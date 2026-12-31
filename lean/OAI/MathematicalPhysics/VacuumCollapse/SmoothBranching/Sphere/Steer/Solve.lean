module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.SteerLayer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Average
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools

/-!
# Steering: angular approximation and pole design

Middle-level toolkit for SB Ab and Xb3. Below deck geometry; no equation
solvers in this file.

* `exists_fit`: on a finite angular band (`good`), smoothly varying right
inverses follow locally from rank hypotheses. Collocation to vector
coordinates; allows disjoint-tag requirement in selecting responses.
* Operations on polynomial readings, Haar approximation targets
`exists_approx` for E (joint jets via `TendsCAt`), two-pass error check
`error_readout`. Error norm ignores primary derivatives to allow arbitrary
fine partitioning in this parameter.
* For I we **don't** approximate. Explicit polynomial readings
(`Pole.reading`) with full control of the marks; these readings exactly
realizable at tangent level up to isotropic offsets in later work.
* `exists_tune`: after the graph construction provides actual angular
wind and gravity with given leading terms, solve for exact marks and
preserve the Lyapunov test by openness. Independent of the graph
mechanism: here K is the normalized gravity shift, B the normalized
wind, both smooth through amplitude zero and with isotropic gravity
offset already removed. Homotopy lifts by extending reserve correction
from endpoint.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Secondary
variable {Ω : Type} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]

open _root_.Set _root_.Filter Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Finite response fit -/

variable {J : Type*}

private theorem greedy {n : ℕ} (tag : J → ℕ) (v : J → V n)
    (span : ∀ N (M : Submodule ℝ (V n)), (∀ i, N ≤ tag i → v i ∈ M) → M = ⊤)
    {k : ℕ} (hk : k ≤ n) :
    ∃ j : Fin k → J, Function.Injective (tag ∘ j) ∧ LinearIndependent ℝ (v ∘ j) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type⟩
  | succ k ih =>
    obtain ⟨j, hj, hv⟩ := ih (Nat.le_of_succ_le hk)
    let M := Submodule.span ℝ (range (v ∘ j))
    have ne : M ≠ ⊤ := by
      intro h
      have he : Module.finrank ℝ M = Fintype.card (Fin k) := finrank_span_eq_card hv
      rw [h, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at he
      exact Nat.ne_of_lt hk he.symm
    obtain ⟨N, hN⟩ := (finite_range (tag ∘ j)).bddAbove
    obtain ⟨i, hi, hv'⟩ : ∃ i, N < tag i ∧ v i ∉ M := by
      by_contra! h
      exact ne (span (N+1) _ h)
    refine ⟨Fin.cons i j, ?_, ?_⟩
    · rw [Fin.comp_cons, Fin.cons_injective_iff]
      exact ⟨fun h => not_le_of_gt hi (hN h), hj⟩
    · rw [Fin.comp_cons]
      exact hv.finCons hv'

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coefficients giving exact synthesis at a. Only finite-dimensional
pointwise smoothness needed for use with any target family. -/
structure Fits (k : ℕ) (M : Submodule ℝ (X → E)) {n : ℕ}
    (v : Fin n → ℝ → X → E) (fit : ℝ → (X → E) → V n) (a : ℝ) : Prop where
  zero : fit a 0 = 0
  exact_fit {w} : w ∈ M → ∑ i, fit a w i • v i a = w
  smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {b : P → ℝ} {f : P → X → E} :
    b p = a → ContDiffAt ℝ k b p →
    (∀ x, ContDiffAt ℝ k (fun q => f q x) p) →
    ContDiffAt ℝ k (fun q => fit (b q) (f q)) p

/-- Pick a finite list of generators with distinct tags, and solve smoothly
nearby for the coefficients realizing any target in the band. -/
theorem exists_fit [FiniteDimensional ℝ E] (M : Submodule ℝ (X → E)) [FiniteDimensional ℝ M]
    (tag : J → ℕ) (v : J → ℝ → X → E) {k : ℕ} {a : ℝ}
    (mem : ∀ i, ∀ᶠ b in 𝓝 a, v i b ∈ M)
    (cd : ∀ i x, ContDiffAt ℝ k (fun b => v i b x) a)
    (span : ∀ N (S : Submodule ℝ (X → E)), S ≤ M → (∀ i, N ≤ tag i → v i a ∈ S) → S = M) :
    ∃ n, ∃ j : Fin n → J, ∃ fit, Function.Injective (tag ∘ j) ∧
      ∀ᶠ b in 𝓝 a, Fits k M (v ∘ j) fit b := by
  obtain ⟨C⟩ : Nonempty (Collocation M (@id (E →ₗ[ℝ] ℝ))) := by
    apply Collocation.nonempty
    intro u hu
    apply (Module.evalEquiv ℝ E).injective
    rw [map_zero]
    exact LinearMap.ext fun f => hu f
  let L : (X → E) →ₗ[ℝ] V C.size :=
    LinearMap.pi fun i => (C.label i).comp (LinearMap.proj (C.point i))
  have lg {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {p : P} {f : P → X → E} (hf : ∀ x, ContDiffAt ℝ k (fun q => f q x) p) :
      ContDiffAt ℝ k (fun q => L (f q)) p :=
    contDiffAt_pi.mpr fun i =>
      (C.label i).toContinuousLinearMap.contDiff.contDiffAt.comp _ (hf (C.point i))
  have ready (N) (T : Submodule ℝ (V C.size)) (h : ∀ i, N ≤ tag i → L (v i a) ∈ T) :
      T = ⊤ := by
    have e := span N (M ⊓ T.comap L) inf_le_left fun i hi =>
      ⟨(mem i).self_of_nhds, h i hi⟩
    apply top_unique
    intro u _
    rw [← C.sample_interp u]
    exact show C.interp u ∈ T.comap L from (inf_eq_left.mp e) (C.interp_mem u)
  obtain ⟨j, hj, h⟩ := greedy tag (fun i => L (v i a)) ready le_rfl
  let A (b : ℝ) : Mat C.size C.size := of fun i z => L (v (j z) b) i
  have hd : (A a).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp h)).ne_zero
  have ha : ContDiffAt ℝ k A a := contDiffAt_matrix.mpr fun i z =>
    contDiffAt_pi.mp (lg (cd (j z))) i
  refine ⟨_, j, fun b w => (A b)⁻¹ *ᵥ L w, hj, ?_⟩
  filter_upwards [eventually_all.mpr (fun i => mem (j i)),
    ha.eventually (by simp), ha.matrix_det.continuousAt.eventually_ne hd] with b hm hb hd
  refine ⟨?_, ?_, ?_⟩
  · rw [map_zero, mulVec_zero]
  · intro w hw
    apply C.ext_sample (M.sum_mem fun i _ => M.smul_mem _ (hm i)) hw
    intro i
    let u := (A b)⁻¹ *ᵥ L w
    have e : A b *ᵥ u = L w := by
      dsimp only [u]
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
        one_mulVec]
    change L (∑ z, u z • v (j z) b) i = L w i
    rw [map_sum, Finset.sum_apply, ← e]
    exact Finset.sum_congr rfl fun z _ => by
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
  · intro P _ _ p b' f e h' hf
    subst b
    exact ((hb.matrix_inv hd).comp _ h').matrix_mulVec (lg hf)

/-! ## Frame band operations -/

variable {n : ℕ}

theorem good_framed {v : V 3 → Trip} (h : APoly n (framed v)) : framed v ∈ good n :=
  mem_good.mpr ⟨h, _, rfl⟩

theorem good_mono {m : ℕ} (hle : m ≤ n) : good m ≤ good n :=
  fun _ h => let ⟨h, l⟩ := mem_good.mp h; mem_good.mpr ⟨h.mono hle, l⟩

theorem framed_ext {v w : V 3 → Trip} (h : framed v = framed w)
    {θ : V 3} (hθ : rad θ = 1) (hv : θ ⬝ᵥ (v θ).2.2 = 0)
    (hw : θ ⬝ᵥ (w θ).2.2 = 0) : v θ = w θ := by
  obtain ⟨g, rfl⟩ := SO.exists_ang hθ
  have h := congrFun h g
  simp only [framed, Prod.mk.injEq] at h
  obtain ⟨e, f, d⟩ := h
  exact Prod.ext e (Prod.ext f (by rw [← SO.up_down g hv, d, SO.up_down g hw]))

theorem framed_congr {v w : V 3 → Trip} (h : ∀ θ, rad θ = 1 → v θ = w θ) :
    framed v = framed w := by
  funext g
  rw [framed, framed, h _ (SO.rad_ang g)]

theorem frame_down_project (g : SO) (v : V 3) :
    (SO.up g)ᵀ *ᵥ project (SO.ang g) v = (SO.up g)ᵀ *ᵥ v := by
  rw [project, mulVec_sub, mulVec_smul, SO.down_ang, smul_zero, sub_zero]

theorem poly_fst {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    {v : SO → F × G} (h : APoly n v) : APoly n (fun g => (v g).1) :=
  h.map (LinearMap.fst ..)

theorem poly_snd {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    {v : SO → F × G} (h : APoly n v) : APoly n (fun g => (v g).2) :=
  h.map (LinearMap.snd ..)

/-- Ambient polynomial ⇒ polynomial framed (one extra degree). -/
theorem good_project {v : V 3 → Trip} (h : APoly n (fun g => v (SO.ang g))) :
    framed (fun θ => ((v θ).1, (v θ).2.1, project θ (v θ).2.2)) ∈ good (1+n) := by
  have l : n ≤ 1 + n := Nat.le_add_left ..
  apply good_framed
  unfold framed
  simp only [frame_down_project]
  refine (poly_fst (h.mono l)).pair ((poly_fst (poly_snd (h.mono l))).pair ?_)
  exact IsPoly.pi fun i => IsPoly.sum (s := Finset.univ) fun j _ =>
    (IsPoly.rot j i.castSucc).mul ((poly_snd (poly_snd h)).apply j)

theorem good_zero_order {f : SO → Trio} (hf : f ∈ good 0) (g : SO) :
    f g = ((f 1).1, (f 1).2.1, 0) := by
  obtain ⟨⟨L, hL⟩, v, hv⟩ := mem_good.mp hf
  have c (h : SO) : f h = f 1 := by
    rw [← hL, ← hL]
    exact congrArg L (funext fun _ => by simp [monom])
  rw [c g]
  obtain ⟨h, ha, hu⟩ : ∃ h : SO, SO.ang h = SO.ang 1 ∧ SO.up h = -SO.up 1 := by
    let D := diagonal ![-1, -1, (1:ℝ)]
    have hd : D ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
      unfold D
      rw [det_diagonal, diagonal_transpose, diagonal_mul_diagonal]
      constructor
      · rw [← diagonal_one]; congr 1; ext i; fin_cases i <;> norm_num
      · rw [Fin.prod_univ_three]
        change (-1 : ℝ) * -1 * 1 = 1
        norm_num
    refine ⟨⟨D, hd⟩, ?_, ?_⟩
    · funext i
      change D i 2 = (1 : Mat 3 3) i 2
      fin_cases i <;> rfl
    · ext i j
      change D i j.castSucc = -(1 : Mat 3 3) i j.castSucc
      fin_cases i <;> fin_cases j <;> simp [D, Matrix.one_apply]
  subst f
  have e := congrArg (fun t => t.2.2) (c h)
  simp only [framed, ha, hu, transpose_neg, neg_mulVec] at e
  exact Prod.ext rfl (Prod.ext rfl (neg_eq_self.mp e))

/-- Allowed scalar fields on the band. -/
def scalar (n : ℕ) (A : SO → ℝ) : Prop :=
  APoly n A ∧ ∃ v : V 3 → ℝ, ∀ g, v (SO.ang g) = A g

/-- Allowed tangent components on the band. -/
def vector (n : ℕ) (b : SO → V 2) : Prop :=
  APoly n b ∧ ∃ v : V 3 → V 3, ∀ g, (SO.up g)ᵀ *ᵥ v (SO.ang g) = b g

theorem scalar_zero : scalar n (fun _ => 0) :=
  ⟨IsPoly.const _, fun _ => 0, fun _ => rfl⟩

theorem vector_zero : vector n (fun _ => 0) :=
  ⟨IsPoly.const _, fun _ => 0, fun _ => mulVec_zero _⟩

theorem good_iff {f : SO → Trio} :
    f ∈ good n ↔ scalar n (fun g => (f g).1) ∧ scalar n (fun g => (f g).2.1) ∧
      vector n (fun g => (f g).2.2) := by
  rw [mem_good]
  constructor
  · rintro ⟨h, v, rfl⟩
    exact ⟨⟨poly_fst h, fun θ => (v θ).1, fun _ => rfl⟩,
      ⟨poly_fst (poly_snd h), fun θ => (v θ).2.1, fun _ => rfl⟩,
      poly_snd (poly_snd h), fun θ => (v θ).2.2, fun _ => rfl⟩
  · rintro ⟨⟨a, v, hv⟩, ⟨b, w, hw⟩, c, z, hz⟩
    exact ⟨a.pair (b.pair c), fun θ => (v θ, w θ, z θ),
      funext fun g => Prod.ext (hv g) (Prod.ext (hw g) (hz g))⟩

/-! ## Approximate E readings

Error norm includes secondary parameter derivatives, not primary derivatives:
this is important when patching over primary settings.
-/

/-- Require a property throughout the germ along the indicated fibers. -/
def Along {Y : Type*} [TopologicalSpace Y] (K : Set Y) (a : ℝ) (P : ℝ × Y → Prop) : Prop :=
  ∀ y ∈ K, ∀ᶠ p in 𝓝 (a, y), P p

theorem Along.mono {Y : Type*} [TopologicalSpace Y] {K : Set Y} {a : ℝ} {P Q : ℝ × Y → Prop}
    (h : Along K a P) (le : ∀ p, P p → Q p) : Along K a Q :=
  fun y hy => (h y hy).mono le

theorem Along.eventually {Y : Type*} [TopologicalSpace Y] {K : Set Y} {a : ℝ} {P : ℝ × Y → Prop}
    (h : Along K a P) (hc : IsCompact K) : ∀ᶠ b in 𝓝 a, Along K b P :=
  hc.eventually_forall_of_forall_eventually fun y hy => (h y hy).eventually_nhds

abbrev Setting (Ω : Type) := ℝ × Ω
abbrev Entry (Ω : Type) := Setting Ω → V 3 → Trip

def slice (T : Entry Ω) (a : ℝ) (z : Ω × V 3) : Trip :=
  T (a, z.1) (dir z.2)

/-- Approximation with exact control of an identically vanishing value
(first reading). -/
structure Hit (j : ℕ) (T R : Entry Ω) (e : ℝ) (p : Setting Ω) : Prop where
  value : (∀ θ, rad θ = 1 → (T p θ).1 = 0) → ∀ θ, rad θ = 1 → (R p θ).1 = 0
  jet : ∀ θ, rad θ = 1 →
    let f := slice R p.1 - slice T p.1
    ContDiffAt ℝ j f (p.2, θ) ∧ jnorm j f (p.2, θ) ≤ e

/-- Nonzero on unit sphere. -/
theorem ne_of_rad {θ : V 3} (h : rad θ = 1) : θ ≠ 0 :=
  rad_pos_iff.mp (h.symm ▸ zero_lt_one)

namespace Hit
variable {j : ℕ} {T R S : Entry Ω} {e : ℝ} {p : Setting Ω}

theorem congr_slice (h : Hit j T R e p)
    (eq : ∀ᶠ w in 𝓝 p.2, ∀ θ, rad θ = 1 → S (p.1, w) θ = R (p.1, w) θ) :
    Hit j T S e p where
  value h0 θ hθ := by
    rw [show S p θ = R p θ from eq.self_of_nhds θ hθ]; exact h.value h0 θ hθ
  jet θ hθ := by
    have f : slice S p.1 =ᶠ[𝓝 (p.2, θ)] slice R p.1 := by
      filter_upwards [continuousAt_fst.eventually eq,
        continuousAt_snd.eventually (eventually_ne_nhds (ne_of_rad hθ))]
        with _ h1 h2 using h1 _ (rad_dir h2)
    obtain ⟨hs, he⟩ := h.jet θ hθ
    have g := f.sub (EventuallyEq.refl _ (slice T p.1))
    exact ⟨hs.congr_of_eventuallyEq g, (jnorm_congr g).trans_le he⟩

theorem congr (h : Hit j T R e p)
    (eq : ∀ᶠ q in 𝓝 p, ∀ θ, rad θ = 1 → S q θ = R q θ) :
    Hit j T S e p :=
  h.congr_slice ((continuousAt_const.prodMk continuousAt_id).eventually eq)

theorem blend (h : Hit j T R e p) (h' : Hit j T S e p)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (he : c+d=1) :
    Hit j T (c • R + d • S) e p where
  value h0 θ hθ := by
    change c * (R p θ).1 + d * (S p θ).1 = 0
    rw [h.value h0 _ hθ, h'.value h0 _ hθ, mul_zero, mul_zero, add_zero]
  jet θ hθ := by
    have id : slice (c • R + d • S) p.1 - slice T p.1 =
        c • (slice R p.1 - slice T p.1) + d • (slice S p.1 - slice T p.1) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, he, one_smul]; rfl
    obtain ⟨hR, leR⟩ := h.jet θ hθ
    obtain ⟨hS, leS⟩ := h'.jet θ hθ
    rw [id]
    have h₁ := hR.const_smul c
    have h₂ := hS.const_smul d
    refine ⟨h₁.add h₂, le_trans (jnorm_add h₁ h₂) ?_⟩
    rw [jnorm_const_smul _ hR, jnorm_const_smul _ hS, Real.norm_of_nonneg hc,
      Real.norm_of_nonneg hd]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left leR hc)
      (mul_le_mul_of_nonneg_left leS hd))
    rw [← add_mul, he, one_mul]

end Hit

def Van (T : Entry Ω) (p : Setting Ω) : Prop :=
  ∀ θ, rad θ = 1 → T p θ = 0

structure Valid (k : ℕ) (T : Entry Ω) (p : Setting Ω) : Prop where
  cd : ∀ θ, rad θ = 1 → ContDiffAt ℝ k (Function.uncurry T) (p, θ)
  tan : ∀ θ, rad θ = 1 → θ ⬝ᵥ (T p θ).2.2 = 0

structure Approximant (k j n : ℕ) (T R : Entry Ω) (e : ℝ) (p : Setting Ω) : Prop where
  valid : Valid k R p
  good : framed (R p) ∈ good n
  hit : Hit j T R e p
  van : Van T p → Van R p

namespace Avg

variable {k j : ℕ} {T : Entry Ω} {p : Setting Ω} {θ : V 3}

private def raw (T : Entry Ω) (n : ℕ) (z : Setting Ω × V 3) : Trip :=
  (cartAvg n (fun u => (T u.1 u.2).1) z, cartAvg n (fun u => (T u.1 u.2).2) z)

private def finish (z : V 3 × Trip) : Trip :=
  (z.2.1, z.2.2.1, project z.1 z.2.2.2)

private theorem finish_cd (z) : ContDiffAt ℝ k finish z :=
  contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.fst.prodMk
    (contDiffAt_snd.snd.snd.sub
      ((contDiffAt_fst.dotProduct contDiffAt_snd.snd.snd).smul contDiffAt_fst)))

private def avEntry (T : Entry Ω) (n : ℕ) : Entry Ω :=
  fun p θ => finish (θ, raw T n (p, θ))

private theorem reg (h : Valid k T p) (hθ : rad θ = 1) :
    (∀ n, ContDiffAt ℝ k (raw T n) (p, θ)) ∧
      TendsCAt k atTop (raw T) (Function.uncurry T) (p, θ) := by
  have hc := fun g : SO => h.cd _ ((SO.rad_mulVec g θ).trans hθ)
  obtain ⟨a, b⟩ := cartAvg_reg (p := (p, θ)) (fun g => (hc g).fst)
  obtain ⟨c, d⟩ := cartAvg_reg (p := (p, θ)) (fun g => (hc g).snd)
  exact ⟨fun n => (a n).prodMk (c n), b.prodMk d⟩

private theorem valid (h : Valid k T p) : Valid k (avEntry T n) p where
  cd _ hθ := (finish_cd _).comp _ (contDiffAt_snd.prodMk ((reg h hθ).1 n))
  tan _ hθ := dot_project hθ _

private theorem mem (h : Valid k T p) : framed (avEntry T n p) ∈ good (1+n*2) := by
  have hc : Continuous (fun g => T p (SO.ang g)) := continuous_iff_continuousAt.mpr
    fun g => (h.cd _ (SO.rad_ang g)).continuousAt.tendsto.comp
      (continuousAt_const.prodMk SO.continuous_ang.continuousAt)
  apply good_project (v := fun θ => raw T n (p, θ))
  exact IsPoly.pair (cartAvg_ang n hc.fst) (cartAvg_ang n hc.snd)

omit [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] in
private theorem value (h : ∀ θ, rad θ = 1 → (T p θ).1 = 0) (θ : V 3) (hθ : rad θ = 1) :
    (avEntry T n p θ).1 = 0 := by
  change cartAvg n (fun z => (T z.1 z.2).1) (p, θ) = 0
  apply cartAvg_zero; exact fun g => h _ ((SO.rad_mulVec g θ).trans hθ)

omit [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] in
private theorem van (h : Van T p) : Van (avEntry T n) p := by
  intro θ hθ
  have hc := fun g : SO => h _ ((SO.rad_mulVec g θ).trans hθ)
  have r : raw T n (p, θ) = 0 := by
    simp only [raw, Prod.mk_eq_zero]
    constructor <;> apply cartAvg_zero
    · exact fun g => congrArg Prod.fst (hc g)
    · exact fun g => congrArg Prod.snd (hc g)
  rw [avEntry, r]
  exact Prod.ext rfl (Prod.ext rfl (show project θ 0 = 0 by simp [project]))

private theorem convergence {a : ℝ} {w : Ω} (h : ∀ᶠ p in 𝓝 (a, w), Valid k T p)
    (hθ : rad θ = 1) {ι : Type} {l : Filter ι} {b : ι → ℝ} {N : ι → ℕ}
    (hb : Tendsto b l (𝓝 a)) (hn : Tendsto N l atTop) :
    TendsCAt k l (fun i => slice (avEntry T (N i)) (b i) - slice T (b i)) 0 (w, θ) := by
  have hd : ContDiffAt ℝ k (fun z : Ω × V 3 => dir z.2) (w, θ) :=
    (contDiffAt_dir (ne_of_rad hθ)).comp (w, θ) contDiffAt_snd
  have base := ((tendsCAt_const hb).prodMk tendsCAt_fst).prodMk hd.tendsCAt
  have ht : Valid k T (a, w) := h.self_of_nhds
  have hr := rad_dir (ne_of_rad hθ)
  have toRaw := base.andThen ((reg ht hr).2.reindex hn)
  have toAvg := (hd.tendsCAt.prodMk toRaw).post (finish_cd _)
  have toT := base.post (ht.cd _ hr)
  refine (toAvg.sub toT).congr (Eventually.of_forall fun _ => rfl) ?_
  have hf : ContinuousAt (fun z : Ω × V 3 => (a, z.1)) (w, θ) :=
    continuousAt_const.prodMk continuousAt_fst
  filter_upwards [hf.eventually h, continuousAt_snd.eventually
    (eventually_ne_nhds (ne_of_rad hθ))] with z hz hn
  apply sub_eq_zero.mpr
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change project (dir z.2) (T (a, z.1) (dir z.2)).2.2 = _
  rw [project, hz.tan _ (rad_dir hn), zero_smul, sub_zero]
  rfl

end Avg

variable [Secondary Ω]

open Avg in
/-- Approximate on a polynomial band uniformly near one primary setting. -/
theorem exists_approx {k j : ℕ} {T : Entry Ω} {a : ℝ} (h : Along (rack Ω) a (Valid k T))
    (hj : j ≤ k) {e : ℝ → ℝ} (he : ContinuousAt e a) (hp : 0 < e a) :
    ∃ m R, Along (rack Ω) a fun p => Approximant k j m T R (e p.1) p := by
  let P (i : ℕ) (z : Setting Ω × V 3) : Prop :=
    let f := slice (avEntry T i) z.1.1 - slice T z.1.1
    ContDiffAt ℝ j f (z.1.2, z.2) ∧ jnorm j f (z.1.2, z.2) ≤ e z.1.1
  have hc := (isCompact_singleton (x := a)).prod (Secondary.compact (Ω := Ω))
  have hc := hc.prod (isCompact_rad_eq (n := 3) 1)
  have hh : ∀ᶠ i in (atTop : Filter ℕ) ×ˢ
      𝓝ˢ (({a} ×ˢ rack Ω) ×ˢ {θ : V 3 | rad θ = 1}), P i.1 i.2 := by
    rw [hc.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    rintro ⟨⟨c, w⟩, θ⟩ ⟨⟨e', hw⟩, hθ⟩
    change c = a at e'
    subst c
    let l := (atTop : Filter ℕ) ×ˢ 𝓝 ((a, w), θ)
    have hz : Tendsto Prod.snd l (𝓝 ((a, w), θ)) := tendsto_snd
    have hz' := tendsto_id.prodMk (hz.fst_nhds.snd_nhds.prodMk_nhds hz.snd_nhds)
    have ht := convergence (h w hw) hθ hz.fst_nhds.fst_nhds tendsto_fst
    have le : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
    have h0 : jnorm j (0 : Ω × V 3 → Trip) (w, θ) = 0 :=
      (jnorm_const ..).trans (norm_zero)
    have lt := ((ht.tendsto_jnorm le).comp hz').eventually_lt
      (he.tendsto.comp hz.fst_nhds.fst_nhds) (h0.trans_lt hp)
    exact ((hz'.eventually (ht.eventually_contDiffAt le (by simp))).and lt).mono
      fun _ ⟨g, r⟩ => ⟨g, r.le⟩
  obtain ⟨n, hn⟩ := hh.curry.exists
  refine ⟨1+n*2, avEntry T n, fun w hw => ?_⟩
  have jet : ∀ᶠ p in 𝓝 (a, w), ∀ θ, rad θ = 1 → P n (p, θ) :=
    (isCompact_rad_eq _).eventually_forall_of_forall_eventually fun θ hθ =>
      hn.filter_mono (nhds_le_nhdsSet
        (show ((a, w), θ) ∈ ({a} ×ˢ rack Ω) ×ˢ {θ | rad θ = 1} from ⟨⟨rfl, hw⟩, hθ⟩))
  exact (jet.and (h w hw)).mono fun _ ⟨hg, ht⟩ =>
    ⟨valid ht, mem ht, ⟨value, hg⟩, van⟩

/-! ## I pole design

A low-band field realizing arbitrary marks. The form
`(-sp θ · v, θ₀ • v)` simplifies horizontals and the Lyapunov test.
We include some general facts for reading off marks from the wind.
-/

namespace Pole
open scoped RealArith SmoothAt

/-- At each of north (true), south (false):
gravity, horizontal value, horizontal Jacobian by columns. -/
abbrev Mark := Bool → ℝ × V 2 × (Fin 2 → V 2)

def sign : Bool → ℝ := fun b => if b then 1 else -1

def pt (b : Bool) : V 3 := tx (sign b) 0

def axis (i : Fin 2) : V 3 := tx 0 (Pi.single i 1)

def marks (K : V 3 → ℝ) (B : V 3 → V 3) : Mark :=
  fun b => (K (pt b), sp (B (pt b)), fun i => sp (fderiv ℝ B (pt b) (axis i)))

def sel (b : Bool) (x : ℝ) : ℝ := (1 + sign b * x) / 2

def heat (m : Mark) (θ : V 3) : ℝ :=
  ∑ b, sel b (θ 0) * (m b).1

def lift (m : Mark) (θ : V 3) : V 2 :=
  ∑ b, (sel b (θ 0) * sign b) • ((m b).2.1 + ∑ i, (sp θ i) • (m b).2.2 i)

def wind (m : Mark) (θ : V 3) : V 3 :=
  tx (-(sp θ ⬝ᵥ lift m θ)) (θ 0 • lift m θ)

/-- Unit-amplitude anisotropic part of I metric readings. -/
def reading (m : Mark) (θ : V 3) : Trip :=
  (0, heat m θ, -wind m θ)

def rate (d : ℝ) (b : Bool) (i : Fin 2) : ℝ :=
  if b then if i = 0 then 1+d else 1-d else -1

/-- Desired marks, excluding spherical shift. -/
def goal (d e : ℝ) : Mark :=
  fun b => (if b then 0 else e, 0, fun i => rate d b i • Pi.single i 1)

theorem sign_mul (b) : sign b * sign b = 1 := by cases b <;> simp [sign]

theorem sign_ne (b) : sign b ≠ 0 := left_ne_zero_of_mul ((sign_mul b).symm ▸ one_ne_zero)

theorem dot (x y : V 3) : x ⬝ᵥ y = x 0 * y 0 + sp x ⬝ᵥ sp y := Fin.sum_univ_succ _

@[simp] theorem pt_0 (b) : pt b 0 = sign b := rfl

@[simp] theorem sp_pt (b) : sp (pt b) = 0 := sp_tx ..

theorem rad_pt (b) : rad (pt b) = 1 := by
  rw [rad_eq_one, dot, sp_pt, dotProduct_zero, add_zero, pt_0, sign_mul]

theorem dot_wind (m θ) : θ ⬝ᵥ wind m θ = 0 := by
  rw [dot, wind, sp_tx, tx_zero, dotProduct_smul, smul_eq_mul, mul_neg, neg_add_cancel]

theorem reading_tan (m θ) : θ ⬝ᵥ (reading m θ).2.2 = 0 :=
  (dotProduct_neg ..).trans (by rw [dot_wind, neg_zero])

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : P} {m : P → Mark} {f : P → V 3} {k : ℕ∞ω}

theorem heat_cd (hm : ContDiffAt ℝ k m p) (hf : ContDiffAt ℝ k f p) :
    ContDiffAt ℝ k (fun z => heat (m z) (f z)) p := by
  unfold heat sel
  smooth_at

theorem wind_cd (hm : ContDiffAt ℝ k m p) (hf : ContDiffAt ℝ k f p) :
    ContDiffAt ℝ k (fun z => wind (m z) (f z)) p := by
  have h : ContDiffAt ℝ k (fun z => lift (m z) (f z)) p := by
    unfold lift sel
    smooth_at
  exact ((hf.sp.dotProduct h).neg).tx ((contDiffAt_pi.mp hf 0).smul h)

theorem reading_cd (hm : ContDiffAt ℝ k m p) (hf : ContDiffAt ℝ k f p) :
    ContDiffAt ℝ k (fun z => reading (m z) (f z)) p :=
  contDiffAt_const.prodMk ((heat_cd hm hf).prodMk (wind_cd hm hf).neg)

theorem goal_cd {d e : P → ℝ} (hd : ContDiffAt ℝ k d p) (he : ContDiffAt ℝ k e p) :
    ContDiffAt ℝ k (fun z => goal (d z) (e z)) p := by
  refine contDiffAt_pi.mpr fun b => ContDiffAt.prodMk ?_ (contDiffAt_const.prodMk
    (contDiffAt_pi.mpr fun i => ContDiffAt.smul
      (show ContDiffAt ℝ k (fun z => rate (d z) b i) p from ?_) contDiffAt_const))
  · cases b
    · exact he
    · exact contDiffAt_const
  · unfold rate; split_ifs <;> smooth_at

theorem good_reading (m) : framed (reading m) ∈ good 4 := by
  have ang (i) : APoly 1 (fun g => SO.ang g i) := IsPoly.rot i 2
  have u (i : Fin 2) : APoly 1 (fun g => sp (SO.ang g) i) := ang i.succ
  have s (b) : APoly 1 (fun g => sel b (SO.ang g 0)) := by
    simp only [sel, div_eq_mul_inv]
    exact ((IsPoly.const 1).add ((ang 0).const_mul _)).mul_const _
  have a : APoly 1 (fun g => heat m (SO.ang g)) :=
    IsPoly.sum fun _ _ => (s _).mul_const _
  have l : APoly 2 (fun g => lift m (SO.ang g)) :=
    IsPoly.sum fun _ _ => ((s _).mul_const _).smul
      ((IsPoly.const _).add (IsPoly.sum fun i _ => (u i).smul_const _))
  have d : APoly 3 (fun g => sp (SO.ang g) ⬝ᵥ lift m (SO.ang g)) :=
    IsPoly.sum fun i _ => (u i).mul (l.apply i)
  have b : APoly 3 (fun g => wind m (SO.ang g)) :=
    (d.neg.pair ((ang 0).smul l)).map (txCLE 2).toLinearMap
  have h : APoly 3 (fun g => reading m (SO.ang g)) :=
    (IsPoly.const _).pair ((a.mono (by decide : 1 ≤ 3)).pair b.neg)
  simpa only [project, reading_tan, zero_smul, sub_zero, Prod.mk.eta] using good_project h

theorem sel_sign (a b : Bool) : sel a (sign b) = if a = b then 1 else 0 := by
  cases a <;> cases b <;> norm_num [sel, sign]

theorem heat_pt (m b) : heat m (pt b) = (m b).1 := by
  simp [heat, sel_sign]

theorem sp_wind_tx (m b u) : sp (wind m (tx (sign b) u)) =
    (m b).2.1 + ∑ i, u i • (m b).2.2 i := by
  simp only [wind, lift, sp_tx, tx_zero, sel_sign, ite_mul, one_mul, zero_mul, ite_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_smul, sign_mul, one_smul]

theorem sp_wind_pt (m b) : sp (wind m (pt b)) = (m b).2.1 := by
  simp [pt, sp_wind_tx]

theorem D_wind (m b u) : sp (fderiv ℝ (wind m) (pt b) (tx 0 u)) =
    ∑ i, u i • (m b).2.2 i := by
  have hf : ContDiffAt ℝ 1 (wind m) (pt b) := wind_cd contDiffAt_const contDiffAt_id
  have h : HasDerivAt (fun t : ℝ => tx (sign b) (t • u)) (tx 0 u) 0 :=
    (hasDerivAt_const ..).tx (by simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const u)
  have hc := (hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 h
    (by simp [pt])
  apply hc.sp.unique
  simp only [Function.comp_apply, sp_wind_tx, Pi.smul_apply, smul_eq_mul, mul_smul,
    ← Finset.smul_sum]
  exact HasDerivAt.const_add _ (by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const (∑ i, u i • (m b).2.2 i))

theorem design_marks (m) : marks (heat m) (wind m) = m := by
  funext b
  exact Prod.ext (heat_pt m b) (Prod.ext (sp_wind_pt m b)
    (funext fun i => by simp [marks, axis, D_wind, Pi.single_apply]))

theorem goal_pos {d : ℝ} (hd : |d| < 1) (e b) {u : V 2} (hu : u ≠ 0) :
    0 < sign b * (u ⬝ᵥ ∑ i, u i • (goal d e b).2.2 i) := by
  have r (i) : 0 < sign b * rate d b i := by
    rw [abs_lt] at hd
    cases b <;> simp [sign, rate]
    split <;> rarith [hd.1, hd.2]
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h; exact hu (funext h)
  suffices 0 < ∑ i, sign b * rate d b i * u i ^ 2 by
    simp only [goal, dotProduct_sum, dotProduct_smul, dotProduct_single,
      smul_eq_mul, Finset.mul_sum]
    exact this.trans_eq (Finset.sum_congr rfl (fun _ _ => by ring))
  exact Finset.sum_pos' (fun j _ => mul_nonneg (r j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (r i) (sq_pos_of_ne_zero hi)⟩

theorem goal_lyap {d : ℝ} (hd : |d| < 1) (e) {θ : V 3} (hθ : rad θ = 1)
    (hne : sp θ ≠ 0) : wind (goal d e) θ 0 < 0 := by
  have h0 : |θ 0| ≤ 1 :=
    ((norm_le_pi_norm θ 0).trans (norm_le_rad θ)).trans_eq hθ
  have hn (b) : 0 ≤ sel b (θ 0) := by
    rw [abs_le] at h0
    cases b <;> simp [sel, sign] <;> rarith [h0.1, h0.2]
  obtain ⟨b, hb⟩ : ∃ b, 0 < sel b (θ 0) := by
    by_contra! h
    simp [sel, sign] at h
    rarith [h.1, h.2]
  have val (b) : (goal d e b).2.1 = 0 := rfl
  rw [wind, tx_zero, neg_lt_zero, lift, dotProduct_sum]
  simp only [val, zero_add]
  simp_rw [show ∀ a (v : V 2), sp θ ⬝ᵥ a • v = (a:ℝ) * (sp θ ⬝ᵥ v) from
    fun _ _ => dotProduct_smul ..]
  simp_rw [mul_assoc]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hn i) (goal_pos hd e i hne).le)
    ⟨b, Finset.mem_univ _, mul_pos hb (goal_pos hd e b hne)⟩

theorem sp_zero {θ : V 3} (hθ : rad θ = 1) (hu : sp θ = 0) : ∃ b, θ = pt b := by
  have h : θ 0 ^ 2 = 1 := by
    rw [← rad_eq_one.mp hθ, dot, hu, dotProduct_zero, add_zero, sq]
  rw [sq_eq_one_iff] at h
  rw [← tx_sp θ, hu]
  rcases h with h|h <;> rw [h]
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

/-! ### Differentiating on the sphere -/

theorem deriv_radialize {x v : V 3} (hx : rad x = 1) (hv : x ⬝ᵥ v = 0)
    {g : V 3 → V 3} (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (g ∘ dir) x v = fderiv ℝ g x v := by
  rw [fderiv_comp x ((dir_eq hx).symm ▸ hg : DifferentiableAt ℝ g (dir x))
      (differentiableAt_dir (ne_of_rad hx)), ContinuousLinearMap.comp_apply,
    fderiv_dir (ne_of_rad hx), dir_eq hx, hv, hx, zero_smul, sub_zero,
    inv_one, one_smul]

theorem deriv_eq {g h : V 3 → V 3} {x v : V 3}
    (e : ∀ θ, rad θ = 1 → g θ = h θ) (hx : rad x = 1) (hv : x ⬝ᵥ v = 0)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    fderiv ℝ g x v = fderiv ℝ h x v := by
  have h : g ∘ dir =ᶠ[𝓝 x] h ∘ dir :=
    (eventually_ne_nhds (ne_of_rad hx)).mono fun _ hu => e _ (rad_dir hu)
  rw [← deriv_radialize hx hv hg, ← deriv_radialize hx hv hh, h.fderiv_eq]

theorem axis_tan (b i) : pt b ⬝ᵥ axis i = 0 := by
  rw [dot, sp_pt, zero_dotProduct, axis, tx_zero, mul_zero, add_zero]

theorem eq_of_sp (b) {u : V 3} (ht : pt b ⬝ᵥ u = 0) :
    u = tx 0 (sp u) := by
  rw [dot, sp_pt, zero_dotProduct, add_zero, pt_0] at ht
  rw [← (mul_eq_zero.mp ht).resolve_left (sign_ne b), tx_sp]

theorem marks_congr {K K' : V 3 → ℝ} {B B' : V 3 → V 3}
    (h : ∀ θ, rad θ = 1 → K θ = K' θ ∧ B θ = B' θ)
    (hd : ∀ b, DifferentiableAt ℝ B (pt b))
    (hd' : ∀ b, DifferentiableAt ℝ B' (pt b)) :
    marks K B = marks K' B' := by
  funext b
  have e₁ := h _ (rad_pt b)
  exact Prod.ext e₁.1 (Prod.ext (congrArg sp e₁.2) (funext fun i =>
    congrArg sp (deriv_eq (fun θ ht => (h θ ht).2) (rad_pt b) (axis_tan b i)
      (hd b) (hd' b))))

theorem marks_design {K : V 3 → ℝ} {B : V 3 → V 3} {m : Mark}
    (h : ∀ θ, rad θ = 1 → K θ = heat m θ ∧ B θ = wind m θ)
    (hd : ∀ b, DifferentiableAt ℝ B (pt b)) :
    marks K B = m := by
  have hw b : ContDiffAt ℝ 1 (wind m) (pt b) :=
    Pole.wind_cd contDiffAt_const contDiffAt_id
  exact (marks_congr h hd (fun b => (hw b).differentiableAt one_ne_zero)).trans (design_marks m)

theorem marks_deriv (K : V 3 → ℝ) (B : V 3 → V 3) (b u) :
    sp (fderiv ℝ B (pt b) (tx 0 u)) = ∑ i, u i • (marks K B b).2.2 i := by
  have h : tx 0 u = ∑ i, u i • axis i := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp [axis, Pi.single_apply]
  rw [h]
  funext j
  simp only [map_sum, map_smul, marks, sp_apply, Finset.sum_apply, Pi.smul_apply]

/-! ### Openness of the polar Lyapunov test -/

private theorem tends_dot {ι : Type*} {l : Filter ι} {x y : ι → V n} {a b}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => x i ⬝ᵥ y i) l (𝓝 (a ⬝ᵥ b)) := by
  exact tendsto_finsetSum _ fun j _ =>
    (tendsto_pi_nhds.mp hx j).mul (tendsto_pi_nhds.mp hy j)

theorem lyap_marks {ι : Type*} {l : Filter ι} {B : ι → V 3 → V 3} {g : V 3 → V 3}
    (h : ∀ θ, rad θ = 1 → TendsCAt 1 l B g θ) {d e : ℝ} (hd : |d| < 1)
    {K : V 3 → ℝ} (hm : marks K g = goal d e)
    (hl : ∀ θ, rad θ = 1 → (∀ b, θ ≠ pt b) → g θ 0 < 0) :
    ∀ᶠ i in l, ∀ θ, rad θ = 1 → (∀ b, θ ≠ pt b) → (∀ b, B i (pt b) = 0) →
      θ ⬝ᵥ B i θ = 0 → B i θ 0 < 0 := by
  refine ev_all_ultra fun u hu θ => Ultrafilter.eventually_imp.mpr fun ht =>
    Ultrafilter.eventually_imp.mpr fun hn => Ultrafilter.eventually_imp.mpr fun hp =>
    Ultrafilter.eventually_imp.mpr fun htan => ?_
  obtain ⟨x, hx, hθ⟩ := compact_lim (isCompact_rad_eq _) ht
  have h := (h x hx).filter_mono hu
  by_cases hu : sp x ≠ 0
  · have hc := tendsto_pi_nhds.mp (h.tendsto_apply hθ) 0
    have hn' b : x ≠ pt b := fun e => hu (by rw [e, sp_pt])
    exact hc.eventually (eventually_lt_nhds (hl _ hx hn'))
  obtain ⟨b, rfl⟩ := sp_zero hx (not_not.mp hu)
  let c := fun i => (rad (θ i - pt b))⁻¹
  obtain ⟨v, hv, hv'⟩ := compact_lim (isCompact_rad_eq _)
    (hn.mono fun i h => rad_dir (sub_ne_zero.mpr (h b)))
  change Tendsto (fun i => c i • (θ i - pt b)) _ _ at hv'
  have htang : pt b ⬝ᵥ v = 0 := by
    have h₀ : (pt b + pt b) ⬝ᵥ v = 0 := by
      refine tendsto_nhds_unique (tends_dot (hθ.add_const (pt b)) hv')
        (tendsto_const_nhds.congr' (ht.mono fun i hi => ?_))
      dsimp only
      rw [dotProduct_smul, add_dotProduct, dotProduct_sub, dotProduct_sub,
        rad_eq_one.mp hi, rad_eq_one.mp hx, dotProduct_comm (pt b) (θ i),
        ← add_sub_assoc, sub_add_cancel, sub_self, smul_zero]
    rw [add_dotProduct] at h₀
    rarith [h₀]
  have pos : 0 < pt b 0 * (sp v ⬝ᵥ sp (fderiv ℝ g (pt b) v)) := by
    have he := eq_of_sp b htang
    rw [he, sp_tx, marks_deriv K g, hm]
    apply goal_pos hd
    intro hz
    exact ne_of_rad hv (by rw [he, hz, tx_zero_zero])
  have hs {x : ι → V 3} {a} (hx : Tendsto x u (𝓝 a)) :
      Tendsto (fun i => sp (x i)) u (𝓝 (sp a)) := (continuous_sp.tendsto a).comp hx
  have hp' := (tendsto_pi_nhds.mp hθ 0).mul (tends_dot (hs hv')
    (hs (h.tendsto_smul_sub tendsto_const_nhds hθ hv')))
  filter_upwards [hp, htan, hp'.eventually (eventually_gt_nhds pos)] with i hi ht hp
  rw [dot, add_comm, add_eq_zero_iff_eq_neg] at ht
  rw [hi, sub_zero, sp_smul, sp_smul, sp_sub, sp_pt, sub_zero,
    dotProduct_smul, smul_dotProduct, ht, smul_eq_mul, smul_eq_mul] at hp
  have hneg : (θ i 0 * c i)^2 * B i (θ i) 0 < 0 := by rarith [hp]
  exact neg_of_mul_neg_right hneg (sq_nonneg _)

theorem lyap {ι : Type*} {l : Filter ι} {B : ι → V 3 → V 3} {g : V 3 → V 3}
    (h : ∀ θ, rad θ = 1 → TendsCAt 1 l B g θ) {d e : ℝ} (hd : |d| < 1)
    (he : ∀ θ, rad θ = 1 → g θ = wind (goal d e) θ) :
    ∀ᶠ i in l, ∀ θ, rad θ = 1 → (∀ b, θ ≠ pt b) → (∀ b, B i (pt b) = 0) →
      θ ⬝ᵥ B i θ = 0 → B i θ 0 < 0 := by
  refine lyap_marks h hd (K := heat (goal d e))
    (marks_design (m := goal d e) (fun θ hθ => ⟨rfl, he θ hθ⟩)
      (fun b => (h _ (rad_pt b)).contDiffAt.differentiableAt one_ne_zero)) ?_
  intro θ hθ hn
  rw [he θ hθ]
  apply goal_lyap hd e hθ
  intro he
  obtain ⟨b, hb⟩ := sp_zero hθ he
  exact hn b hb

/-- At a zero on the sphere, tangential derivatives of a tangential
field are tangential. -/
theorem dot_deriv {g : V 3 → V 3} {x v : V 3}
    (ht : ∀ θ, rad θ = 1 → θ ⬝ᵥ g θ = 0) (hx : rad x = 1)
    (hg : DifferentiableAt ℝ g x) (h₀ : g x = 0) (hv : x ⬝ᵥ v = 0) :
    x ⬝ᵥ fderiv ℝ g x v = 0 := by
  rw [← deriv_radialize hx hv hg]
  let h (t : ℝ) := x + t • v
  have he : h 0 = x := by simp [h]
  have hd : HasDerivAt h v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have nd := ne_of_rad hx
  have h₁ := differentiableAt_dir nd
  have h₂ := ((dir_eq hx).symm ▸ hg : DifferentiableAt ℝ g (dir x)).comp x h₁
  have hb := (h₂.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd he.symm).tendsto_slope_zero_right
  simp only [Function.comp_apply, he, dir_eq hx, h₀, sub_zero, zero_add] at hb
  have hl : Tendsto h (𝓝[>] 0) (𝓝 x) :=
    he ▸ hd.continuousAt.continuousWithinAt
  have ha := h₁.continuousAt.tendsto.comp hl
  rw [dir_eq hx] at ha
  refine tendsto_nhds_unique (tends_dot ha hb) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hl.eventually (eventually_ne_nhds nd)] with t hn
  simp only [Function.comp_apply, dotProduct_smul, ht _ (rad_dir hn), smul_zero]

theorem marks_cd {K : P → V 3 → ℝ} {B : P → V 3 → V 3}
    (hk : ∀ b, ContDiffAt ℝ k (Function.uncurry K) (p, pt b))
    (hb : ∀ b, ContDiffAt ℝ (k+1) (Function.uncurry B) (p, pt b)) :
    ContDiffAt ℝ k (fun z => marks (K z) (B z)) p := by
  apply contDiffAt_pi.mpr; intro b
  have h₁ := (hk b).comp p (contDiffAt_id.prodMk contDiffAt_const)
  have h₂ := ((hb b).of_le (show k ≤ k+1 from le_self_add)).comp p
    (contDiffAt_id.prodMk contDiffAt_const)
  have h₃ : ContDiffAt ℝ k (fun z => fderiv ℝ (B z) (pt b)) p :=
    (hb b).fderiv contDiffAt_const le_rfl
  exact h₁.prodMk (h₂.sp.prodMk (contDiffAt_pi.mpr (fun _ => (h₃.clm_apply contDiffAt_const).sp)))

end Pole

open Pole

/-- Settings with auxiliary I-mark reserve. -/
abbrev Knob (Ω : Type) := ℝ × Ω × Pole.Mark

abbrev Raw (Ω : Type) := Knob Ω × ℝ

namespace Pole

def request (r : Knob Ω) : Mark :=
  goal (splitD r.2.1) (shiftE r.2.1) + r.2.2

theorem request_cd (r : Knob Ω) (k : ℕ∞ω) : ContDiffAt ℝ k request r := by
  exact (goal_cd (split_cd.comp_contDiffAt _ contDiffAt_snd.fst)
    (shift_cd.comp_contDiffAt _ contDiffAt_snd.fst)).add contDiffAt_snd.snd

/-- Needed regularity of normalized shift and wind, and model at λ=0,
on homotopy setting s=1. -/
structure Model (k : ℕ) (K : Raw Ω → V 3 → ℝ) (B : Raw Ω → V 3 → V 3) (p : Raw Ω) : Prop where
  heat_cd : ∀ θ, rad θ = 1 → ContDiffAt ℝ k (Function.uncurry K) (p, θ)
  wind_cd : ∀ θ, rad θ = 1 → ContDiffAt ℝ (k+1 : ℕ∞ω) (Function.uncurry B) (p, θ)
  tan : ∀ θ, rad θ = 1 → θ ⬝ᵥ B p θ = 0
  base : p.2 = 0 → ∀ θ, rad θ = 1 →
    K p θ = heat (request p.1) θ ∧ B p θ = wind (request p.1) θ

structure Ready (d e : ℝ) (K : V 3 → ℝ) (B : V 3 → V 3) : Prop where
  lyap : ∀ θ, rad θ = 1 → (∀ b, θ ≠ pt b) → B θ 0 < 0
  shift : ∀ b, K (pt b) = if b then 0 else e
  pole : ∀ b, B (pt b) = 0
  jac : ∀ b i, fderiv ℝ B (pt b) (axis i) = rate d b i • axis i

theorem ready_of_marks {K : V 3 → ℝ} {B : V 3 → V 3} {d e : ℝ}
    (ht : ∀ θ, rad θ = 1 → θ ⬝ᵥ B θ = 0)
    (hdif : ∀ b, DifferentiableAt ℝ B (pt b))
    (he : marks K B = goal d e)
    (hl : (∀ b, B (pt b) = 0) → ∀ θ, rad θ = 1 → (∀ b, θ ≠ pt b) → B θ 0 < 0) :
    Ready d e K B := by
  have hv (b) : B (pt b) = 0 := by
    rw [eq_of_sp b (ht _ (rad_pt b)),
      show sp (B (pt b)) = 0 from congrArg (fun x => x.2.1) (congrFun he b), tx_zero_zero]
  refine ⟨hl hv, fun b => congrArg Prod.fst (congrFun he b), hv, fun b i => ?_⟩
  have hd : sp (fderiv ℝ B (pt b) (axis i)) = rate d b i • Pi.single i 1 :=
    congrArg (fun x => x.2.2 i) (congrFun he b)
  rw [eq_of_sp b (dot_deriv ht (rad_pt b) (hdif b) (hv b) (axis_tan b i)),
    hd, axis, ← tx_smul, mul_zero]

variable {k : ℕ} {K : Raw Ω → V 3 → ℝ} {B : Raw Ω → V 3 → V 3} {p : Raw Ω}

theorem Model.diff (h : Model k K B p) (b) : DifferentiableAt ℝ (B p) (pt b) :=
  ((h.wind_cd _ (rad_pt b)).comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    (by simp)

theorem Model.base_marks (h : Model k K B p) (hp : p.2 = 0) :
    marks (K p) (B p) = request p.1 :=
  marks_design (h.base hp) h.diff

theorem Model.ready (h : Model k K B p) {d e : ℝ}
    (he : marks (K p) (B p) = goal d e)
    (hl : (∀ b, B p (pt b) = 0) → ∀ θ, rad θ = 1 → (∀ b, θ ≠ pt b) → B p θ 0 < 0) :
    Ready d e (K p) (B p) :=
  ready_of_marks h.tan h.diff he hl

end Pole

/-- Insert reserve (IFT correction). -/
def take (v : GPar Ω → Pole.Mark) (p : GPar Ω) : Raw Ω :=
  ((p.1, p.2.1, v p), p.2.2)

omit [Secondary Ω] in
theorem take_cd {v : GPar Ω → Pole.Mark} {p} {k : ℕ∞ω} (hv : ContDiffAt ℝ k v p) :
    ContDiffAt ℝ k (take v) p :=
  (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hv)).prodMk contDiffAt_snd.snd

structure Tune (k : ℕ) (K : Raw Ω → V 3 → ℝ) (B : Raw Ω → V 3 → V 3) (v : GPar Ω → Pole.Mark)
    (a : ℝ) (w : Ω) : Prop where
  cd : ContDiffAt ℝ k v (a, w, 0)
  models : ∀ᶠ p in 𝓝 (a, w, 0), (p.2.2 = 0 → v p = 0) ∧ (blend p.2.1 = 1 →
    Pole.Ready (splitD p.2.1) (shiftE p.2.1) (K (take v p)) (B (take v p)))

theorem Tune.zero {k K B v a} {w : Ω} (h : Tune k K B v a w) : v (a, w, 0) = 0 :=
  h.models.self_of_nhds.1 rfl

/-- Solve at s=1 for marks and extend correction by constancy in s. -/
theorem exists_tune [FiniteDimensional ℝ Ω] {k : ℕ} (hk : 1 ≤ k) {K : Raw Ω → V 3 → ℝ} {B : Raw Ω → V 3 → V 3}
    (h : ∀ a, ∀ w ∈ rack Ω, ∀ᶠ p in 𝓝 ((a, w, 0), 0), blend p.1.2.1 = 1 → Pole.Model k K B p) :
    ∃ v, ∀ a, ∀ w ∈ rack Ω, Tune k K B v a w := by
  let F (q : GPar Ω × Mark) : Raw Ω :=
    ((q.1.1, finish q.1.2.1, q.2), q.1.2.2)
  let G (p : GPar Ω) : Mark := goal (splitD p.2.1) (shiftE p.2.1)
  let R (q : GPar Ω × Mark) : Mark := marks (K (F q)) (B (F q)) - G q.1
  let v := nearZero R
  refine ⟨v, fun a w hw => ?_⟩
  let p₀ : GPar Ω := (a, w, 0)
  have hf : ContDiffAt ℝ k F (p₀, 0) :=
    (contDiffAt_fst.fst.prodMk
      ((finish_cd.comp_contDiffAt _ contDiffAt_fst.snd.fst).prodMk contDiffAt_snd)).prodMk
        contDiffAt_fst.snd.snd
  have hm : ∀ᶠ q in 𝓝 (p₀, (0 : Mark)), Pole.Model k K B (F q) :=
    (hf.continuousAt.eventually (h a _ (finish_mem hw))).mono fun _ h => h (finish_blend _)
  have m := hm.self_of_nhds
  have hr : ContDiffAt ℝ k R (p₀, 0) := by
    have hg : ContDiffAt ℝ k G p₀ := goal_cd
      (split_cd.comp_contDiffAt _ contDiffAt_snd.fst) (shift_cd.comp_contDiffAt _ contDiffAt_snd.fst)
    exact ((marks_cd (fun b => m.heat_cd _ (rad_pt b))
      (fun b => m.wind_cd _ (rad_pt b))).comp _ hf).sub (hg.comp (p₀, 0) contDiffAt_fst)
  have e (q : GPar Ω × Mark) (m : Pole.Model k K B (F q)) (hz : q.1.2.2 = 0) :
      R q = q.2 :=
    sub_eq_iff_eq_add'.mpr (by
      simpa only [F, G, Pole.request, finish_split, finish_shift] using m.base_marks hz)
  have he := e _ m rfl
  have hv0 : v p₀ = 0 := nearZero_zero he
  have eq : (fun x => R (p₀, x)) =ᶠ[𝓝 0] id :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hm).mono fun _ h => e _ h rfl
  obtain ⟨hv, hv', _⟩ := nearZero_contDiff hr (by exact_mod_cast hk) he
    (by rw [eq.fderiv_eq, fderiv_id]; exact ⟨ContinuousLinearEquiv.refl .., rfl⟩)
  have ht : Tendsto (fun p => (p, v p)) (𝓝 p₀) (𝓝 (p₀, 0)) :=
    hv0 ▸ tendsto_id.prodMk_nhds hv.continuousAt
  let P := fun p => F (p, v p)
  have hp : Tendsto P (𝓝 p₀) (𝓝 (F (p₀, 0))) :=
    hf.continuousAt.tendsto.comp ht
  have hl (θ) (hθ : rad θ = 1) :
      TendsCAt 1 (𝓝 p₀) (fun p => B (P p)) (B (F (p₀, 0))) θ :=
    ((tendsCAt_const hp).prodMk tendsCAt_id).post
      ((m.wind_cd _ hθ).of_le le_add_self)
  have hd : |splitD w| < 1 := split_lt hw
  have he (θ) (hθ : rad θ = 1) : B (F (p₀, 0)) θ = wind (goal (splitD w) (shiftE w)) θ := by
    simpa only [Pole.request, F, p₀, finish_split, finish_shift, add_zero] using (m.base rfl _ hθ).2
  refine ⟨hv, ?_⟩
  filter_upwards [ht.eventually hm, hv', lyap hl hd he] with p m h0 hl
  refine ⟨fun hp => (e (p, v p) m hp).symm.trans h0, fun hs => ?_⟩
  rw [show take v p = F (p, v p) by simp [F, take, finish_eq hs]]
  exact m.ready (sub_eq_zero.mp h0) fun h θ hθ hn => hl θ hθ hn h (m.tan θ hθ)

/-- First-pass target for E steering (order λ²). -/
def stageOne (D : GDesign Ω) : Entry Ω :=
  fun p θ => (0, (D (p.1, p.2, θ)).2)

/-- Second-pass target for E steering (order λ⁴), given value contamination P. -/
def stageTwo (D : GDesign Ω) (P : Setting Ω → V 3 → ℝ) : Entry Ω :=
  fun p θ => ((D (p.1, p.2, θ)).1 - P p θ, 0, 0)

def Aim (k : ℕ) (T : Entry Ω) : Prop :=
  ∀ a, Along (rack Ω) a fun p => Valid k T p ∧ (blend p.2 = 0 → Van T p)

variable {k : ℕ} {D : GDesign Ω} {P : Setting Ω → V 3 → ℝ}

theorem Spec.smooth_near (h : Spec k D) (a) :
    Along (rack Ω) a fun p => ∀ θ, rad θ = 1 → ContDiffAt ℝ k
      (fun z : Setting Ω × V 3 => D (z.1.1, z.1.2, z.2)) (p, θ) := by
  refine fun w hw => (isCompact_rad_eq _).eventually_forall_of_forall_eventually fun θ hθ => ?_
  have hd : ContDiffAt ℝ k (fun z : Setting Ω × V 3 => D (z.1.1, z.1.2, z.2)) ((a, w), θ) :=
    (h.smooth a _ hw θ hθ).comp ((a, w), θ) (contDiffAt_fst.fst.prodMk
      (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  exact hd.eventually (by simp)

theorem Spec.aim_one (h : Spec k D) : Aim k (stageOne D) := by
  intro a w hw
  filter_upwards [h.smooth_near a w hw, h.data a w hw] with p hc hd
  refine ⟨⟨fun θ ht => contDiffAt_const.prodMk (hc θ ht).snd,
    fun θ ht => (hd θ ht).1⟩, fun he θ ht => ?_⟩
  rw [stageOne, (hd θ ht).2 he]
  rfl

theorem Spec.aim_two (h : Spec k D) (hp : ∀ a, Along (rack Ω) a fun p => ∀ θ, rad θ = 1 →
    ContDiffAt ℝ k (Function.uncurry P) (p, θ) ∧ (blend p.2 = 0 → P p θ = -1)) :
    Aim k (stageTwo D P) := by
  intro a w hw
  filter_upwards [h.smooth_near a w hw, h.data a w hw, hp a w hw] with p hc hd hp
  refine ⟨⟨fun θ ht => ((hc θ ht).fst.sub (hp θ ht).1).prodMk contDiffAt_const,
    fun _ _ => dotProduct_zero _⟩, fun he θ ht => ?_⟩
  rw [stageTwo, (hd θ ht).2 he, (hp θ ht).2 he, sub_self]
  rfl

omit [Secondary Ω] in
/-- Check the combined error in `ReadingOK`. -/
theorem error_readout {e a : ℝ} {w : Ω} {F G : Entry Ω} {R : GReadout Ω}
    (h : Hit k (stageOne D) F e (a, w)) (g : Hit k (stageTwo D P) G e (a, w))
    (r : ∀ᶠ p in 𝓝 (a, w), ∀ θ, rad θ = 1 →
      R ((p.1, p.2, 0), θ) = (P p θ + (G p θ).1, (F p θ).2))
    (θ : V 3) (hθ : rad θ = 1) :
    jnorm k (fun z : Ω × V 3 =>
      R ((a, z.1, 0), dir z.2) - D (a, z.1, dir z.2)) (w, θ) ≤ e := by
  obtain ⟨hF, iF⟩ := h.jet θ hθ
  obtain ⟨hG, iG⟩ := g.jet θ hθ
  rw [jnorm_prod hF, max_le_iff] at iF
  rw [jnorm_prod hG, max_le_iff] at iG
  refine Eq.trans_le (jnorm_congr ?_) ((jnorm_prodMk hG.fst hF.snd).trans_le
    (max_le iG.1 iF.2))
  have hc : ContinuousAt (fun z : Ω × V 3 => (a, z.1)) (w, θ) :=
    continuousAt_const.prodMk continuousAt_fst
  filter_upwards [hc.eventually r, continuousAt_snd.eventually
    (eventually_ne_nhds (ne_of_rad hθ))] with z he hn
  rw [he _ (rad_dir hn)]
  refine Prod.ext ?_ rfl
  simp only [slice, stageTwo, Pi.sub_apply, Prod.fst_sub]
  ring

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer
