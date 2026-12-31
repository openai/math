module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Oven.Chassis
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Genericity for balanced kinematics

A rational-parametrization engine for F, A3 and ADS, bchirp. We use
a projection *onto* the balancing locus; genericity can then be tested
in unconstrained Euclidean space. In particular:

* weights must solve homogeneous linear equations;
* provided the rows are independent there is a rational projection,
  with no need to specify a choice of independent columns;
* nonvanishing of rational expressions, witnessed at a regular point,
  thus holds generically.

We call an expression regular at a particular point if there is a global
real-analytic function, nonzero there, clearing denominators. This makes
the last claim quick to prove by the identity principle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Oven

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Matrix
open Ext.Tree hiding vec
open SW.Rosen hiding mom
open scoped Topology Matrix

/-- Dense-open filter. -/
def general (X : Type) [TopologicalSpace X] : Filter X where
  sets := {s | Dense (interior s)}
  univ_sets := by simp
  sets_of_superset h e := Dense.mono (interior_mono e) h
  inter_sets := by
    rintro s t (hs : Dense _) (ht : Dense _)
    simpa only [Set.mem_ofPred_eq, interior_inter] using hs.inter_of_isOpen_left ht isOpen_interior

theorem general_dense {X : Type} [TopologicalSpace X] {s : Set X}
    (h : s ∈ general X) : Dense s :=
  Dense.mono interior_subset h

theorem residual_general {X : Type} [TopologicalSpace X] : residual X ≤ general X :=
  fun _ h => mem_of_superset (residual_of_dense_open isOpen_interior h) interior_subset

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {K : Type} [NormedField K] [NormedAlgebra ℝ K]

/-- Regular at x: some real-analytic function nonzero there clears denominators. -/
def Reg (x : X) (f : X → K) : Prop :=
  ∃ d : X → K, AnalyticOnNhd ℝ d Set.univ ∧ d x ≠ 0 ∧
    AnalyticOnNhd ℝ (fun y => f y * d y) Set.univ

namespace Reg
variable {x : X} {f g : X → K}

theorem continuous (h : Reg x f) : ContinuousAt f x := by
  obtain ⟨d, hd, e, hf⟩ := h
  have cd := (hd x trivial).continuousAt
  refine ((hf x trivial).continuousAt.div cd e).congr ?_
  filter_upwards [cd.eventually_ne e] with y hy
  exact mul_div_cancel_right₀ _ hy

theorem witness (h : Reg x f) (hx : f x ≠ 0) :
    ∀ᶠ y in general X, f y ≠ 0 := by
  obtain ⟨d, -, e, hf⟩ := h
  let s := {y | f y * d y ≠ 0}
  have hs : Dense s := by
    intro y
    rw [mem_closure_iff_frequently]
    intro hy
    apply mul_ne_zero hx e
    exact hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (Set.mem_univ y)
      (hy.mono fun _ h => not_not.mp h) (Set.mem_univ x)
  have cs : IsOpen s := isOpen_ne_fun
    (continuous_iff_continuousAt.mpr fun y => (hf y trivial).continuousAt) continuous_const
  exact hs.mono (interior_maximal (fun y hy => left_ne_zero_of_mul hy) cs)

theorem analytic (h : AnalyticOnNhd ℝ f Set.univ) : Reg x f :=
  ⟨fun _ => 1, analyticOnNhd_const, one_ne_zero, h.mul analyticOnNhd_const⟩

theorem const (k : K) : Reg x (fun _ => k) :=
  analytic analyticOnNhd_const

theorem clm (F : X →L[ℝ] K) : Reg x F := analytic (F.analyticOnNhd _)

theorem real {x : ℝ} : Reg x (fun y => y) := analytic fun _ _ => analyticAt_id

theorem add (hf : Reg x f) (hg : Reg x g) : Reg x (fun y => f y + g y) := by
  obtain ⟨d, hd, hdx, fd⟩ := hf
  obtain ⟨e, he, hex, ge⟩ := hg
  exact ⟨_, hd.mul he, mul_ne_zero hdx hex,
    ((fd.mul he).add (ge.mul hd)).congr isOpen_univ (fun _ _ => by dsimp; ring)⟩

theorem neg (hf : Reg x f) : Reg x (fun y => -f y) := by
  obtain ⟨d, hd, e, fd⟩ := hf
  refine ⟨d, hd, e, ?_⟩
  simp only [neg_mul]
  exact fd.neg

theorem sub (hf : Reg x f) (hg : Reg x g) : Reg x (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Reg x f) (hg : Reg x g) : Reg x (fun y => f y * g y) := by
  obtain ⟨d, hd, hdx, fd⟩ := hf
  obtain ⟨e, he, hex, ge⟩ := hg
  exact ⟨_, hd.mul he, mul_ne_zero hdx hex,
    (fd.mul ge).congr isOpen_univ (fun _ _ => mul_mul_mul_comm ..)⟩

theorem inv (hf : Reg x f) (hx : f x ≠ 0) : Reg x (fun y => (f y)⁻¹) := by
  obtain ⟨d, hd, e, fd⟩ := hf
  refine ⟨_, fd.mul fd, mul_self_ne_zero.mpr (mul_ne_zero hx e), ?_⟩
  refine (hd.mul fd).congr isOpen_univ (fun y _ => ?_)
  by_cases hy : f y = 0
  · simp [hy]
  rw [← mul_assoc (f y)⁻¹, ← mul_assoc (f y)⁻¹, inv_mul_cancel₀ hy, one_mul]

theorem div (hf : Reg x f) (hg : Reg x g) (hx : g x ≠ 0) :
    Reg x (fun y => f y / g y) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hx)

theorem pow_two (hf : Reg x f) : Reg x (fun y => f y ^ 2) := by
  simpa only [_root_.pow_two] using hf.mul hf

theorem ofReal {f : X → ℝ} (hf : Reg x f) : Reg x (fun y => (f y : ℂ)) := by
  obtain ⟨d, hd, e, fd⟩ := hf
  refine ⟨fun y => (d y : ℂ), ?_, Complex.ofReal_ne_zero.mpr e, ?_⟩
  · intro y hy; exact (Complex.ofRealCLM.analyticAt _).comp (hd y hy)
  · simp_rw [← Complex.ofReal_mul]
    intro y hy; exact (Complex.ofRealCLM.analyticAt _).comp (fd y hy)

theorem sum {ι : Type} {s : Finset ι} {a : X → ι → K}
    (h : ∀ i ∈ s, Reg x (fun y => a y i)) :
    Reg x (fun y => ∑ i ∈ s, a y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact const _
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

variable [CharZero K]

private def rel (x : X) (K : Type) [NormedField K] [NormedAlgebra ℝ K] [CharZero K] :
    EE.Rel (X → K) (X → K) where
  r _ _ g := Reg x g
  mono h _ := h
  add := Reg.add
  mul := Reg.mul
  neg := Reg.neg
  zero := const _
  one := const _
  half := const _

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : X → Matrix ι ι K}

theorem det (ha : ∀ i j, Reg x (fun y => A y i j)) :
    Reg x (fun y => (A y).det) :=
  (rel x K).det_pi (p := 0) (g := 0) (g' := A) ha

theorem inverse (ha : ∀ i j, Reg x (fun y => A y i j)) (e : (A x).det ≠ 0) (i j) :
    Reg x (fun y => (A y)⁻¹ i j) := by
  have adj : Reg x (fun y => (A y).adjugate i j) :=
    (rel x K).adjugate_pi (p := 0) (g := 0) (g' := A) ha i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((det ha).inv e).mul adj

variable {σ : Type}

theorem reg_beam {v : X → V2 K} {w : X → K}
    (hv : ∀ i, Reg x (fun y => v y i)) (hw : Reg x w) (i) :
    Reg x (fun y => beam (v y) (w y) i) := by
  simp_rw [beam_coords]
  fin_cases i
  · exact hw
  · exact hw.mul (hv _)
  · exact hw.mul (hv _)
  · exact hw.mul (((hv 0).pow_two.add (hv 1).pow_two).div (const 2) (by norm_num))

omit [CharZero K] in
theorem reg_pol {v : X → V2 K} (hv : ∀ i, Reg x (fun y => v y i)) (a i j) :
    Reg x (fun y => pol 1 1 (v y) a i j) := by
  have r (a i) : Reg x (fun y => co 1 1 (v y) a i) := by
    simp_rw [flat_co]
    fin_cases i
    · exact const _
    · exact const _
    · exact const _
    · exact hv _
  unfold pol SW.pols
  by_cases h : a = 0
  · simp only [h, ite_true]
    exact ((r 0 i).mul (r 0 j)).sub ((r 1 i).mul (r 1 j))
  · simp only [ite_eq_right h]
    exact ((r 0 i).mul (r 1 j)).add ((r 1 i).mul (r 0 j))

omit [CharZero K] in
theorem reg_sq {v : X → V K} (hv : ∀ i, Reg x (fun y => v y i)) :
    Reg x (fun y => Tree.sq (η K) (v y)) := by
  simp_rw [flat_sq]
  exact ((hv _).pow_two.add (hv _).pow_two).sub (((const _).mul (hv _)).mul (hv _))

variable {q : X → σ → V K}

omit [CharZero K] in
theorem reg_mom (hq : ∀ i j, Reg x (fun y => q y i j)) (I) (a) :
    Reg x (fun y => mom (q y) I a) := by
  simp_rw [mom, Finset.sum_apply]
  exact sum (fun i _ => hq i a)

private theorem across (hq : ∀ i j, Reg x (fun y => q y i j)) (L) :
    Across (rel x K) L (fun _ => η K) (fun _ => η K) q q where
  metric _ _ := const _
  di := const _
  unit := const _
  momenta i _ := hq i

private theorem hard (hq : ∀ i j, Reg x (fun y => q y i j)) {L D}
    (hd : Hard (η K) (q x) L D) :
    AcrossHard (rel x K) L (fun _ => η K) (fun _ => η K) q q D :=
  fun I hi he hn => (reg_sq (reg_mom hq I)).inv (hd I hi he hn)

variable [Finite σ] [Tree.Theory] {L : Finset σ}

theorem reg_amp (hq : ∀ i j, Reg x (fun y => q y i j)) {h : X → σ → M K}
    (hh : ∀ i j k, Reg x (fun y => h y i j k))
    (hd : Hard (η K) (q x) L (channel L)) :
    Reg x (fun y => amp (η K) (q y) (h y) L) :=
  (across hq L).amp (h := h) (h' := h) (fun i _ => hh i) (hard hq hd)

theorem reg_row {v : X → σ → V2 K} {w : X → σ → K}
    (hv : ∀ i j, Reg x (fun y => v y i j)) (hw : ∀ i, Reg x (fun y => w y i))
    (hd : Hard (η K) (p (v x) (w x)) L (channel L)) (k) :
    Reg x (fun y => row 1 1 1 (v y) (w y) L k) :=
  reg_amp (q := fun y => p (v y) (w y)) (fun i => reg_beam (hv i) (hw i))
    (h := fun y => basis 1 1 (v y) k) (fun i => reg_pol (hv i) (k i)) hd

theorem reg_optic (hq : ∀ i j, Reg x (fun y => q y i j)) {h : X → σ → M K}
    (hh : ∀ i j k, Reg x (fun y => h y i j k)) (hn : 2 ≤ L.card)
    (hd : Hard (η K) (q x) L Set.univ) {u : V K}
    (sep : ∀ I, I ⊂ L → 2 ≤ I.card → mom (q x) I ⬝ᵥ u ≠ 0) :
    Reg x (fun y => optic (η K) (q y) (h y) u L) := by
  refine (across hq L).acrossOptic (h := h) (h' := h) (fun i _ => hh i)
    (hard hq hd) (u := fun _ => u) (u' := fun _ => u) (fun _ => const _) ?_ hn
  intro I _ hi hc a
  have r : Reg x (fun y => mom (q y) I ⬝ᵥ u) := sum
    (a := fun y i => mom (q y) I i * u i) fun i _ => (reg_mom hq I i).mul (const _)
  exact (r.inv (sep I hi hc)).mul (const (u a))

end Reg

/-! ## Balancing

Constraints are homogeneous linear equations in the weights. At full row
rank, project by the inverse Gram matrix. -/

variable {σ τ : Type} [Fintype σ]

def Rank (A : Matrix τ σ ℝ) : Prop := Function.Surjective A.mulVec

variable [Fintype τ] [DecidableEq τ] {A : Matrix τ σ ℝ}

private theorem dot_nonzero {ι : Type} [Fintype ι] {v : ι → ℝ} (h : v ⬝ᵥ v = 0) : v = 0 := by
  funext i
  exact mul_self_eq_zero.mp <| (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => mul_self_nonneg _)).mp h i (Finset.mem_univ i)

omit [DecidableEq τ] in
private theorem Rank.ann (ha : Rank A) {v} (hv : v ᵥ* A = 0) : v = 0 := by
  obtain ⟨w, rfl⟩ := ha v
  apply dot_nonzero
  rw [dotProduct_mulVec, hv, zero_dotProduct]

private theorem gram_ne (h : ∀ v, v ᵥ* A = 0 → v = 0) : (A * Aᵀ).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro v w e
  apply sub_eq_zero.mp
  apply h
  apply dot_nonzero
  calc
    _ = (v - w) ⬝ᵥ ((A * Aᵀ) *ᵥ (v - w)) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
    _ = 0 := by rw [mulVec_sub, e, sub_self, dotProduct_zero]

theorem Rank.det (h : Rank A) : (A * Aᵀ).det ≠ 0 :=
  gram_ne fun _ => h.ann

def solve (A : Matrix τ σ ℝ) : Matrix σ τ ℝ := Aᵀ * (A * Aᵀ)⁻¹

private theorem solve_eq (h : (A * Aᵀ).det ≠ 0) (v) : A *ᵥ solve A *ᵥ v = v := by
  rw [mulVec_mulVec, solve, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

theorem Rank.solve_eq (h : Rank A) (v) : A *ᵥ solve A *ᵥ v = v :=
  Oven.solve_eq h.det v

theorem rank_det (h : (A * Aᵀ).det ≠ 0) : Rank A :=
  fun v => ⟨_, solve_eq h v⟩

omit [DecidableEq τ] in
theorem rank_of (h : ∀ v, v ᵥ* A = 0 → v = 0) : Rank A := by
  classical
  exact rank_det (gram_ne h)

/-- Polynomial/rational constraints in velocity parameters. -/
structure Chart (X τ σ : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype σ] where
  rows : X → Matrix τ σ ℝ
  reg : ∀ z : X × (σ → ℝ), ∀ i j, Reg z (fun y => rows y.1 i j)

namespace Chart
variable (c : Chart X τ σ) {x : X} {w : σ → ℝ}

def proj (z : X × (σ → ℝ)) : X × (σ → ℝ) :=
  (z.1, z.2 - solve (c.rows z.1) *ᵥ (c.rows z.1 *ᵥ z.2))

def generic : Filter (X × (σ → ℝ)) := map c.proj (general _)

structure Valid (x : X) (w : σ → ℝ) : Prop where
  rank : Rank (c.rows x)
  balance : c.rows x *ᵥ w = 0

variable {c}

theorem Valid.fix (h : c.Valid x w) : c.proj (x, w) = (x, w) := by
  simp [proj, h.balance]

variable (c)

omit [DecidableEq τ] [Fintype τ] in
private theorem regGram (z : X × (σ → ℝ)) (i j) :
    Reg z (fun y => (c.rows y.1 * (c.rows y.1)ᵀ) i j) := by
  simp only [mul_apply, transpose_apply]
  exact Reg.sum fun k _ => (c.reg z i k).mul (c.reg z j k)

/-- Regularity at raw projection parameters of full velocity rank. -/
theorem regProj {z : X × (σ → ℝ)} (h : Rank (c.rows z.1)) (i) :
    Reg z (fun y => (c.proj y).2 i) := by
  have rs (i j) : Reg z (fun y => solve (c.rows y.1) i j) := by
    simp only [solve, mul_apply, transpose_apply]
    exact Reg.sum fun k _ => (c.reg z k i).mul (Reg.inverse (c.regGram z) h.det k j)
  have r (i) : Reg z (fun y => y.2 i) :=
    Reg.clm ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ X (σ → ℝ)))
  have r0 (i) : Reg z (fun y => (c.rows y.1 *ᵥ y.2) i) := by
    unfold mulVec dotProduct
    exact Reg.sum fun j _ => (c.reg z i j).mul (r j)
  simp only [proj, Pi.sub_apply]
  apply (r i).sub
  simp only [mulVec, dotProduct]
  exact Reg.sum fun j _ => (rs i j).mul (r0 j)

variable {c}

theorem Valid.witness (h : c.Valid x w) (f : X → (σ → ℝ) → K)
    (hx : f x w ≠ 0) (reg : Reg (x, w) (fun y => f y.1 (c.proj y).2)) :
    ∀ᶠ z in c.generic, f z.1 z.2 ≠ 0 :=
  reg.witness (by simpa only [h.fix] using hx)

theorem valid (h : Rank (c.rows x)) : ∀ᶠ z in c.generic, c.Valid z.1 z.2 := by
  rw [generic, eventually_map]
  filter_upwards [(Reg.det (c.regGram (x, 0))).witness h.det] with z hz
  have r := rank_det hz
  refine ⟨r, ?_⟩
  simp only [proj, mulVec_sub, r.solve_eq, sub_self]

private theorem Valid.proj (h : c.Valid x w) :
    Tendsto c.proj (𝓝 (x, w)) (𝓝 (x, w)) := by
  nth_rw 2 [← h.fix]
  exact continuous_fst.continuousAt.prodMk
    (continuousAt_pi.mpr fun i => (c.regProj h.rank i).continuous)

theorem Valid.near (h : c.Valid x w) {P : X × (σ → ℝ) → Prop}
    (good : ∀ᶠ z in c.generic, P z) : ∃ᶠ z in 𝓝 (x, w), P z := by
  rw [generic, eventually_map] at good
  exact h.proj.frequently <| mem_closure_iff_frequently.mp (general_dense good _)

theorem Valid.baire [BaireSpace (X × (σ → ℝ))] (h : c.Valid x w)
    {ι : Type} [Countable ι] {P : X × (σ → ℝ) → ι → Prop}
    (hg : ∀ i, ∀ᶠ z in c.generic, P z i) :
    ∃ᶠ z in 𝓝 (x, w), ∀ i, P z i := by
  have e : ∀ᶠ z in residual _, ∀ i, P (c.proj z) i :=
    eventually_countable_forall.mpr fun i => residual_general (hg i)
  exact h.proj.frequently <| mem_closure_iff_frequently.mp (dense_of_mem_residual e _)

end Chart

/-! ## Rational data -/

abbrev rats : Subring ℝ := (Rat.castHom ℝ).range

private def rationalRel : EE.Rel ℝ ℝ where
  r _ x _ := x ∈ rats
  mono h _ := h
  add := add_mem
  mul := mul_mem
  neg := neg_mem
  zero := zero_mem _
  one := one_mem _
  half := RingHom.mem_range.mpr ⟨_, rfl⟩

private theorem ratSolve (ha : ∀ i j, A i j ∈ rats) (i j) : solve A i j ∈ rats := by
  let G := A * Aᵀ
  have hr : rationalRel.mat 0 G G := rationalRel.mul_mat (p := 0) (q := 0) ha (fun _ _ => ha ..)
  have hd : G.det ∈ rats := rationalRel.det hr
  have hi (i j) : G⁻¹ i j ∈ rats := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    refine mul_mem ?_ (rationalRel.adjugate hr i j)
    obtain ⟨q, hq⟩ := RingHom.mem_range.mp hd
    exact RingHom.mem_range.mpr ⟨q⁻¹, by rw [map_inv₀, hq]⟩
  exact sum_mem (fun _ _ => mul_mem (ha ..) (hi ..))

abbrev Plane (σ : Type) := (σ → ℝ) × (σ → ℝ)

namespace Chart
variable {c : Chart (σ → ℝ) τ σ} {x w : σ → ℝ}

theorem Valid.rational (h : c.Valid x w)
    (rows : ∀ y, RatData y → ∀ i j, c.rows y i j ∈ rats)
    {P : Plane σ → Prop} (good : ∀ᶠ z in c.generic, P z) :
    ∃ᶠ z in 𝓝 (x, w), P z ∧ RatData z.1 ∧ RatData z.2 := by
  have den : Dense {x : σ → ℝ | RatData x} := by
    let f := Pi.map (fun _ : σ => ((↑) : ℚ → ℝ))
    have : Dense (Set.range f) := DenseRange.piMap (fun _ => Rat.denseRange_cast)
    exact this.mono (by rintro _ ⟨y, rfl⟩ i; exact ⟨_, rfl⟩)
  have d : Dense (interior {z | P (c.proj z)}) := good
  apply h.proj.frequently
  refine (mem_closure_iff_frequently.mp
    (d.inter_of_isOpen_left (den.prod den) isOpen_interior _)).mono ?_
  rintro z ⟨hz, h1, h2⟩
  have hz' : z ∈ {z | P (c.proj z)} := interior_subset hz
  refine ⟨hz', h1, fun i => ?_⟩
  have a := rows z.1 h1
  change (c.proj z).2 i ∈ rats
  simp only [Chart.proj, Pi.sub_apply, mulVec, dotProduct]
  exact sub_mem (h2 _) (sum_mem fun _ _ =>
    mul_mem (ratSolve a ..) (sum_mem fun _ _ => mul_mem (a ..) (h2 _)))

end Chart

/-! ## Plane charts

Use for physical data (three rows) and complementary incidence
(fourth row: partial weight). For the cut induction we work with any
label, not necessarily univ; the indices outside it are spectators. -/

section
variable [DecidableEq σ] {L I : Finset σ}

/-- Optional half and hence optional fourth balancing equation. -/
abbrev Rows (I : Finset σ) := Fin 3 ⊕ {_v : Unit // I.Nonempty}

def board (L I : Finset σ) : Chart (σ → ℝ) (Rows I) σ where
  rows u := Matrix.of fun
    | .inl a, i => if i ∈ L then ![1, u i, u i ^ 2] a else 0
    | .inr _, i => if i ∈ I then 1 else 0
  reg := by
    rintro z (a | b) i
    · simp only [Matrix.of_apply]
      by_cases hi : i ∈ L
      · simp only [hi, ite_true]
        have r : Reg z (fun y => y.1 i) :=
          Reg.clm ((ContinuousLinearMap.proj i).comp
            (ContinuousLinearMap.fst ℝ (σ → ℝ) (σ → ℝ)))
        fin_cases a
        · exact Reg.const 1
        · exact r
        · exact r.pow_two
      · simp only [hi, ite_false]; exact Reg.const 0
    · exact Reg.const (if i ∈ I then 1 else 0)

theorem board_rat (u : σ → ℝ) (h : RatData u) (a i) :
    (board L I).rows u a i ∈ rats := by
  cases a with
  | inl a =>
    simp only [board, of_apply]
    split
    · fin_cases a
      · exact one_mem _
      · exact h i
      · exact pow_mem (show u i ∈ rats from h i) 2
    · exact zero_mem _
  | inr _ =>
    simp only [board, of_apply]
    split
    · exact one_mem _
    · exact zero_mem _

theorem board_eval (L I : Finset σ) (u w : σ → ℝ) :
    (board L I).rows u *ᵥ w = Sum.elim
      ![∑ i ∈ L, w i, ∑ i ∈ L, w i * u i, ∑ i ∈ L, w i * u i ^ 2]
      (fun _ => ∑ i ∈ I, w i) := by
  funext r
  rcases r with a | b
  · simp only [mulVec, dotProduct, board, of_apply, ite_mul, zero_mul, Finset.sum_ite_mem,
      Finset.univ_inter]
    fin_cases a <;> simp [mul_comm]
  · simp [mulVec, dotProduct, board, ite_mul]

omit [Fintype σ] [DecidableEq σ] in
theorem conserved (L : Finset σ) (u w : σ → ℝ) :
    mom (P u w) L = 0 ↔
      (∑ i ∈ L, w i) = 0 ∧ (∑ i ∈ L, w i * u i) = 0 ∧ (∑ i ∈ L, w i * u i ^ 2) = 0 := by
  rw [mom_plane]
  constructor
  · intro h
    refine ⟨congrFun h 0, congrFun h 1, ?_⟩
    simpa using congrFun h 3
  · rintro ⟨h0, h1, h2⟩
    rw [h0, h1, h2, zero_div]
    funext i
    fin_cases i <;> rfl

variable {u w : σ → ℝ}

omit [DecidableEq σ] in
theorem balance_iff : Balance u w ↔ mom (P u w) Finset.univ = 0 := by
  rw [conserved]
  exact ⟨fun h => ⟨h.mass, h.first, h.second⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem balanced : (board L I).rows u *ᵥ w = 0 ↔
    mom (P u w) L = 0 ∧ ∑ i ∈ I, w i = 0 := by
  rw [conserved, board_eval]
  constructor
  · intro h
    refine ⟨⟨congrFun h (.inl 0), congrFun h (.inl 1), congrFun h (.inl 2)⟩, ?_⟩
    rcases I.eq_empty_or_nonempty with rfl | hi
    · simp
    · exact congrFun h (.inr ⟨(), hi⟩)
  · rintro ⟨⟨h0, h1, h2⟩, h⟩
    rw [h0, h1, h2, h]
    funext r
    rcases r with a | b
    · fin_cases a <;> rfl
    · rfl

omit [Fintype σ] [DecidableEq σ] in
/-- A quadratic is determined by three values. -/
theorem vandermonde {a b c : ℝ} (hr : 3 ≤ (L.image u).card)
    (h : ∀ i ∈ L, a + b * u i + c * u i ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨x, hx, y, hy, z, hz, exy, exz, eyz⟩ := Finset.two_lt_card.mp hr
  have hv {v} (hv : v ∈ L.image u) : a + b * v + c * v ^ 2 = 0 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact h i hi
  have he {v} (hm : v ∈ L.image u) (e : x ≠ v) : b + c * (x + v) = 0 := by
    have : (x - v) * (b + c * (x + v)) = 0 := by linear_combination hv hx - hv hm
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr e)
  have h0 : (y - z) * c = 0 := by linear_combination he hy exy - he hz exz
  obtain rfl := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr eyz)
  have hb := he hy exy
  rw [zero_mul, add_zero] at hb
  subst b
  simpa using hv hx

theorem wide_rank (hI : I ⊆ L) (hc : (L \ I).Nonempty)
    (hr : 3 ≤ ((L \ I).image u).card ∨ 3 ≤ (I.image u).card) :
    Rank ((board L I).rows u) := by
  refine rank_of fun v hv => ?_
  let a := v (.inl 0)
  let b := v (.inl 1)
  let c := v (.inl 2)
  let d := ∑ j, v (.inr j)
  have h (i) (hi : i ∈ L) :
      a + b * u i + c * u i ^ 2 + (if i ∈ I then d else 0) = 0 := by
    have h := congrFun hv i
    rw [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three] at h
    by_cases hm : i ∈ I
    · simpa [board, a, b, c, d, hi, hm] using h
    · simpa [board, a, b, c, hi, hm] using h
  have out (i) (hi : i ∈ L \ I) : a + b * u i + c * u i ^ 2 = 0 := by
    obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hi
    simpa [hn] using h i hi
  have inside (i) (hi : i ∈ I) : (a + d) + b * u i + c * u i ^ 2 = 0 := by
    have e := h i (hI hi)
    rw [ite_eq_left hi] at e
    linear_combination e
  obtain ⟨hb, hc'⟩ : b = 0 ∧ c = 0 :=
    hr.elim (fun x => (vandermonde x out).2) fun x => (vandermonde x inside).2
  obtain ⟨i, hi⟩ := hc
  have ha : a = 0 := by simpa [hb, hc'] using out i hi
  funext r
  rcases r with r | r
  · fin_cases r
    · exact ha
    · exact hb
    · exact hc'
  · obtain ⟨j, hj⟩ := r.property
    have hd : d = 0 := by simpa [ha, hb, hc'] using inside j hj
    exact (Fintype.sum_subsingleton _ r).symm.trans hd

theorem out_rank (hI : I ⊆ L) (hr : 3 ≤ ((L \ I).image u).card) :
    Rank ((board L I).rows u) :=
  wide_rank hI (Finset.card_pos.mp
    (lt_of_lt_of_le (by decide : 0 < 3) (hr.trans Finset.card_image_le))) (.inl hr)

theorem base_rank (hr : 3 ≤ (L.image u).card) : Rank ((board L ∅).rows u) :=
  out_rank (by simp) (by simpa using hr)

theorem mark (hr : Rank ((board L I).rows u)) (hc : mom (P u w) L = 0)
    (hi : ∑ i ∈ I, w i = 0) :
    (board L I).Valid u w := ⟨hr, balanced.mpr ⟨hc, hi⟩⟩

theorem base (hr : 3 ≤ (L.image u).card) (hc : mom (P u w) L = 0) :
    (board L ∅).Valid u w :=
  mark (base_rank hr) hc (by simp)

theorem valid_regular (hr : Regular L (line u) w) (hn : 4 ≤ L.card) :
    (board L ∅).Valid u w :=
  base (by rw [Finset.card_image_iff.mpr (plane_distinct hr hn)]; omega) hr.conserve

/-- Varying weights at three distinct velocities realizes every momentum
in the Lorentz three-plane. -/
theorem realize (hr : 3 ≤ (L.image u).card) {v : V ℝ} (hv : v 2 = 0) :
    ∃ w, mom (P u w) L = v := by
  obtain ⟨w, h⟩ := base_rank hr (Sum.elim ![v 0, v 1, 2 * v 3] 0)
  rw [board_eval] at h
  refine ⟨w, ?_⟩
  rw [mom_plane]
  funext a
  fin_cases a
  · exact congrFun h (.inl 0)
  · exact congrFun h (.inl 1)
  · exact hv.symm
  · have he : (∑ i ∈ L, w i * u i ^ 2) = 2 * v 3 := congrFun h (.inl 2)
    simp [he]

end

/-- Regular functions of parameters as planar inputs. -/
structure Ink (x : X) (z : X → Plane σ) : Prop where
  first (i) : Reg x (fun y => (z y).1 i)
  second (i) : Reg x (fun y => (z y).2 i)

namespace Ink

theorem raw (x : Plane σ) : Ink x (fun y => y) where
  first i := Reg.clm ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.fst ℝ (σ → ℝ) (σ → ℝ)))
  second i := Reg.clm ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ (σ → ℝ) (σ → ℝ)))

theorem on_board [DecidableEq σ] {L I : Finset σ} {u w : σ → ℝ}
    (hv : (board L I).Valid u w) :
    Ink (u, w) (board L I).proj :=
  ⟨(raw _).first, (board L I).regProj hv.rank⟩

variable {z : X → Plane σ} {x : X} (hz : Ink x z)
include hz

omit [Fintype σ] in
theorem velocity (i a) : Reg x (fun y => line (z y).1 i a) := by
  fin_cases a
  · exact hz.first _
  · exact Reg.const _

omit [Fintype σ] in
theorem beam (i a) : Reg x (fun y => P (z y).1 (z y).2 i a) :=
  Reg.reg_beam (hz.velocity i) (hz.second i) a

omit [Fintype σ] in
theorem motion : ContinuousAt (fun y => P (z y).1 (z y).2) x :=
  continuousAt_pi.mpr fun _ => continuousAt_pi.mpr fun _ => (hz.beam _ _).continuous

omit [Fintype σ] in
theorem fields (k) : ContinuousAt (fun y => basis 1 1 (line (z y).1) k) x :=
  continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun a =>
    continuousAt_pi.mpr fun b => (Reg.reg_pol (hz.velocity i) (k i) a b).continuous

theorem amplitude [Tree.Theory] {L} (hr : Regular L (line (z x).1) (z x).2) (k) :
    Reg x (fun y => row 1 1 1 (line (z y).1) (z y).2 L k) :=
  Reg.reg_row hz.velocity hz.second hr.hard k

end Ink

omit [Fintype σ] in
theorem gauge_value (u w : σ → ℝ) (I : Finset σ) :
    mom (P u w) I ⬝ᵥ gauge 1 = ∑ i ∈ I, w i := by
  rw [mom_plane]
  simp [gauge, vec, dotProduct, Fin.sum_univ_four]

section
variable [DecidableEq σ] [Tree.Theory] {L I : Finset σ} {u w : σ → ℝ}

theorem row_witness (hv : (board L I).Valid u w) (hr : Regular L (line u) w)
    {k} (hw : row 1 1 1 (line u) w L k ≠ 0) :
    ∀ᶠ z in (board L I).generic, row 1 1 1 (line z.1) z.2 L k ≠ 0 :=
  hv.witness (fun v w => row 1 1 1 (line v) w L k) hw
    ((Ink.on_board hv).amplitude (by rwa [hv.fix]) k)

theorem optic_witness (hv : (board L I).Valid u w)
    {J : Finset σ} (hn : 2 ≤ J.card) (hb : Bright J u w) :
    ∀ᶠ z in (board L I).generic, opticRow 1 1 1 (line z.1) z.2 J 0 ≠ 0 := by
  refine hv.witness (fun v w => opticRow 1 1 1 (line v) w J 0) hb.test ?_
  have hz := Ink.on_board hv
  let z := (board L I).proj
  refine Reg.reg_optic (q := fun y => P (z y).1 (z y).2)
    (h := fun y => basis 1 1 (line (z y).1) 0) hz.beam
    (fun i => Reg.reg_pol (hz.velocity i) 0) hn ?_ ?_
  · dsimp only [z]
    rw [hv.fix]; exact hb.hard
  · intro S hs hc
    dsimp only [z]
    rw [hv.fix, gauge_value]
    exact hb.sep _ hs (Finset.card_pos.mp (by omega))

end

/-! ## Plane gaps

Arbitrary integer tests, needing to separate *all* pairs of inequivalent
coefficients. We can test at very degenerate momenta: put opposite weights
at an equal-velocity pair. For square tests use two such pairs.
-/

theorem numbering (σ : Type) [Fintype σ] : Nonempty (σ ↪ ℝ) :=
  (nonempty_embedding_nat σ).map (fun e => e.trans (Infinite.natEmbedding ℝ))

variable [DecidableEq σ]

/-- Shapes of the balancing equations where we test gaps:
optionally split into halves, each part of size at least 6. -/
structure Room (L I : Finset σ) : Prop where
  sub : I ⊆ L
  out_size : 6 ≤ (L \ I).card
  in_size : I = ∅ ∨ 6 ≤ I.card

namespace Room

open Finset
variable {L I : Finset σ}

omit [Fintype σ] in
theorem basic (h : 6 ≤ L.card) : Room L ∅ := ⟨by simp, by simpa, .inl rfl⟩

omit [Fintype σ] in
theorem size (h : Room L I) : 6 ≤ L.card :=
  h.out_size.trans (card_le_card sdiff_subset)

variable (h : Room L I)
include h

/-- Distinct off at most two exceptions suffices for balance rank. -/
private theorem sparse_rank {u : σ → ℝ} (e : σ ↪ ℝ) (exc : Finset σ)
    (he : exc.card ≤ 2) (hu : ∀ i, i ∉ exc → u i = e i) :
    Rank ((board L I).rows u) := by
  let S := (L \ I) \ exc
  have hj : Set.InjOn u ↑S := by
    intro i hi j hj g
    rw [hu i (mem_sdiff.mp hi).2, hu j (mem_sdiff.mp hj).2] at g
    exact e.injective g
  apply out_rank h.sub
  calc
    3 ≤ S.card := (by have := h.out_size; omega : 3 ≤ (L \ I).card - exc.card).trans
      (le_card_sdiff ..)
    _ = (S.image u).card := (card_image_iff.mpr hj).symm
    _ ≤ _ := card_le_card (image_mono _ sdiff_subset)

theorem example_valid : ∃ u, (board L I).Valid u 0 := by
  obtain ⟨e⟩ := numbering σ
  exact ⟨e, h.sparse_rank e ∅ (by simp) (fun _ _ => rfl), mulVec_zero _⟩

theorem generic_valid : ∀ᶠ z in (board L I).generic, (board L I).Valid z.1 z.2 := by
  obtain ⟨_, hv⟩ := h.example_valid
  exact Chart.valid hv.rank

section
omit [Fintype σ] h

private def dip (i j k : σ) : ℝ := (if k = i then 1 else 0) - if k = j then 1 else 0

private theorem mass (i j : σ) (L : Finset σ) :
    ∑ k ∈ L, dip i j k = (if i ∈ L then 1 else 0) - if j ∈ L then 1 else 0 := by
  simp [dip, sum_sub_distrib]

private theorem wave {i j} (hi : i ∈ L) (hj : j ∈ L) {u : σ → ℝ}
    (hu : u j = u i) (c : σ → ℝ) :
    mom (P u (fun k => c k * dip i j k)) L = plane (u i) (c i - c j) := by
  simp only [mom, P_apply, plane, beam_vec, dip, mul_sub, mul_ite, mul_one, mul_zero,
    sub_smul, ite_smul, zero_smul, sum_sub_distrib]
  simp [hi, hj, hu]

private theorem vanish {i j} (hi : i ∈ L) (hj : j ∈ L) {u : σ → ℝ}
    (hu : u j = u i) : mom (P u (dip i j)) L = 0 := by
  simpa [plane, beam_vec] using wave hi hj hu (fun _ => 1)

omit [DecidableEq σ] in
theorem mom_sub (u w v : σ → ℝ) (L : Finset σ) :
    mom (P u (w - v)) L = mom (P u w) L - mom (P u v) L := by
  simp only [mom, P_apply, plane, beam_vec, Pi.sub_apply, sub_smul, sum_sub_distrib]

end

private theorem long_gap (c : σ → ℝ) {i j} (hi : i ∈ L) (hj : j ∈ L)
    (he : i ∈ I ↔ j ∈ I) (hc : c i ≠ c j) :
    ∀ᶠ z in (board L I).generic, ∑ k ∈ L, c k * z.2 k ≠ 0 := by
  obtain ⟨e⟩ := numbering σ
  let u k := if k = j then e i else e k
  have hr : Rank ((board L I).rows u) := by
    refine h.sparse_rank e {j} (by simp) ?_
    intro k hk; simp only [mem_singleton] at hk; exact ite_eq_right hk
  have hv : (board L I).Valid u (dip i j) :=
    mark hr (vanish hi hj (by simp [u])) (by simp [mass, he])
  refine hv.witness (fun _ w => ∑ k ∈ L, c k * w k) ?_
    (Reg.sum fun k _ => (Reg.const _).mul ((Ink.on_board hv).second k))
  simpa [dip, mul_sub, sum_sub_distrib, hi, hj] using sub_ne_zero.mpr hc

section
omit [Fintype σ] h

private theorem matching (c : σ → ℝ)
    (hc : ¬∃ i ∈ L, ∃ a, ∀ j ∈ L, j ≠ i → c j = a)
    {S : Finset σ} (hS : S ⊆ L) (hs : 2 ≤ S.card) (ht : 2 ≤ (L \ S).card) :
    ∃ i ∈ S, ∃ j ∈ L \ S, ∃ k ∈ S, ∃ l ∈ L \ S,
      i ≠ k ∧ j ≠ l ∧ c i ≠ c j ∧ c k ≠ c l := by
  let T := L \ S
  obtain ⟨i, hi, j, hj, hij⟩ : ∃ i ∈ S, ∃ j ∈ T, c i ≠ c j := by
    by_contra! hn
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (L \ S).card by omega)
    refine hc ⟨i, hS hi, c i, fun k hk _ => ?_⟩
    by_cases he : k ∈ S
    · exact (hn k he j hj).trans (hn i hi j hj).symm
    · exact (hn i hi k (mem_sdiff.mpr ⟨hk, he⟩)).symm
  by_cases g : ∃ k ∈ S, ∃ l ∈ T, k ≠ i ∧ l ≠ j ∧ c k ≠ c l
  · obtain ⟨k, hk, l, hl, hki, hlj, hkl⟩ := g
    exact ⟨_, hi, _, hj, _, hk, _, hl, hki.symm, hlj.symm, hij, hkl⟩
  push Not at g
  change 2 ≤ T.card at ht
  obtain ⟨k, hk⟩ := card_pos.mp
    (show 0 < (S.erase i).card by rw [card_erase_of_mem hi]; omega)
  obtain ⟨l, hl⟩ := card_pos.mp
    (show 0 < (T.erase j).card by rw [card_erase_of_mem hj]; omega)
  obtain ⟨hki, hk⟩ := mem_erase.mp hk
  obtain ⟨hlj, hl⟩ := mem_erase.mp hl
  have e := g k hk l hl hki hlj
  have rest (v) (hv : v ∈ L) (hvi : v ≠ i) (hvj : v ≠ j) : c v = c k := by
    by_cases he : v ∈ S
    · exact (g v he l hl hvi hlj).trans e.symm
    · exact (g k hk v (mem_sdiff.mpr ⟨hv, he⟩) hki hvj).symm
  refine ⟨_, hi, _, hl, _, hk, _, hj, hki.symm, hlj, ?_, ?_⟩
  · intro he
    refine hc ⟨j, (mem_sdiff.mp hj).1, c k, ?_⟩
    intro v hv hvj
    by_cases hvi : v = i
    · subst v; exact he.trans e.symm
    · exact rest v hv hvi hvj
  · intro he
    refine hc ⟨i, hS hi, c k, ?_⟩
    intro v hv hvi
    by_cases hvj : v = j
    · subst v; exact he.symm
    · exact rest v hv hvi hvj

end

private theorem square_gap (c : σ → ℝ)
    (hc : ¬∃ i ∈ L, ∃ a, ∀ j ∈ L, j ≠ i → c j = a) :
    ∀ᶠ z in (board L I).generic,
      Tree.sq (η ℝ) (mom (P z.1 (fun i => c i * z.2 i)) L) ≠ 0 := by
  obtain ⟨S, hS, hs, ht, shape⟩ : ∃ S ⊆ L, 2 ≤ S.card ∧ 2 ≤ (L \ S).card ∧ (I = S ∨ I = ∅) := by
    rcases h.in_size with e | hn
    · have := h.size
      obtain ⟨S, hS, hs⟩ := exists_subset_card_eq (by omega : 2 ≤ L.card)
      exact ⟨S, hS, hs.ge, by rw [card_sdiff_of_subset hS]; omega, .inr e⟩
    · exact ⟨I, h.sub, by omega, (by decide : 2 ≤ 6).trans h.out_size, .inl rfl⟩
  obtain ⟨i, hi, j, hj, k, hk, l, hl, ik, jl, cij, ckl⟩ := matching c hc hS hs ht
  obtain ⟨hjL, hj⟩ := mem_sdiff.mp hj
  obtain ⟨hlL, hl⟩ := mem_sdiff.mp hl
  obtain ⟨e⟩ := numbering σ
  let u v := if v = j then e i else if v = l then e k else e v
  have us (v) (hv : v ∈ S) : u v = e v :=
    (ite_eq_right (ne_of_mem_of_not_mem hv hj)).trans (ite_eq_right (ne_of_mem_of_not_mem hv hl))
  have eij : u j = u i := by rw [us i hi]; exact ite_eq_left rfl
  have ekl : u l = u k := by rw [us k hk]; simp [u, jl.symm]
  have uik : u i ≠ u k := by rw [us i hi, us k hk]; exact e.injective.ne ik
  let w := dip i j - dip k l
  have hv : (board L I).Valid u w := by
    refine mark (h.sparse_rank e {j, l} (card_pair jl).le ?_) ?_ ?_
    · simp only [mem_insert, mem_singleton, not_or]
      rintro v ⟨vj, vl⟩; simp [u, vj, vl]
    · unfold w
      rw [mom_sub, vanish (hS hi) hjL eij, vanish (hS hk) hlL ekl, sub_self]
    · rcases shape with hI | hI
      · simp [hI, w, sum_sub_distrib, mass, hi, hj, hk, hl]
      · simp [hI]
  refine hv.witness (fun u w => Tree.sq (η ℝ) (mom (P u (fun i => c i * w i)) L)) ?_ ?_
  · have diff : (fun v => c v * w v) =
        (fun v => c v * dip i j v) - (fun v => c v * dip k l v) := by
      funext v; exact mul_sub ..
    rw [diff, mom_sub, wave (hS hi) hjL eij, wave (hS hk) hlL ekl,
      sub_eq_add_neg, ← plane_neg, plane_pair]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr cij))
      (neg_ne_zero.mpr (sub_ne_zero.mpr ckl))) (pow_ne_zero _ (sub_ne_zero.mpr uik))
  · let z' (y : Plane σ) : Plane σ := (y.1, fun i => c i * ((board L I).proj y).2 i)
    have hz := Ink.on_board hv
    have hz' : Ink (u, w) z' := ⟨hz.first, fun i => (Reg.const _).mul (hz.second i)⟩
    exact Reg.reg_sq (Reg.reg_mom hz'.beam L)

/-- In particular all internal channel squares are nonzero. -/
theorem regular : ∀ᶠ z in (board L I).generic, Regular L (line z.1) z.2 := by
  have ev : ∀ᶠ z in (board L I).generic,
      Hard (η ℝ) (P z.1 z.2) L (channel L) := by
    simp only [Hard, eventually_all]
    intro J hJ hc hn
    let c (i) : ℝ := if i ∈ J then 1 else 0
    have na : ¬∃ i ∈ L, ∃ a, ∀ j ∈ L, j ≠ i → c j = a := by
      rintro ⟨i, -, a, he⟩
      have ho : 2 ≤ (L \ J).card := by
        rw [card_sdiff_of_subset hJ]; have := hc.2; omega
      have pick (S : Finset σ) (hs : 2 ≤ S.card) : ∃ j ∈ S, j ≠ i := by
        have h : 0 < (S.erase i).card :=
          (by omega : 0 < S.card - 1).trans_le pred_card_le_card_erase
        obtain ⟨j, hj⟩ := card_pos.mp h
        exact ⟨j, (mem_erase.mp hj).symm⟩
      obtain ⟨j, hj, e⟩ := pick J hn
      obtain ⟨k, hk, g⟩ := pick _ ho
      obtain ⟨hk, hk'⟩ := mem_sdiff.mp hk
      have := (he j (hJ hj) e).trans (he k hk g).symm
      simp [c, hj, hk'] at this
    filter_upwards [h.square_gap c na] with z hz
    have e : mom (P z.1 (fun i => c i * z.2 i)) L = mom (P z.1 z.2) J := by
      unfold mom
      rw [← sum_subset hJ]
      · exact sum_congr rfl fun i hi => by simp [P_apply, c, hi]
      · intro i _ hi; simp [P_apply, c, hi, plane, beam_vec]
    rwa [e] at hz
  filter_upwards [ev, h.generic_valid] with z hr hv
  exact ⟨(balanced.mp hv.balance).1, hr⟩

theorem separation {S} (hs : S ⊆ L) (he : ∀ i ∈ S, ∀ j ∈ S, i ∈ I ↔ j ∈ I) :
    ∀ᶠ z in (board L I).generic,
      ∀ J, J ⊂ S → J.Nonempty → ∑ i ∈ J, z.2 i ≠ 0 := by
  simp only [eventually_all]
  rintro J hJ ⟨i, hi⟩
  obtain ⟨j, hj, hn⟩ := exists_of_ssubset hJ
  let c (i) : ℝ := if i ∈ J then 1 else 0
  have hm := h.long_gap c (hs (hJ.1 hi)) (hs hj) (he i (hJ.1 hi) j hj)
    (by simp [c, hi, hn])
  simpa [c, ite_mul, inter_eq_right.mpr (hJ.1.trans hs)] using hm

omit h in
private theorem vertex_lift {c : σ → ℤ}
    (hc : ∃ i ∈ univ, ∃ a : ℝ, ∀ j ∈ univ, j ≠ i → (c j : ℝ) = a) :
    ∃ i : σ, ∃ a, ∀ j, j ≠ i → c j = a := by
  obtain ⟨i, -, a, ha⟩ := hc
  by_cases hm : ∃ j, j ≠ i
  · obtain ⟨j, hj⟩ := hm
    refine ⟨i, c j, fun k hk => ?_⟩
    exact_mod_cast (ha k (mem_univ _) hk).trans (ha j (mem_univ _) hj).symm
  · exact ⟨i, 0, fun k hk => (hm ⟨_, hk⟩).elim⟩

omit h in
/-- Gaps, for any finite list of integer tests. -/
theorem gaps (h : Room univ I) {S : Set (σ → ℤ)} (hS : S.Finite) :
    ∀ᶠ z in (board univ I).generic, Gaps I z.1 z.2 S := by
  have long : ∀ᶠ z in (board univ I).generic,
      ∀ c ∈ S, ∀ i j, (i ∈ I ↔ j ∈ I) → (∑ a, (c a : ℝ) * z.2 a) = 0 → c i = c j := by
    rw [eventually_all_finite hS]
    intro c _
    simp only [eventually_all]
    intro i j he
    by_cases eq : c i = c j
    · exact Eventually.of_forall fun _ _ => eq
    have ne : (c i : ℝ) ≠ c j := by exact_mod_cast eq
    filter_upwards [h.long_gap (fun k => c k) (mem_univ i) (mem_univ j) he ne] with z hz
    exact fun hj => (hz hj).elim
  have trans : ∀ᶠ z in (board univ I).generic,
      ∀ c ∈ S, disc z.1 (fun i => c i * z.2 i) = 0 →
        ∃ i, ∃ a, ∀ j, j ≠ i → c j = a := by
    rw [eventually_all_finite hS]
    intro c _
    by_cases hm : ∃ i, ∃ a, ∀ j, j ≠ i → c j = a
    · exact Eventually.of_forall fun _ _ => hm
    filter_upwards [h.square_gap (fun k => c k) (mt vertex_lift hm)] with z hz
    intro hh
    apply (hz ?_).elim
    rw [flat_sq, mom_plane]
    simp
    unfold disc at hh
    linear_combination -hh
  filter_upwards [h.generic_valid, h.regular, long, trans] with z hv hr hl ht
  have hn : 4 ≤ (univ : Finset σ).card := (by decide : 4 ≤ 6).trans h.size
  refine ⟨balance_iff.mpr hr.conserve, (balanced.mp hv.balance).2,
    fun c hc he i j h => hl c hc i j h he, ht, fun i => weight_ne hr hn i (mem_univ i),
    ?_, hr.conserve, hr.hard⟩
  exact fun {_ _} => plane_distinct hr hn (mem_univ _) (mem_univ _)

end Room

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Oven
