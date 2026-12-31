module

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Cluster
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EqJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonCrossing

/-!
# Multiplicity criterion for cluster separation (Ce3)

Proof of the criterion in `Cluster` (used at Ce4). Organization:

1. **Dual Rolle interpolation.** After reduction, four moving inputs
   cluster at one or more directions; allotted multiplicities sum to
   < 4. At each base direction we have C³ convergence of the remaining
   scalar position residual R and covector K along an implicit curve.
   Base R has exact order m.

   Choose a family of hyperplane normals n depending linearly on
   controls in a space A of dimension > total multiplicity.
   Solve K·n = R·P in the moving configuration at four nodes per
   cluster (adding nodes to get four distinct), with auxiliary
   polynomial P (4−m coefficients per cluster). This is the dual form
   of interpolating all covector components and then trying to annihilate
   their low degree parts simultaneously. Normalize the whole solution.
   The limit equations hold through three derivatives by Rolle (our
   shortcut to divided differences for these homogeneous equations).
   Hence n annihilates the directions through multiplicity; it annihilates
   even a limit of a combination with very large coefficients (subject
   to a residual tolerance). Triangularity shows the limiting controls
   are nonzero. See `interpolate`.

2. **Reducing a failed separation.** A `Cutout` selects two of the
   three position equations to solve, the residual and the free
   parameter. A base path should solve those two equations through
   order m, and exhibit the multiplicity. We then get all the needed
   implicit curves, even for perturbed sheets. The base path works as
   well as the implicit curve when testing the eventual limiting normal
   on K. See `test_of_not_separated`.

3. **Mixed charts.** Write z,x,y for spatial coordinates,
   v for the second slope plus c·y. In a mixed chart over x,v,
   use y as residual and solve for x and height z−vy+c y²/2, using
   v as free parameter. The leaf path at fixed x and varying v works
   as base path thanks to the extra order of height agreement from
   contact. We say the multiplicity is m if y agrees through order m−1
   (but, if m<4, not through order m). This is read off from pure
   derivatives of the potential. See `Lens.sharp`. When testing n
   on K we can freeze the metric, using only the slope jet computed
   from the potential. See `Lens.has_of_slice`.

4. **Null geometry and conclusion.** Use positivity of pairings of
   distinct null directions. Any nonzero limiting n must detect slope
   variation on the sky, because otherwise it would have to be
   proportional to the tangent, yet it annihilates the distinct target
   direction. We get a graph of the sky section (if necessary, switch
   axes at a simple direction) and slope jet agreement. See `glints`.
   At total multiplicity < 3 suitable low-dimensional choices of the
   family of normals give a contradiction (using also that at a double
   direction there is a nontrivial slope derivative). At total 3 take
   the full space of normals, getting a nonzero one and finishing.

Thus we don't need an independent theorem on spans of covectors at
multiple directions, or to invariantly define multiplicity, and we
encode the codimension-one sky condition using an explicit additional
variable (the normal) instead of a determinant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

namespace Generic.Cluster
open SmoothBranching.Extensions

open Hb hiding Phase
open Leaf Bichar _root_.Filter Topology _root_.Set Function
open scoped _root_.ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed

section

/-! ## Scalar jets -/

variable {f g : ℝ → ℝ} {n m : ℕ} {x : ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EqJet.iter {k : ℕ} (h : EqJet n f g x) (hk : k ≤ n) :
    iteratedDeriv k f x = iteratedDeriv k g x := by
  simp only [iteratedDeriv_eq_iteratedFDeriv, h.eq _ hk]

lemma jet_of_iter (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (h : ∀ k ≤ n, iteratedDeriv k f x = iteratedDeriv k g x) : EqJet n f g x :=
  ⟨hf, hg, fun k hk => ContinuousMultilinearMap.ext_ring (by
    simpa only [iteratedDeriv_eq_iteratedFDeriv] using h k hk)⟩

abbrev Flat (n : ℕ) (f : ℝ → ℝ) (x : ℝ) := EqJet n f (fun _ => 0) x

lemma Flat.iter {k : ℕ} (h : Flat n f x) (hk : k ≤ n) :
    iteratedDeriv k f x = 0 := (EqJet.iter h hk).trans (by rw [iteratedDeriv_const, ite_self])

lemma flat_of_iter (hf : ContDiffAt ℝ n f x) (h : ∀ k ≤ n, iteratedDeriv k f x = 0) :
    Flat n f x :=
  jet_of_iter hf contDiffAt_const fun k hk => by rw [h k hk, iteratedDeriv_const, ite_self]

lemma Flat.mul_left (h : Flat n f x) (hg : ContDiffAt ℝ n g x) :
    Flat n (fun y => g y * f y) x := by
  simpa only [mul_zero] using (EqJet.refl hg).mul h

lemma Flat.of_mul_left (hg : ContDiffAt ℝ n g x) (hne : g x ≠ 0)
    (h : Flat n (fun y => g y * f y) x) :
    Flat n f x := by
  refine (h.mul_left (hg.inv hne)).congr_left ?_
  filter_upwards [hg.continuousAt.eventually_ne hne] with y hy
  exact (inv_mul_cancel_left₀ hy _).symm

lemma Flat.divide (hf : ContDiffAt ℝ (n+1 : ℕ) f x)
    (h : Flat (n+1) (fun y => (y - x) * f y) x) :
    Flat n f x := by
  refine flat_of_iter (hf.of_le (by simp)) fun k hk => ?_
  have h0 := h.iter (Nat.succ_le_succ hk)
  have h1 : ContDiffAt ℝ (k+1 : ℕ) (fun y => y - x) x :=
    contDiffAt_id.sub contDiffAt_const
  change iteratedDeriv _ ((fun y => y - x) * f) _ = 0 at h0
  rw [iteratedDeriv_mul h1 (hf.of_le (by exact_mod_cast Nat.succ_le_succ hk))] at h0
  have em (i : ℕ) :
      iteratedDeriv i (fun y => y - x) x = if i = 1 then 1 else 0 := by
    rw [show (fun y => y - x) = (fun y => id (y - x)) from rfl,
        iteratedDeriv_comp_sub_const]
    dsimp only
    rw [iteratedDeriv_id, sub_self]
    cases i <;> simp only [↓reduceIte, Nat.succ_ne_zero, Nat.zero_ne_one]
  rw [Finset.sum_eq_single_of_mem 1 (by simp)] at h0
  · rw [em, ite_eq_left rfl, mul_one, Nat.choose_one_right, Nat.add_sub_cancel] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by positivity)
  · intro i _ hi
    rw [em, ite_eq_right hi, mul_zero, zero_mul]

def horner (x y : ℝ) : {n : ℕ} → V n →ₗ[ℝ] ℝ
  | 0 => 0
  | n+1 => LinearMap.proj 0 +
      (y - x) • (horner x y).comp (show V (n+1) →ₗ[ℝ] V n from
        LinearMap.pi fun i => .proj i.succ)

lemma horner_succ (x y : ℝ) (c : V (n+1)) :
    horner x y c = c 0 + (y - x) * horner x y (fun i => c i.succ) := rfl

lemma cd_horner {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    {k : ℕ∞ω} {c : E → V n} {y : E → ℝ}
    (hc : ContDiffAt ℝ k c z) (hy : ContDiffAt ℝ k y z) :
    ContDiffAt ℝ k (fun w => horner x (y w) (c w)) z := by
  induction n with
  | zero => exact contDiffAt_const (c := (0:ℝ))
  | succ n ih =>
    simp_rw [horner_succ]
    exact (contDiffAt_pi.mp hc 0).add ((hy.sub contDiffAt_const).mul
      (ih (contDiffAt_pi.mpr fun i => contDiffAt_pi.mp hc i.succ)))

/-- Polynomial correction is visible to the joint jet. -/
lemma visible (hm : ¬Flat m f x) {k : ℕ} (c : V k) (hk : m + k ≤ n+1)
    (cd : ContDiffAt ℝ n f x) (h : Flat n (fun y => horner x y c * f y) x) :
    c = 0 := by
  induction k generalizing n with
  | zero => ext i; exact Fin.elim0 i
  | succ k ih =>
    have h0 : c 0 = 0 := by
      by_contra h0
      have he : horner x x c ≠ 0 := by simpa [horner_succ]
      exact hm ((Flat.of_mul_left (cd_horner contDiffAt_const contDiffAt_id) he h).of_le (by omega))
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h0
    · have hj := j.isLt
      obtain _|n := n
      · omega
      have head : (fun i : Fin k => c i.succ) = 0 := by
        refine ih (n := n) _ (by omega) (cd.of_le (by simp)) ?_
        exact Flat.divide ((cd_horner contDiffAt_const contDiffAt_id).mul cd)
          (h.congr_left (Eventually.of_forall fun y => by
            dsimp only
            rw [horner_succ, h0, zero_add, mul_assoc]))
      exact congrFun head j

/-! ## Rolle limit -/

lemma rolle {a b : ℝ} {k : ℕ} (cd : ∀ x ∈ Ioo a b, ContDiffAt ℝ n f x)
    {p : Fin (n+1) → ℝ} (mp : StrictMono p) (hp : ∀ i, p i ∈ Ioo a b)
    (eqn : ∀ i, f (p i) = 0) (hk : k ≤ n) :
    ∃ x ∈ Ioo a b, iteratedDeriv k f x = 0 := by
  induction k generalizing n f with
  | zero => exact ⟨_, hp 0, by rw [iteratedDeriv_zero, eqn]⟩
  | succ k ih =>
    obtain _|n := n
    · omega
    have hm (i : Fin (n+1)) := exists_deriv_eq_zero
      (mp (Fin.castSucc_lt_succ (i := i)))
      (fun x hx => (cd x ⟨(hp _).1.trans_le hx.1, hx.2.trans_lt (hp _).2⟩).continuousAt.continuousWithinAt)
      ((eqn _).trans (eqn _).symm)
    choose q hq eq' using hm
    rw [iteratedDeriv_succ']
    refine ih ?_ ?_ (fun i => ⟨(hp _).1.trans (hq i).1, (hq i).2.trans (hp _).2⟩)
      eq' (Nat.le_of_succ_le_succ hk)
    · exact fun x hx => ((cd x hx).fderiv_right (by simp)).clm_apply contDiffAt_const
    · intro i j hij
      exact (hq i).2.trans ((mp.monotone (show i.succ ≤ j.castSucc from hij)).trans_lt (hq j).1)

variable {α : Type} {l : Filter α}

lemma rolle_limit [l.NeBot] {F : α → ℝ → ℝ} (t : TendsCAt n l F f x)
    {p : α → Fin (n+1) → ℝ} (mp : ∀ i, StrictMono (p i))
    (tp : ∀ j, Tendsto (fun i => p i j) l (𝓝 x))
    (eqn : ∀ i j, F i (p i j) = 0) :
    Flat n f x := by
  refine ⟨t.contDiffAt, contDiffAt_const, fun k hk => ?_⟩
  have zero : iteratedFDeriv ℝ k (fun _ => (0 : ℝ)) x = 0 :=
    ContinuousMultilinearMap.ext_ring (by rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_const, ite_self]; rfl)
  rw [zero]
  by_contra he
  obtain ⟨u, hu, v, hv, h⟩ := mem_prod_iff.mp <|
    (t.eventually_contDiffAt le_rfl (by simp)).and
      ((t.tendsto_jet k (by exact_mod_cast hk)).eventually (eventually_ne_nhds he))
  obtain ⟨⟨a,b⟩, hx, sub⟩ := (nhds_basis_Ioo x).mem_iff.mp hv
  have : ∀ᶠ i in l, ∀ j, p i j ∈ Ioo a b :=
    eventually_all.mpr fun j => (tp j).eventually (Ioo_mem_nhds hx.1 hx.2)
  obtain ⟨i, hi, hp⟩ := ((eventually_mem_set.mpr hu).and this).exists
  obtain ⟨y, hy, e⟩ := rolle (fun y hy => (h (a := (i,y)) ⟨hi, sub hy⟩).1)
    (mp i) hp (eqn i) hk
  rw [iteratedDeriv_eq_iteratedFDeriv] at e
  exact (h (a := (i,y)) ⟨hi, sub hy⟩).2 (ContinuousMultilinearMap.ext_ring e)

/-- Add nodes if needed to get `n` distinct, still coalescing. -/
lemma pad {ι : Type} [Fintype ι] {δ : α → ℝ} (ne : ∀ i, δ i ≠ 0)
    (small : Tendsto δ l (𝓝 0)) (card : Fintype.card ι ≤ n)
    {z : α → ι → ℝ} (tz : ∀ k, Tendsto (fun i => z i k) l (𝓝 x)) :
    ∃ p : α → Fin n → ℝ, (∀ i, StrictMono (p i)) ∧
      (∀ j, Tendsto (fun i => p i j) l (𝓝 x)) ∧
      ∀ i k, z i k ∈ range (p i) := by
  let w (i : α) (j : Fin n) := x + δ i * j.val
  have hi (i) : Injective (w i) := fun _ _ h => Fin.ext
    (Nat.cast_injective (mul_left_cancel₀ (ne i) (add_left_cancel h)))
  let s i := Finset.univ.image (z i)
  let t i := Finset.univ.image (w i)
  have this (i) := Finset.exists_subsuperset_card_eq
    (Finset.subset_union_left (s₁ := s i) (s₂ := t i))
    (n := n) (Finset.card_image_le.trans (by simpa))
    (le_trans (by simp [t, Finset.card_image_of_injective _ (hi i)])
      (Finset.card_le_card Finset.subset_union_right))
  choose u hsu hut e using this
  refine ⟨fun i => (u i).orderEmbOfFin (e i), fun _ => OrderEmbedding.strictMono _, ?_, ?_⟩
  · intro j v hv
    have hw (k) : Tendsto (fun i => w i k) l (𝓝 x) := by
      simpa using tendsto_const_nhds (x := x) |>.add (small.mul_const (k.val : ℝ))
    change ∀ᶠ i in l, (u i).orderEmbOfFin (e i) j ∈ v
    filter_upwards [eventually_all.mpr (fun k => (tz k).eventually_mem hv),
      eventually_all.mpr (fun k => (hw k).eventually_mem hv)] with i hz hw
    rcases Finset.mem_union.mp (hut i ((u i).orderEmbOfFin_mem (e i) j)) with h|h
    · obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h
      exact hk ▸ hz k
    · obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h
      exact hk ▸ hw k
  · intro i k
    rw [Finset.range_orderEmbOfFin]
    exact hsu i (Finset.mem_image_of_mem _ (Finset.mem_univ k))

/-! ## Limiting hyperplane -/

/-- Reduced curves for one cluster: final residual `R`, covector
`K`. The base residual has exact multiplicity `m`. -/
structure Strip (l : Filter α) (m : ℕ) where
  x : ℝ
  R : α → ℝ → ℝ
  K : α → ℝ → V 4
  r : ℝ → ℝ
  k : ℝ → V 4
  residual : TendsCAt 3 l R r x
  covector : TendsCAt 3 l K k x
  low : Flat (m-1) r x
  exact : ¬Flat m r x

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {ι : Type}
variable {d : ι → ℕ}

abbrev Ansatz (A : Type) (d : ι → ℕ) := A × ((j : ι) → V (4 - d j))

lemma lim_kernel [FiniteDimensional ℝ A] {B : Type} [AddCommGroup B] [Module ℝ B]
    [FiniteDimensional ℝ B] (u : Ultrafilter α) (L : α → A →ₗ[ℝ] B)
    (gap : Module.finrank ℝ B < Module.finrank ℝ A) :
    ∃ z a, Tendsto z u (𝓝 a) ∧ a ≠ 0 ∧ ∀ i, L i (z i) = 0 := by
  have hz (i) : ∃ y ∈ Metric.sphere (0 : A) 1, L i y = 0 := by
    obtain ⟨y,hy,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := L i) gap)
    rw [LinearMap.mem_ker] at hy
    refine ⟨‖y‖⁻¹ • y, ?_, by rw [map_smul, hy, smul_zero]⟩
    simp [norm_smul, ne]
  choose z h k using hz
  let := FiniteDimensional.proper_real A
  obtain ⟨a,ha,t⟩ := (isCompact_sphere (0 : A) 1).ultrafilter_le_nhds (u.map z)
    (le_principal_iff.mpr (show _ ∈ map z (u : Filter α) from mem_map.mpr (Eventually.of_forall h)))
  exact ⟨z, a, t, fun e => by simp [e] at ha, k⟩

lemma gap [FiniteDimensional ℝ A] [Fintype ι]
    (dim : ∑ j, d j < Module.finrank ℝ A) :
    Module.finrank ℝ (ι → V 4) < Module.finrank ℝ (Ansatz A d) := by
  rw [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_pi_fintype]
  refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right dim _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [V, Module.finrank_pi, Fintype.card_fin]
  omega

lemma cd_dot {n : ℕ∞ω} {x : V 4 × V 4} : ContDiffAt ℝ n (fun w => w.1 ⬝ᵥ w.2) x := by
  unfold dotProduct
  fun_prop

lemma eq_of_sub (h : Flat n (fun y => f y - g y) x)
    (hg : ContDiffAt ℝ n g x) : EqJet n f g x := by
  simpa only [sub_add_cancel, zero_add] using h.add (EqJet.refl hg)

namespace Strip

variable (s : Strip l m)

/-- Limit of the homogeneous equation. -/
lemma limit [l.NeBot] {p : α → Fin 4 → ℝ} (mp : ∀ i, StrictMono (p i))
    (tp : ∀ j, Tendsto (fun i => p i j) l (𝓝 s.x))
    {a : V 4} {aa : α → V 4} (ta : Tendsto aa l (𝓝 a))
    {c : V (4-m)} {cc : α → V (4-m)} (tc : Tendsto cc l (𝓝 c))
    (eqn : ∀ i j, s.K i (p i j) ⬝ᵥ aa i = horner s.x (p i j) (cc i) * s.R i (p i j))
    (hm : m ≤ 3) :
    Flat (m-1) (fun y => s.k y ⬝ᵥ a) s.x ∧ (a = 0 → c = 0) := by
  have hK := (s.covector.prodMk (tendsCAt_const ta)).post cd_dot
  have hR := (((tendsCAt_const tc).prodMk tendsCAt_id).post
    (cd_horner (x := s.x) contDiffAt_fst contDiffAt_snd)).mul s.residual
  have h := rolle_limit (n := 3) (hK.sub hR) mp tp fun i j => sub_eq_zero.mpr (eqn i j)
  have he := eq_of_sub h hR.contDiffAt
  refine ⟨(he.of_le (by omega)).trans
    (s.low.mul_left (cd_horner contDiffAt_const contDiffAt_id)), ?_⟩
  rintro rfl
  exact visible (n := 3) s.exact c (by omega) s.residual.contDiffAt
    (by simpa only [dotProduct_zero] using he.symm)

end Strip

def equation (Λ : A →ₗ[ℝ] V 4) (j : ι) (s : Strip l (d j)) (i : α) (y : ℝ) :
    Ansatz A d →ₗ[ℝ] ℝ where
  toFun a := s.K i y ⬝ᵥ Λ a.1 - horner s.x y (a.2 j) * s.R i y
  map_add' a b := by
    rw [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, map_add, dotProduct_add, add_mul,
      add_sub_add_comm]
  map_smul' c a := by
    rw [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, map_smul, dotProduct_smul,
      smul_mul_assoc, ← smul_sub]
    rfl

theorem interpolate [Fintype ι] [FiniteDimensional ℝ A]
    {u : Ultrafilter α} (s : ∀ j, Strip u (d j)) (low : ∀ j, d j ≤ 3)
    {δ : α → ℝ} (ne : ∀ i, δ i ≠ 0) (small : Tendsto δ u (𝓝 0))
    {σ : Type} [Fintype σ] (card : Fintype.card σ ≤ 4)
    (cluster : σ → ι) (z : ι → α → σ → ℝ)
    (tz : ∀ j k, Tendsto (fun i => z j i k) u (𝓝 (s j).x))
    (w : α → σ → ℝ)
    (res : ∀ k, let j := cluster k; Tendsto
      (fun i => w i k * (s j).R i (z j i k)) u (𝓝 0))
    {q : V 4} (tq : Tendsto
      (fun i => ∑ k, let j := cluster k; w i k • (s j).K i (z j i k)) u (𝓝 q))
    (Λ : A →ₗ[ℝ] V 4) (dim : ∑ j, d j < Module.finrank ℝ A) :
    ∃ a, a ≠ 0 ∧ q ⬝ᵥ Λ a = 0 ∧
      ∀ j, Flat (d j-1) (fun y => (s j).k y ⬝ᵥ Λ a) (s j).x := by
  choose p mp tp cover using fun j => pad ne small card (tz j)
  obtain ⟨c,a,t,ha,h⟩ := lim_kernel u
    (fun i => LinearMap.pi fun j => LinearMap.pi fun b =>
      equation (d := d) Λ j (s j) i (p j i b)) (gap dim)
  have eqn (j i b) : (s j).K i (p j i b) ⬝ᵥ Λ (c i).1 =
      horner (s j).x (p j i b) ((c i).2 j) * (s j).R i (p j i b) :=
    sub_eq_zero.mp (congrFun (congrFun (h i) j) b)
  have ta := (Λ.continuous_of_finiteDimensional.tendsto _).comp t.fst_nhds
  have tc := tendsto_pi_nhds.mp t.snd_nhds
  have jets (j) := (s j).limit (mp j) (tp j) ta (tc j) (eqn j) (low j)
  refine ⟨a.1, fun e => ha (Prod.ext e (funext fun j => (jets j).2 (by rw [e, map_zero]))),
    ?_, fun j => (jets j).1⟩
  have h0 (k) : let j := cluster k
                Tendsto (fun i => w i k • (s j).K i (z j i k) ⬝ᵥ Λ (c i).1) u (𝓝 0) := by
    intro j
    have rh := (cd_horner (x := (s j).x) (k := 0) contDiffAt_fst contDiffAt_snd).continuousAt.tendsto.comp
      ((tc j).prodMk_nhds (tz j k))
    have hmul := rh.mul (res k)
    rw [mul_zero] at hmul
    apply hmul.congr
    intro i
    change horner (s j).x (z j i k) _ * (_ * (s j).R i (z j i k)) = _
    obtain ⟨b,hb⟩ := cover j i k
    rw [← hb, smul_dotProduct, eqn, smul_eq_mul, mul_left_comm]
  apply tendsto_nhds_unique ((cd_dot (n := 0)).continuousAt.tendsto.comp (tq.prodMk_nhds ta))
  simpa only [comp_def, sum_dotProduct, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun k _ => h0 k)

/-! ## Weighted errors -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two converging sequences, with the difference going to zero even
after weighting. -/
structure Tracks (l : Filter α) (c : α → ℝ) (x y : α → E) (z : E) : Prop where
  left : Tendsto x l (𝓝 z)
  right : Tendsto y l (𝓝 z)
  error : Tendsto (fun i => c i • (x i - y i)) l (𝓝 0)

namespace Tracks
variable {c : α → ℝ} {a b : α → E} {z : E}

lemma refl (h : Tendsto a l (𝓝 z)) : Tracks l c a a z :=
  ⟨h, h, by simpa using tendsto_const_nhds⟩

lemma prodMk {a' b' : α → F} {z' : F} (h : Tracks l c a b z) (h' : Tracks l c a' b' z') :
    Tracks l c (fun i => (a i, a' i)) (fun i => (b i, b' i)) (z,z') :=
  ⟨h.left.prodMk_nhds h'.left, h.right.prodMk_nhds h'.right,
    h.error.prodMk_nhds h'.error⟩

lemma congr {a' b' : α → E} (h : Tracks l c a b z)
    (ha : a =ᶠ[l] a') (hb : b =ᶠ[l] b') : Tracks l c a' b' z :=
  ⟨h.left.congr' ha, h.right.congr' hb, h.error.congr' (by
    filter_upwards [ha,hb] with i e f using by rw [e, f])⟩

lemma post (h : Tracks l c a b z) {g : α → E → F} {g₀ : E → F}
    (t : TendsCAt 3 l g g₀ z) :
    Tracks l c (fun i => g i (a i)) (fun i => g i (b i)) (g₀ z) := by
  refine ⟨t.tendsto_apply h.left, t.tendsto_apply h.right, ?_⟩
  obtain ⟨M,hM⟩ := exists_gt ‖fderiv ℝ g₀ z‖
  obtain ⟨u, hu, v, hv, hM⟩ := mem_prod_iff.mp <|
    (t.eventually_contDiffAt le_rfl (by decide)).and
      ((t.fderiv_right (m := 0) (by decide)).tendsto.norm.eventually (gt_mem_nhds hM))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hv
  have e := h.error.norm.const_mul M
  rw [norm_zero, mul_zero] at e
  refine squeeze_zero_norm' ?_ e
  filter_upwards [hu, h.left.eventually_mem (Metric.ball_mem_nhds z hr),
    h.right.eventually_mem (Metric.ball_mem_nhds z hr)] with i hi ha hb
  rw [norm_smul, norm_smul, mul_left_comm M]
  exact mul_le_mul_of_nonneg_left ((convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hM (a := (i,x)) ⟨hi, sub hx⟩).1.differentiableAt (by decide))
    (fun x hx => le_of_lt (hM (a := (i,x)) ⟨hi, sub hx⟩).2) hb ha) (norm_nonneg _)

lemma symm (h : Tracks l c a b z) : Tracks l c b a z := by
  refine ⟨h.right,h.left,?_⟩
  simpa only [← smul_neg, neg_sub, neg_zero] using h.error.neg

lemma trans (h : Tracks l c a b z) {b' : α → E} (h' : Tracks l c b b' z) :
    Tracks l c a b' z := by
  refine ⟨h.left,h'.right,?_⟩
  simpa only [← smul_add, sub_add_sub_cancel, add_zero] using h.error.add h'.error

end Tracks

/-! ## Implicit curve reduction -/

abbrev CellFilm := Wing → V 3 × V 4

/-- Two position equations to solve and one scalar residual.
The free coordinate is taken from the base chart. `path` is the
comparison path (on a single leaf in our application). -/
structure Cutout where
  v : Wing → ℝ
  panel : ℝ → V 3 → U
  y : V 3 → ℝ
  path : ℝ → Wing

namespace Cutout

def chart (b : Cutout) (s : V 3) (g : CellFilm) (w : Wing) : U × ℝ :=
  (b.panel (b.v w) (g w).1 - b.panel (b.v w) s, b.v w)

def diff (b : Cutout) (s : V 3) (g : CellFilm) (v : ℝ) : ℝ :=
  b.y (g (b.path v)).1 - b.y s

/-- At a base incidence, `path` solves the two equations through
order `m`. The residual has order exactly `m` there. -/
structure Sharp (b : Cutout) (s : V 3) (w : Wing) (g : CellFilm) (m : ℕ) : Prop where
  bound : m ≤ 3
  at_w : (g w).1 = s
  at_v : b.path (b.v w) = w
  cd : ContDiffAt ℝ 3 g w
  path : ContDiffAt ℝ 3 b.path (b.v w)
  cd_v : ContDiffAt ℝ 3 b.v w
  cd_panel : ContDiff ℝ 3 (uncurry b.panel)
  cd_y : ContDiff ℝ 3 b.y
  jac : (fderiv ℝ (b.chart s g) w).IsInvertible
  through : EqJet m (fun y => b.chart s g (b.path y)) (fun y => (0,y)) (b.v w)
  low : Flat (m-1) (b.diff s g) (b.v w)
  high : ¬ Flat m (b.diff s g) (b.v w)

variable {b : Cutout} {s : V 3} {w : Wing} {base : CellFilm} {F' : α → CellFilm}

/-- Strip for C³ perturbations of the film. -/
structure Fits (b : Cutout) (s : V 3) (w : Wing) (base : CellFilm)
    (Y : α → V 3) (f : α → CellFilm) (r : Strip l m) : Prop where
  x : r.x = b.v w
  shadow : EqJet m r.k (fun v => (base (b.path v)).2) (b.v w)
  snap {a : α → Wing} (h : Tendsto a l (𝓝 w)) {c : α → ℝ}
      (e : Tracks l c (fun i => (f i (a i)).1) Y s) :
    Tendsto (fun i => c i * r.R i (b.v (a i))) l (𝓝 0) ∧
      Tendsto (fun i => c i • (r.K i (b.v (a i)) - (f i (a i)).2)) l (𝓝 0)

lemma Sharp.t_chart (h : b.Sharp s w base m) (t : TendsCAt 3 l F' base w)
    {Y : α → V 3} (ts : Tendsto Y l (𝓝 s)) :
    TendsCAt 3 l (fun i => b.chart (Y i) (F' i)) (b.chart s base) w := by
  have v := h.cd_v.tendsCAt (l := l)
  exact (((v.prodMk t.fst).post h.cd_panel.contDiffAt).sub
    ((v.prodMk (tendsCAt_const ts)).post h.cd_panel.contDiffAt)).prodMk v

lemma Sharp.chart (h : b.Sharp s w base m) :
    b.chart s base w = (0,b.v w) := by simp [Cutout.chart, h.at_w]

lemma Sharp.snap (h : b.Sharp s w base m) {a : α → Wing} (ha : Tendsto a l (𝓝 w))
    {Y : α → V 3} {c : α → ℝ}
    (e : Tracks l c (fun i => (F' i (a i)).1) Y s) :
    Tracks l c (fun i => b.chart (Y i) (F' i) (a i)) (fun i => (0,b.v (a i))) (0,b.v w) := by
  have v := Tracks.refl (c := c) (h.cd_v.continuousAt.tendsto.comp ha)
  have p := (v.prodMk e).post h.cd_panel.contDiffAt.tendsCAt
  suffices Tracks l c (fun i => b.panel (b.v (a i)) (F' i (a i)).1 - b.panel (b.v (a i)) (Y i))
      (fun _ => 0) 0 from this.prodMk v
  refine ⟨?_, tendsto_const_nhds, ?_⟩
  · simpa only [sub_self] using! p.left.sub p.right
  · simp only [sub_zero]
    exact p.error

lemma Sharp.reduce (h : b.Sharp s w base m) (t : TendsCAt 3 l F' base w)
    {Y : α → V 3} (ts : Tendsto Y l (𝓝 s)) :
    ∃ r : Strip l m, b.Fits s w base Y F' r := by
  obtain ⟨J,j,tj,ll,left,_,_⟩ := (h.t_chart t ts).exists_inverse (by decide) h.jac
  rw [h.chart] at tj
  have j0 : j (0,b.v w) = w := by rw [← h.chart]; exact left.self_of_nhds
  have jp := ((tendsCAt_const (tendsto_const_nhds (x := (0 : U)))).prodMk tendsCAt_id).andThen tj
  have tp := jp.andThen (g₀ := base) (g := F') (by rwa [j0])
  have hm : (m : ℕ∞ω) ≤ 3 := by exact_mod_cast h.bound
  have jpath : EqJet m (fun v => j (0,v)) b.path (b.v w) := by
    refine (h.through.symm.post (tj.contDiffAt.of_le hm)).congr_right ?_
    have hp := h.path.continuousAt.tendsto
    rw [h.at_v] at hp
    filter_upwards [hp.eventually left] with v hv using hv.symm
  have pp := (EqJet.refl (t.contDiffAt.of_le hm)).comp_of_eq jpath j0
  have dy := (pp.fst.post (h.cd_y.contDiffAt.of_le hm)).sub (EqJet.const (b.y s))
  let r : Strip l m :=
    { x := b.v w
      R := _
      r := _
      K := _
      k := _
      residual := (tp.fst.post h.cd_y.contDiffAt).sub
        (tendsCAt_const (h.cd_y.continuous.continuousAt.tendsto.comp ts))
      covector := tp.snd
      low := (dy.of_le (Nat.sub_le ..)).trans h.low
      exact := fun a => h.high (dy.symm.trans a) }
  refine ⟨r, rfl, pp.snd, ?_⟩
  intro a ha c e
  have a' := ((h.snap ha e).post tj).symm
  rw [j0] at a'
  have jd : (fun i => J i (b.chart (Y i) (F' i) (a i))) =ᶠ[l] a :=
    (tendsto_id.prodMk ha).eventually ll
  have aj := a'.congr EventuallyEq.rfl jd
  refine ⟨?_, (aj.post t.snd).error⟩
  have fst := aj.post t.fst
  rw [h.at_w] at fst
  exact ((fst.trans e).post h.cd_y.contDiffAt.tendsCAt).error

end Cutout

/-! ## Apply to failure of separation -/

variable [Fintype ι] [FiniteDimensional ℝ A]
  {scene : Scene} {q : Phase} {t : ℝ} {r : ι → Shot} {b : ι → Cutout}

/-- Given cutouts and failure of separation, we can find a nontrivial
member of any family of candidate hyperplane normals (of dimension
exceeding the total multiplicity) which works through multiplicity and
for the target covector. Nontriviality here refers to the coefficients
in the family. -/
def SliceTest (scene : Scene) (t : ℝ) (q : Phase) (r : ι → Shot) (d : ι → ℕ)
    (b : ι → Cutout) (Λ : A →ₗ[ℝ] V 4) : Prop :=
  ∃ a, a ≠ 0 ∧ cov scene.g t q ⬝ᵥ Λ a = 0 ∧
    ∀ j, Flat (d j - 1) (fun v => (scene.film (r j) ((b j).path v)).2 ⬝ᵥ Λ a)
      ((b j).v (r j).wing)

lemma sample_test (cut : ∀ j, (b j).Sharp q.1 (r j).wing (scene.film (r j)) (d j))
    {u : Ultrafilter α} {δ : α → ℝ} (ne : ∀ i, δ i ≠ 0) (small : Tendsto δ u (𝓝 0))
    {σ : Type} [Fintype σ] (card : Fintype.card σ ≤ 4) (cl : σ → ι)
    {g : ι → α → CellFilm}
    (cf : ∀ j, TendsCAt 3 u (g j) (scene.film (r j)) (r j).wing)
    (c : α → σ → ℝ)
    {W : α → σ → Wing} (tw : ∀ k, Tendsto (fun i => W i k) u (𝓝 (r (cl k)).wing))
    {Y : α → V 3} (ty : Tendsto Y u (𝓝 q.1))
    (pos : ∀ k, Tracks u (fun i => c i k) (fun i => (g (cl k) i (W i k)).1) Y q.1)
    (target : Tendsto (fun i => ∑ k, c i k • (g (cl k) i (W i k)).2) u (𝓝 (cov scene.g t q)))
    (Λ : A →ₗ[ℝ] V 4) (dim : ∑ j, d j < Module.finrank ℝ A) :
    SliceTest scene t q r d b Λ := by
  classical
  choose s hs using fun j => (cut j).reduce (cf j) ty
  have snap (k) := (hs (cl k)).snap (tw k) (pos k)
  let z j i k := if j = cl k then (b j).v (W i k) else (s j).x
  have tz (j k) : Tendsto (fun i => z j i k) u (𝓝 (s j).x) := by
    by_cases h : j = cl k
    · subst j
      rw [(hs _).x]
      simp only [z, ↓reduceIte]
      exact (cut _).cd_v.continuousAt.tendsto.comp (tw k)
    · simpa only [z, ite_eq_right h] using (tendsto_const_nhds (x := (s j).x))
  have tk : Tendsto (fun i => ∑ k, c i k • (s (cl k)).K i (z (cl k) i k)) u
      (𝓝 (cov scene.g t q)) := by
    simpa only [z, ↓reduceIte, smul_sub, Finset.sum_sub_distrib, sub_add_cancel,
      Finset.sum_const_zero, zero_add] using
      (tendsto_finsetSum Finset.univ fun k _ => (snap k).2).add target
  obtain ⟨a,na,target',inp⟩ := interpolate s (fun j => (cut j).bound)
    ne small card cl z tz c (fun k => by simpa only [z, ↓reduceIte] using (snap k).1) tk Λ dim
  refine ⟨a, na, target', fun j => ?_⟩
  refine ((((hs j).shadow.symm.prodMk (.const _)).post cd_dot).of_le (Nat.sub_le ..)).trans ?_
  rw [← (hs j).x]
  exact inp j

lemma near_tends {X : Shot} {g : α → CellFilm} {R : ℝ} (hR : 0 < R)
    (cd : ContDiffAt ℝ 3 (scene.film X) X.wing)
    {δ : α → ℝ} (small : Tendsto δ l (𝓝 0))
    (near : ∀ i, scene.NearFilm X (g i) R (δ i)) :
    TendsCAt 3 l g (scene.film X) X.wing := by
  have h := (tendsto_snd (f := l)).eventually_mem (Metric.ball_mem_nhds X.wing hR)
  refine ⟨cd, fun hk _ => h.mono (fun z hz => (near _ _ (le_of_lt hz)).1.of_le hk),
    fun k hk => ((cd.continuousAt_iteratedFDeriv hk).tendsto.comp tendsto_snd).congr_dist ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (small.comp tendsto_fst)
  filter_upwards [h] with z hz
  rw [dist_comm]
  exact (near z.1 z.2 (le_of_lt hz)).2 k (by exact_mod_cast hk)

theorem test_of_not_separated (cut : ∀ j, (b j).Sharp q.1 (r j).wing (scene.film (r j)) (d j))
    {I : Finset ℕ} {X : ℕ → Shot} (hne : I.Nonempty) (card : I.card ≤ 4)
    (cover : ∀ k ∈ I, ∃ j, r j = X k) (failure : ¬scene.Separated t q I X)
    (Λ : A →ₗ[ℝ] V 4) (dim : ∑ j, d j < Module.finrank ℝ A) :
    SliceTest scene t q r d b Λ := by
  classical
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  let δ (i : ℕ) : ℝ := 1 / (i+1)
  have dpos (i) : 0 < δ i := by unfold δ; positivity
  have small : Tendsto δ u (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  unfold Scene.Separated at failure
  push Not at failure
  obtain ⟨R,hR,h⟩ := failure
  choose G W c ε _ near dev pos size hit using fun i => h _ (dpos i)
  choose cl eqn using fun k : I => cover k k.2
  let g j i := if j ∈ range cl then G i (r j) else scene.film (r j)
  have gi (k i) : g (cl k) i = G i (X k) := by
    unfold g
    rw [ite_eq_left (mem_range_self k), eqn]
  have cf (j) : TendsCAt 3 u (g j) (scene.film (r j)) (r j).wing := by
    by_cases hj : j ∈ range cl
    · obtain ⟨k,rfl⟩ := hj
      exact near_tends hR (cut _).cd small (fun i => by rw [gi, eqn]; exact near i k k.2)
    · have : g j = fun _ => scene.film (r j) := funext fun _ => ite_eq_right hj
      rw [this]
      exact (cut _).cd.tendsCAt
  have tw (k) : Tendsto (fun i => W i k.val) u (𝓝 (r (cl k)).wing) := by
    rw [eqn, tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => dev i k k.2) small
  have ty (k) := (cf (cl k)).fst.tendsto_apply (tw k)
  simp only [(cut _).at_w] at ty
  let k₀ : I := ⟨_,hne.choose_spec⟩
  refine sample_test cut (fun i => (dpos i).ne') small (by simpa) cl cf
    (fun i (k : I) => c i k) (W := fun i k => W i k) tw (ty k₀) ?_ ?_ Λ dim
  · intro k
    refine ⟨ty k, ty k₀, squeeze_zero_norm (fun i => ?_) small⟩
    rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm_sub, gi, gi]
    exact (mul_le_mul_of_nonneg_left (pos i k k.2 k₀ k₀.2) (abs_nonneg _)).trans (size i k k.2)
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) small
    simp only [gi]
    simpa only [← I.sum_attach (fun k => c i k • (G i (X k) (W i k)).2)] using! hit i

end

/-! ## Mixed generating charts -/

section

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma after {k : ℕ∞ω} {x : E} {f : E → F} {g : F → G} {y}
    (h : ContDiffAt ℝ k f x) (t : ContDiffAt ℝ k g y) (e : f x = y) :
    ContDiffAt ℝ k (g ∘ f) x := by
  subst y; exact t.comp _ h

end

namespace Flag

variable (f : Flag)

abbrev c₀ := front f.face
def L := Cut.front f.face.1 f.face.2
def z (s : V 3) := (f.c₀.coord s).1

lemma coord (s : V 3) : f.c₀.coord s = f.L s := by
  change f.L (s - 0) = _
  rw [sub_zero]

variable {k : ℕ∞ω}

lemma cd_z : ContDiff ℝ k f.z := (Cut.affine_coord _ _).fst
lemma cd_x : ContDiff ℝ k f.x := contDiff_pi.mp (Cut.affine_coord _ _).snd _
lemma cd_y : ContDiff ℝ k f.y := contDiff_pi.mp (Cut.affine_coord _ _).snd _

lemma both (i : Fin 2) : i = f.axis ∨ i = f.axis.rev := by
  generalize f.axis = a; fin_cases i <;> fin_cases a <;> decide

lemma slope_x (x y) : f.slope x y f.axis = x := ite_eq_left rfl

lemma slope_y (x y) : f.slope x y f.axis.rev = y :=
  ite_eq_right (by generalize f.axis = a; fin_cases a <;> decide)

lemma own (v : V 2) : f.slope (v f.axis) (v f.axis.rev) = v := by
  funext i
  rcases f.both i with rfl|rfl
  · exact f.slope_x ..
  · exact f.slope_y ..

def xyz (x y z : ℝ) := f.L.symm (z,f.slope x y)

lemma read (x y z) :
    f.x (f.xyz x y z) = x ∧ f.y (f.xyz x y z) = y ∧ f.z (f.xyz x y z) = z := by
  simp only [Flag.x, Flag.y, Flag.z, coord, xyz, ContinuousLinearEquiv.apply_symm_apply,
    slope_x, slope_y, true_and]

lemma write (s) : f.xyz (f.x s) (f.y s) (f.z s) = s := by
  simp only [x,y,z,xyz,own,coord]
  exact f.L.symm_apply_apply _

lemma cd_slope : ContDiff ℝ k (uncurry f.slope) := by
  apply contDiff_pi.mpr
  intro i
  unfold uncurry slope
  by_cases h : i = f.axis
  · simp_rw [ite_eq_left h]
    exact contDiff_fst
  · simp_rw [ite_eq_right h]
    exact contDiff_snd

def Z (v : ℝ) (s : V 3) := f.z s - v * f.y s + f.c * (f.y s)^2 / 2

lemma cd_Z : ContDiff ℝ k (uncurry f.Z) :=
  ((f.cd_z.comp contDiff_snd).sub (contDiff_fst.mul (f.cd_y.comp contDiff_snd))).add
    ((contDiff_const.mul ((f.cd_y.comp contDiff_snd).pow 2)).div_const _)

lemma eqJet {n : ℕ} {v : ℝ} {s t : ℝ → V 3}
    (hx : EqJet n (fun v => f.x (s v)) (fun v => f.x (t v)) v)
    (hy : EqJet n (fun v => f.y (s v)) (fun v => f.y (t v)) v)
    (hz : EqJet n (fun v => f.Z v (s v)) (fun v => f.Z v (t v)) v) :
    EqJet n s t v := by
  have z₁ := hz.sub (hy.post (g := fun y => f.c * y^2 / 2)
    ((contDiffAt_const.mul (contDiffAt_id.pow 2)).div_const _))
  simp only [Z, add_sub_cancel_right] at z₁
  have z₂ := z₁.add (EqJet.id.mul hy)
  simp only [sub_add_cancel] at z₂
  have h := (z₂.prodMk ((hx.prodMk hy).post f.cd_slope.contDiffAt)).post
    f.L.symm.contDiff.contDiffAt
  exact h.congr (Eventually.of_forall fun i => (f.write _).symm)
    (Eventually.of_forall fun i => (f.write _).symm)

/-! ### Slope sky -/

def sky (σ p : ℝ) := (f.c₀.ofChart (0, f.slope σ p)).2

lemma sky_ne (σ p) : f.sky σ p ≠ 0 :=
  (Cut.There.valid ((Cut.affine_global ..).there _)).ne

lemma sky_dot (σ p) (s : V 3) :
    f.sky σ p ⬝ᵥ s = f.z s - (σ * f.x s + p * f.y s) := by
  have hil (j : Fin 2) (w q : V 2) : w ⬝ᵥ q = w j * q j + w j.rev * q j.rev := by
    rw [dotProduct, Fin.sum_univ_two]
    fin_cases j
    · rfl
    · exact add_comm _ _
  unfold sky x y z
  rw [Cut.ofChart_dot, hil f.axis, coord]
  unfold c₀ front
  rw [Cut.d_affine_coord]
  dsimp only
  rw [slope_x, slope_y]
  rfl

lemma cd_sky : ContDiff ℝ k (uncurry f.sky) := by
  unfold uncurry sky Cut.ofChart c₀ front
  simp only [Cut.d_affine_coord]
  apply contDiff_pi.mpr
  intro i
  unfold dotProduct
  exact contDiff_const.sub (ContDiff.sum fun j _ => (contDiff_pi.mp f.cd_slope j).mul contDiff_const)

lemma cd_omega : ContDiff ℝ k f.c₀.omega := by
  have : f.c₀.omega = fun e => e.2 ⬝ᵥ f.L.symm (1,0) :=
    funext fun _ => Cut.omega_affine ..
  rw [this]; unfold dotProduct; fun_prop

lemma sky_scale {e : Phase} (he : f.c₀.Valid e) {σ p}
    (hs : (f.c₀.chart e).2 = f.slope σ p) :
    f.sky σ p = (f.c₀.omega e)⁻¹ • e.2 := by
  unfold sky
  rw [← hs]
  refine Eq.trans (b := (f.c₀.ofChart (f.c₀.chart e)).2) ?_ (congrArg Prod.snd he.ofChart)
  unfold Cut.ofChart c₀ front
  simp only [Cut.d_affine_coord]

lemma cd_echo {r : Request} {σ} (h : Sliced r.1) :
    ContDiffAt ℝ k (uncurry f.echo) (r,σ) := by
  have id : ContDiffAt ℝ k (fun z => z) (r,σ) := contDiffAt_id
  have u := id.snd.prodMk (id.fst.snd.snd.snd.sub
      ((contDiffAt_const (c := f.c)).mul id.fst.snd.snd.fst))
  have hp := id.fst.fst.prodMk (f.cd_sky.contDiffAt.comp _ u)
  have w := after hp (cd_wav h (f.sky_ne σ (r.2.2.2 - f.c * r.2.2.1))) rfl
  exact cd_dot.comp _ (w.prodMk id.fst.snd.fst)

end Flag

section Vertical

variable {f : U → ℝ} {k : ℕ} {x v : ℝ}

lemma d_vertical (h : DifferentiableAt ℝ f (x,v)) :
    HasDerivAt (fun t => f (x,t)) (fderiv ℝ f (x,v) (0,1)) v :=
  h.hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const v x).prodMk (hasDerivAt_id _))

lemma last_slot (h : ContDiffAt ℝ (k+1 : ℕ) f (x,v))
    (m : Fin (k+1) → U) :
    iteratedFDeriv ℝ (k+1) f (x,v) m =
      iteratedFDeriv ℝ k (fun y => fderiv ℝ f y (m (Fin.last k))) (x,v) (Fin.init m) := by
  let L := ContinuousLinearMap.apply ℝ ℝ (m (Fin.last k))
  change _ = iteratedFDeriv ℝ k (L ∘ fderiv ℝ f) (x,v) _
  rw [iteratedFDeriv_succ_apply_right,
    L.iteratedFDeriv_comp_left (h.fderiv_right (by simp)) le_rfl]
  rfl

lemma vertical (h : ContDiffAt ℝ k f (x,v)) :
    iteratedFDeriv ℝ k f (x,v) (fun _ => (0,1)) =
      iteratedDeriv k (fun t => f (x,t)) v := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [last_slot h, iteratedDeriv_succ']
    refine (ih ((h.fderiv_right (by simp)).clm_apply (contDiffAt_const (c := (0,1))))).trans ?_
    apply EventuallyEq.iteratedDeriv_eq
    have t : Tendsto (fun t => (x,t)) (𝓝 v) (𝓝 (x,v)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [t.eventually (h.eventually (by simp))] with y hy
    exact (d_vertical (hy.differentiableAt (by simp))).deriv.symm

end Vertical

structure Event where
  d : Scene
  t : ℝ
  q : Phase
  slice : Sliced (d.g (tx t q.1))
  unit : rad q.2 = 1
  cd : ContDiffAt ℝ 3 d.g (tx t q.1)

namespace Event
variable (a : Event)

abbrev s := a.q.1
abbrev G := a.d.g (tx a.t a.s)
abbrev goal := wav a.G a.q.2
abbrev card (r : Rep) := r.Cards a.d a.t a.q
abbrev film (r : Rep) := a.d.film r.x

end Event

/-- A mixed chart as in Ce3, after choosing an axis order. Ignore
the number field of `f` until we select a multiplicity. -/
structure Lens (a : Event) (r : Rep) where
  card : a.card r
  f : Flag
  fits : (r.patch f).Fits r.b

namespace Lens

variable {a : Event} {r : Rep} (l : Lens a r)

abbrev p := r.patch l.f
abbrev seed := l.p.seed r.b
abbrev leaf := l.p.leaf r.b
abbrev v₀ := l.seed.2.2.2
abbrev x₀ := l.seed.2.2.1

lemma opens : l.p.Opens r.b 10 :=
  l.card.laws.opens l.fits

lemma valid : l.f.c₀.Valid r.dir :=
  l.fits.valid

lemma x_eq : l.x₀ = l.f.x a.s := congrArg l.f.x l.card.pos

lemma cd_leaf : ContDiffAt ℝ 10 l.leaf (l.x₀,l.v₀) :=
  after (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)) l.opens.cd_G rfl

abbrev Params := ℝ × U

def expand (h : Params) := l.p.lift r.b (r.x.time, h)

def read (h : Params) := l.p.G r.b (r.x.time, h)

def dial (w : Wing) := (l.p.coords r.b (r.x.time, w)).2.2.2

lemma cd_expand : ContDiffAt ℝ 10 l.expand l.seed.2 :=
  after (contDiffAt_const.prodMk contDiffAt_id) l.opens.cd_lift rfl

lemma cd_read : ContDiffAt ℝ 10 l.read l.seed.2 :=
  after (contDiffAt_const.prodMk contDiffAt_id) l.opens.cd_G rfl

lemma expand_seed : l.expand l.seed.2 = r.x.a.x :=
  l.opens.lift_seed

lemma cd_dial : ContDiffAt ℝ 10 l.dial r.x.wing :=
  (after (contDiffAt_const.prodMk contDiffAt_id) l.opens.cd_coords rfl).snd.snd.snd

abbrev ray (w : Wing) := l.p.ray r.b (r.x.time, w)

lemma cd_ray : ContDiffAt ℝ 10 l.ray r.x.wing :=
  after (g := l.p.ray r.b) (contDiffAt_const.prodMk contDiffAt_id) (l.card.laws.cd l.card.good) rfl

lemma play :
    ∀ᶠ w in 𝓝 r.x.wing, a.film r w = ((l.ray w).1, cov a.d.g a.t (l.ray w)) := by
  filter_upwards [l.card.film] with w hw
  unfold ray
  rw [l.card.time]
  exact hw

include l

lemma cd_film : ContDiffAt ℝ 3 (a.film r) r.x.wing := by
  have hr := l.cd_ray.of_le (show 3 ≤ (10 : ℕ∞ω) by decide)
  have hg := after (contDiffAt_const.tx hr.fst) a.cd
    (congrArg (tx a.t) (show (l.ray r.x.wing).1 = a.s from l.card.pos))
  have hv := after (hg.prodMk hr.snd) (cd_wav a.slice l.valid.ne)
    (Prod.ext (congrArg (fun s => a.d.g (tx a.t s)) l.card.pos) rfl)
  exact (hr.fst.prodMk hv).congr_of_eventuallyEq l.play

lemma film_pos : (a.film r r.x.wing).1 = a.s :=
  (congrArg Prod.fst l.play.self_of_nhds).trans l.card.pos

def pos (h : Params) := (a.film r (l.expand h).2).1

structure Snap (h : Params) : Prop where
  co : l.p.coords r.b (l.expand h) = (r.x.time,h)
  pos : l.pos h = (l.p.ray r.b (l.expand h)).1
  opens : (l.p.move (l.expand h)).Opens r.b 10
  germ : l.p.G r.b =ᶠ[𝓝 (r.x.time,h)] (l.p.move (l.expand h)).G r.b

lemma snap : ∀ᶠ h in 𝓝 l.seed.2, l.Snap h := by
  have t : Tendsto (fun h => (r.x.time,h)) (𝓝 l.seed.2) (𝓝 l.seed) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have u := l.cd_expand.continuousAt.tendsto
  rw [l.expand_seed] at u
  filter_upwards [t.eventually l.opens.coords_lift, u.eventually l.opens.move,
    u.snd_nhds.eventually l.play] with h co m e
  change l.p.coords r.b (l.expand h) = _ at co
  rw [co] at m
  refine ⟨co, (congrArg Prod.fst e).trans ?_, l.card.laws.opens m.1, m.2⟩
  exact congrArg (fun z => (l.p.ray r.b z).1) (Prod.ext ((Prod.ext_iff.mp co.symm).1) rfl)

abbrev point (h) := l.p.point r.b (l.expand h)

namespace Snap
variable {l} {h : Params}

lemma clock (e : l.Snap h) : (r.x.time,(l.expand h).2) = l.expand h :=
  Prod.ext ((Prod.ext_iff.mp e.co.symm).1) rfl

lemma x (e : l.Snap h) : l.f.x (l.pos h) = h.2.1 := by
  rw [e.pos]
  exact congrArg (fun z => z.2.2.1) e.co

lemma rev (e : l.Snap h) :
    (l.point h).2 l.f.axis.rev + l.f.c * l.f.y (l.pos h) = h.2.2 := by
  rw [e.pos]
  exact congrArg (fun z => z.2.2.2) e.co

lemma dial (e : l.Snap h) : l.dial (l.expand h).2 = h.2.2 := by
  rw [Lens.dial, e.clock, e.co]

lemma Z (e : l.Snap h) : l.f.Z h.2.2 (l.pos h) = l.read h := by
  rw [← e.rev, e.pos]
  rfl

end Snap

def line (v : ℝ) : Params := (l.seed.2.1, l.x₀, v)

lemma cd_line {k} : ContDiffAt ℝ k l.line l.v₀ :=
  contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)

lemma photo : ∀ᶠ v in 𝓝 l.v₀, l.Snap (l.line v) :=
  (l.cd_line (k := 0)).continuousAt.eventually l.snap

def path (v : ℝ) := (l.expand (l.line v)).2

lemma cd_path : ContDiffAt ℝ 10 l.path l.v₀ :=
  (after l.cd_line l.cd_expand rfl).snd

lemma path0 : l.path l.v₀ = r.x.wing :=
  congrArg Prod.snd l.expand_seed

abbrev surface (v : ℝ) := l.pos (l.line v)
abbrev light (v : ℝ) := l.ray (l.path v)

lemma light0 : l.light l.v₀ = r.dir := congrArg l.ray l.path0

lemma cd_light : ContDiffAt ℝ 10 l.light l.v₀ := after (g := l.ray) l.cd_path l.cd_ray l.path0

lemma cd_surface : ContDiffAt ℝ 3 l.surface l.v₀ :=
  (after (l.cd_path.of_le (by decide)) l.cd_film l.path0).fst

lemma surface0 : l.surface l.v₀ = a.s :=
  (congrArg (fun w => (a.film r w).1) l.path0).trans l.film_pos

def slope (v : ℝ) := fderiv ℝ l.leaf (l.x₀,v) (1,0)
def minus (v : ℝ) := fderiv ℝ l.leaf (l.x₀,v) (0,1)

lemma cd_slope : ContDiffAt ℝ 9 l.slope l.v₀ :=
  (after (contDiffAt_const.prodMk contDiffAt_id)
    (l.cd_leaf.fderiv_right (by decide)) rfl).clm_apply contDiffAt_const

lemma cd_minus : ContDiffAt ℝ 9 l.minus l.v₀ :=
  (after (contDiffAt_const.prodMk contDiffAt_id)
    (l.cd_leaf.fderiv_right (by decide)) rfl).clm_apply contDiffAt_const

lemma grad {v} (e : l.Snap (l.line v)) :
    l.slope v = (l.point (l.line v)).2 l.f.axis ∧
    l.minus v = -l.f.y (l.surface v) := by
  let m := l.p.move (l.expand (l.line v))
  have seed : m.seed r.b = (r.x.time,l.line v) := e.co
  have root : m.root r.b = (l.x₀,v) := (congrArg (fun z => z.2.2) seed)
  have germ : l.leaf =ᶠ[𝓝 (l.x₀,v)] m.leaf r.b := by
    unfold Patch.leaf
    rw [seed]
    have t : Tendsto (fun u => (r.x.time, l.seed.2.1, u)) (𝓝 (l.x₀,v))
        (𝓝 (r.x.time,l.line v)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
    exact t.eventually e.germ
  have d (w) :
      fderiv ℝ l.leaf (l.x₀,v) w =
        (l.point (l.line v)).2 l.f.axis * w.1 + -l.f.y (l.surface v) * w.2 := by
    unfold surface
    rw [e.pos, germ.fderiv_eq]
    have h := e.opens.gradient w
    rw [root] at h
    exact h
  simp [slope, minus, d]

lemma cchart {v} (e : l.Snap (l.line v)) :
    (l.f.c₀.chart (l.light v)).2 =
      l.f.slope (l.slope v) (v - l.f.c * l.f.y (l.surface v)) := by
  unfold light ray path
  have p : (l.point (l.line v)).2 l.f.axis.rev =
      v - l.f.c * l.f.y (l.surface v) := eq_sub_of_add_eq e.rev
  rw [e.clock, ← p, (l.grad e).1, l.f.own]
  rfl

lemma cchart0 :
    (l.f.c₀.chart r.dir).2 =
      l.f.slope (l.slope l.v₀) (l.v₀ - l.f.c * l.f.y a.s) := by
  rw [← l.light0, l.cchart l.photo.self_of_nhds, l.surface0]

lemma minus0 : l.minus l.v₀ = -l.f.y a.s := by
  rw [(l.grad l.photo.self_of_nhds).2, l.surface0]

lemma slope_iter (k) (hk : k ≤ 9) :
    iteratedFDeriv ℝ (k+1) l.leaf (l.x₀,l.v₀) (Fin.snoc (fun _ => (0,1)) (1,0)) =
      iteratedDeriv k l.slope l.v₀ := by
  have h := l.cd_leaf.of_le
    (show ((k+1 : ℕ) : ℕ∞ω) ≤ 10 by exact_mod_cast Nat.succ_le_succ hk)
  rw [last_slot h, Fin.init_snoc, Fin.snoc_last]
  exact vertical ((h.fderiv_right (by simp)).clm_apply contDiffAt_const)

lemma minus_iter (k) (hk : k ≤ 9) :
    iteratedFDeriv ℝ (k+1) l.leaf (l.x₀,l.v₀) (fun _ => (0,1)) =
      iteratedDeriv k l.minus l.v₀ := by
  have h := l.cd_leaf.of_le
    (show ((k+1 : ℕ) : ℕ∞ω) ≤ 10 by exact_mod_cast Nat.succ_le_succ hk)
  rw [last_slot h]
  exact vertical ((h.fderiv_right (by simp)).clm_apply contDiffAt_const)

/-- Projection agrees in the remaining coordinate through order k. -/
abbrev Along (k) := EqJet k l.minus (fun _ => -l.f.y a.s) l.v₀

lemma along₀ : l.Along 0 :=
  EqJet.of_zero (l.cd_minus.of_le (by decide)) contDiffAt_const l.minus0

lemma along_iter {k n} (h : l.Along n) (hk : 1 ≤ k) (hx : k ≤ n) :
    iteratedDeriv k l.minus l.v₀ = 0 := by
  rw [h.iter hx, iteratedDeriv_const, ite_eq_right (by omega)]

lemma regular : r.b.Regular r.x.a ↔ ¬ l.Along 1 := by
  have e := l.minus_iter 1 (by decide)
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply] at e
  refine (l.opens.mixed ⟨_,_,rfl⟩).trans ?_
  rw [show l.p.hess r.b (0,1) (0,1) = _ from e]
  refine not_congr ⟨fun hh => jet_of_iter
    (l.cd_minus.of_le (by decide)) contDiffAt_const (fun k hk => ?_),
    fun h => l.along_iter h le_rfl le_rfl⟩
  interval_cases k
  · simpa using l.minus0
  · rw [hh, iteratedDeriv_const, ite_eq_right (by decide)]

/-- Maximal tested multiplicity; truncated at four. -/
structure Order (m : ℕ) : Prop where
  lower : 1 ≤ m
  upper : m ≤ 4
  along : l.Along (m-1)
  maximal : m ≤ 3 → ¬ l.Along m

lemma order : ∃ m, l.Order m := by
  classical
  have h : ∃ n, n = 4 ∨ ¬ l.Along n := ⟨4, .inl rfl⟩
  have h0 : 1 ≤ Nat.find h := by
    by_contra ha
    have h' := Nat.find_spec h
    rw [show Nat.find h = 0 by omega] at h'
    exact (h'.resolve_left (by decide)) l.along₀
  exact ⟨_, h0, Nat.find_min' h (.inl rfl),
    by_contra fun hh => Nat.find_min h (show Nat.find h - 1 < _ by omega) (.inr hh),
    fun hm => (Nat.find_spec h).resolve_left (by omega)⟩

lemma order_one (reg : r.b.Regular r.x.a) : l.Order 1 :=
  ⟨le_rfl, by decide, l.along₀, fun _ => l.regular.mp reg⟩

variable {m : ℕ}

def flag (m : ℕ) : Flag := { l.f with m }

lemma simple (h : l.Order m) : r.b.Regular r.x.a ↔ m = 1 := by
  rw [l.regular]
  have := h.lower
  exact ⟨fun reg => by_contra fun hm => reg (h.along.of_le (by omega)), by
    rintro rfl; exact h.maximal (by decide)⟩

lemma rules (h : l.Order m) :
    (l.flag m).Rules (r.patch (l.flag m)) r.b := by
  refine ⟨h.lower, h.upper, (l.simple h).mp, l.fits, ?_⟩
  intro k lo hi
  change k < m at hi
  have := h.upper
  exact (l.minus_iter k (by omega)).trans (l.along_iter h.along lo (by omega))

lemma yjet {k} (h : l.Along k) :
    EqJet k (fun v => l.f.y (l.surface v)) (fun _ => l.f.y a.s) l.v₀ := by
  refine h.neg.congr ?_ (Eventually.of_forall fun _ => (neg_neg _).symm)
  filter_upwards [l.photo] with v e using (neg_eq_iff_eq_neg.mp (l.grad e).2.symm)

lemma xeq : (fun v => l.f.x (l.surface v)) =ᶠ[𝓝 l.v₀] fun _ => l.f.x a.s := by
  filter_upwards [l.photo] with v e using e.x.trans l.x_eq

lemma Zjet (h : l.Order m) :
    EqJet m (fun v => l.f.Z v (l.surface v)) (fun v => l.f.Z v a.s) l.v₀ := by
  let G := fun v => l.leaf (l.x₀,v)
  have he : (fun v => l.f.Z v (l.surface v)) =ᶠ[𝓝 l.v₀] G := by
    filter_upwards [l.photo] with v e using e.Z
  have dh : deriv G =ᶠ[𝓝 l.v₀] l.minus := by
    have t : Tendsto (fun v => (l.x₀,v)) (𝓝 l.v₀) (𝓝 (l.x₀,l.v₀)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [t.eventually (l.cd_leaf.eventually (by decide))] with v hv
    exact (d_vertical (hv.differentiableAt (by decide))).deriv
  have dz : deriv (fun v => l.f.Z v a.s) = fun _ => -l.f.y a.s := by
    funext v
    unfold Flag.Z
    rw [(((hasDerivAt_id' v).mul_const _).const_sub _ |>.add_const _).deriv, one_mul]
  refine EqJet.congr_left (jet_of_iter
    (after (contDiffAt_const.prodMk contDiffAt_id)
      (l.cd_leaf.of_le (by exact_mod_cast h.upper.trans (by decide))) rfl)
    (l.f.cd_Z.contDiffAt.comp _ (contDiffAt_id.prodMk contDiffAt_const))
    ?_) he
  intro k hk
  change iteratedDeriv _ G _ = _
  cases k with
  | zero =>
    rw [iteratedDeriv_zero, iteratedDeriv_zero, ← he.self_of_nhds]
    exact congrArg (l.f.Z _) l.surface0
  | succ k =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ', dz, dh.iteratedDeriv_eq]
    exact h.along.iter (by omega)

lemma frozen (h : l.Order m) :
    EqJet (m-1) l.surface (fun _ => a.s) l.v₀ :=
  l.f.eqJet ((EqJet.const _).congr_left l.xeq) (l.yjet h.along)
    ((l.Zjet h).of_le (Nat.sub_le ..))

/-! ### The implicit curve hypotheses -/

def cut : Cutout where
  v := l.dial
  panel v s := (l.f.Z v s, l.f.x s)
  y := l.f.y
  path := l.path

lemma diff_test {k} : Flat k (l.cut.diff a.s (a.film r)) l.v₀ ↔ l.Along k := by
  change Flat k (fun v => l.f.y (l.surface v) - l.f.y a.s) l.v₀ ↔ _
  constructor
  · intro h
    refine (eq_of_sub h contDiffAt_const).neg.congr_left ?_
    filter_upwards [l.photo] with v e using (l.grad e).2
  · intro h
    simpa only [sub_self] using (l.yjet h).sub (EqJet.const (l.f.y a.s))

lemma through (h : l.Order m) :
    EqJet m (fun v => l.cut.chart a.s (a.film r) (l.path v)) (fun v => (0,v)) l.v₀ := by
  have xp := (l.Zjet h).prodMk ((EqJet.const _).congr_left l.xeq)
  have sub := xp.sub (EqJet.refl xp.right)
  simp only [sub_self] at sub
  refine (sub.prodMk EqJet.id).congr_left ?_
  filter_upwards [l.photo] with v e
  have d : l.cut.v (l.path v) = v := e.dial
  unfold Cutout.chart
  rw [d]
  rfl

abbrev display := l.cut.chart a.s (a.film r)

lemma cd_panel : ContDiff ℝ 3 (uncurry l.cut.panel) :=
  l.f.cd_Z.prodMk (l.f.cd_x.comp contDiff_snd)

lemma dvd : DifferentiableAt ℝ l.display r.x.wing := by
  have v := l.cd_dial.of_le (show 3 ≤ (10 : ℕ∞ω) by decide)
  exact (((l.cd_panel.contDiffAt.comp _ (v.prodMk l.cd_film.fst)).sub
    (l.cd_panel.contDiffAt.comp _ (v.prodMk contDiffAt_const))).prodMk v).differentiableAt (by decide)

lemma display_expand :
    (fun h => l.display (l.expand h).2) =ᶠ[𝓝 l.seed.2]
      (fun h => ((l.read h - l.f.Z h.2.2 a.s, h.2.1 - l.f.x a.s), h.2.2)) := by
  filter_upwards [l.snap] with h e
  unfold display Cutout.chart
  rw [show l.cut.v _ = _ from e.dial]
  change ((l.f.Z _ (l.pos h) - _, l.f.x (l.pos h) - _), _) = _
  rw [e.Z, e.x]
  rfl

lemma read_across :
    0 < fderiv ℝ l.read l.seed.2 (1,0) := by
  have d : DifferentiableAt ℝ (l.p.G r.b) (r.x.time,l.seed.2) :=
    l.opens.cd_G.differentiableAt (by decide)
  have e := (hasFDerivAt_const (𝕜 := ℝ) r.x.time l.seed.2).prodMk (hasFDerivAt_id _)
  unfold read
  rw [show (fun h => l.p.G r.b (r.x.time,h)) =
    (l.p.G r.b) ∘ (fun h => (r.x.time,h)) from rfl,
    (d.hasFDerivAt.comp l.seed.2 e).fderiv]
  exact l.opens.across

lemma display_der (v : Params) :
    fderiv ℝ l.display r.x.wing ((fderiv ℝ (fun h => (l.expand h).2) l.seed.2) v) =
      ((fderiv ℝ l.read l.seed.2 v - fderiv ℝ (fun y => l.f.Z y a.s) l.v₀ v.2.2, v.2.1), v.2.2) := by
  let H := fun h => (l.expand h).2
  have eH : H l.seed.2 = r.x.wing := congrArg Prod.snd l.expand_seed
  have dH : DifferentiableAt ℝ H l.seed.2 :=
    l.cd_expand.snd.differentiableAt (by decide)
  rw [← eH]
  have d₀ := (show DifferentiableAt ℝ l.display (H l.seed.2) by rw [eH]; exact l.dvd)
    |>.hasFDerivAt.comp l.seed.2 dH.hasFDerivAt
  have dr := (l.cd_read.differentiableAt (by decide)).hasFDerivAt
  have du := (hasFDerivAt_id (𝕜 := ℝ) l.seed.2).snd
  have dz : DifferentiableAt ℝ (fun y => l.f.Z y a.s) l.v₀ :=
    ((l.f.cd_Z (k := 1)).contDiffAt.comp _ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)
  have dh := ((dr.sub (dz.hasFDerivAt.comp l.seed.2 du.snd)).prodMk
    (du.fst.sub_const (l.f.x a.s))).prodMk du.snd
  exact DFunLike.congr_fun (d₀.unique (dh.congr_of_eventuallyEq l.display_expand)) v

lemma jac : (fderiv ℝ l.display r.x.wing).IsInvertible := by
  let L := (fderiv ℝ l.display r.x.wing).toLinearMap
  have sur : Surjective L := by
    rintro ⟨⟨z,x⟩,v⟩
    let R := fderiv ℝ l.read l.seed.2
    let M := fderiv ℝ (fun y => l.f.Z y a.s) l.v₀
    let c := (z + M v - R (0,x,v)) / R (1,0)
    refine ⟨_, (l.display_der (c,x,v)).trans (Prod.ext (Prod.ext ?_ rfl) rfl)⟩
    change R (c,x,v) - M v = z
    rw [show ((c,x,v) : Params) = c • (1,0) + (0,x,v) by simp, map_add, map_smul, smul_eq_mul]
    unfold c
    rw [div_mul_cancel₀ _ (show R (1,0) ≠ 0 from l.read_across.ne'), sub_add_cancel, add_sub_cancel_right]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (by simp [Wing, U])).mpr sur
  exact ⟨(LinearEquiv.ofBijective L ⟨inj,sur⟩).toContinuousLinearEquiv, rfl⟩

lemma sharp (h : l.Order m) (low : m ≤ 3) :
    l.cut.Sharp a.s r.x.wing (a.film r) m where
  bound := low
  at_w := l.film_pos
  at_v := l.path0
  cd := l.cd_film
  path := l.cd_path.of_le (by decide)
  cd_v := l.cd_dial.of_le (by decide)
  cd_panel := l.cd_panel
  cd_y := l.f.cd_y
  jac := l.jac
  through := l.through h
  low := l.diff_test.mpr h.along
  high := fun hh => h.maximal low (l.diff_test.mp hh)

/-! ### Sky probes -/

/-- Frozen homogeneous hyperplane test as slope varies. -/
def test (n : V 4) (v σ : ℝ) := l.f.echo (a.G,n,l.f.y a.s,v) σ
def beam (n : V 4) (v : ℝ) := l.test n v (l.slope v)

def Has (m) (n : V 4) := Flat (m-1) (l.beam n) l.v₀

lemma cd_test {k : ℕ∞ω} {n v σ} :
    ContDiffAt ℝ k (uncurry (l.test n)) (v,σ) := by
  have u : ContDiffAt ℝ k _ (v,σ) :=
    ((contDiffAt_const (c := a.G)).prodMk ((contDiffAt_const (c := n)).prodMk
      ((contDiffAt_const (c := l.f.y a.s)).prodMk contDiffAt_fst))).prodMk contDiffAt_snd
  have h := after u (l.f.cd_echo (r := (a.G,n,l.f.y a.s,v)) (σ := σ) a.slice) rfl
  exact h

lemma cd_beam (n : V 4) : ContDiffAt ℝ 9 (l.beam n) l.v₀ := by
  have t := after (contDiffAt_id.prodMk l.cd_slope) (l.cd_test (n := n)) rfl
  exact t

lemma center (n : V 4) :
    l.beam n l.v₀ = (l.f.c₀.omega r.dir)⁻¹ * (wav a.G r.dir.2 ⬝ᵥ n) := by
  change wav _ (l.f.sky _ _) ⬝ᵥ _ = _
  rw [l.f.sky_scale l.valid l.cchart0, wav_smul _ _ (inv_nonneg.mpr l.valid.pos.le), smul_dotProduct,
    smul_eq_mul]

lemma center_zero {n} :
    l.beam n l.v₀ = 0 ↔ wav a.G r.dir.2 ⬝ᵥ n = 0 := by
  rw [l.center, mul_eq_zero, or_iff_right (inv_ne_zero l.valid.pos.ne')]

lemma trail : ∀ᶠ v in 𝓝 l.v₀, ∀ n : V 4,
    l.f.echo (a.d.g (tx a.t (l.surface v)), n, l.f.y (l.surface v), v) (l.slope v) =
      (l.f.c₀.omega (l.light v))⁻¹ * ((a.film r (l.path v)).2 ⬝ᵥ n) := by
  have t := l.cd_light.continuousAt.tendsto
  rw [l.light0] at t
  have u := l.cd_path.continuousAt.tendsto
  rw [l.path0] at u
  filter_upwards [t.eventually l.valid.eventually, l.photo, u.eventually l.play]
    with v vl e eqn
  intro n
  change wav _ (l.f.sky _ _) ⬝ᵥ _ = _
  rw [l.f.sky_scale vl (l.cchart e), wav_smul _ _ (inv_nonneg.mpr vl.pos.le), smul_dotProduct]
  rw [eqn, show l.surface v = _ from congrArg Prod.fst eqn]
  rfl

lemma has_of_slice {n} (h : l.Order m)
    (hf : Flat (m-1) (fun v => (a.film r (l.path v)).2 ⬝ᵥ n) l.v₀) :
    l.Has m n := by
  have k3 : ((m-1 : ℕ) : ℕ∞ω) ≤ 3 := by
    have := h.upper
    exact_mod_cast (show m-1 ≤ 3 by omega)
  have pos : EqJet (m-1) (fun _ => a.s) l.surface l.v₀ := (l.frozen h).symm
  have cg : ContDiffAt ℝ (m-1 : ℕ) (fun s => a.d.g (tx a.t s)) a.s :=
    after (g := a.d.g) (contDiffAt_const.tx contDiffAt_id) (a.cd.of_le k3) rfl
  have req := ((pos.post cg).prodMk ((EqJet.const n).prodMk
    ((pos.post l.f.cd_y.contDiffAt).prodMk EqJet.id))).prodMk
      (EqJet.refl (l.cd_slope.of_le (k3.trans (by decide))))
  have ev := req.post (l.f.cd_echo (r := (a.G,n,l.f.y a.s,l.v₀)) (σ := l.slope l.v₀) a.slice)
  have om := l.f.cd_omega.contDiffAt.comp _ (l.cd_light.of_le (k3.trans (by decide)))
  have nz : (l.f.c₀.omega ∘ l.light) l.v₀ ≠ 0 := by
    rw [comp_apply, l.light0]
    exact l.valid.pos.ne'
  have flat := hf.mul_left (om.inv nz)
  exact ev.trans (flat.congr_left (l.trail.mono fun v e => e n))

lemma one (n : V 4) (hc : wav a.G r.dir.2 ⬝ᵥ n = 0) : l.Has 1 n :=
  EqJet.of_zero ((l.cd_beam n).of_le (by decide)) contDiffAt_const (l.center_zero.mpr hc)

lemma refocus (reg : r.b.Regular r.x.a) (i : Fin 2) :
    ∃ l' : Lens a r, l'.f.face = l.f.face ∧ l'.f.axis = i := by
  obtain ⟨b,h⟩ := l.card.laws.mixed_regular l.fits.toFaces reg i
  exact ⟨⟨l.card, ⟨l.f.face,i,b,1⟩, h⟩, rfl, rfl⟩

end Lens

lemma nz {p : V 3} (hp : rad p = 1) : p ≠ 0 := by rintro rfl; simp at hp

lemma choose_lens {a : Event} {r : Rep} (h : a.card r) : Nonempty (Lens a r) := by
  obtain ⟨i,b,v⟩ := Cut.exists_valid_front 0 (e := r.dir) (nz h.unit)
  let p : Patch := ⟨(i,b), r.central, .graph, r.x.a⟩
  have face : p.Faces r.b := ⟨h.good, h.peels, v⟩
  obtain ⟨j,c,m⟩ := h.laws.mixed face h.regular
  exact ⟨⟨h, ⟨(i,b),j,c,1⟩, m⟩⟩

end

section

/-! ## Solving a scalar germ with a rational seed -/

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {f : B → ℝ → ℝ} {r : B} {x : ℝ}

def closest (f : B → ℝ → ℝ) (q : ℚ) (s : B) : ℝ :=
  Classical.epsilon fun σ => f s σ = 0 ∧ ∀ t, f s t = 0 → dist σ q ≤ dist t q

def lift (f : B → ℝ → ℝ) (z : B × ℝ) := (z.1, f z.1 z.2)

variable [FiniteDimensional ℝ B]

lemma jacobian (h : DifferentiableAt ℝ (uncurry f) (r,x)) (hx : deriv (f r) x ≠ 0) :
    (fderiv ℝ (lift f) (r,x)).IsInvertible := by
  let L := (fderiv ℝ (lift f) (r,x)).toLinearMap
  have dx : deriv (f r) x = fderiv ℝ (uncurry f) (r,x) (0,1) :=
    (h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x r).prodMk (hasDerivAt_id _))).deriv
  have inj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have dv : L v = (v.1, fderiv ℝ (uncurry f) (r,x) v) :=
      DFunLike.congr_fun ((hasFDerivAt_id _).fst.prodMk h.hasFDerivAt).fderiv _
    rw [dv] at hv
    obtain ⟨h1,h2⟩ : v.1 = 0 ∧ fderiv ℝ (uncurry f) (r,x) v = 0 := Prod.ext_iff.mp hv
    have : v.2 • (0,1) = v := Prod.ext (by simpa using h1.symm) (mul_one _)
    rw [← this, map_smul, ← dx, smul_eq_mul] at h2
    exact Prod.ext h1 ((mul_eq_zero.mp h2).resolve_right hx)
  exact ⟨(LinearEquiv.ofBijective L ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩)
    |>.toContinuousLinearEquiv, rfl⟩

omit [NormedSpace ℝ B] [FiniteDimensional ℝ B] in
lemma seeded {S : B → ℝ} (h : Tendsto S (𝓝 r) (𝓝 x))
    (root : ∀ᶠ s in 𝓝 r, f s (S s) = 0)
    (uniq : ∀ᶠ z : B × ℝ in 𝓝 (r,x), f z.1 z.2 = 0 → S z.1 = z.2) :
    ∃ q, S =ᶠ[𝓝 r] closest f q := by
  rw [nhds_prod_eq] at uniq
  obtain ⟨u, hu, t, ht, v⟩ := mem_prod_iff.mp uniq
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_dist_lt x (half_pos hε)
  use q
  filter_upwards [hu, root,
    (h.dist tendsto_const_nhds).eventually (gt_mem_nhds hq)] with s hs eqn close
  have force (y) (hy : f s y = 0) (near : dist y q ≤ dist (S s) q) : S s = y := by
    have : dist y x < ε := (dist_triangle y q x).trans_lt (by
      rw [dist_comm _ x]
      exact (add_lt_add (near.trans_lt close) hq).trans_eq (add_halves _))
    exact v (a := (s,y)) ⟨hs,sub this⟩ hy
  let P σ := f s σ = 0 ∧ ∀ y, f s y = 0 → dist σ q ≤ dist y q
  have hP : P (S s) := ⟨eqn, fun y hy => le_of_not_gt (fun hn => by
    rw [force y hy hn.le] at hn
    exact lt_irrefl _ hn)⟩
  have e := Classical.epsilon_spec (p := P) ⟨_, hP⟩
  exact force _ e.1 (e.2 _ eqn)

lemma solve_jet {m : ℕ} (hm : m ≤ 8) {v : ℝ} {arg : ℝ → B} {σ : ℝ → ℝ}
    (ha : ContDiffAt ℝ m arg v) (hs : ContDiffAt ℝ m σ v)
    (h : ContDiffAt ℝ 8 (uncurry f) (arg v, σ v))
    (hx : deriv (f (arg v)) (σ v) ≠ 0)
    (flat : Flat m (fun y => f (arg y) (σ y)) v) :
    ∃ q, ContDiffAt ℝ 8 (closest f q) (arg v) ∧
      EqJet m σ (closest f q ∘ arg) v := by

  have c : ContDiffAt ℝ 8 (lift f) (arg v, σ v) := contDiffAt_fst.prodMk h
  obtain ⟨_,I,t,_,left,_,right⟩ :=
    (c.tendsCAt (l := pure ())).exists_inverse (by decide)
      (jacobian (h.differentiableAt (by decide)) hx)
  have e : lift f (arg v, σ v) = (arg v, 0) := Prod.ext rfl flat.value
  have ej := ((EqJet.refl ha).prodMk flat).post
    (t.contDiffAt.of_le (by exact_mod_cast hm))
  rw [e] at right t
  let S y := (I (y,0)).2
  have s0 : S (arg v) = σ v := by unfold S; rw [← e, left.self_of_nhds]
  have cs : ContDiffAt ℝ 8 S (arg v) :=
    (after (contDiffAt_id.prodMk contDiffAt_const) t.contDiffAt rfl).snd
  obtain ⟨q,eqs⟩ := seeded (f := f) (x := σ v)
    (by rw [← s0]; exact cs.continuousAt)
    (S := S) (by
      filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually right] with y hy
      obtain ⟨a,b⟩ : (I (y,0)).1 = y ∧ f (I (y,0)).1 (S y) = 0 := Prod.ext_iff.mp hy
      rwa [a] at b)
    (by
      filter_upwards [left] with z hz
      intro he
      rw [show lift f z = (z.1,0) from Prod.ext rfl he] at hz
      exact congrArg Prod.snd hz)
  refine ⟨q, cs.congr_of_eventuallyEq eqs.symm,
    ej.snd.congr ?_ (eqs.symm.comp_tendsto ha.continuousAt)⟩
  filter_upwards [(ha.prodMk hs).continuousAt.eventually left] with y hy
  exact congrArg Prod.snd hy.symm

/-! ## Pairings and sky transversality -/

variable {a : Event} {r : Rep} {m : ℕ} {n : V 4}

lemma cross {p q : V 3} (hp : rad p = 1) (hq : rad q = 1) (hne : p ≠ q) :
    0 < wav a.G p ⬝ᵥ tang a.G q := by
  have ge := (wav_spec a.slice (nz hp)).mono a.slice _ (tang_causal a.slice (nz hq))
  refine lt_of_le_of_ne ge (Ne.symm fun h => hne ?_)
  have := (wav_tang_zero_iff a.slice (nz hp) (nz hq)).mp h
  simpa [dir,hp,hq]

namespace Event

variable (a : Event)

def T (r : Rep) := tang a.G r.dir.2

/-- Spatial part after subtracting a multiple of the tangent. -/
def van (r : Rep) (n : V 4) := sp (n - n 0 • a.T r)

lemma split : tx 0 (a.van r n) + n 0 • a.T r = n := by
  rw [← eq_sub_iff_add_eq]
  have h := tx_sp (n - n 0 • a.T r)
  simpa only [van,T, Pi.sub_apply, Pi.smul_apply, tang_time, smul_eq_mul, mul_one, sub_self] using h

end Event

namespace Lens
variable (l : Lens a r)

include l
lemma ne : r.dir.2 ≠ a.q.2 := fun h => l.card.ne (Prod.ext l.card.pos h)

lemma pair : 0 < a.goal ⬝ᵥ a.T r :=
  cross a.unit l.card.unit l.ne.symm

lemma van_ne (hn : n ≠ 0) (eqn : a.goal ⬝ᵥ n = 0) :
    a.van r n ≠ 0 := by
  intro e
  have h := a.split (r := r) (n := n)
  rw [e, show tx 0 (0 : V 3) = 0 by simp, zero_add] at h
  rw [← h, dotProduct_smul, smul_eq_mul] at eqn
  rw [(mul_eq_zero.mp eqn).resolve_right l.pair.ne', zero_smul] at h
  exact hn h.symm

lemma spatial (w : V 3) (v σ) :
    l.test (tx 0 w) v σ = l.f.z w -
      (σ * l.f.x w + (v - l.f.c * l.f.y a.s) * l.f.y w) := by
  change wav a.G (l.f.sky _ _) ⬝ᵥ tx 0 w = _
  rw [dot_tx, mul_zero, zero_add, sp_wav, l.f.sky_dot]

lemma proj (n v σ) : l.test n v σ = wav a.G (l.f.sky σ (v-l.f.c*l.f.y a.s)) ⬝ᵥ n := rfl

lemma add (n m : V 4) (v σ) :
    l.test (n+m) v σ = l.test n v σ + l.test m v σ := by
  simp only [l.proj, dotProduct_add]

lemma smul (c : ℝ) (n : V 4) (v σ) :
    l.test (c • n) v σ = c * l.test n v σ := by
  simp only [l.proj, dotProduct_smul, smul_eq_mul]

lemma split (n : V 4) (v σ) :
    l.test n v σ =
      (l.f.z (a.van r n) - (σ * l.f.x (a.van r n) + (v - l.f.c * l.f.y a.s) * l.f.y (a.van r n))) +
      n 0 * l.test (a.T r) v σ := by
  rw [← l.spatial, ← l.smul, ← l.add, a.split]

lemma center_tangent : l.test (a.T r) l.v₀ (l.slope l.v₀) = 0 :=
  l.center_zero.mpr (wav_tang a.slice l.valid.ne)

lemma tangent {v σ : ℝ → ℝ} {x : ℝ} (ev : v x = l.v₀) (es : σ x = l.slope l.v₀)
    (hv : DifferentiableAt ℝ v x) (hs : DifferentiableAt ℝ σ x) :
    HasDerivAt (fun y => l.test (a.T r) (v y) (σ y)) 0 x := by
  have low (y) : 0 ≤ l.test (a.T r) (v y) (σ y) := by
    rw [l.proj]
    exact (wav_spec a.slice (l.f.sky_ne _ _)).mono a.slice _ (tang_causal a.slice l.valid.ne)
  have h : IsLocalMin (fun y => l.test (a.T r) (v y) (σ y)) x :=
    Eventually.of_forall fun y => by dsimp only; rw [ev, es, l.center_tangent]; exact low y
  rw [← h.deriv_eq_zero]
  have d : DifferentiableAt ℝ (uncurry (l.test (a.T r))) (v x,σ x) :=
    (l.cd_test (k := 1)).differentiableAt (by decide)
  exact (d.comp x (hv.prodMk hs)).hasDerivAt

lemma deriv_test {v σ : ℝ → ℝ} {x : ℝ} (ev : v x = l.v₀) (es : σ x = l.slope l.v₀)
    {v' σ'} (hv : HasDerivAt v v' x) (hs : HasDerivAt σ σ' x) :
    deriv (fun y => l.test n (v y) (σ y)) x =
      -(σ' * l.f.x (a.van r n) + v' * l.f.y (a.van r n)) := by
  have t := l.tangent ev es hv.differentiableAt hs.differentiableAt
  conv_lhs => arg 1; ext; rw [l.split]
  rw [((((hs.mul_const _).fun_add ((hv.sub_const _).mul_const _)).const_sub _).fun_add
      (t.const_mul _)).deriv, mul_zero, add_zero]

lemma head (h : l.Has m n) : wav a.G r.dir.2 ⬝ᵥ n = 0 :=
  l.center_zero.mp h.value

lemma first (h : l.Has m n) (hi : 2 ≤ m) :
    deriv (l.beam n) l.v₀ = 0 := by
  simpa using Flat.iter h (k := 1) (by omega)

/-- At a multiple direction, the chosen first transverse axis
already detects the hyperplane section. At a simple direction we
can re-choose it. -/
lemma detects (ho : wav a.G r.dir.2 ⬝ᵥ n = 0) (hn : n ≠ 0)
    (eqn : a.goal ⬝ᵥ n = 0) (hx : l.f.x (a.van r n) = 0) :
    l.f.y (a.van r n) ≠ 0 := by
  intro hy
  have e := l.center_zero.mpr ho
  unfold beam at e
  rw [l.split, hx, hy, l.center_tangent, mul_zero, mul_zero, mul_zero,
    add_zero, add_zero, sub_zero] at e
  have : l.f.c₀.coord (a.van r n) = 0 := by
    refine Prod.ext e (funext fun i => ?_)
    rcases l.f.both i with rfl|rfl
    · exact hx
    · exact hy
  rw [l.f.coord] at this
  exact l.van_ne hn eqn (l.f.L.injective (this.trans (map_zero _).symm))

lemma refit (ord : l.Order m) (h : l.Has m n)
    (hn : n ≠ 0) (eqn : a.goal ⬝ᵥ n = 0) :
    ∃ l' : Lens a r, l'.Order m ∧ l'.Has m n ∧ l'.f.x (a.van r n) ≠ 0 := by
  by_cases hx : l.f.x (a.van r n) = 0
  · have hy := l.detects (l.head h) hn eqn hx
    have hm : m = 1 := by
      by_contra hm
      have hi : 2 ≤ m := by have := ord.lower; omega
      have e := l.first h hi
      unfold beam at e
      rw [l.deriv_test (v := fun x => x) (σ := l.slope) rfl rfl (hasDerivAt_id' _)
        (l.cd_slope.differentiableAt (by decide)).hasDerivAt, hx, mul_zero, zero_add,
        one_mul, neg_eq_zero] at e
      exact hy e
    subst m
    have reg := (l.simple ord).mpr rfl
    obtain ⟨l',e,i⟩ := l.refocus reg l.f.axis.rev
    refine ⟨l', l'.order_one reg, l'.one n (l.head h), ?_⟩
    rw [Flag.x, e, i]; exact hy
  · exact ⟨l, ord, h, hx⟩

lemma glints (ord : l.Order m) (h : l.Has m n) (hx : l.f.x (a.van r n) ≠ 0) :
    (l.flag m).Glints (r.patch (l.flag m)) r.b a.G n a.s := by
  let g (v : ℝ) := (a.G,n,l.f.y a.s,v)
  have k := ord.upper
  have dp : deriv (l.f.echo (g l.v₀)) (l.slope l.v₀) ≠ 0 := by
    change deriv (fun σ => l.test n l.v₀ σ) _ ≠ _
    rw [l.deriv_test (v := fun _ => l.v₀) (σ := fun x => x)
      (x := l.slope l.v₀) rfl rfl (hasDerivAt_const ..) (hasDerivAt_id' _),
      one_mul, zero_mul, add_zero]
    exact neg_ne_zero.mpr hx
  obtain ⟨seed,cs,ej⟩ := solve_jet (m := m-1) (arg := g) (σ := l.slope)
    (by omega)
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)))
    (l.cd_slope.of_le (by exact_mod_cast (show m-1 ≤ 9 by omega)))
    (l.f.cd_echo (r := g l.v₀) a.slice) dp h
  refine ⟨l.head h, seed, cs, fun j hj => ?_⟩
  change j < m at hj
  exact (l.slope_iter j (by omega)).trans ((ej.iter (by omega)).trans iteratedDeriv_eq_iteratedFDeriv)

lemma has_smul (h : l.Has m n) (c : ℝ) : l.Has m (c • n) :=
  (Flat.mul_left h (contDiffAt_const (c := c))).congr_left
    (Eventually.of_forall fun _ => l.smul ..)

/-- Spatial vector dual to the slope coordinate v. -/
def dual : V 4 := tx 0 (l.f.xyz 0 (-1) (-(l.v₀ - l.f.c * l.f.y a.s)))

lemma beam_dual (v) : l.beam l.dual v = v - l.v₀ := by
  rw [beam,dual,l.spatial,(l.f.read ..).2.2,(l.f.read ..).1,(l.f.read ..).2.1]
  ring

lemma on_dual : wav a.G r.dir.2 ⬝ᵥ l.dual = 0 :=
  l.center_zero.mp ((l.beam_dual _).trans (sub_self _))

lemma double_dual (hi : 2 ≤ m) (b c : ℝ)
    (hh : l.Has m (b • a.T r + c • l.dual)) : c = 0 := by
  have d : HasDerivAt (l.beam (a.T r)) 0 l.v₀ :=
    l.tangent (v := fun x => x) (σ := l.slope) rfl rfl differentiableAt_id
      (l.cd_slope.differentiableAt (by decide))
  have e : l.beam (b • a.T r + c • l.dual) =
      fun v => b * l.beam (a.T r) v + c * (v - l.v₀) := by
    funext v; rw [← l.beam_dual]; unfold beam; rw [l.add, l.smul, l.smul]
  have hz := l.first hh hi
  rwa [e, ((d.const_mul _).fun_add (((hasDerivAt_id' _).sub_const _).const_mul _)).deriv,
    mul_zero, zero_add, mul_one] at hz

end Lens

/-! ## Small multiplicity totals -/

lemma triple {p q r s t u : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) {x y z : ℝ}
    (h₁ : y*p + z*q = 0) (h₂ : x*r + z*s = 0) (h₃ : x*t + y*u = 0) :
    (x,y,z) = 0 := by
  have e : z * (p*s*t + q*r*u) = 0 := by
    linear_combination r*u*h₁ + p*t*h₂ - p*r*h₃
  have ez := (mul_eq_zero.mp e).resolve_right (by positivity)
  rw [ez, zero_mul, add_zero] at h₁ h₂
  rw [ez, (mul_eq_zero.mp h₁).resolve_right hp.ne', (mul_eq_zero.mp h₂).resolve_right hr.ne']
  rfl

def pair (x y : V 4) : ℝ × ℝ →ₗ[ℝ] V 4 :=
  (LinearMap.fst ..).smulRight x + (LinearMap.snd ..).smulRight y

def trio (x y z : V 4) : ℝ × ℝ × ℝ →ₗ[ℝ] V 4 :=
  (LinearMap.fst ..).smulRight x + (pair y z).comp (LinearMap.snd ..)

variable {ι : Type} [Fintype ι]
  {rs : ι → Rep} {l : ∀ j, Lens a (rs j)} {d : ι → ℕ}

/-- The homogeneous linear test we got from cluster interpolation. -/
def Depth (l : ∀ j, Lens a (rs j)) (d : ι → ℕ) :=
  ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (Λ : A →ₗ[ℝ] V 4), ∑ j, d j < Module.finrank ℝ A →
    ∃ b, b ≠ 0 ∧ a.goal ⬝ᵥ Λ b = 0 ∧ ∀ j, (l j).Has (d j) (Λ b)

namespace Event
variable (a)

abbrev Q := tang a.G a.q.2
abbrev W (r : Rep) := wav a.G r.dir.2

lemma zero : a.goal ⬝ᵥ a.Q = 0 := wav_tang a.slice (nz a.unit)

end Event

lemma Lens.zero (l : Lens a r) : a.W r ⬝ᵥ a.T r = 0 := wav_tang a.slice l.valid.ne
lemma Lens.target (l : Lens a r) : 0 < a.W r ⬝ᵥ a.Q := cross l.card.unit a.unit l.ne

lemma trio_dot (v x y z : V 4) (i j k : ℝ) :
    v ⬝ᵥ trio x y z (i,j,k) = i*(v ⬝ᵥ x) + (j*(v ⬝ᵥ y) + k*(v ⬝ᵥ z)) := by
  change v ⬝ᵥ (i • x + (j • y + k • z)) = _
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]

namespace Depth

lemma two (h : Depth l d) (i : ι) : 2 ≤ ∑ j, d j := by
  by_contra! dim
  obtain ⟨⟨x,y⟩,ne,e,f⟩ := h (pair a.Q (a.T (rs i))) (by simpa using dim)
  have g : a.W (rs i) ⬝ᵥ (x • a.Q + y • a.T (rs i)) = 0 := (l i).head (f i)
  change a.goal ⬝ᵥ (x • a.Q + y • a.T (rs i)) = 0 at e
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at e g
  rw [a.zero, mul_zero, zero_add] at e
  rw [(l i).zero, mul_zero, add_zero] at g
  exact ne (Prod.ext ((mul_eq_zero.mp g).resolve_right (l i).target.ne')
    ((mul_eq_zero.mp e).resolve_right (l i).pair.ne'))

lemma if_double (h : Depth l d) (i : ι) (hi : 2 ≤ d i) : 3 ≤ ∑ j, d j := by
  by_contra! dim
  obtain ⟨⟨x,y,z⟩,ne,e,f⟩ := h (trio a.Q (a.T (rs i)) (l i).dual) (by simpa using dim)
  have g := (l i).head (f i)
  rw [trio_dot, (l i).on_dual, (l i).zero, mul_zero, mul_zero, add_zero, add_zero] at g
  obtain rfl := (mul_eq_zero.mp g).resolve_right (l i).target.ne'
  have hh : (l i).Has (d i) ((0:ℝ) • a.Q + (y • a.T (rs i) + z • (l i).dual)) := f i
  rw [zero_smul, zero_add] at hh
  obtain rfl := (l i).double_dual hi y z hh
  rw [trio_dot, zero_mul, zero_mul, zero_add, add_zero] at e
  obtain rfl := (mul_eq_zero.mp e).resolve_right (l i).pair.ne'
  exact ne rfl

lemma three (h : Depth l d) (i : ι) (inj : Injective (fun j => (rs j).dir)) :
    3 ≤ ∑ j, d j := by
  by_cases one : ∀ j, i = j
  · have hh := h.two i
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj => (hj (one j).symm).elim)] at hh
    exact h.if_double i hh
  obtain ⟨j, hj⟩ := not_forall.mp one
  have ne : (rs i).dir.2 ≠ (rs j).dir.2 := fun e => hj (inj
    (Prod.ext ((l i).card.pos.trans (l j).card.pos.symm) e))
  by_contra! dim
  obtain ⟨⟨x,y,z⟩,nz,e,f⟩ := h (trio a.Q (a.T (rs i)) (a.T (rs j))) (by simpa using dim)
  have g := (l i).head (f i)
  have k := (l j).head (f j)
  rw [trio_dot, a.zero, mul_zero, zero_add] at e
  rw [trio_dot, (l i).zero, mul_zero, zero_add] at g
  rw [trio_dot, (l j).zero, mul_zero, add_zero] at k
  exact nz (triple (l i).pair (l j).pair (l i).target
    (cross (l i).card.unit (l j).card.unit ne)
    (l j).target (cross (l j).card.unit (l i).card.unit ne.symm) e g k)

lemma normal (h : Depth l d) (dim : ∑ j, d j < 4) :
    ∃ n, n ≠ 0 ∧ (∃ i, n i = 1) ∧ a.goal ⬝ᵥ n = 0 ∧ ∀ j, (l j).Has (d j) n := by
  obtain ⟨n,ne,e,f⟩ := h LinearMap.id (by simpa [V] using dim)
  obtain ⟨i,hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra! w; exact ne (funext w)
  refine ⟨(n i)⁻¹ • n, smul_ne_zero (inv_ne_zero hi) ne, ⟨i, inv_mul_cancel₀ hi⟩,
    ?_, fun j => (l j).has_smul (f j) _⟩
  rw [dotProduct_smul, show a.goal ⬝ᵥ n = 0 from e, smul_zero]

end Depth

/-! ## Assembly -/

lemma depth_of_failure (ord : ∀ j, (l j).Order (d j))
    (dim : ∑ j, d j < 4)
    {I : Finset ℕ} {X : ℕ → Shot} (hne : I.Nonempty) (card : I.card ≤ 4)
    (cover : ∀ k ∈ I, ∃ j, (rs j).x = X k)
    (failure : ¬a.d.Separated a.t a.q I X) :
    Depth l d := by
  intro A _ _ _ Λ dimA
  have low (j) : d j ≤ 3 :=
    (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans
      (Nat.le_of_lt_succ dim)
  obtain ⟨b,hb,g,c⟩ := test_of_not_separated
    (fun j => (l j).sharp (ord j) (low j)) hne card cover failure Λ dimA
  exact ⟨b,hb,g,fun j => (l j).has_of_slice (ord j) (c j)⟩

public theorem makeCluster : ClusterAPI := by
  constructor
  intro scene t q I X ι _ rs hne card unit cover inj slice cd cards failure
  let a : Event := ⟨scene,t,q,slice,unit,cd⟩
  let l (j) : Lens a (rs j) := Classical.choice (choose_lens (cards j))
  choose d ord using fun j => (l j).order
  rcases le_or_gt 4 (∑ j, d j) with high|low
  · exact ⟨fun j => (l j).flag (d j), fun j => (l j).rules (ord j), Or.inl high⟩
  have h : Depth l d := depth_of_failure ord low hne card cover failure
  obtain ⟨n,ne,norm,eqn,f⟩ := h.normal low
  choose l' ord' f' hx using fun j => (l j).refit (ord j) (f j) ne eqn
  obtain ⟨k,hk⟩ := hne
  obtain ⟨i,_⟩ := cover k hk
  exact ⟨fun j => (l' j).flag (d j), fun j => (l' j).rules (ord' j), Or.inr
    ⟨le_antisymm (Nat.le_of_lt_succ low) (h.three i inj),
      n,norm,eqn,fun j => (l' j).glints (ord' j) (f' j) (hx j)⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.Cluster.makeCluster

end

end Generic.Cluster

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
