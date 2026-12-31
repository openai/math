module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Song.Spline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyIBP
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Hilbert space of the doubled system

Represent pairs of fields on the hemisphere as fields on the sphere.
`Rep x f`: x is represented by f, an arbitrary pair of functions on the sphere;
only the restriction of f to the closed hemisphere counts here.
Similarly `MRep` for operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Song

set_option autoImplicit false

public section
noncomputable section
open Filter Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology ContDiff

open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open Action.Height (north)

-- Bundle the Hilbert structure so we can keep the implementation private.

structure Hall where
  room : Type
  [nag : NormedAddCommGroup room]
  [ips : InnerProductSpace ℂ room]
  [ns : NormedSpace ℝ room]

/-- Spatial L². -/
def hall : Hall := ⟨Lp Fiber 2 area3⟩

@[expose] def H := hall.room
instance : NormedAddCommGroup H := hall.nag
instance : InnerProductSpace ℂ H := hall.ips
instance : NormedSpace ℝ H := hall.ns
instance : IsScalarTower ℝ ℂ H := (inferInstance : IsScalarTower ℝ ℂ (Lp Fiber 2 area3))
instance : CompleteSpace H := (inferInstance : CompleteSpace (Lp Fiber 2 area3))

abbrev Op := H →L[ℂ] H
abbrev Duo (E : Type) := Bool → S3 → E

private abbrev val (x : H) : Lp Fiber 2 area3 := x

private def which (q : S3) := decide (S3.z q < 0)

@[expose] def swap : Bool → S3 → S3
| false => id
| true => Neg.neg

@[expose] def dbl {E : Type} (f : S3 → E) : Duo E := fun s q => f (swap s q)

variable {E : Type}

lemma twice_neg (q : S3) : - - q = q := Subtype.ext (neg_neg _)

lemma neg_cont : Continuous (fun q : S3 => -q) :=
  continuous_induced_rng.mpr (continuous_subtype_val.neg)

lemma swap_twice (s q) : swap s (swap s q) = q := by cases s; rfl; exact twice_neg _

lemma swap_cont (s) : Continuous (swap s) := by cases s; exact continuous_id; exact neg_cont

private def here (q : S3) := swap (which q) q

private def cut (f : Duo E) (q : S3) := f (which q) (here q)

private lemma here_mem (q) : here q ∈ north := by
  change 0 ≤ S3.z (here q)
  by_cases h : S3.z q < 0
  · rw [here,which,decide_eq_true h]; change 0 ≤ -S3.z q; exact neg_nonneg.mpr h.le
  · rw [here,which,decide_eq_false h]; exact not_lt.mp h

private lemma cut_dbl (f : S3 → E) : cut (dbl f) = f := by
  funext q; simp only [cut, dbl, here, swap_twice]

def Rep (x : H) (f : Duo Fiber) : Prop := val x =ᵐ[area3] cut f
def MRep (A : Op) (m : Duo Endo) : Prop :=
  ∀ ⦃x f⦄, Rep x f → Rep (A x) (fun s q => m s q (f s q))

variable {x y : H} {f g : Duo Fiber} {A B : Op} {m n : Duo Endo}

lemma Rep.unique (hx : Rep x f) (hy : Rep y f) : x = y :=
  Lp.ext (hx.trans hy.symm)

lemma Rep.congr (hx : Rep x f) (eq : ∀ s q, q ∈ north → f s q = g s q) : Rep x g :=
  hx.trans (Eventually.of_forall fun q => eq _ _ (here_mem q))

lemma Rep.eq (hx : Rep x f) (hy : Rep y g)
    (eq : ∀ s q, q ∈ north → f s q = g s q) : x = y :=
  (hx.congr eq).unique hy

lemma rep_zero : Rep 0 (fun _ _ => 0) := Lp.coeFn_zero ..

lemma Rep.add (hx : Rep x f) (hy : Rep y g) :
    Rep (x+y) (fun s q => f s q + g s q) :=
  (Lp.coeFn_add (val x) (val y)).trans (EventuallyEq.add hx hy)

lemma Rep.sub (hx : Rep x f) (hy : Rep y g) :
    Rep (x-y) (fun s q => f s q - g s q) :=
  (Lp.coeFn_sub (val x) (val y)).trans (EventuallyEq.sub hx hy)

lemma Rep.neg (hx : Rep x f) : Rep (-x) (fun s q => -f s q) :=
  (Lp.coeFn_neg (val x)).trans (EventuallyEq.neg hx)

lemma Rep.smul (hx : Rep x f) (c : ℂ) : Rep (c • x) (fun s q => c • f s q) :=
  (Lp.coeFn_smul c (val x)).trans (EventuallyEq.const_smul hx c)

lemma Rep.real (hx : Rep x f) (c : ℝ) : Rep (c • x) (fun s q => c • f s q) :=
  (Lp.coeFn_smul c (val x)).trans (EventuallyEq.const_smul hx c)

lemma rep_sum' {ι : Type} (a : Finset ι) {x : ι → H} {f : ι → Duo Fiber}
    (hx : ∀ i, Rep (x i) (f i)) :
    Rep (∑ i ∈ a, x i) (fun s q => ∑ i ∈ a, f i s q) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact rep_zero
  | insert i _ h ih => simp only [Finset.sum_insert h]; exact (hx i).add ih

lemma rep_sum {ι : Type} [Fintype ι] {x : ι → H} {f : ι → Duo Fiber}
    (hx : ∀ i, Rep (x i) (f i)) :
    Rep (∑ i, x i) (fun s q => ∑ i, f i s q) := rep_sum' _ hx

lemma rep_all (x : H) : ∃ f, Rep x f := by
  refine ⟨dbl (val x), ?_⟩
  rw [Rep, cut_dbl]

lemma MRep.unique (hA : MRep A m) (hB : MRep B m) : A = B := by
  ext x; obtain ⟨f,hf⟩ := rep_all x
  exact (hA hf).unique (hB hf)

lemma MRep.act (hA : MRep A m) (hx : Rep x f) :
    Rep (A x) (fun s q => m s q (f s q)) := hA hx

lemma MRep.congr (hA : MRep A m) (eq : ∀ s q, q ∈ north → m s q = n s q) : MRep A n :=
  fun _ _ hx => (hA hx).congr fun s q h => by rw [eq _ _ h]

lemma MRep.eq (hA : MRep A m) (hB : MRep B n)
    (eq : ∀ s q, q ∈ north → m s q = n s q) : A = B :=
  MRep.unique (hA.congr eq) hB

lemma mrep_zero : MRep 0 (fun _ _ => 0) := fun _ _ _ => rep_zero

lemma mrep_one : MRep 1 (fun _ _ => 1) := fun _ _ hx => hx

lemma MRep.add (hA : MRep A m) (hB : MRep B n) :
    MRep (A+B) (fun s q => m s q + n s q) :=
  fun _ _ hx => (hA hx).add (hB hx)

lemma MRep.sub (hA : MRep A m) (hB : MRep B n) :
    MRep (A-B) (fun s q => m s q - n s q) :=
  fun _ _ hx => (hA hx).sub (hB hx)

lemma MRep.neg (hA : MRep A m) : MRep (-A) (fun s q => -m s q) :=
  fun _ _ hx => (hA hx).neg

lemma MRep.smul (hA : MRep A m) (c : ℂ) : MRep (c • A) (fun s q => c • m s q) :=
  fun _ _ hx => (hA hx).smul c

lemma MRep.real (hA : MRep A m) (c : ℝ) : MRep (c • A) (fun s q => c • m s q) :=
  fun _ _ hx => (hA hx).real c

lemma MRep.mul (hA : MRep A m) (hB : MRep B n) :
    MRep (A*B) (fun s q => m s q * n s q) :=
  fun _ _ hx => hA (hB hx)

lemma mrep_sum {ι : Type} [Fintype ι] {A : ι → Op} {m : ι → Duo Endo}
    (hA : ∀ i, MRep (A i) (m i)) :
    MRep (∑ i, A i) (fun s q => ∑ i, m i s q) := by
  intro x f hx
  rw [sum_apply]
  refine (rep_sum fun i => hA i hx).congr (fun s q _ => ?_)
  exact (sum_apply ..).symm

private lemma cut_pos (u : Duo E) {q} (h : 0 < S3.z q) :
    cut u q = u false q ∧ cut u (-q) = u true q := by
  constructor
  · rw [cut,here,which,decide_eq_false (not_lt.mpr h.le)]; rfl
  · have : S3.z (-q) < 0 := neg_neg_of_pos h
    rw [cut,here,which,decide_eq_true this]
    exact congrArg _ (twice_neg q)

private lemma split [NormedAddCommGroup E] [NormedSpace ℝ E] {u : S3 → E}
    (hu : Integrable u area3) (f : Duo E) (eq : u =ᵐ[area3] cut f) :
    ∫ q, u q ∂area3 = ∑ s, ∫ q in north, f s q ∂area3 := by
  rw [integral_congr_ae eq, S3.integral_split_neg (hu.congr eq),
    Fintype.sum_bool, add_comm]
  exact congrArg₂ _ (integral_congr_ae (S3.ae_half_pos.mono fun q h => (cut_pos f h).2))
    (integral_congr_ae (S3.ae_half_pos.mono fun q h => (cut_pos f h).1))

lemma Rep.inner (hx : Rep x f) (hy : Rep y g) :
    ⟪x,y⟫_ℂ = ∑ s, ∫ q in north, ⟪f s q, g s q⟫_ℂ ∂area3 :=
  split (L2.integrable_inner (val x) (val y)) (fun s q => ⟪f s q, g s q⟫_ℂ)
    ((hx.and hy).mono fun _ h => congrArg₂ _ h.1 h.2)

lemma Rep.sq (hx : Rep x f) :
    ‖x‖^2 = ∑ s, ∫ q in north, ‖f s q‖^2 ∂area3 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [show ⟪x,x⟫_ℂ = _ from L2.inner_def (val x) (val x)]
  have int := L2.integrable_inner (𝕜 := ℂ) (val x) (val x)
  rw [← integral_re int]
  refine split int.re (fun s q => ‖f s q‖^2) (hx.mono fun q h => ?_)
  dsimp only
  rw [inner_self_eq_norm_sq,h]
  rfl

lemma star_eq (hA : MRep A m) (hB : MRep B n)
    (eq : ∀ s q, q ∈ north → star (m s q) = n s q) : star A = B := by
  ext x; apply ext_inner_left ℂ; intro y
  obtain ⟨f,hx⟩ := rep_all x
  obtain ⟨g,hy⟩ := rep_all y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    (hA hy).inner hx, hy.inner (hB hx)]
  refine Finset.sum_congr rfl fun s _ =>
    integral_congr_ae (S3.ae_half_pos.mono fun q h => ?_)
  dsimp only
  rw [← eq _ _ h.le, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

lemma Rep.le (hx : Rep x f) (hy : Rep y g) {C : ℝ}
    (h : ∀ s q, q ∈ north → ‖f s q‖ ≤ C * ‖g s q‖) : ‖x‖ ≤ C * ‖y‖ :=
  Lp.norm_le_mul_norm_of_ae_le_mul (f := val x) (g := val y)
    ((hx.and hy).mono fun q hh => by rw [hh.1,hh.2]; exact h _ _ (here_mem _))

lemma MRep.bound (hA : MRep A m) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s q, q ∈ north → ‖m s q‖ ≤ C) : ‖A‖ ≤ C := by
  refine A.opNorm_le_bound hC fun x => ?_
  obtain ⟨f,hx⟩ := rep_all x
  exact (hA hx).le hx (fun s q hq => ContinuousLinearMap.le_of_opNorm_le _ (h _ _ hq) _)

def pack (f : Duo Fiber) : H := Classical.epsilon fun x => Rep x f
def play (m : Duo Endo) : Op := Classical.epsilon fun A => MRep A m

private abbrev DuoC (E : Type) [TopologicalSpace E] := Bool → C(S3,E)

private def coeD {E : Type} [TopologicalSpace E] (f : DuoC E) : Duo E := fun s => f s

private lemma cut_bound [NormedAddCommGroup E] (f : DuoC E) (q) :
    ‖cut (coeD f) q‖ ≤ ‖f‖ :=
  ((f _).norm_coe_le_norm _).trans (norm_le_pi_norm f _)

private lemma cut_meas [NormedAddCommGroup E] (f : DuoC E) :
    AEStronglyMeasurable (cut (coeD f)) area3 := by
  have eq : cut (coeD f) = fun q => if S3.z q < 0 then f true (-q) else f false q := by
    funext q; split_ifs with h <;> simp [cut, here, which, h, coeD, swap]
  rw [eq]
  have meas : MeasurableSet {q | S3.z q < 0} := measurableSet_lt S3.continuous_z.measurable measurable_const
  exact ((f true).continuous.comp neg_cont).aestronglyMeasurable.piecewise (s := {q | S3.z q < 0})
    meas
    (f false).continuous.aestronglyMeasurable

private lemma packC (f : DuoC Fiber) : Rep (pack (coeD f)) (coeD f) :=
  let h : MemLp (cut (coeD f)) 2 area3 :=
    MemLp.of_bound (cut_meas f) _ (Eventually.of_forall (cut_bound f))
  Classical.epsilon_spec (show ∃ x, Rep x (coeD f) from ⟨h.toLp _, h.coeFn_toLp⟩)

private lemma playC (m : DuoC Endo) : MRep (play (coeD m)) (coeD m) := by
  let v (x : H) q := cut (coeD m) q (val x q)
  have hv (x) : MemLp (v x) 2 area3 :=
    (Lp.memLp (val x)).of_le_mul
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((cut_meas m).prodMk (Lp.aestronglyMeasurable _)))
      (Eventually.of_forall fun q => ContinuousLinearMap.le_of_opNorm_le _ (cut_bound m q) _)
  let w (x) : H := (hv x).toLp _
  have hw {x f} (hx : Rep x f) : Rep (w x) (fun s q => m s q (f s q)) :=
    (hv x).coeFn_toLp.trans (hx.mono fun q h => congrArg (fun z => cut (coeD m) q z) h)
  let L : H →ₗ[ℂ] H :=
    { toFun := w
      map_add' := fun x y =>
        let ⟨_,hx⟩ := rep_all x; let ⟨_,hy⟩ := rep_all y
        (hw (hx.add hy)).eq ((hw hx).add (hw hy)) (fun _ _ _ => map_add ..)
      map_smul' := fun c x =>
        let ⟨_,hx⟩ := rep_all x
        (hw (hx.smul c)).eq ((hw hx).smul c) (fun _ _ _ => map_smul ..) }
  have bl (x) : ‖w x‖ ≤ ‖m‖ * ‖x‖ :=
    let ⟨_,hx⟩ := rep_all x
    (hw hx).le hx fun s q _ => ContinuousLinearMap.le_of_opNorm_le _
      (((m s).norm_coe_le_norm q).trans (norm_le_pi_norm _ _)) _
  exact Classical.epsilon_spec (show ∃ A, MRep A (coeD m) from ⟨L.mkContinuous ‖m‖ bl, @hw⟩)

lemma rep_pack (hf : ∀ s, Continuous (f s)) : Rep (pack f) f :=
  packC fun s => ⟨_,hf s⟩

lemma mrep_play (hm : ∀ s, Continuous (m s)) : MRep (play m) m :=
  playC fun s => ⟨_,hm s⟩

@[expose] def now (u : Side E) (t : ℝ) : Duo E := fun s q => u s (t,q)

variable {u v : Side Fiber} {t : ℝ}

lemma Rep.slices (h : Rep x (now u t)) :
    ‖x‖^2 = ∑ s, slice t (u s)^2 := by
  rw [h.sq]
  refine Finset.sum_congr rfl fun s _ => ?_
  have meas : AEStronglyMeasurable (now u t s) (area3.restrict north) :=
    have hcut := (Lp.aestronglyMeasurable _).congr h
    match s with
    | false => hcut.restrict.congr
        (S3.ae_half_pos.mono fun _ h => (cut_pos _ h).1)
    | true => (hcut.restrict.comp_measurePreserving S3.half_mp_neg).congr
        (S3.ae_half_pos.mono fun _ h => (cut_pos _ h).2)
  change _ = lpNorm (now u t s) 2 _ ^ 2
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) meas,
    ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp
  · positivity

lemma Rep.slice_le (h : Rep x (now u t)) (s) : slice t (u s) ≤ ‖x‖ :=
  le_of_sq_le_sq (h.slices.symm ▸ Finset.single_le_sum
    (f := fun s => slice t (u s)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ s)) (norm_nonneg _)

lemma Rep.le_slices (h : Rep x (now u t)) : ‖x‖ ≤ ∑ s, slice t (u s) := by
  have pos (s) : 0 ≤ slice t (u s) := lpNorm_nonneg
  rw [Fintype.sum_bool]
  refine le_of_sq_le_sq ?_ (add_nonneg (pos _) (pos _))
  rw [h.slices, Fintype.sum_bool, add_sq]
  gcongr
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (pos _)) (pos _))

lemma Rep.bracket (hx : Rep x (now u t)) (hy : Rep y (now v t)) :
    ⟪x,y⟫_ℂ = bracket t u v := hx.inner hy

def sing : C(S3,Fiber) →L[ℂ] H := ContinuousMap.toLp 2 area3 ℂ

lemma sing_dense : DenseRange sing := ContinuousMap.toLp_denseRange _ _ _ (by simp)

lemma sing_rep (f : C(S3,Fiber)) : Rep (sing f) (dbl f) := by
  rw [Rep, cut_dbl]; exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) area3 f

private def antiIso : H →ₗᵢ[ℂ] H := Lp.compMeasurePreservingₗᵢ _ _ S3.area_mp_neg

def W : Op := antiIso.toContinuousLinearMap

lemma W_norm (x) : ‖W x‖ = ‖x‖ := antiIso.norm_map _

lemma W_inner (x y) : ⟪W x, W y⟫_ℂ = ⟪x,y⟫_ℂ := antiIso.inner_map_map ..

lemma Rep.flip (hx : Rep x f) : Rep (W x) (fun s => f (!s)) := by
  refine (Lp.coeFn_compMeasurePreserving (val x) S3.area_mp_neg).trans
    ((S3.area_mp_neg.quasiMeasurePreserving.ae hx).and S3.ae_z_ne_zero |>.mono fun q ⟨e,h⟩ => e.trans ?_)
  rcases lt_or_gt_of_ne h with h|h
  · have hh : 0 < S3.z (-q) := neg_pos.mpr h
    rw [← twice_neg q] -- also LHS
    rw [twice_neg (-q), (cut_pos _ hh).2, (cut_pos _ hh).1]; rfl
  · rw [(cut_pos _ h).1, (cut_pos _ h).2]; rfl

lemma W_twice (x) : W (W x) = x :=
  let ⟨_,h⟩ := rep_all x
  h.flip.flip.eq h (fun s q _ => by rw [Bool.not_not])

lemma MRep.flip (h : MRep A m) : MRep (W*A*W) (fun s => m (!s)) :=
  fun _ _ hx => (h hx.flip).flip.congr fun s q _ => by rw [Bool.not_not]

def matrix : Endo →ₐ[ℂ] Op where
  toFun M := play (fun _ _ => M)
  map_zero' := (mrep_play fun _ => continuous_const).unique mrep_zero
  map_one' := (mrep_play fun _ => continuous_const).unique mrep_one
  map_add' M N := (mrep_play fun _ => continuous_const).unique
    ((mrep_play fun _ => continuous_const).add (mrep_play fun _ => continuous_const))
  map_mul' M N := (mrep_play fun _ => continuous_const).unique
    ((mrep_play fun _ => continuous_const).mul (mrep_play fun _ => continuous_const))
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact (mrep_play fun _ => continuous_const).unique (mrep_one.smul c)

lemma matrix_rep (M) : MRep (matrix M) (fun _ _ => M) :=
  mrep_play fun _ => continuous_const

private def lift (f : C(S3,ℝ)) := play (dbl fun q => f q • 1)

private lemma lift_rep (f) : MRep (lift f) (dbl fun q => f q • 1) :=
  mrep_play fun s => (f.continuous.comp (swap_cont s)).smul continuous_const

def ρ : C(S3,ℝ) →ₐ[ℝ] Op where
  toFun := lift
  map_zero' := (lift_rep 0).eq mrep_zero (fun _ _ _ => zero_smul ..)
  map_one' := (lift_rep 1).eq mrep_one (fun _ _ _ => one_smul ..)
  map_add' f g := (lift_rep _).eq ((lift_rep f).add (lift_rep g))
    (fun _ _ _ => add_smul ..)
  map_mul' f g := (lift_rep _).eq ((lift_rep f).mul (lift_rep g))
    (fun _ _ _ => by simp only [dbl, ContinuousMap.mul_apply, mul_smul, smul_mul_assoc, one_mul])
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    refine (lift_rep _).eq (mrep_one.real c) (fun _ _ _ => ?_)
    simp only [dbl, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]

lemma ρ_rep (f) : MRep (ρ f) (dbl fun q => f q • 1) := lift_rep _

lemma ρ_bound (f) : ‖ρ f‖ ≤ ‖f‖ :=
  (ρ_rep f).bound (norm_nonneg _) (fun _ _ _ =>
    (norm_smul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (by simp)).trans
      (f.norm_coe_le_norm _)))

lemma ρ_star (f) : star (ρ f) = ρ f := star_eq (ρ_rep _) (ρ_rep _) fun _ _ _ => by
  unfold dbl; rw [star_smul, star_one, star_trivial]

private def bundle : DuoC Fiber →L[ℝ] H :=
  let L : DuoC Fiber →ₗ[ℝ] H :=
    { toFun := fun f => pack (coeD f)
      map_add' := fun f g => (packC _).unique ((packC f).add (packC g))
      map_smul' := fun c f => (packC _).unique ((packC f).real c) }
  L.mkContinuous _ (fun f => Lp.norm_le_of_ae_bound (f := val (pack (coeD f)))
    (norm_nonneg f) ((packC f).mono fun q h => by rw [h]; exact cut_bound ..))

private def equip : DuoC Endo →L[ℝ] Op :=
  let L : DuoC Endo →ₗ[ℝ] Op :=
    { toFun := fun f => play (coeD f)
      map_add' := fun f g => (playC _).unique ((playC f).add (playC g))
      map_smul' := fun c f => (playC _).unique ((playC f).real c) }
  L.mkContinuous 1 (fun f => by
    rw [one_mul]
    exact (playC f).bound (norm_nonneg _) fun s q _ =>
      ((f s).norm_coe_le_norm q).trans (norm_le_pi_norm _ _))

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {field : Side E}

lemma diff_smooth (h : ∀ s, Cm ESU ∞ (field s)) (i) (s) :
    Cm ESU ∞ (diff i field s) := (h s).Ederiv i

private def curry (h : ∀ s, Cm ESU ∞ (field s)) (t : ℝ) : DuoC E :=
  fun s => ContinuousMap.curry (⟨field s, (h s).continuous⟩ : C(ℝ × S3,E)) t

lemma now_cont (h : ∀ s, Cm ESU ∞ (field s)) (t s) : Continuous (now field t s) :=
  (curry h t s).continuous

open intervalIntegral

private lemma curry_deriv [CompleteSpace E] (h : ∀ s, Cm ESU ∞ (field s)) (t) :
    HasDerivAt (curry h) (curry (diff_smooth h 0) t) t := by
  refine hasDerivAt_pi.mpr fun s => ?_
  let v t := curry (diff_smooth h 0) t s
  have cv : Continuous v := (ContinuousMap.curry
    (⟨_, (diff_smooth h 0 s).continuous⟩ : C(ℝ × S3,E))).continuous
  have eq : (fun a => curry h a s) = fun a => (∫ r in t..a, v r) + curry h t s := by
    funext a
    rw [← sub_eq_iff_eq_add]
    ext q
    let L := ContinuousMap.evalCLM ℝ q (M := E)
    change field s (a,q) - field s (t,q) = L (∫ r in t..a, v r)
    rw [← L.intervalIntegral_comp_comm (cv.intervalIntegrable t a)]
    exact (integral_eq_sub_of_hasDerivAt
      (fun r _ => hasDerivAt_Ederiv ((h s (r,q)).of_le (by simp)))
      ((L.continuous.comp cv).intervalIntegrable _ _)).symm
  rw [eq]
  exact (integral_hasDerivAt_right (cv.intervalIntegrable t t)
    (cv.stronglyMeasurableAtFilter _ _) cv.continuousAt).add_const _

end

@[expose] def voice (u : Side Fiber) t := pack (now u t)
@[expose] def instrument (u : Side Endo) t := play (now u t)

lemma voice_rep (hu : ∀ s, Cm ESU ∞ (u s)) (t) :
    Rep (voice u t) (now u t) := rep_pack (now_cont hu t)

lemma voice_deriv (hu : ∀ s, Cm ESU ∞ (u s)) (t) :
    HasDerivAt (voice u) (voice (diff 0 u) t) t :=
  let h := bundle.hasFDerivAt.comp_hasDerivAt t (curry_deriv hu t)
  h

lemma instrument_rep {u : Side Endo} (hu : ∀ s, Cm ESU ∞ (u s)) (t) :
    MRep (instrument u t) (now u t) := mrep_play (now_cont hu t)

lemma instrument_deriv {u : Side Endo} (hu : ∀ s, Cm ESU ∞ (u s)) (t) :
    HasDerivAt (instrument u) (instrument (diff 0 u) t) t :=
  let h := equip.hasFDerivAt.comp_hasDerivAt t (curry_deriv hu t)
  h

/-! ## Weak derivative and matching traces -/

open S3

structure Soft (f : Duo Fiber) : Prop where
  smooth : ∀ s, Cm S3 ∞ (f s)
  seam : ∀ q, z q = 0 → f true q = f false (-q)

lemma soft_now {k : ℕ} {I : Set ℝ} (hu : Stitched k I u) (ht : t ∈ I) :
    Soft (now u t) where
  smooth s q := CmAt.slice_right (M := line) (hu.smooth s (t,q)) reg
  seam q h := hu.seam_dw [] (Nat.zero_le _) true (t,q) ht h

lemma soft_dbl {φ : S3 → Fiber} (hφ : Cm S3 ∞ φ) : Soft (dbl φ) where
  smooth
    | false => hφ
    | true => hφ.comp cd_neg
  seam _ _ := rfl

@[expose] def D (i : Fin 3) (φ : S3 → Fiber) (q : S3) :=
  (-Complex.I) • Qderiv i φ q

lemma smoothD {φ : S3 → Fiber} (hφ : Cm S3 ∞ φ) (i) : Cm S3 ∞ (D i φ) :=
  cm_const.smul (hφ.Qderiv i)

@[expose] def d (i : Fin 3) (f : Duo Fiber) : Duo Fiber := fun s => D i (f s)

lemma d_now (hu : ∀ s, Cm ESU ∞ (u s)) (t i) :
    d i (now u t) = now (freq i u) t := by
  funext s q
  exact congrArg _ (Ederiv_space ((hu s (t,q)).of_le (by simp)) i).symm

lemma d_dbl {φ : S3 → Fiber} (hφ : Cm S3 ∞ φ) (i) :
    d i (dbl φ) = dbl (D i φ) := by
  funext s q; cases s; rfl
  exact congrArg _ (Qderiv_neg_arg ((hφ _).of_le (by simp)) i)

private lemma zeroFlux {w : Duo ℂ} (hw : ∀ s, Cm S3 ∞ (w s))
    (seam : ∀ q, z q = 0 → w true q = w false (-q)) (i) :
    ∑ s, ∫ q in north, Qderiv i (w s) q ∂area3 = 0 := by
  have h1 s := (hw s).of_le (show 1 ≤ ∞ by simp)
  rw [← integral_Qderiv_eq_zero (h1 false) i,
    integral_split_neg (((hw false).Qderiv i).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),
    Fintype.sum_bool, add_comm]
  refine congrArg₂ _ rfl ?_
  have eq : (fun q => Qderiv i (w false) (-q)) = Qderiv i (fun q => w false (-q)) :=
    funext fun _ => (Qderiv_neg_arg (h1 _ _) i).symm
  have hn : Cm S3 1 (fun q => w false (-q)) := (h1 false).comp cd_neg
  unfold north
  rw [eq, integral_Qderiv_half (fun q _ => h1 true q), integral_Qderiv_half (fun q _ => hn q)]
  exact integral_congr_ae (Eventually.of_forall fun _ => congrArg _ (seam _ (z_equator _)))

private def pair : Fiber →L[ℝ] Fiber →L[ℝ] ℂ :=
  let l : Fiber →ₗ[ℝ] Fiber →L[ℝ] ℂ :=
    { toFun := fun x => (innerSL ℂ x).restrictScalars ℝ
      map_add' := fun x y => ContinuousLinearMap.ext fun z => inner_add_left (𝕜 := ℂ) x y z
      map_smul' := fun r x => ContinuousLinearMap.ext fun y => by
        change ⟪r • x, y⟫_ℂ = _
        rw [← Complex.coe_smul]; exact inner_smul_real_left (𝕜 := ℂ) x y r }
  l.toContinuousLinearMap

lemma flux {x' y' : H} {i : Fin 3} (hf : Soft f) (hg : Soft g)
    (hx : Rep x f) (hy : Rep y g) (hx' : Rep x' (d i f)) (hy' : Rep y' (d i g)) :
    ⟪x',y⟫_ℂ = ⟪x,y'⟫_ℂ := by
  let w : Duo ℂ := fun s q => ⟪f s q, g s q⟫_ℂ
  have hw s : Cm S3 ∞ (w s) :=
    ((cm_const (y := pair)).clm_apply (hf.smooth s)).clm_apply (hg.smooth s)
  have seam q (h : z q = 0) : w true q = w false (-q) :=
    congrArg₂ (inner ℂ) (hf.seam q h) (hg.seam q h)
  rw [hx'.inner hy, hx.inner hy', ← sub_eq_zero, ← mul_zero Complex.I,
      ← zeroFlux hw seam i, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have int {φ : S3 → ℂ} (hφ : Continuous φ) : IntegrableOn φ north area3 :=
    hφ.continuousOn.integrableOn_compact compact_hemi
  unfold d
  rw [← integral_sub
       (int ((smoothD (hf.smooth s) i).continuous.inner (hg.smooth s).continuous))
       (int ((hf.smooth s).continuous.inner (smoothD (hg.smooth s) i).continuous)),
      ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have eq : Qderiv i (w s) q =
      ⟪Qderiv i (f s) q, g s q⟫_ℂ + ⟪f s q, Qderiv i (g s) q⟫_ℂ :=
    frD_bilin ((hf.smooth s q).of_le (by simp)) ((hg.smooth s q).of_le (by simp)) pair i
  dsimp only [D]
  rw [eq, inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg,
    neg_mul, sub_neg_eq_add, mul_add]

lemma freq_smooth (hu : ∀ s, Cm ESU ∞ (u s)) (i s) : Cm ESU ∞ (freq i u s) :=
  (cm_const (y := -Complex.I)).smul (diff_smooth hu i.succ s)

lemma freq_voice_rep (hu : ∀ s, Cm ESU ∞ (u s)) (t i) :
    Rep (voice (freq i u) t) (d i (now u t)) :=
  (d_now hu t i).symm ▸ voice_rep (freq_smooth hu i) t

lemma ibp {I : Set ℝ} (hu : Stitched 0 I u) (hv : Stitched 0 I v) (ht : t ∈ I) (i) :
    bracket t (freq i u) v = bracket t u (freq i v) := by
  have hx := voice_rep hu.smooth t
  have hy := voice_rep hv.smooth t
  rw [← (voice_rep (freq_smooth hu.smooth i) t).bracket hy,
      ← hx.bracket (voice_rep (freq_smooth hv.smooth i) t)]
  exact flux (soft_now hu ht) (soft_now hv ht) hx hy
    (freq_voice_rep hu.smooth t i) (freq_voice_rep hv.smooth t i)

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma flip_all {φ : S3 → E} (hφ : Cm S3 ∞ φ) (w) :
    Qderivs w (fun q => φ (-q)) = fun q => Qderivs w φ (-q) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change Qderiv i (Qderivs w _) = _
    rw [ih]; exact funext fun q => Qderiv_neg_arg
      (((hφ.Qderivs w) _).of_le (by simp)) i

@[expose] def Amp (u : Side E) (t M : ℝ) : Prop :=
  ∀ (w : List (Fin 4)), w.length ≤ 12 → ∀ s q, q ∈ north → ‖dw w u s (t,q)‖ ≤ M

lemma score {u : Side E} {I : Set ℝ} {k : ℕ} (hu : Stitched k I u) (hk : 1 ≤ k)
    (ht : t ∈ I) {M} (bd : Amp u t M) (L : E →L[ℝ] ℝ) :
    ∃ f : C(S3,ℝ), Splined f (‖L‖ * M) ∧
      MRep (ρ f) (fun s q => L (u s (t,q)) • 1) := by
  have c (s) : Cm S3 ∞ (now u t s) :=
    fun q => CmAt.slice_right (M := line) (hu.smooth s (t,q)) reg
  let g s q := L (now u t s q)
  have cg s : Cm S3 ∞ (g s) := (cm_const (y := L)).clm_apply (c s)
  let h s q := g s (swap s q)
  have ch : ∀ s, Cm S3 ∞ (h s)
    | false => cg false
    | true => (cg true).comp cd_neg
  have eval s w q : Qderivs w (h s) q =
      L (dw (w.map Fin.succ) u s (t,swap s q)) := by
    have eq : Qderivs w (h s) q = Qderivs w (g s) (swap s q) := by
      cases s; rfl; exact congrFun (flip_all (cg true) w) q
    have kw : (w.length : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    rw [eq]
    refine (isDFrame.frDs_clm _ ((c s _).of_le kw) L).trans (congrArg L ?_)
    exact (Ederivs_space w ((hu.smooth s _).of_le kw)).symm
  have seam q (hq : z q = 0) (w : List (Fin 3)) (hw : w.length ≤ 1) :
      Qderivs w (h true) q = Qderivs w (h false) q := by
    rw [eval, eval]
    exact congrArg L (hu.seam_dw _ (by rw [List.length_map]; exact hw.trans hk)
      false (t,q) ht hq).symm
  have seam0 q (hq : z q = 0) : h true q = h false q := seam q hq [] (by simp)
  let f : C(S3,ℝ) := ⟨fun q => if z q ≤ 0 then h true q else h false q,
    (ch true).continuous.if_le (ch false).continuous continuous_z continuous_const seam0⟩
  have join s q (hq : 0 ≤ z (swap s q)) : f q = h s q := by
    cases s
    · rcases le_or_gt (z q) 0 with hl|hl
      · exact (ite_eq_left hl).trans (seam0 _ (le_antisymm hl hq))
      · exact ite_eq_right hl.not_ge
    · exact ite_eq_left (neg_nonneg.mp hq)
  have side s q (hq : 0 ≤ z (swap s q)) : qNorm 12 (h s) q ≤ ‖L‖ * M ∧ f q = h s q := by
    refine ⟨frNorm_le_iff.mpr fun w hw => ?_, join _ _ hq⟩
    change ‖Qderivs w (h s) q‖ ≤ _
    rw [eval]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (bd _ (by rw [List.length_map]; exact hw) s _ hq) (norm_nonneg _))
  refine ⟨f, ⟨_,_,ch true, ch false, (fun q hq => side true q (neg_nonneg.mpr hq)),
    side false, seam⟩, (ρ_rep f).congr (fun s q hq => ?_)⟩
  dsimp only [dbl]
  have eq := join s (swap s q) (by rw [swap_twice]; exact hq)
  dsimp only [h] at eq
  rw [eq,swap_twice]; rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Song
