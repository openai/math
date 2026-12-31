module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.InstantAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Play.RayBorel
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray

open scoped Names

open_stabilization_methods

/-!
# Ray steering: solution of the normal equations and pulses

For a smooth echo-periodic base with aligned frame, solve the twisted jet
equations on the ray. Normal-symbol elimination: wave on the nonpivot rows,
constraint on the longitudinal pivots, remaining constraint by propagation.
Pure angular pivots are free to trigger any one of the frame obstructions.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

/-!
## Normal jets for ray steering (Hh3.1)

Part of the proof of ray steering. Work with ordinary smooth functions. Take
spatial Taylor coefficients **in the aligned chart**, without changing
unknowns or tensor components. Fields vanishing to a given order along the ray
then automatically see just the normal symbol, computed by changing frame at
each point of the ray.

Here we only need a diffeomorphism carrying the time axis to the ray. We show
the basic calculus, and in particular the normal-symbol formula for wave
operators. We also set up the triangular order of coefficients (pivot
construction), and the smooth realization of a twisted table of jets.
-/

section
namespace Normal
open SmoothBranching

open _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "I" => Fin 4

/-- Triple of orders in the longitudinal and two angular coordinates. -/
structure Row where
  a : ℕ
  b : ℕ
  c : ℕ

namespace Row

def list (m : Row) : List I :=
  List.replicate m.a 1 ++ List.replicate m.b 2 ++ List.replicate m.c 3

def deg (m : Row) := m.a + m.b + m.c

def A (m : Row) : Row := ⟨m.a+1, m.b, m.c⟩
def B (m : Row) : Row := ⟨m.a, m.b+1, m.c⟩
def C (m : Row) : Row := ⟨m.a, m.b, m.c+1⟩

@[local simp] lemma length_list (m : Row) : m.list.length = m.deg := by simp [list, deg, add_assoc]

variable (m : Row)

def bump (j : Fin 3) : Row := ![m.A, m.B, m.C] j

@[local simp] lemma deg_A : m.A.deg = m.deg + 1 := by simp [deg, A]; omega
@[local simp] lemma deg_B : m.B.deg = m.deg + 1 := by simp [deg, B]; omega
@[local simp] lemma deg_C : m.C.deg = m.deg + 1 := rfl

lemma deg_bump (j) : (m.bump j).deg = m.deg + 1 := by
  fin_cases j <;> simp [bump]

lemma perm_bump (j : Fin 3) : (m.list ++ [j.succ]).Perm (m.bump j).list := by
  rw [List.perm_iff_count]
  intro i
  fin_cases j <;> simp [list, bump, A, B, C, List.replicate_succ, List.count_cons]
  all_goals omega

lemma perm_of_counts {l : List I} (h : 0 ∉ l) (ha : m.a = l.count 1)
    (hb : m.b = l.count 2) (hc : m.c = l.count 3) : l.Perm m.list := by
  rw [List.perm_iff_count]
  intro i
  fin_cases i <;> simp [list, List.count_replicate, ha, hb, hc]
  exact List.count_eq_zero.mpr h

lemma exists_perm {l : List I} (h : 0 ∉ l) : ∃ m : Row, l.Perm m.list :=
  ⟨⟨_, _, _⟩, perm_of_counts _ h rfl rfl rfl⟩

end Row

/-- Straightening map from aligned to Eulerian points, and inverse. -/
structure Axis (P : ℝ) where
  map : X → X
  back : X → X
  cd : ContDiff ℝ ∞ map
  back_cd : ContDiff ℝ ∞ back
  left (x) : back (map x) = x
  right (x) : map (back x) = x
  echo (x) : map (x + tx P 0) = map x + tx P 0

variable {P : ℝ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Axis

variable (r : Axis P)

def ray (t : ℝ) := r.map (tx t 0)

def jet (v : X → E) (m : Row) (t : ℝ) : E :=
  pds m.list (v ∘ r.map) (tx t 0)

def Soft (v : X → E) : Prop := ∀ t, ContDiffAt ℝ ∞ v (r.ray t)

/-- Vanishing to order d (spatial jets strictly below d zero). -/
def Dark (v : X → E) (d : ℕ) : Prop :=
  ∀ m : Row, m.deg < d → ∀ t, r.jet v m t = 0

/-- Inverse Jacobian. -/
def W (y : X) := jacmat r.back (r.map y)

lemma ray_cd : ContDiff ℝ ∞ r.ray :=
  r.cd.comp (contDiff_id.tx contDiff_const)

lemma ray_echo (t) : r.ray (t + P) = r.ray t + tx P 0 := by
  simp [ray, ← r.echo, ← tx_add]

lemma back_echo (x) : r.back (x + tx P 0) = r.back x + tx P 0 := by
  nth_rw 1 [← r.right x]
  rw [← r.echo, r.left]

lemma W_cd : ContDiff ℝ ∞ r.W :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (r.back_cd.contDiffAt.jacmat le_rfl).comp _ r.cd.contDiffAt

lemma W_mul (x) : r.W x * jacmat r.map x = 1 := by
  unfold W
  rw [← jacmat_comp (r.back_cd.differentiable (by decide) _)
    (r.cd.differentiable (by decide) x), show r.back ∘ r.map = id from funext r.left,
    jacmat_id]

lemma W_eq_inv (x) : r.W x = (jacmat r.map x)⁻¹ :=
  (Matrix.inv_eq_left_inv (r.W_mul x)).symm

variable {r} {v w : X → E} {m : Row} {t : ℝ} {d : ℕ}

lemma Soft.pull (hv : r.Soft v) (t) : ContDiffAt ℝ ∞ (v ∘ r.map) (tx t 0) :=
  (hv t).comp (tx t 0) r.cd.contDiffAt

lemma cast_le {n : ℕ} : (n : ℕ∞ω) ≤ ∞ :=
  by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

lemma Soft.pull' (hv : r.Soft v) {n : ℕ} : ContDiffAt ℝ n (v ∘ r.map) (tx t 0) :=
  (hv.pull t).of_le cast_le

lemma Soft.sub (hv : r.Soft v) (hw : r.Soft w) : r.Soft (v - w) :=
  fun _ => (hv _).sub (hw _)

lemma Soft.pd (hv : r.Soft v) (i) : r.Soft (SmoothBranching.pd i v) :=
  fun _ => (hv _).pd i le_rfl

lemma inf_plus {n : ℕ} : (∞ : ℕ∞ω) + n ≤ ∞ :=
  by exact_mod_cast (le_top : (⊤ : ℕ∞) + n ≤ ⊤)

lemma Soft.jet_cd (hv : r.Soft v) (m) : ContDiff ℝ ∞ (r.jet v m) :=
  contDiff_iff_contDiffAt.mpr fun t =>
    (((hv.pull t).pds _ inf_plus).comp t (contDiffAt_id.tx contDiffAt_const))

lemma jet_sub (hv : r.Soft v) (hw : r.Soft w) :
    r.jet (v-w) m t = r.jet v m t - r.jet w m t :=
  pds_sub hv.pull' hw.pull'

lemma jet_add (hv : r.Soft v) (hw : r.Soft w) :
    r.jet (v+w) m t = r.jet v m t + r.jet w m t :=
  pds_add hv.pull' hw.pull'

lemma jet_smul (c : ℝ) :
    r.jet (c • v) m t = c • r.jet v m t :=
  pds_fun_const_smul c

lemma jet_zero : r.jet (0 : X → E) m t = 0 := by
  simpa using (jet_smul (v := (0 : X → E)) (r := r) (m := m) (t := t) 0)

lemma jet_clm (L : E →L[ℝ] F) (hv : r.Soft v) :
    r.jet (fun x => L (v x)) m t = L (r.jet v m t) :=
  pds_clm_comp L hv.pull'

/-! ## Vanishing and principal coefficients -/

private lemma time_zero (hv : r.Soft v) {l : List I}
    (hl : ∀ t : ℝ, pds l (v ∘ r.map) (tx t 0) = 0) :
    pds (0 :: l) (v ∘ r.map) (tx t 0) = 0 := by
  rw [pds_cons]
  apply (hasDerivAt_tx_left (((hv.pull t).pds _ inf_plus).differentiableAt (by decide))).unique
  rw [funext hl]
  exact hasDerivAt_const _ _

lemma Dark.pds_zero (hz : r.Dark v d) (hv : r.Soft v) (l : List I) (hl : l.length < d) :
    pds l (v ∘ r.map) (tx t 0) = 0 := by
  induction n : l.length using Nat.strong_induction_on generalizing l t with
  | h n ih =>
    by_cases h : 0 ∈ l
    · have hp := List.perm_cons_erase h
      rw [pds_perm hp hv.pull']
      apply time_zero hv
      have := hp.length_eq
      rw [List.length_cons] at this
      intro t'
      exact ih _ (by omega) _ (by omega) rfl
    · obtain ⟨m, hp⟩ := Row.exists_perm h
      rw [pds_perm hp hv.pull']
      exact hz m (by simpa [hp.length_eq, Row.length_list] using hl) _

private lemma ev_diff {n : ℕ} {v : V n → E} {x : V n} (hv : ContDiffAt ℝ ∞ v x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y :=
  ((hv.of_le (show (1 : ℕ∞ω) ≤ ∞ by decide)).eventually (by decide)).mono
    (fun _ h => h.differentiableAt (by decide))

/-- Only the leading term remains when the input vanishes to order. -/
lemma pds_lead {x : X} {L : X → E →L[ℝ] F} (hv : ContDiffAt ℝ ∞ v x)
    (hL : ContDiffAt ℝ ∞ L x) (l : List I)
    (hz : ∀ k : List I, k.length < l.length → pds k v x = 0) :
    pds l (fun y => L y (v y)) x = L x (pds l v x) := by
  induction l using List.reverseRecOn generalizing v L with
  | nil => rfl
  | append_singleton l i ih =>
    have dL := hL.pd i (show ∞ + 1 ≤ (∞ : ℕ∞ω) from le_rfl)
    have dv := hv.pd i (show ∞ + 1 ≤ (∞ : ℕ∞ω) from le_rfl)
    have h : pd i (fun y => L y (v y)) =ᶠ[𝓝 x]
        fun y => pd i L y (v y) + L y (pd i v y) := by
      filter_upwards [ev_diff hL, ev_diff hv] with y h g
      exact pd_clm_apply h g
    rw [pds_append, pds_append, pds_cons, pds_cons, pds_nil, pds_nil, h.pds_eq,
      pds_fun_add ((dL.clm_apply hv).of_le cast_le) ((hL.clm_apply dv).of_le cast_le),
      ih hv dL, ih dv hL, hz _ (by simp), map_zero, zero_add]
    · intro k hk
      simpa only [pds_append, pds_cons, pds_nil] using hz (k ++ [i]) (by simpa)
    · intro k hk
      exact hz k (by simp; omega)

lemma Dark.jet_lead (hz : r.Dark v d) (hv : r.Soft v)
    {L : X → E →L[ℝ] F} (hL : r.Soft L) (hm : m.deg ≤ d) :
    r.jet (fun x => L x (v x)) m t = L (r.ray t) (r.jet v m t) :=
  pds_lead (hv.pull _) (hL.pull _) _ (fun k hk => hz.pds_zero hv _ <|
    lt_of_lt_of_le hk (by rwa [Row.length_list]))

lemma Dark.clm (hz : r.Dark v d) (hv : r.Soft v)
    {L : X → E →L[ℝ] F} (hL : r.Soft L) :
    r.Dark (fun x => L x (v x)) d := by
  intro m hm t
  rw [hz.jet_lead hv hL hm.le, hz m hm, map_zero]

private lemma pull_pd (hv : r.Soft v) (i : I) :
    pd i v ∘ r.map =ᶠ[𝓝 (tx t 0)]
      (fun y => ∑ j, r.W y j i • pd j (v ∘ r.map) y) := by
  filter_upwards [ev_diff (hv.pull t)] with y hy
  have h : DifferentiableAt ℝ (v ∘ r.map) (r.back (r.map y)) := by rwa [r.left]
  have h' : (v ∘ r.map) ∘ r.back = v :=
    funext fun _ => congrArg v (r.right _)
  simpa only [Function.comp_apply, W, jacmat_apply, h', r.left, fderiv_apply_eq_sum_pd] using
    pd_comp (i := i) h (r.back_cd.differentiable (by decide) _)

lemma Dark.jet_pd (hz : r.Dark v d) (hv : r.Soft v) (hm : m.deg < d) (i : I) :
    r.jet (pd i v) m t =
      ∑ j : Fin 3, r.W (tx t 0) j.succ i • r.jet v (m.bump j) t := by
  let g := v ∘ r.map
  have hg j : ContDiffAt ℝ ∞ (pd j g) (tx t 0) := (hv.pull _).pd j le_rfl
  have hW j : ContDiffAt ℝ ∞ (fun y => r.W y j i) (tx t 0) :=
    ((entryL j i).contDiff.comp r.W_cd).contDiffAt
  calc
    _ = ∑ j : I, r.W (tx t 0) j i • pds (m.list ++ [j]) g (tx t 0) := by
      rw [jet, (pull_pd hv i).pds_eq, pds_fun_sum (φ := fun j y => r.W y j i • pd j g y)
        (fun j _ =>
        ((hW j).smul (hg j)).of_le cast_le)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pds_append, pds_cons, pds_nil]
      refine pds_lead (hg j) ((ContinuousLinearMap.lsmul ℝ ℝ).contDiff.contDiffAt.comp _ (hW j)) _ ?_
      intro k hk
      rw [Row.length_list] at hk
      simpa only [pds_append, pds_cons, pds_nil] using
        hz.pds_zero (t := t) hv (k ++ [j]) (by simpa using lt_of_le_of_lt hk hm)
    _ = _ := by
      have ht : pds (m.list ++ [0]) g (tx t 0) = 0 :=
        (pds_perm List.perm_append_comm hv.pull').trans (time_zero hv (hz m hm))
      rw [Fin.sum_univ_succ, ht, smul_zero, zero_add]
      exact Finset.sum_congr rfl fun j _ =>
        congrArg _ (pds_perm (m.perm_bump j) hv.pull')

lemma Dark.pd_dark (hz : r.Dark v d) (hv : r.Soft v) (i : I) :
    r.Dark (pd i v) (d-1) := by
  intro m hm t
  rw [hz.jet_pd hv (by omega)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hz _ (by rw [Row.deg_bump]; omega), smul_zero]

lemma Dark.euler (hz : r.Dark v d) (hv : r.Soft v) (l : List I) (hl : l.length < d) :
    pds l v (r.ray t) = 0 := by
  induction l using List.reverseRecOn generalizing v d with
  | nil => exact hz ⟨0,0,0⟩ hl t
  | append_singleton l i ih =>
    rw [pds_append, pds_cons, pds_nil]
    simp only [List.length_append, List.length_singleton] at hl
    exact ih (hz.pd_dark hv _) (hv.pd _) (by omega)

lemma jet_zero_iff (hv : r.Soft v) :
    (∀ m t, r.jet v m t = 0) ↔ (∀ t n, iteratedFDeriv ℝ n v (r.ray t) = 0) := by
  constructor
  · intro h t n
    have hz : r.Dark v (n+1) := fun m _ => h m
    refine ContinuousMultilinearMap.ext fun w => ?_
    rw [iteratedFDeriv_apply_eq_sum_pds ((hv _).of_le cast_le)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hz.euler hv _ (by simp), smul_zero]
  · intro h m t
    have e : ftaylorSeries ℝ v (r.map (tx t 0)) =
        ftaylorSeries ℝ (0 : X → E) (r.map (tx t 0)) :=
      funext fun n => (h t n).trans (congrFun iteratedFDeriv_zero _).symm
    rw [jet, pds_eq_iteratedFDeriv hv.pull',
      iteratedFDeriv_comp (x := tx t 0) (hv t) r.cd.contDiffAt cast_le, e,
      ← iteratedFDeriv_comp (g := (0 : X → E)) contDiffAt_const r.cd.contDiffAt cast_le,
      show (0 : X → E) ∘ r.map = 0 from rfl, iteratedFDeriv_zero]
    rfl

/-! ## Jet bundles -/

open SmoothBranching.WJ ContinuousLinearMap

lemma Soft.one (hv : r.Soft v) : r.Soft (j1 v) :=
  fun _ => j1_cd (hv _) le_rfl

lemma Soft.two (hv : r.Soft v) : r.Soft (j2 v) :=
  fun _ => j2_cd (hv _) le_rfl

lemma jet_one (hv : r.Soft v) : r.jet (j1 v) m t =
    (r.jet v m t, fun i => r.jet (pd i v) m t) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · exact (jet_clm (fst ℝ _ _) hv.one).symm
  · exact (jet_clm ((ContinuousLinearMap.proj i).comp (snd ℝ _ _)) hv.one).symm

lemma Dark.one (hz : r.Dark v d) (hv : r.Soft v) : r.Dark (j1 v) (d-1) := by
  intro m hm t
  rw [jet_one hv, hz m (by omega)]
  exact Prod.ext rfl (funext fun i => hz.pd_dark hv i m hm t)

lemma jet_two (hv : r.Soft v) : r.jet (j2 v) m t =
    (r.jet (j1 v) m t, fun i j => r.jet (pd i (pd j v)) m t) := by
  refine Prod.ext ?_ (funext fun i => funext fun j => ?_)
  · exact (jet_clm (fst ℝ _ _) hv.two).symm
  · let lj : (I → E) →L[ℝ] E := ContinuousLinearMap.proj j
    let li : Hess E →L[ℝ] (I → E) := ContinuousLinearMap.proj i
    exact (jet_clm (lj.comp (li.comp (snd ℝ _ _))) hv.two).symm

lemma Dark.two (hz : r.Dark v d) (hv : r.Soft v) : r.Dark (j2 v) (d-2) := by
  intro m hm t
  rw [jet_two hv]
  exact Prod.ext (hz.one hv m (by omega) t) (funext fun i => funext fun j =>
    (hz.pd_dark hv j).pd_dark (hv.pd j) i m (by omega) t)

private lemma flip {S T : Type} [Fintype S] [Fintype T] {M : Type*} [AddCommMonoid M]
    (f : S → S → T → T → M) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  let g (i : S × S) (k : T × T) := f i.1 i.2 k.1 k.2
  have h : ∑ i, ∑ k, g i k = ∑ k, ∑ i, g i k := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

private lemma box_pull (A U : Mat 4 4) (s : Fin 3 → Fin 3 → E) :
    boxJet A (fun i j => ∑ k : Fin 3, U k.succ i •
      (∑ l : Fin 3, U l.succ j • s k l)) =
      ∑ k : Fin 3, ∑ l : Fin 3, (U * A * Uᵀ) k.succ l.succ • s k l := by
  rw [mul_assoc]
  simp only [boxJet, Finset.smul_sum, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_smul, mul_smul]
  rw [flip]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  exact smul_comm _ _ _

lemma Dark.jet_hess (hz : r.Dark v d) (hv : r.Soft v) (hm : m.deg+2 ≤ d) (i j) :
    r.jet (pd i (pd j v)) m t =
    ∑ k : Fin 3, r.W (tx t 0) k.succ i •
      (∑ l : Fin 3, r.W (tx t 0) l.succ j • r.jet v ((m.bump k).bump l) t) := by
  rw [(hz.pd_dark hv j).jet_pd (hv.pd j) (by omega)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hz.jet_pd hv (by rw [Row.deg_bump]; omega)]

def AxisQ (r : Axis P) (a : Mat 4 4) (t : ℝ) :=
  let U := r.W (tx t 0)
  U * a * Uᵀ

lemma Dark.wave {S : Type*} [Fintype S]
    {w : X → S → ℝ} (hz : r.Dark w d) (hw : r.Soft w)
    (hm : m.deg+2 ≤ d) {lc : X → LC S ℝ} (hc : r.Soft lc) :
    r.jet (fun x => (lc x).resid (j2 w x)) m t =
      -∑ k : Fin 3, ∑ l : Fin 3,
        r.AxisQ (lc (r.ray t)).a t k.succ l.succ • r.jet w ((m.bump k).bump l) t := by
  let L x := LC.residL S ℝ (lc x)
  have hL : r.Soft L := fun _ => (LC.residL S ℝ).contDiff.contDiffAt.comp _ (hc _)
  change r.jet (fun x => L x (j2 w x)) m t = _
  rw [(hz.two hw).jet_lead hw.two hL (by omega), jet_two hw, hz.one hw m (by omega)]
  have h0 : (lc (r.ray t)).lower 0 = 0 := by simp [LC.lower]
  simp only [L, LC.residL_apply, LC.resid, h0, add_zero, hz.jet_hess hw hm]
  exact congrArg Neg.neg (box_pull _ _ (fun k l => r.jet w ((m.bump k).bump l) t))

/-! ## Angular profiles and shifting -/

lemma pds_tx {n : ℕ} {f : V (n+1) → E} {x : V n}
    (hf : ContDiffAt ℝ ∞ f (tx t x)) (l : List (Fin n)) :
    pds l (fun y => f (tx t y)) x = pds (l.map Fin.succ) f (tx t x) := by
  induction l using List.reverseRecOn generalizing f with
  | nil => rfl
  | append_singleton l i ih =>
    have e : pd i (fun y => f (tx t y)) =ᶠ[𝓝 x] fun y => pd i.succ f (tx t y) := by
      have h : Continuous (tx t : V n → _) := continuous_const.tx continuous_id
      exact ((h.tendsto x).eventually (ev_diff hf)).mono fun _ hy => pd_tx_right hy i
    simp only [List.map_append, List.map_cons, List.map_nil, pds_append, pds_cons, pds_nil]
    rw [e.pds_eq, ih (hf.pd i.succ le_rfl)]

end Axis

def Row.angle (s : Multiset (Fin 2)) : Row := ⟨0, s.count 0, s.count 1⟩

lemma Row.angle_perm (s : Multiset (Fin 2)) :
    ((s.toList.map Fin.succ).map Fin.succ).Perm (Row.angle s).list := by
  have h (i : Fin 2) : s.toList.count i = s.count i := by
    simpa using (Multiset.coe_count i s.toList).symm
  apply Row.perm_of_counts
  · simp
  · symm
    apply List.count_eq_zero.mpr
    rw [List.map_map, List.mem_map]
    rintro ⟨i, -, h⟩
    revert h
    fin_cases i <;> decide
  · rw [List.map_map]
    simpa [angle, h] using (s.toList.count_map_of_injective
      (Fin.succ ∘ Fin.succ) (Fin.succ_injective _ |>.comp (Fin.succ_injective _)) 0).symm
  · rw [List.map_map]
    simpa [angle, h] using (s.toList.count_map_of_injective
      (Fin.succ ∘ Fin.succ) (Fin.succ_injective _ |>.comp (Fin.succ_injective _)) 1).symm

lemma Row.deg_angle (s : Multiset (Fin 2)) : (Row.angle s).deg = s.card := by
  simpa [Row.length_list] using (Row.angle_perm s).length_eq.symm

namespace Axis

variable {r : Axis P} {v w : X → E} {m : Row} {t : ℝ} {d : ℕ}

/-- Angular metric tests can also contract by a smooth matrix. -/
lemma Dark.angle (hz : r.Dark v d) (hv : r.Soft v) {L : X → E →L[ℝ] F}
    (hL : ContDiffAt ℝ ∞ L (tx t 0)) {s : Multiset (Fin 2)} (hs : s.card ≤ d) :
    Taylor.coeff (fun θ => L (tx t (tx 0 θ)) (v (r.map (tx t (tx 0 θ))))) s =
      L (tx t 0) (r.jet v (Row.angle s) t) := by
  let f y := L y (v (r.map y))
  have hf : ContDiffAt ℝ ∞ f (tx t 0) := hL.clm_apply (hv.pull _)
  have hg : ContDiffAt ℝ ∞ (fun y => f (tx t y)) (tx 0 0) := by
    rw [tx_zero_zero]
    exact hf.comp _ (contDiffAt_const.tx contDiffAt_id)
  change pds s.toList (fun θ => f (tx t (tx 0 θ))) 0 = _
  rw [pds_tx hg, tx_zero_zero, pds_tx hf, pds_perm (Row.angle_perm s) (hf.of_le cast_le)]
  exact pds_lead (hv.pull _) hL _ (fun _ h =>
    hz.pds_zero hv _ (lt_of_lt_of_le h (by rwa [Row.length_list, Row.deg_angle])))

lemma jet_echo (h : ∀ᶠ x in 𝓝 (r.ray t), v (x + tx P 0) = w x) :
    r.jet v m (t + P) = r.jet w m t := by
  have e : (fun y => (v ∘ r.map) (tx P 0 + y)) =ᶠ[𝓝 (tx t 0)] w ∘ r.map :=
    ((r.cd.continuous.tendsto (tx t 0)).eventually h).mono fun y hy => by
      simpa only [Function.comp_apply, add_comm (tx P 0) y, r.echo] using hy
  rw [jet, jet, ← e.pds_eq, Taylor.pds_translate]
  simp only [add_comm (tx P 0) (tx t 0), ← tx_add, add_zero]

end Axis

/-! ## Pivot order

At each total degree, order first by longitudinal exponent a, then
*outward* in angular exponents b,c starting with the two central coefficients
b=k and b=k+1. If the degree is too small to reach those, start instead with
the nearest end, c=0 and c=1. These angular seeds are called pivots.

A nonpivot row is used to solve one equation on wave coefficients. Pivots at
positive longitudinal exponent are used to enforce one equation on constraint
coefficients. All remaining rows can be prescribed. We organize this as a
triangular solve on smooth jets (`pivot_solve`).
-/

namespace Row

def gap (k : ℕ) (m : Row) := (k - m.b) + (m.b - (k+1))

def Before (k : ℕ) : Row → Row → Prop :=
  InvImage (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) fun m => (m.deg, m.a, m.gap k)

lemma wf (k) : WellFounded (Before k) :=
  InvImage.wf _ (wellFounded_lt.prod_lex (wellFounded_lt.prod_lex wellFounded_lt))

variable {m n : Row} {k : ℕ}

lemma Before.degree (hd : m.deg < n.deg) : Before k m n :=
  .left _ _ hd

lemma Before.longitudinal (hd : m.deg = n.deg) (ha : m.a < n.a) : Before k m n := by
  simp only [Before, InvImage, hd]
  exact .right _ (.left _ _ ha)

lemma Before.angular (hd : m.deg = n.deg) (ha : m.a = n.a)
    (hg : m.gap k < n.gap k) : Before k m n := by
  simp only [Before, InvImage, hd, ha]
  exact .right _ (.right _ hg)

lemma Before.le (h : Before k m n) : m.deg ≤ n.deg := by
  rcases Prod.lex_iff.mp h with h | h
  · exact h.le
  · exact h.1.le

/-- Axis of elimination (1 or 2 among spatial indices) at a given wave equation. -/
def axis (k : ℕ) (n : Row) : Fin 3 := if k ≤ n.b then 1 else 2

lemma axis_ne (n : Row) (k) : n.axis k ≠ 0 := by
  unfold axis; split <;> decide

/-- Index solving for wave coefficient n. -/
def raise (k : ℕ) (n : Row) : Row := (n.bump (n.axis k)).bump (n.axis k)

def Pivot (k : ℕ) (m : Row) : Prop := m.b < k+2 ∧ (k ≤ m.b ∨ m.c < 2)

lemma deg_raise : (n.raise k).deg = n.deg+2 := by rw [raise, deg_bump, deg_bump]

lemma raise_eq : n.raise k = if k ≤ n.b then n.B.B else n.C.C := by
  unfold raise axis
  split <;> rfl

lemma not_pivot (n : Row) (k) : ¬ Pivot k (n.raise k) := by
  rw [raise_eq]
  split <;> simp only [Pivot, B, C] <;> omega

lemma raise_inj : Function.Injective (raise k) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩
  simp only [raise_eq]
  split <;> split <;> simp [B, C] <;> omega

lemma cases_pivot (m : Row) (k) : Pivot k m ∨ ∃ n, m = raise k n := by
  rcases m with ⟨a,b,c⟩
  by_cases hk : k+2 ≤ b
  · right
    refine ⟨⟨a,b-2,c⟩, ?_⟩
    rw [raise_eq, ite_eq_left (by simp; omega)]
    simp [B]; omega
  by_cases h : k ≤ b ∨ c < 2
  · exact .inl ⟨lt_of_not_ge hk, h⟩
  right
  refine ⟨⟨a,b,c-2⟩, ?_⟩
  rw [raise_eq, ite_eq_right (by simp; omega)]
  simp [C]; omega

lemma cases_A (m : Row) : m.a = 0 ∨ ∃ n, m = A n := by
  rcases m with ⟨_ | a,b,c⟩
  · exact .inl rfl
  · exact .inr ⟨⟨a,b,c⟩, rfl⟩

lemma A_inj : Function.Injective A := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩
  simp [A]

lemma a_ne (m : Row) : m.A.a ≠ 0 := Nat.succ_ne_zero _

lemma bump_before_A (n : Row) {j : Fin 3} (hj : j ≠ 0) :
    Before k (n.bump j) n.A := by
  apply Before.longitudinal (by rw [deg_bump, deg_A])
  fin_cases j
  · exact (hj rfl).elim
  all_goals exact Nat.lt_succ_self _

lemma off_axis (n : Row) {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0)
    (h : ¬ (i = n.axis k ∧ j = n.axis k)) :
    Before k ((n.bump i).bump j) (n.raise k) := by
  apply Before.angular (by rw [deg_bump, deg_bump, deg_raise])
  · have e (m : Row) (l : Fin 3) (ne : l ≠ 0) : (m.bump l).a = m.a := by
      fin_cases l <;> first | rfl | exact (ne rfl).elim
    rw [raise, e _ _ hj, e _ _ hi, e _ _ (axis_ne _ _), e _ _ (axis_ne _ _)]
  · have e (m : Row) (l : Fin 3) : (m.bump l).b = m.b + (if l = 1 then 1 else 0) := by
      fin_cases l <;> rfl
    simp only [gap, raise, e, axis] at h ⊢
    by_cases hp : k ≤ n.b <;> simp [hp] at h ⊢
    all_goals split_ifs <;> omega

end Row

section Triangular

variable {U Y : Type*} [Zero U] [Zero Y]

/-- One step in the triangular solve. With earlier rows already given,
we can prescribe a coefficient so that the target is met regardless of
later choices. -/
def CanSet (k : ℕ) (jet : U → Row → Y) (smooth : U → Prop) (good : Y → Prop)
    (n : Row) (target : U → Prop) : Prop :=
  ∀ u, smooth u → jet u n = 0 → ∃ y, good y ∧ (target u → y = 0) ∧
    ∀ v, smooth v → (∀ i, Row.Before k i n → jet v i = jet u i) → jet v n = y →
      target v

/-- Order-by-order solve, preserving a block of zero coefficients through
low orders if desired. -/
private theorem triangular (k D : ℕ) (jet : U → Row → Y)
    (smooth : U → Prop) (good : Y → Prop)
    (realize : ∀ f, (∀ i, good (f i)) → ∃ u, smooth u ∧ jet u = f)
    (sm : smooth 0) (base : ∀ i, jet 0 i = 0) (z : good 0)
    (target : Row → U → Prop)
    (step : ∀ i, CanSet k jet smooth good i (target i))
    (cut : ∀ i, i.deg < D → target i 0) :
    ∃ u, smooth u ∧ (∀ i : Row, i.deg < D → jet u i = 0) ∧ ∀ i, target i u := by
  classical
  let Slot (i : Row) := {y : Y // good y ∧ (i.deg < D → y = 0)}
  have next (i : Row) (prev : ∀ j, Row.Before k j i → Slot j) :
      ∃ y : Slot i, ∀ v, smooth v →
        (∀ j e, jet v j = (prev j e).1) → jet v i = y.1 → target i v := by
    by_cases low : i.deg < D
    · obtain ⟨y, g, e, t⟩ := step i 0 sm (base i)
      exact ⟨⟨y, g, fun _ => e (cut i low)⟩, fun v hv eq =>
        t v hv (fun j p => (eq j p).trans <|
          ((prev j p).2.2 (p.le.trans_lt low)).trans (base j).symm)⟩
    · let f (j) := if e : Row.Before k j i then (prev j e).1 else 0
      have g j : good (f j) := by
        unfold f
        split
        · exact (prev _ _).2.1
        · exact z
      obtain ⟨u, hu, eq⟩ := realize f g
      have he : ¬Row.Before k i i := fun e => (Row.wf k).asymmetric _ _ e e
      obtain ⟨y, gy, -, t⟩ := step i u hu (by rw [eq]; exact dite_eq_right he)
      refine ⟨⟨y, gy, fun h => (low h).elim⟩, fun v hv ep => t v hv (fun j p => ?_)⟩
      rw [eq]
      exact (ep j p).trans (by simp [f, p])
  choose y hy using next
  let tab := (Row.wf k).fix (C := Slot) y
  obtain ⟨u, hu, e⟩ := realize _ (fun i => (tab i).2.1)
  refine ⟨u, hu, (by rw [e]; exact fun i => (tab i).2.2), fun i => ?_⟩
  apply hy i (fun j _ => tab j) u hu (fun j _ => congrFun e j)
  exact (congrFun e i).trans (congrArg Subtype.val ((Row.wf k).fix_eq (C := Slot) y i))

theorem pivot_solve (k D : ℕ) (jet : U → Row → Y)
    (smooth : U → Prop) (good : Y → Prop)
    (realize : ∀ f, (∀ i, good (f i)) → ∃ u, smooth u ∧ jet u = f)
    (sm : smooth 0) (base : ∀ i, jet 0 i = 0) (z : good 0)
    (w c : Row → U → Prop) (hom : 0 < D → ∀ i, w i 0 ∧ c i 0)
    (sw : ∀ i : Row, CanSet k jet smooth good (i.raise k) (w i))
    (sc : ∀ i : Row, CanSet k jet smooth good i.A (c i))
    (seed : Row → Y) (gs : ∀ i, good (seed i)) :
    ∃ u, smooth u ∧ (∀ i : Row, i.deg < D → jet u i = 0) ∧
      (∀ i, w i u) ∧ (∀ i : Row, i.Pivot k → c i u) ∧
      (∀ i : Row, i.Pivot k → i.a = 0 → i.deg = D → jet u i = seed i) := by
  let t (m : Row) (u : U) :=
    (∀ i : Row, i.raise k = m → w i u) ∧
    (m.Pivot k → ∀ i : Row, i.A = m → c i u) ∧
    (m.Pivot k → m.a = 0 → jet u m = if m.deg = D then seed m else 0)
  have step m : CanSet k jet smooth good m (t m) := by
    rcases m.cases_pivot k with p | ⟨i, rfl⟩
    · have nr (j : Row) : j.raise k ≠ m := fun e => j.not_pivot k (e ▸ p)
      rcases m.cases_A with h|⟨i, rfl⟩
      · have na (j : Row) : j.A ≠ m := fun e => j.a_ne (e ▸ h)
        intro u _ eu
        refine ⟨if m.deg = D then seed m else 0, ?_, fun g => (g.2.2 p h).symm.trans eu,
          fun _ _ _ eq => ⟨fun j e => (nr j e).elim, fun _ j e => (na j e).elim,
            fun _ _ => eq⟩⟩
        split
        · exact gs _
        · exact z
      · have e : t i.A = c i := by funext; simp [t, nr, p, Row.A_inj.eq_iff, Row.a_ne]
        rw [e]
        exact sc i
    · have e : t (i.raise k) = w i := by funext; simp [t, Row.not_pivot, Row.raise_inj.eq_iff]
      rw [e]
      exact sw i
  have cut (m : Row) (h : m.deg < D) : t m 0 :=
    let h₀ := hom (by omega)
    ⟨fun i _ => (h₀ i).1, fun _ i _ => (h₀ i).2, fun _ _ => by rw [ite_eq_right h.ne, base]⟩
  obtain ⟨u, g, low, hu⟩ := triangular k D jet smooth good realize sm base z t step cut
  exact ⟨u, g, low, fun i => (hu _).1 i rfl,
    fun i p => (hu i.A).2.1 p i rfl, fun i p a e => ((hu i).2.2 p a).trans (ite_eq_left e)⟩

end Triangular

namespace Axis

open SmoothBranching.WJ

/-- Rows preceding m are zero. -/
def Prior (r : Axis P) (k : ℕ) (m : Row) (v : X → E) : Prop :=
  ∀ i, Row.Before k i m → ∀ t, r.jet v i t = 0

variable {r : Axis P} {k : ℕ} {m : Row} {v : X → E} {t : ℝ}

lemma Prior.dark (h : r.Prior k m v) : r.Dark v m.deg :=
  fun i d => h i (.degree d)

/-- Constraint step uses just the longitudinal symbol. -/
lemma Prior.one (h : r.Prior k m.A v) (hv : r.Soft v) :
    r.jet (j1 v) m t =
      (0, fun i => r.W (tx t 0) 1 i • r.jet v m.A t) := by
  have hd : m.deg < m.A.deg := by simp [Row.deg_A]
  rw [jet_one hv, h.dark m hd]
  refine Prod.ext rfl (funext fun i => ?_)
  dsimp only
  rw [h.dark.jet_pd hv hd, Finset.sum_eq_single (0 : Fin 3)]
  · rfl
  · intro j _ hj
    rw [h _ (m.bump_before_A hj), smul_zero]
  · simp

/-- Degenerate wave symbol on the normal bundle, involving just the two
angular directions. We only use nonvanishing of both diagonal coefficients. -/
structure Angular (Q : Mat 4 4) : Prop where
  left (j : Fin 3) : Q 1 j.succ = 0
  right (i : Fin 3) : Q i.succ 1 = 0
  ne (i : Fin 3) (hi : i ≠ 0) : Q i.succ i.succ ≠ 0

variable {S : Type*} [Fintype S] {w : X → S → ℝ} {lc : X → LC S ℝ}

lemma Prior.wave (h : r.Prior k (m.raise k) w) (hw : r.Soft w) (hc : r.Soft lc)
    {Q : Mat 4 4} (eq : r.AxisQ (lc (r.ray t)).a t = Q) (ha : Angular Q) :
    r.jet (fun x => (lc x).resid (j2 w x)) m t =
      -(Q (m.axis k).succ (m.axis k).succ • r.jet w (m.raise k) t) := by
  have vanish (i j : Fin 3) (hij : ¬ (i = m.axis k ∧ j = m.axis k)) :
      Q i.succ j.succ • r.jet w ((m.bump i).bump j) t = 0 := by
    by_cases hi : i = 0
    · subst i
      rw [Fin.succ_zero_eq_one, ha.left, zero_smul]
    by_cases hj : j = 0
    · subst j
      rw [Fin.succ_zero_eq_one, ha.right, zero_smul]
    rw [h _ (m.off_axis hi hj hij), smul_zero]
  rw [h.dark.wave hw (by rw [Row.deg_raise]) hc, eq,
    Finset.sum_eq_single_of_mem (m.axis k) (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem (m.axis k) (Finset.mem_univ _)]
  · rfl
  · exact fun j _ hj => vanish _ _ fun hij => hj hij.2
  · exact fun i _ hi => Finset.sum_eq_zero fun _ _ => vanish _ _ fun hij => hi hij.1

/-- For a homogeneous wave, vanishing on pivot rows implies vanishing on all rows. -/
lemma wave_unique (k : ℕ) (hw : r.Soft w) (hc : r.Soft lc)
    (ha : ∀ t, Angular (r.AxisQ (lc (r.ray t)).a t))
    (he : ∀ m t, r.jet (fun x => (lc x).resid (j2 w x)) m t = 0)
    (hz : ∀ m : Row, m.Pivot k → ∀ t, r.jet w m t = 0) :
    ∀ m t, r.jet w m t = 0 := by
  intro m
  induction m using (Row.wf k).induction with
  | h m ih =>
    rcases m.cases_pivot k with p | ⟨n, rfl⟩
    · exact hz m p
    · intro t
      have h : r.Prior k (n.raise k) w := ih
      have e := he n t
      rw [h.wave hw hc rfl (ha t), neg_eq_zero, smul_eq_zero] at e
      exact e.resolve_left ((ha t).ne _ (n.axis_ne k))

end Axis

/-! ## Smooth twisted realization -/

private lemma on_line {q : ℝ → X} {i : I} (hq : ∀ s, HasDerivAt q (Pi.single i 1) s)
    {f : X → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) (s : ℝ) :
    iteratedDeriv n (fun x => f (q x)) s = pds (List.replicate n i) f (q s) := by
  induction n generalizing s with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    have h : DifferentiableAt ℝ (pds (List.replicate n i) f) (q s) :=
      (hf.contDiffAt.pds _ Axis.inf_plus).differentiableAt (by decide)
    rw [iteratedDeriv_succ, funext ih, List.replicate_succ, pds_cons]
    exact (h.hasFDerivAt.comp_hasDerivAt _ (hq s)).deriv

private lemma nested {f : X → E} (hf : ContDiff ℝ ∞ f) (m : Row) (t : ℝ) :
    iteratedDeriv m.a (fun a => iteratedDeriv m.b (fun b =>
      iteratedDeriv m.c (fun c => f ![t,a,b,c]) 0) 0) 0 =
    pds m.list f (tx t 0) := by
  have hc a b c : HasDerivAt (fun x => ![t,a,b,x]) (Pi.single 3 1) c := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> first | exact hasDerivAt_const _ _ | exact hasDerivAt_id _
  have hb a b : HasDerivAt (fun x => ![t,a,x,0]) (Pi.single 2 1) b := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> first | exact hasDerivAt_const _ _ | exact hasDerivAt_id _
  have ha a : HasDerivAt (fun x => ![t,x,0,0]) (Pi.single 1 1) a := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> first | exact hasDerivAt_const _ _ | exact hasDerivAt_id _
  simp_rw [on_line (hc _ _) hf]
  simp_rw [on_line (hb _) (hf.pds _ Axis.inf_plus)]
  rw [on_line ha ((hf.pds _ Axis.inf_plus).pds _ Axis.inf_plus), Row.list,
    pds_append, pds_append, show ![t,0,0,0] = tx t 0 from funext fun i => by fin_cases i <;> rfl]

private theorem realize_echo [CompleteSpace E] (r : Axis P) (A : E →L[ℝ] E)
    (f : Row → ℝ → E) (hf : ∀ m, ContDiff ℝ ∞ (f m))
    (hp : ∀ m t, f m (t + P) = A (f m t)) :
    ∃ v : X → E, ContDiff ℝ ∞ v ∧
      (∀ x, v (x + tx P 0) = A (v x)) ∧ ∀ m t, r.jet v m t = f m t := by
  obtain ⟨g, hg, jg, eg⟩ := SmoothBranching.Play.borel_axis3 (fun a b c => hf ⟨a,b,c⟩)
  let h (x : X) := g (((x 0, x 1), x 2), x 3)
  have hh : ContDiff ℝ ∞ h :=
    hg.comp ((((contDiff_apply ℝ ℝ _).prodMk (contDiff_apply ℝ ℝ _)).prodMk
      (contDiff_apply ℝ ℝ _)).prodMk (contDiff_apply ℝ ℝ _))
  refine ⟨h ∘ r.back, hh.comp r.back_cd, fun x => ?_, fun m t => ?_⟩
  · simp only [Function.comp_apply, r.back_echo, h, Pi.add_apply]
    let y := r.back x
    change g (((y 0 + P, y 1 + 0), y 2 + 0), y 3 + 0) = _
    rw [add_zero, add_zero, add_zero]
    exact (eg _ _ A (fun _ _ _ => (hp _ _).symm) _ _ _).symm
  · have e : (h ∘ r.back) ∘ r.map = h := funext fun x => congrArg h (r.left x)
    rw [Axis.jet, e, ← nested hh]
    exact jg t m.a m.b m.c

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Complexified through real probes, smooth and twisted. -/
structure Nice (p : D) (z : ℂ) (f : ℂ → D → E) : Prop where
  cd (b) : ContDiff ℝ ∞ (f b)
  add_probe (b c) : f (b+c) = f b + f c
  smul_probe (a : ℝ) (b) : f (a • b) = a • f b
  echo (b x) : f b (x+p) = f (b*z) x

variable {p : D} {z : ℂ}

namespace Nice

variable {f g : ℂ → D → E}

lemma zero : Nice p z (0 : ℂ → D → E) where
  cd _ := contDiff_const
  add_probe _ _ := (add_zero 0).symm
  smul_probe _ _ := (smul_zero _).symm
  echo _ _ := rfl

lemma sub (hf : Nice p z f) (hg : Nice p z g) : Nice p z (f-g) where
  cd b := (hf.cd b).sub (hg.cd b)
  add_probe b c := by simp only [Pi.sub_apply, hf.add_probe, hg.add_probe, add_sub_add_comm]
  smul_probe a b := by simp only [Pi.sub_apply, hf.smul_probe, hg.smul_probe, smul_sub]
  echo _ _ := by simp only [Pi.sub_apply, hf.echo, hg.echo]

lemma clm (hf : Nice p z f) {L : D → E →L[ℝ] F}
    (hL : ContDiff ℝ ∞ L) (hp : Function.Periodic L p) :
    Nice p z (fun b x => L x (f b x)) where
  cd b := hL.clm_apply (hf.cd b)
  add_probe b c := by rw [hf.add_probe]; exact funext fun x => map_add (L x) _ _
  smul_probe a b := by rw [hf.smul_probe]; exact funext fun x => map_smul (L x) _ _
  echo b x := by rw [hp, hf.echo]

end Nice

namespace Axis

def table (r : Axis P) (v : ℂ → X → E) (m : Row) (b : ℂ) (t : ℝ) :=
  r.jet (v b) m t

variable {r : Axis P} {v : ℂ → X → E}

lemma table_zero (m) : r.table (0 : ℂ → X → E) m = 0 :=
  funext fun _ => funext fun _ => jet_zero

lemma nice_table (hv : ∀ b, r.Soft (v b))
    (ha : ∀ b c, v (b+c) = v b + v c)
    (hs : ∀ (a : ℝ) b, v (a • b) = a • v b)
    (hp : ∀ m b t, r.jet (v b) m (t+P) = r.jet (v (b*z)) m t)
    (m) : Nice P z (r.table v m) where
  cd b := (hv b).jet_cd m
  add_probe b c := by funext; simp only [Pi.add_apply, table, ha, jet_add (hv b) (hv c)]
  smul_probe a b := by funext; simp only [Pi.smul_apply, table, hs, jet_smul]
  echo := hp m

theorem realize [CompleteSpace E] (r : Axis P)
    (f : Row → ℂ → ℝ → E) (hf : ∀ m, Nice P z (f m)) :
    ∃ v, Nice (tx P 0) z v ∧ r.table v = f := by
  let F (m : Row) (t : ℝ) : ℂ →L[ℝ] E := LinearMap.toContinuousLinearMap
    { toFun := fun b => f m b t
      map_add' := fun b c => congrFun ((hf m).add_probe b c) t
      map_smul' := fun a b => congrFun ((hf m).smul_probe a b) t }
  let M := LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ z)
  let A := (ContinuousLinearMap.compL ℝ ℂ ℂ E).flip M
  obtain ⟨w, hw, pw, jw⟩ := realize_echo r A F
    (fun m => contDiff_clm_apply_iff.mpr (hf m).cd)
    (fun m t => ContinuousLinearMap.ext fun b => (hf m).echo b t)
  refine ⟨fun b x => w x b, ⟨contDiff_clm_apply_iff.mp hw,
    fun b c => funext fun x => map_add (w x) b c,
    fun a b => funext fun x => map_smul (w x) a b,
    fun b x => DFunLike.congr_fun (pw x) b⟩, ?_⟩
  funext m b t
  let L := ContinuousLinearMap.apply ℝ E b
  exact (jet_clm L (show r.Soft w from fun _ => hw.contDiffAt)).trans (congrArg L (jw m t))

end Axis

end Normal
end

/-! ## Normal symbol of the linearized system -/

open SmoothBranching

open Branching.Cusp SmoothBranching.Cusp Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "H" => V 4 → Ten ℝ

open Ray.Normal

variable {θ : Turf} {i : Input θ} {P : ℝ}

namespace Model

variable (hi : Model i P)

include hi in
lemma frame_cd : ContDiff ℝ ∞ i.frame := hi.q.fst

def axis : Axis P where
  map := Frame.chart i.frame
  back := Frame.unchart i.frame
  cd := contDiff_iff_contDiffAt.mpr fun _ => Frame.cd_chart hi.frame_cd.contDiffAt
  back_cd := contDiff_iff_contDiffAt.mpr fun _ =>
    Frame.cd_unchart hi.frame_cd.contDiffAt (hi.aligned.good _).ok
  left _ := Frame.unchart_chart (hi.aligned.good _).ok
  right _ := Frame.chart_unchart (hi.aligned.good _).ok
  echo x := by
    have e : sp (x + tx P 0) = sp x := by ext; simp [sp]
    simp [Frame.chart, hi.aligned.periodic _, e, ← tx_add]

lemma ray (t) : hi.axis.ray t = i.tip t :=
  Frame.chart_tx i.frame t 0

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : X → E}

lemma soft (h : ContDiff ℝ ∞ v) : hi.axis.Soft v := fun _ => h.contDiffAt

lemma of_tip (h : ∀ t, ContDiffAt ℝ ∞ v (i.tip t)) : hi.axis.Soft v := by
  intro t; rw [ray]; exact h t

lemma flat_iff (h : hi.axis.Soft v) :
    Flat i v ↔ ∀ m t, hi.axis.jet v m t = 0 := by
  rw [Axis.jet_zero_iff h]
  simp only [ray]
  rfl

end

def U (t : ℝ) := hi.axis.W (tx t 0)

lemma U_cd : ContDiff ℝ ∞ hi.U := hi.axis.W_cd.comp (contDiff_id.tx contDiff_const)

lemma U_det (t) : (hi.U t).det ≠ 0 :=
  left_ne_zero_of_mul (by rw [U, ← Matrix.det_mul, hi.axis.W_mul, det_one]; exact one_ne_zero)

lemma U_per : Function.Periodic hi.U P := by
  intro t
  have e : (tx (t+P) 0 : X) = tx t 0 + tx P 0 := by rw [← tx_add, add_zero]
  rw [U, U, Axis.W_eq_inv, Axis.W_eq_inv, e]
  congr 1
  ext j k
  simp only [jacmat, of_apply]
  rw [← pd_shift, funext hi.axis.echo, pd_add_const]

lemma U_frame (t) : hi.U t =
    ((i.frame t).Xjet (Frame.field i.met i.r t (i.frame t)) 0)⁻¹ := by
  rw [U, Axis.W_eq_inv]
  exact congrArg Inv.inv (Frame.jac_chart_tx (hi.aligned.hasDerivAt t) 0)

def Z (t : ℝ) := hi.U t * (i.met (hi.axis.ray t))⁻¹ * (hi.U t)ᵀ

lemma Z_cd : ContDiff ℝ ∞ hi.Z := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hg : ContDiffAt ℝ ∞ i.met (hi.axis.ray t) := Reduced.decode_cd hi.u.contDiffAt
  refine (hi.U_cd.contDiffAt.matrix_mul ((hg.matrix_inv ?_).comp _ hi.axis.ray_cd.contDiffAt)).matrix_mul
    hi.U_cd.contDiffAt.matrix_transpose
  rw [ray]
  exact (hi.aligned.good t).reg.sliced_near.self_of_nhds.det_ne

lemma Z_per : Function.Periodic hi.Z P := by
  intro t
  rw [Z, Z, hi.U_per, hi.axis.ray_echo, hi.aligned.periodic_g]

lemma Z_targets [Frame.InstantAPI] (t) :
    hi.Z t 0 1 ≠ 0 ∧ ∀ j : Fin 3, hi.Z t j.succ 1 = 0 := by
  let J := (i.frame t).Xjet (Frame.field i.met i.r t (i.frame t))
  let W (x) := (J x)⁻¹ * (i.met (tx t ((i.frame t).X x)))⁻¹ * (J x)⁻¹ᵀ
  have ha : 2 ≤ θ.a := le_trans (by decide) hi.aligned.valid.large
  obtain ⟨h, d, hd, e⟩ := Frame.targets (r := i.r) (W := W) ha
    (hi.aligned.good t) rfl (contDiffAt_const (c := (1 : ℝ))) (Eventually.of_forall fun x => by
      rw [one_smul])
  have ew : hi.Z t = W 0 := by rw [Z, U_frame, ray]; rfl
  rw [ew, e, one_mul]
  exact ⟨hd.ne, Fin.cases h.vv h.mixed⟩

def u₀ (t : ℝ) := i.u.uncurry (hi.axis.ray t)

lemma u₀_cd : ContDiff ℝ ∞ hi.u₀ := hi.u.comp hi.axis.ray_cd

lemma u₀_per : Function.Periodic hi.u₀ P := by
  intro t; rw [u₀, u₀, hi.axis.ray_echo, periodic_uncurry hi.per.u]

lemma good₀ (t) : Reduced.Good (hi.u₀ t) := by rw [u₀, ray]; exact hi.good t

def Q (t : ℝ) := hi.U t * Reduced.psym (hi.u₀ t) * (hi.U t)ᵀ

lemma Q_per : Function.Periodic hi.Q P := by intro t; rw [Q, Q, hi.U_per, hi.u₀_per]

lemma Q_cd : ContDiff ℝ ∞ hi.Q :=
  contDiff_iff_contDiffAt.mpr fun t =>
    (hi.U_cd.contDiffAt.matrix_mul (Reduced.psym_cd hi.u₀_cd.contDiffAt (hi.good₀ t))).matrix_mul
      hi.U_cd.contDiffAt.matrix_transpose

lemma angular [Frame.InstantAPI] (t) : Axis.Angular (hi.Q t) := by
  have h : Lorentz (hi.Q t) := by
    simpa only [Q, pull, transpose_transpose] using
      (hi.good₀ t).goodA.1.pull (A := (hi.U t)ᵀ) (by rw [det_transpose]; exact hi.U_det t)
  have hr (j : Fin 3) : hi.Q t j.succ 1 = 0 := by
    rw [Q, Reduced.psym_decode, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
    exact (congrArg (_ • ·) ((hi.Z_targets t).2 j)).trans (smul_zero _)
  have hl (j : Fin 3) : hi.Q t 1 j.succ = 0 := (h.isSymm.apply ..).trans (hr j)
  refine ⟨hl, hr, ?_⟩
  intro j hj hjj
  obtain ⟨c, e⟩ := h.collinear (v := Pi.single 1 1) (w := Pi.single j.succ 1)
    (by rw [bil_single]; exact (hr 0).le)
    (by simp) (by rw [bil_single, hjj]) (by rw [bil_single, hl])
  have hj' : j.succ ≠ 1 := fun eq => hj (Fin.succ_injective _ eq)
  simpa [hj'] using congrFun e j.succ

/-! ## Jet solve -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : ℂ}

def probe (v : ℂ → H) (hv : Nice (tx P 0) z v) : Cx H where
  toFun := v
  map_add' := hv.add_probe
  map_smul' := hv.smul_probe

structure Linear (T : H → X → E) : Prop where
  soft {u} : ContDiff ℝ ∞ u → hi.axis.Soft (T u)
  add {u v} : ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → T (u+v) = T u + T v
  smul (a : ℝ) (u) : T (a • u) = a • T u
  deck {u : Cx H} (hu : ∀ b, ContDiff ℝ ∞ (u b)) (z b : ℂ) :
    T (defect (tx P 0) z u b) = (fun x => T (u b) (x + tx P 0)) - T (u (b * z))

lemma linear_op : hi.Linear (op i) where
  soft hu := hi.of_tip fun t => hi.cd_op t hu.contDiffAt
  add := op_add i
  smul := op_smul i
  deck := op_defect hi.per

lemma linear_cons : hi.Linear (cons i) where
  soft hu := hi.of_tip fun t => hi.cd_cons t hu.contDiffAt
  add := cons_add i
  smul := cons_smul i
  deck := cons_defect hi.per

def row (T : H → X → E) (m : Row) (v : ℂ → H) :=
  hi.axis.table (fun b => T (v b)) m

namespace Linear

variable {hi} {T : H → X → E} (hT : hi.Linear T)
include hT

lemma zero : T 0 = 0 := by simpa using hT.smul 0 0
lemma neg (u) : T (-u) = -T u := by simpa using hT.smul (-1) u

lemma sub {u v} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    T (u - v) = T u - T v := by
  rw [sub_eq_add_neg, hT.add (v := -v) hu hv.neg, hT.neg, ← sub_eq_add_neg]

lemma row_zero (m) : hi.row T m 0 = 0 := by
  simp only [row, Pi.zero_apply, hT.zero]; exact Axis.table_zero m

lemma of_deck {v : Cx H} (hv : ∀ b, ContDiff ℝ ∞ (v b))
    (he : ∀ b, Flat i (T (defect (tx P 0) z v b))) (m) :
    Nice P z (hi.row T m v) := by
  refine Axis.nice_table (fun b => hT.soft (hv b)) (fun b c => ?_) (fun a b => ?_) ?_ m
  · rw [map_add, hT.add (hv b) (hv c)]
  · rw [map_smul, hT.smul]
  · intro n b t
    have h := he b
    have h1 : hi.axis.Soft (fun x => T (v b) (x + tx P 0)) := by
      intro s
      have hs := hT.soft (hv b) (s + P)
      rw [hi.axis.ray_echo] at hs
      exact hs.comp (f := fun x => x + tx P 0) _ (contDiffAt_id.add contDiffAt_const)
    have h2 := hT.soft (hv (b*z))
    rw [hT.deck hv, hi.flat_iff (h1.sub h2)] at h
    have e := h n t
    rw [Axis.jet_sub h1 h2, sub_eq_zero] at e
    exact (Axis.jet_echo (Eventually.of_forall fun _ => rfl)).trans e

lemma of_nice {v : ℂ → H} (hv : Nice (tx P 0) z v) (m) : Nice P z (hi.row T m v) := by
  refine hT.of_deck (v := probe v hv) hv.cd (fun b => ?_) m
  have e : defect (tx P 0) z (probe v hv) b = 0 := funext fun x => sub_eq_zero.mpr (hv.echo b x)
  rw [e, hT.zero, hi.flat_iff (hi.soft (v := 0) contDiff_const)]
  exact fun _ _ => Axis.jet_zero

/-- Establish a triangular step by the normal symbol, specifying
a smooth periodic right inverse for this pivot. -/
lemma set {k : ℕ} {m n : Row} {L : ℝ → E →L[ℝ] G} (hc : ContDiff ℝ ∞ L)
    (hp : Function.Periodic L P)
    (symbol : ∀ (u : H) (_ : hi.axis.Soft u) (_ : hi.axis.Prior k m u) (t) (y : E),
      hi.axis.jet u m t = L t y → hi.axis.jet (T u) n t = y)
    {target} (ht : Nice P z target) :
    CanSet k hi.axis.table (Nice (tx P 0) z) (Nice P z) m (fun v => hi.row T n v = target) := by
  intro u hu h0
  refine ⟨_, (ht.sub (hT.of_nice hu n)).clm hc hp, fun e => ?_, ?_⟩
  · rw [e, sub_self]
    exact funext fun _ => funext fun _ => map_zero _
  intro v hv earlier now
  funext b t
  have sv := hi.soft (hv.cd b)
  have su := hi.soft (hu.cd b)
  have pv : hi.axis.Prior k m (v b - u b) := by
    intro a ha s
    rw [Axis.jet_sub sv su, sub_eq_zero]
    exact congrFun (congrFun (earlier a ha) b) s
  have key : hi.axis.jet (v b - u b) m t = L t ((target - hi.row T n u) b t) := by
    rw [Axis.jet_sub sv su, show hi.axis.jet (u b) m t = 0 from congrFun (congrFun h0 b) t, sub_zero]
    exact congrFun (congrFun now b) t
  have e := symbol _ (sv.sub su) pv t _ key
  rw [hT.sub (hv.cd b) (hu.cd b), Axis.jet_sub (hT.soft (hv.cd b)) (hT.soft (hu.cd b))] at e
  exact sub_left_inj.mp e

end Linear

lemma wave_step [Frame.InstantAPI] (k) (n : Row) {target} (ht : Nice P z target) :
    CanSet k hi.axis.table (Nice (tx P 0) z) (Nice P z) (n.raise k)
      (fun v => hi.row (op i) n v = target) := by
  let j := (n.axis k).succ
  have hne (t) : hi.Q t j j ≠ 0 := (hi.angular t).ne _ (n.axis_ne k)
  refine hi.linear_op.set (L := fun t => (-(hi.Q t j j)⁻¹) • ContinuousLinearMap.id ℝ G)
    (((hi.Q_cd.matrix_elem j j).inv hne).neg.smul contDiff_const)
    (fun t => by dsimp only; rw [hi.Q_per]) ?_ ht
  intro u su pu t y hy
  unfold op
  rw [pu.wave su (hi.of_tip hi.cd_lc) rfl (hi.angular t), hy]
  change -(hi.Q t j j • ((-(hi.Q t j j)⁻¹) • y)) = y
  rw [neg_smul, smul_neg, neg_neg, smul_inv_smul₀ (hne t)]

def mv {m n : ℕ} : Mat m n →L[ℝ] (V n →L[ℝ] V m) :=
  LinearMap.toContinuousLinearMap
    ((Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap)

lemma constraint_step (k) (n : Row) {target} (ht : Nice P z target) :
    CanSet k hi.axis.table (Nice (tx P 0) z) (Nice P z) n.A
      (fun v => hi.row (cons i) n v = target) := by
  have hne (t) : hi.U t 1 ≠ 0 := fun h =>
    hi.U_det t (Matrix.det_eq_zero_of_row_eq_zero 1 (fun j => congrFun h j))
  have hc : ContDiff ℝ ∞ (fun t => Reduced.backC (hi.u₀ t) (hi.U t 1)) :=
    contDiff_iff_contDiffAt.mpr fun t => Reduced.backC_cd hi.u₀_cd.contDiffAt
      (contDiff_pi.mpr (hi.U_cd.matrix_elem 1)).contDiffAt (hi.good₀ t) (hne t)
  refine hi.linear_cons.set (L := fun t => mv (Reduced.backC (hi.u₀ t) (hi.U t 1)))
    (mv.contDiff.comp hc) (fun t => by dsimp only; rw [hi.u₀_per, hi.U_per]) ?_ ht
  intro u su pu t y hy
  let d (x) := fderiv ℝ Reduced.C (i.env x, j1 i.u.uncurry x)
  let L := fun x => (d x).comp (ContinuousLinearMap.inr ℝ _ _)
  have s : hi.axis.Soft L := hi.of_tip fun t => by
    have g : ContDiffAt ℝ ∞ Reduced.C (i.env (i.tip t), j1 i.u.uncurry (i.tip t)) :=
      Reduced.C_cd contDiffAt_id (hi.good t)
    have h : ContDiffAt ℝ ∞ d (i.tip t) :=
      (g.fderiv_right le_rfl).comp (f := fun x => (i.env x, j1 i.u.uncurry x)) _ (hi.cd1 t)
    exact h.clm_comp contDiffAt_const
  change hi.axis.jet (fun x => L x (j1 u x)) n t = y
  rw [(pu.dark.one su).jet_lead su.one s (by simp [Row.deg_A]), pu.one su, hy]
  refine (Reduced.C_symbol (z := (i.env (hi.axis.ray t), j1 i.u.uncurry (hi.axis.ray t)))
    (hi.good₀ t) (hi.U t 1) (Reduced.backC (hi.u₀ t) (hi.U t 1) *ᵥ y)).trans ?_
  change Reduced.sC (hi.u₀ t) (hi.U t 1) *ᵥ _ = y
  rw [mulVec_mulVec, Reduced.sC_backC (hi.good₀ t) (hne t), one_mulVec]

section
variable [Frame.InstantAPI]

/-- Solve for a twisted unknown. Prescribe all jets of the reduced wave
output and all pivot jets of the constraint, and seed selected angular jets
in a single degree. In homogeneous problems one may start at this degree. -/
lemma solve (k D : ℕ)
    {w : Row → ℂ → ℝ → G} {c : Row → ℂ → ℝ → X}
    (hw : ∀ m, Nice P z (w m)) (hc : ∀ m, Nice P z (c m))
    (hom : 0 < D → w = 0 ∧ c = 0)
    {a : Row → ℂ → ℝ → G} (ha : ∀ m, Nice P z (a m)) :
    ∃ v : Cx H, (∀ b, ContDiff ℝ ∞ (v b)) ∧ v.Twist (tx P 0) z ∧
      (∀ m, hi.row (op i) m v = w m) ∧
      (∀ m : Row, m.Pivot k → hi.row (cons i) m v = c m) ∧
      (∀ b, hi.axis.Dark (v b) D) ∧
      ∀ m : Row, m.Pivot k → m.a = 0 → m.deg = D → hi.axis.table v m = a m := by
  obtain ⟨u, hu, h0, h1, h2, h3⟩ := pivot_solve k D hi.axis.table _ _
    (hi.axis.realize (z := z)) Nice.zero Axis.table_zero Nice.zero
    (fun m v => hi.row (op i) m v = w m) (fun m v => hi.row (cons i) m v = c m)
    (fun hd m => by
      rcases hom hd with ⟨rfl, rfl⟩
      exact ⟨hi.linear_op.row_zero m, hi.linear_cons.row_zero m⟩)
    (fun m => hi.wave_step k m (hw m)) (fun m => hi.constraint_step k m (hc m)) a ha
  exact ⟨probe u hu, hu.cd, hu.echo, h1, h2,
    (fun b m h => congrFun (congrFun (h0 m h) b)), h3⟩

include hi in
lemma wave {f : Cx H} (hf : ∀ b, ContDiff ℝ ∞ (f b)) (ht : f.Twist (tx P 0) z) :
    ∃ v : Cx H, (∀ b, ContDiff ℝ ∞ (v b)) ∧ v.Twist (tx P 0) z ∧
      ∀ b, Flat i (op i (v b) - f b) := by
  have s b := hi.soft (hf b)
  have hw : ∀ m, Nice P z (hi.axis.table f m) :=
    Axis.nice_table s (map_add f) (map_smul f)
      (fun _ b _ => Axis.jet_echo (Eventually.of_forall (ht b)))
  obtain ⟨v, hv, ht, e, -⟩ :=
    hi.solve 0 0 hw (fun _ => Nice.zero) (by simp) (fun _ => Nice.zero)
  refine ⟨v, hv, ht, fun b => ?_⟩
  have g := hi.linear_op.soft (hv b)
  rw [hi.flat_iff (g.sub (s b))]
  intro m t
  rw [Axis.jet_sub g (s b), sub_eq_zero]
  exact congrFun (congrFun (e m) b) t

/-! ## Propagating the constraint -/

omit [Frame.InstantAPI] in
lemma dif_zero {f : H} (sf : hi.axis.Soft f) (hf : ∀ m t, hi.axis.jet f m t = 0) (m) (t) :
    hi.axis.jet (dif i f) m t = 0 := by
  let A (x) := mv (Reduced.normE (i.u.uncurry x))
  let B (x) := (mv (Reduced.normC (i.u.uncurry x))⁻¹).comp
    (Reduced.D (i.env x, j1 i.u.uncurry x))
  have sA : hi.axis.Soft A := hi.of_tip fun t =>
    mv.contDiff.comp_contDiffAt _ (Reduced.normE_cd hi.u.contDiffAt (hi.good t))
  have sB : hi.axis.Soft B := hi.of_tip fun t =>
    (mv.contDiff.comp_contDiffAt _
      ((Reduced.normC_cd hi.u.contDiffAt (hi.good t)).matrix_inv (hi.good t).normC_det)).clm_comp
      (Reduced.D_cd (hi.cd1 t) (hi.good t))
  have zf : hi.axis.Dark f (m.deg+2) := fun n _ => hf n
  have s : hi.axis.Soft (fun x => A x (f x)) := fun t => (sA t).clm_apply (sf t)
  exact (((zf.clm sf sA).one s).clm s.one sB) m (by omega) t

section
variable [Reduced.ReducedAPI]

/-- Vanishing on constraint pivots propagates to all coefficients. -/
lemma both (hr : Rich i) (k) {v : H} (hv : ContDiff ℝ ∞ v)
    (ho : ∀ m t, hi.axis.jet (op i v) m t = 0)
    (hc : ∀ m : Row, m.Pivot k → ∀ t, hi.axis.jet (cons i v) m t = 0) :
    Both i v := by
  have s := hi.linear_op.soft hv
  have g := hi.linear_cons.soft hv
  refine ⟨(hi.flat_iff s).mpr ho, (hi.flat_iff g).mpr ?_⟩
  refine Axis.wave_unique k g (hi.of_tip hi.cd_cw) hi.angular ?_ hc
  intro m t
  have sa := hi.of_tip (fun t => hi.cd_side t hv.contDiffAt)
  have sb := hi.of_tip (fun t => hi.cd_dif t (hi.cd_op t hv.contDiffAt))
  have e := (hi.flat_iff (sa.sub sb)).mp (hi.flat_cw hr hv) m t
  rw [Axis.jet_sub sa sb, hi.dif_zero s ho, sub_zero] at e
  exact e

include hi in
lemma repair (hr : Rich i) {h : Cx H} (hh : ∀ b, ContDiff ℝ ∞ (h b))
    (he : ∀ b, Both i (defect (tx P 0) z h b)) :
    ∃ v : Cx H, (∀ b, ContDiff ℝ ∞ (v b)) ∧ v.Twist (tx P 0) z ∧
      ∀ b, Both i (h b + v b) := by
  obtain ⟨v, hv, ht, ho, hc, -⟩ := hi.solve 0 0
    (fun m => Nice.zero.sub (hi.linear_op.of_deck hh (fun b => (he b).1) m))
    (fun m => Nice.zero.sub (hi.linear_cons.of_deck hh (fun b => (he b).2) m))
    (by simp) (fun _ => Nice.zero)
  refine ⟨v, hv, ht, fun b => hi.both hr 0 ((hh b).add (hv b)) ?_ ?_⟩
  · intro m t
    have e := congrFun (congrFun (ho m) b) t
    rw [op_add i (hh b) (hv b),
      Axis.jet_add (hi.linear_op.soft (hh b)) (hi.linear_op.soft (hv b)), add_comm, ← eq_sub_iff_add_eq]
    exact e
  · intro m hm t
    rw [cons_add i (hh b) (hv b),
      Axis.jet_add (hi.linear_cons.soft (hh b)) (hi.linear_cons.soft (hv b)), add_comm,
      ← eq_sub_iff_add_eq]
    exact congrFun (congrFun (hc m hm) b) t

end

end

/-! ## Pulses -/

local notation "M" => Mat 4 4

def mm : M →L[ℝ] M →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ M))

def congruence (A : M) := (mm.flip A).comp (mm Aᵀ)

lemma congruence_apply (A B) : congruence A B = pull B A := rfl

lemma congruence_cd : ContDiff ℝ ∞ congruence :=
  mm.flip.contDiff.clm_comp (mm.contDiff.comp contDiff_id.matrix_transpose)

variable (i) in
def vel (t : ℝ) := Frame.field i.met i.r t (i.frame t)

def alignedJet (t : ℝ) (y : X) : G →L[ℝ] M :=
  (congruence ((i.frame t).Xjet (vel i t) (sp y))).comp
    (fderiv ℝ Reduced.decode (i.u.uncurry (hi.axis.map y)))

lemma alignedJet_cd (t) : ContDiff ℝ ∞ (hi.alignedJet t) := by
  have h : ContDiff ℝ ∞ Reduced.decode :=
    contDiff_iff_contDiffAt.mpr fun _ => Reduced.decode_cd contDiffAt_id
  have g : ContDiff ℝ ∞ (fun y : X => (i.frame t).Xjet (vel i t) (sp y)) :=
    contDiff_iff_contDiffAt.mpr fun _ => Frame.Slot.cd_Xjet contDiffAt_const
      contDiffAt_const contDiff_sp.contDiffAt
  exact (congruence_cd.comp g).clm_comp
    ((h.fderiv_right le_rfl).comp (hi.u.comp hi.axis.cd))

variable (i) in
def coeff (h : H) (t) :=
  Taylor.coeff (fun θ => (i.frame t).metric (vel i t) (metric i h) t (tx 0 θ))

lemma aligned_coeff {h : H} (hh : ContDiff ℝ ∞ h)
    {d} (hz : hi.axis.Dark h d) (t) {s : Multiset (Fin 2)} (hs : s.card ≤ d) :
    coeff i h t s = hi.alignedJet t (tx t 0) (hi.axis.jet h (Row.angle s) t) := by
  exact hz.angle (hi.soft hh) (hi.alignedJet_cd t).contDiffAt hs

def clock : G := Pi.single (ix 0 0) 1

/-- Preimage of the clock tensor (ignoring the exponential). -/
def clockJet (t : ℝ) : G := (Reduced.lift (hi.u₀ t))⁻¹ *ᵥ clock

lemma clockJet_cd : ContDiff ℝ ∞ hi.clockJet :=
  contDiff_iff_contDiffAt.mpr fun t =>
    ((Reduced.lift_cd hi.u₀_cd.contDiffAt).matrix_inv
      (Reduced.lift_det (hi.good₀ t))).matrix_mulVec contDiffAt_const

lemma clockJet_per : Function.Periodic hi.clockJet P := by
  intro t
  rw [clockJet, clockJet, hi.u₀_per]

lemma clock_decode (t : ℝ) : fderiv ℝ Reduced.decode (hi.u₀ t) (hi.clockJet t) =
    Real.exp (2 * Reduced.size (hi.u₀ t)) • Matrix.single 0 0 1 := by
  have hm : mat clock = Matrix.single 0 0 1 := by
    ext a b
    rw [mat_apply, clock, Pi.single_apply, Matrix.single, of_apply]
    simp only [ix_eq, or_self, eq_comm (b := (0 : Fin 4))]
  rw [clockJet, Reduced.fderiv_decode, mulVec_mulVec, mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (Reduced.lift_det (hi.good₀ t))), one_mulVec, hm]

lemma pull_clock (A : M) (h : A 0 0 = 1) :
    pull (Matrix.single 0 0 1) A 0 0 = 1 := by
  rw [pull, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 4)]
  · rw [Matrix.mul_single_apply_same, transpose_apply, h, mul_one, mul_one]
  · intro j _ hj
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj, zero_mul]
  · simp

lemma aligned_clock (t) :
    hi.alignedJet t (tx t 0) (hi.clockJet t) 0 0 = Real.exp (2 * Reduced.size (hi.u₀ t)) := by
  rw [alignedJet, ContinuousLinearMap.comp_apply,
    show i.u.uncurry (hi.axis.map (tx t 0)) = hi.u₀ t from rfl,
    clock_decode, congruence_apply,
    smul_pull, Matrix.smul_apply, pull_clock _ rfl, smul_eq_mul, mul_one]

/-- Gain from the clock tensor to the Hamiltonian test. -/
def gain (t : ℝ) :=
  (-(1/2) * hi.Z t 0 1) * Real.exp (2 * Reduced.size (hi.u₀ t))

lemma gain_cd : ContDiff ℝ ∞ hi.gain :=
  (contDiff_const.mul (hi.Z_cd.matrix_elem 0 1)).mul
    (contDiff_const.mul (Reduced.sizeL.contDiff.comp hi.u₀_cd)).exp

lemma gain_per : Function.Periodic hi.gain P := by
  intro t; rw [gain, gain, hi.Z_per, hi.u₀_per]

lemma Z_base (t) : ((i.frame t).metric (vel i t) i.met t 0)⁻¹ = hi.Z t := by
  rw [Frame.Slot.metric, inv_pull, Z, U_frame, ray]
  rfl

/-- For any nonneutral mode, its coefficient test can be met by prescribing
pure angular pivots. We just need one coefficient (angular modes), or
two consecutive ones (move modes or off-diagonal matrix modes). -/
lemma test_scheme {a : ℕ} (r : Frame.Rates) (j : Frame.Mode a) (hj : ¬ j.neutral) :
    ∃ k : ℕ, ∃ f : Row → ℝ, ∀ (t : ℝ) (C : Multiset (Fin 2) → ℝ),
      (∀ s, s.card = j.degree → (Row.angle s).Pivot k →
        C s = j.mult r t * f (Row.angle s)) → j.test r t C := by
  cases j with
  | scale => exact (hj trivial).elim
  | spin => exact (hj trivial).elim
  | ang s =>
    refine ⟨s.val.count 0, fun _ => 1, fun t C h => ?_⟩
    rw [Frame.Mode.test]
    rw [h _ rfl (by simp [Row.angle, Row.Pivot]), mul_one]
  | move n =>
    let k := (Row.angle {n}).b
    let j : Frame.Mode a := .move n
    refine ⟨0, (fun m => if m.b = k then j.rate r - r.κ + r.b n else 0), fun t C h => ?_⟩
    dsimp only at h
    have hp (l : Fin 2) : (Row.angle {l}).Pivot 0 := by unfold Row.Pivot; fin_cases l <;> decide
    have inj (l : Fin 2) (hne : l ≠ n) : (Row.angle {l}).b ≠ k := by
      unfold k
      fin_cases n <;> fin_cases l <;> first | contradiction | decide
    refine ⟨?_, fun l hl => ?_⟩
    · rw [h {n} rfl (hp n), ite_eq_left rfl]
    · rw [h {l} rfl (hp l), ite_eq_right (inj l hl), mul_zero]
  | mat n l =>
    let j : Frame.Mode a := .mat n l
    let k := (Row.angle {l}).b
    refine ⟨k, (fun m => if m.b = 1 then j.rate r - r.κ + r.b n + r.b l else 0), fun t C h => ?_⟩
    dsimp only at h
    change n ≠ l at hj
    have hp : (Row.angle (n ::ₘ {l})).Pivot k ∧ (Row.angle (n ::ₘ {l})).b = 1 := by
      unfold k Row.Pivot
      fin_cases n <;> fin_cases l <;> first | contradiction | decide
    have hq : (Row.angle (l ::ₘ {l})).Pivot k ∧ (Row.angle (l ::ₘ {l})).b ≠ 1 := by
      unfold k Row.Pivot
      fin_cases l <;> decide
    constructor
    · rw [h _ rfl hp.1, ite_eq_left hp.2]
    · rw [h _ rfl hq.1, ite_eq_right hq.2, mul_zero]

variable [Frame.InstantAPI]

lemma gain_ne (t) : hi.gain t ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (hi.Z_targets t).1) (Real.exp_ne_zero _)

def seed (j : Frame.Mode θ.a) (f : Row → ℝ) (m : Row) (b : ℂ) (t : ℝ) : G :=
  (b.re * (j.mult i.r t * f m) / hi.gain t) • hi.clockJet t

lemma seed_nice (j : Frame.Mode θ.a) (f) (m) :
    Nice P (j.mult i.r P) (hi.seed j f m) where
  cd _ := (contDiff_const.mul
    ((contDiff_id.mul contDiff_const).exp.mul contDiff_const)
    |>.div hi.gain_cd hi.gain_ne).smul hi.clockJet_cd
  add_probe b c := by
    funext t
    rw [Pi.add_apply, seed, seed, seed, Complex.add_re, add_mul, add_div, add_smul]
  smul_probe a b := by
    funext t
    rw [Pi.smul_apply, seed, seed, Complex.real_smul, Complex.re_ofReal_mul, mul_assoc,
        mul_div_assoc, mul_smul]
  echo b t := by
    rw [seed, seed, hi.gain_per, hi.clockJet_per, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    unfold Frame.Mode.mult
    rw [add_mul, Real.exp_add, mul_comm (Real.exp (t * _)), mul_assoc, mul_assoc]

include hi in
lemma pulse [Reduced.ReducedAPI] {j : Frame.Mode θ.a} (hj : ¬ j.neutral) :
    ∃ h : H, ContDiff ℝ ∞ h ∧
      (∀ x, h (x + tx P 0) = j.mult i.r P • h x) ∧
      Flat i (op i h) ∧ (Rich i → Flat i (cons i h)) ∧
      Frame.Control P i.met i.r i.frame j (metric i h) := by
  obtain ⟨k, f, test⟩ := test_scheme i.r j hj
  obtain ⟨v, hv, ht, ho, hc, hz, hs⟩ := hi.solve k j.degree
    (fun _ => Nice.zero) (fun _ => Nice.zero) (fun _ => ⟨rfl, rfl⟩) (hi.seed_nice j f)
  have twist (x) : v 1 (x + tx P 0) = j.mult i.r P • v 1 x := by
    rw [ht, mul_comm, ← Complex.real_smul, map_smul, Pi.smul_apply]
  have wo (m) : ∀ t, hi.axis.jet (op i (v 1)) m t = 0 :=
    congrFun (congrFun (ho m) 1)
  refine ⟨v 1, hv 1, twist, (hi.flat_iff (hi.linear_op.soft (hv 1))).mpr wo,
    fun hr => (hi.both hr k (hv 1) wo (fun m hm => congrFun (congrFun (hc m hm) 1))).2,
    { cd := ?_, symm := ?_, coefficients := ?_, twist := ?_ }⟩
  · exact fun t => (hi.cd_metric t (hv 1).contDiffAt).of_le Axis.cast_le
  · intro t
    exact Eventually.of_forall fun x => by
      rw [metric, Reduced.fderiv_decode]; exact (isSymm_mat _).smul _
  · intro t
    refine ⟨fun s hd => ?_, test t _ (fun s hd hp => ?_)⟩
    · change coeff i (v 1) t s = _
      rw [hi.aligned_coeff (hv 1) (hz 1) t hd.le,
        hz 1 _ (by rwa [Row.deg_angle]), map_zero]
    · change (-(1/2) * ((i.frame t).metric (vel i t) i.met t 0)⁻¹ 0 1) *
          coeff i (v 1) t s 0 0 = _
      have e : hi.axis.jet (v 1) (Row.angle s) t = hi.seed j f (Row.angle s) 1 t :=
        congrFun (congrFun (hs _ hp rfl ((Row.deg_angle s).trans hd)) 1) t
      rw [hi.Z_base, hi.aligned_coeff (hv 1) (hz 1) t hd.le, e, seed, Complex.one_re,
        one_mul, map_smul, Matrix.smul_apply, hi.aligned_clock, smul_eq_mul, mul_left_comm]
      exact div_mul_cancel₀ _ (hi.gain_ne t)
  · intro t
    exact Eventually.of_forall fun x => by
      rw [metric, metric, twist, periodic_uncurry hi.per.u, map_smul]

end Model

public theorem makePulseAPI [Frame.InstantAPI] [Reduced.ReducedAPI] : PulseAPI where
  wave hi _ _ := hi.wave
  repair hi hr _ _ := hi.repair hr
  pulse hi := hi.pulse

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Play.Ray.makePulseAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray
