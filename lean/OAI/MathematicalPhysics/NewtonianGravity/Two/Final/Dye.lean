module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Tower
import OAI.MathematicalPhysics.NewtonianGravity.NC.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Painting the link and leg displacements

First, the cutoff lemma. Then the actual construction and bounds.

## Finite-smoothness cutoff in NC

Used for column link extensions (§ Column estimates). Piecewise rational transitions
from odd powers of absolute value, applied to squared distances in the coordinates supplied
by the NC framework. No analyticity across the cutoff.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final

open NC Set Filter
open scoped Topology

namespace Cutoff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]

/-! ### A scalar transition -/

def hinge (k : ℕ) (x : ℝ) := |x| ^ (2 * k + 1) + x ^ (2 * k + 1)

theorem hinge_cd (k : ℕ) : ContDiff ℝ k (hinge k) := by
  unfold hinge
  apply ContDiff.add _ (contDiff_id.pow _)
  have h : ContDiff ℝ k (fun x : ℝ => (x ^ 2) ^ ((k : ℝ) + 1 / 2)) :=
    (contDiff_id.pow 2).rpow_const_of_le (le_add_of_nonneg_right (by norm_num))
  refine (congrArg (ContDiff ℝ k) ?_).mpr h
  funext x
  rw [← sq_abs x, ← Real.rpow_natCast_mul (abs_nonneg _), ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

theorem hinge_zero (k : ℕ) {x : ℝ} (hx : x ≤ 0) : hinge k x = 0 := by
  have ho : Odd (2 * k + 1) := ⟨_, rfl⟩
  rw [hinge, abs_of_nonpos hx, ho.neg_pow, neg_add_cancel]

theorem hinge_lower (k : ℕ) {x r : ℝ} (hr : 0 ≤ r) (hx : r ≤ x) :
    r ^ (2 * k + 1) ≤ hinge k x := by
  rw [hinge, abs_of_nonneg (hr.trans hx)]
  exact (pow_le_pow_left₀ hr hx _).trans
    (le_add_of_nonneg_right (pow_nonneg (hr.trans hx) _))

theorem hinge_nn (k : ℕ) (x : ℝ) : 0 ≤ hinge k x := by
  rcases le_total x 0 with h | h
  · exact (hinge_zero k h).ge
  · exact (pow_nonneg le_rfl _).trans (hinge_lower k le_rfl h)

/-- One up to 0, zero past 1. -/
def profile (k : ℕ) (x : ℝ) := hinge k (1 - x) / (hinge k (1 - x) + hinge k x)

variable {k : ℕ}

theorem denom_separated (k : ℕ) (x : ℝ) :
    (1 / 2) ^ (2 * k + 1) ≤ hinge k (1 - x) + hinge k x := by
  have hn : 0 ≤ (1 : ℝ)/2 := by norm_num
  rcases le_total (1 / 2) x with h | h
  · exact le_add_of_nonneg_of_le (hinge_nn k _) (hinge_lower k hn h)
  · have h' : 1 / 2 ≤ 1 - x := by
      rw [le_sub_comm]
      exact h.trans (by norm_num)
    exact le_add_of_le_of_nonneg (hinge_lower k hn h') (hinge_nn k _)

theorem denom_pos (k : ℕ) (x : ℝ) :
    0 < hinge k (1 - x) + hinge k x :=
  lt_of_lt_of_le (pow_pos (by norm_num) _) (denom_separated k x)

theorem profile_bounds (k : ℕ) (x : ℝ) : profile k x ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (hinge_nn k _) (denom_pos k x).le,
    (div_le_one (denom_pos k x)).mpr (le_add_of_nonneg_right (hinge_nn k x))⟩

theorem profile_one (k : ℕ) {x : ℝ} (h : x ≤ 0) : profile k x = 1 := by
  rw [profile, div_eq_one_iff_eq (denom_pos k x).ne', hinge_zero k h, add_zero]

theorem profile_zero (k : ℕ) {x : ℝ} (h : 1 ≤ x) : profile k x = 0 := by
  rw [profile, hinge_zero k (sub_nonpos.mpr h), zero_div]

theorem profile_cd (k : ℕ) : ContDiff ℝ k (profile k) :=
  let h : ContDiff ℝ k (fun x => hinge k (1 - x)) :=
    (hinge_cd k).comp (contDiff_const.sub contDiff_id)
  h.div (h.add (hinge_cd k)) (fun x => (denom_pos k x).ne')

theorem profile_nc (k : ℕ) : NCOn (profile k) univ := by
  intro β C x hx _
  have hh {y : β → ℝ} (hy : RunsR .nc C y) :
      RunsR .nc C (fun a => hinge k (y a)) :=
    (hy.abs.pow _).add (hy.pow _)
  have hl := hh (RunsR.one.sub hx)
  exact hl.div (hl.add (hh hx))
    ((Guarded.const (pow_pos (half_pos (zero_lt_one' ℝ)) (2 * k + 1))).mono
      (.of_forall fun a => (denom_separated k (x a)).trans (le_abs_self _)))

/-! ### Local separation -/

/-- Squared distance in coordinates. -/
def square {n : ℕ} (x y : Fin n → ℝ) := ∑ i, (x i - y i) ^ 2

theorem square_cd {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ContDiff ℝ k (square x) :=
  ContDiff.sum fun i _ => (contDiff_const.sub (contDiff_apply ℝ ℝ i)).pow 2

theorem square_small {n : ℕ} {x y : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : square x y < δ ^ 2) : dist x y < δ := by
  rw [dist_pi_lt_iff hδ]
  intro i
  rw [Real.dist_eq]
  apply lt_of_pow_lt_pow_left₀ 2 hδ.le
  rw [sq_abs]
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j => (x j - y j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) h

theorem exists_square_small {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ q : Fin n → ℚ, square (fun i => q i) x < r :=
  have hc : Continuous (fun y => square y x) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).pow 2
  have h : square x x < r := by
    simpa only [square, sub_self, sq, zero_mul, Finset.sum_const_zero]
  (DenseRange.piMap fun _ => Rat.denseRange_cast).mem_nhds
    (s := {y | square y x < r}) (hc.continuousAt.eventually (gt_mem_nhds h))

/-- Separate `t` and the outside of `s`, landing in `[0,1]`. -/
def Separates (k : ℕ) (s t : Set E) : Prop :=
  ∃ f : E → ℝ, ContDiff ℝ k f ∧ NCOn f univ ∧
    (∀ x ∈ t, ∀ᶠ y in 𝓝 x, f y = 1) ∧
    (∀ x ∉ s, ∀ᶠ y in 𝓝 x, f y = 0) ∧
    ∀ x, f x ∈ Icc (0 : ℝ) 1

theorem scale_nc (q : Fin (Coord.d E) → ℚ) (r : ℚ) :
    NCOn (fun y => square (fun i => q i) (Coord.e E y) / r - 1) univ := by
  intro β C y hy _
  unfold square
  refine (RunsR.div_const ?_ (.ratCast r)).sub .one
  exact RunsR.sum fun i _ => ((RunsR.ratCast _).sub (hy.coord i)).pow 2

theorem separable_nhds (k : ℕ) {x : E} {s : Set E} (hs : s ∈ 𝓝 x) :
    ∃ t ∈ 𝓝 x, Separates k s t := by
  let e := Coord.e E
  have hv : e.symm ⁻¹' s ∈ 𝓝 (e x) :=
    e.symm.continuous.continuousAt (by rwa [e.symm_apply_apply])
  obtain ⟨δ, hδ, hs'⟩ := Metric.mem_nhds_iff.mp hv
  have hd := half_pos hδ
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (half_pos (pow_pos hd 2))
  obtain ⟨q, hq⟩ := exists_square_small (e x) hr
  let c : Fin (Coord.d E) → ℝ := fun i => q i
  let g : E → ℝ := fun y => square c (e y) / r - 1
  have hcd : ContDiff ℝ k g :=
    (((square_cd k c).comp e.contDiff).div_const _).sub contDiff_const
  have hgx : g x < 0 := sub_neg.mpr ((div_lt_one hr).mpr hq)
  refine ⟨{y | g y < 0}, hcd.continuous.continuousAt (gt_mem_nhds hgx),
    profile k ∘ g, (profile_cd k).comp hcd,
    (profile_nc k).comp (scale_nc q r) (mapsTo_univ ..), ?_, ?_,
    fun _ => profile_bounds _ _⟩
  · intro y (hy : g y < 0)
    exact (hcd.continuous.continuousAt.eventually (gt_mem_nhds hy)).mono fun _ h =>
      profile_one _ (le_of_lt h)
  · intro y hy
    have hj : 1 < g y := by
      apply lt_of_not_ge
      intro h
      have hy' : square c (e y) ≤ 2 * r :=
        (div_le_iff₀ hr).mp ((sub_le_iff_le_add.mp h).trans (by norm_num))
      have dy := square_small hd (hy'.trans_lt ((lt_div_iff₀' zero_lt_two).mp hr'))
      have dx := square_small hd ((hq.trans hr').trans (half_lt_self (pow_pos hd _)))
      have dm : dist (e y) (e x) < δ := by
        rw [dist_comm] at dy
        exact (dist_triangle _ _ _).trans_lt
          ((add_lt_add dy dx).trans_eq (add_halves _))
      exact hy ((e.symm_apply_apply y) ▸ (show e.symm (e y) ∈ s from hs' dm))
    exact (hcd.continuous.continuousAt.eventually (lt_mem_nhds hj)).mono fun _ h =>
      profile_zero _ (le_of_lt h)

theorem Separates.mono {s t u : Set E} (htu : t ⊆ u) (h : Separates k s u) :
    Separates k s t := by
  obtain ⟨f, hf, nf, one, zero, b⟩ := h
  exact ⟨f, hf, nf, fun x hx => one x (htu hx), zero, b⟩

theorem Separates.union {s t u : Set E} (ht : Separates k s t) (hu : Separates k s u) :
    Separates k s (t ∪ u) := by
  obtain ⟨f, hf, nf, f1, f0, bf⟩ := ht
  obtain ⟨g, hg, ng, g1, g0, bg⟩ := hu
  refine ⟨fun x => 1 - (1 - f x) * (1 - g x),
    contDiff_const.sub ((contDiff_const.sub hf).mul (contDiff_const.sub hg)),
    ?_, ?_, ?_, ?_⟩
  · intro β C y hy hu
    exact RunsR.one.sub ((RunsR.one.sub (nf hy hu)).mul (RunsR.one.sub (ng hy hu)))
  · rintro x (hx | hx)
    · exact (f1 x hx).mono fun y h => by beta_reduce; rw [h, sub_self, zero_mul, sub_zero]
    · exact (g1 x hx).mono fun y h => by beta_reduce; rw [h, sub_self, mul_zero, sub_zero]
  · exact fun x hx => ((f0 x hx).and (g0 x hx)).mono fun y h => by
      beta_reduce; rw [h.1, h.2, sub_zero, one_mul, sub_self]
  · intro x
    have sub : ∀ {a : ℝ}, a ∈ Icc (0 : ℝ) 1 → 1 - a ∈ Icc (0 : ℝ) 1 :=
      fun {_} h => ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
    have bx := sub (bf x)
    have cx := sub (bg x)
    exact sub ⟨mul_nonneg bx.1 cx.1, (mul_le_of_le_one_left cx.1 bx.2).trans cx.2⟩

theorem Separates.empty (k : ℕ) (s : Set E) : Separates k s ∅ := by
  refine ⟨fun _ => 0, contDiff_const, ?_, fun _ h => h.elim,
    fun _ _ => Eventually.of_forall fun _ => rfl, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  intro _ _ _ _ _
  exact RunsR.zero

end Cutoff

open Cutoff

/-- NC cutoff with prescribed finite regularity. -/
private theorem exists_nc_cutoff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    (k : ℕ) {K s : Set E} (hK : IsCompact K) (hs : s ∈ 𝓝ˢ K) :
    ∃ f : E → ℝ, ContDiff ℝ k f ∧ NCOn f univ ∧
      (∀ᶠ x in 𝓝ˢ K, f x = 1) ∧ tsupport f ⊆ s ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  have A : Separates k s K := by
    refine hK.induction_on (Separates.empty k s)
      (fun _ _ => Separates.mono) (fun _ _ => Separates.union) fun x hx => ?_
    obtain ⟨t, ht, h⟩ := separable_nhds k (mem_nhdsSet_iff_forall.mp hs x hx)
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  obtain ⟨f, hf, nf, f1, f0, b⟩ := A
  exact ⟨f, hf, nf, mem_nhdsSet_iff_forall.mpr f1, fun x =>
    not_imp_not.mp (fun h => notMem_tsupport_iff_eventuallyEq.mpr (f0 x h)), b⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

/-!
## The paintings

Choose the cutoffs and prove the required decay in root units. The Decays
estimate here is the input to the tower argument.

Key to the quantifier order is to choose the cutoffs based only on box
geometry, *before* we have any mixed derivative bounds. We separately
keep spatial smallness, via the tolerance in `Approx` (in C¹), and mixed
estimates with no control of constants.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Column
open Set Filter Metric
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

/-- Use this power upstream of column extension, to decay with power `N`
through `k` derivatives in root units (`k ≥ 1`). -/
@[expose] public def boost (k N : ℕ) := 1 + 3*k + N

variable {d k N : ℕ}

section Reframing
/-! We always talk about the trip toward root, in nominal seat coordinates
even for the leg (apply the prescribed word to specify a point of work). -/

variable (S : Stage d)

@[expose] public def along (b : Bool) (i : ℕ) : Loc d → PC d := ((S.link b i).map b).f

@[expose] public def enter (b : Bool) (t : SyncBranch d) (i : ℕ) (x : Loc d) : PC d :=
  ((S.leg b t i).map b).f (x.1, t.word.act x.2)

variable {S} {b : Bool} {t : SyncBranch d} {D C : ℕ}

public theorem family (h : S.req.Valid) (b) : SyncReq.Family (S.legs b) := by
  cases b
  · exact h.send
  · exact h.recv

public theorem against (h : S.Valid D C) (ht : t ∈ S.legs b) :
    S.Track D C (S.output t) (S.leg b t) b t.word.rev
      (fun i p => -S.legBias b t i p) := by
  simpa only [Bool.not_not] using (h.leg b t ht).against

public theorem enter_estimate (h : S.Valid D C) (ht : t ∈ S.legs b) :
    AAll (S.patch ×ˢ S.input t) (fun i x => enter S b t i x - x.2)
      (fun i => S.τ i ^ D) := by
  let f (x : Loc d) := (x.1, t.word.act x.2)
  have pull : AAll (S.patch ×ˢ S.input t) (fun _ => f) 1 := by
    refine AEst.fixed_compact (K := S.patch ×ˢ S.input t)
      (h.compact.prod ((family h.req b).valid t ht).compact.cthickening)
      (fun _ _ => ?_) ?_
    · exact (contDiff_fst.prodMk
        (t.word.contDiff_act.comp contDiff_snd)).contDiffAt.analyticAt
    · intro u hu
      change ∀ᶠ z : ℕ × Loc d in wide ⊤ (fun _ => S.patch ×ˢ S.input t), z.2 ∈ u
      exact eventually_wide.mpr (.of_forall fun _ _ hx => subset_of_mem_nhdsSet hu hx)
  have tend : Tendsto (fun z : ℕ × Loc d => (z.1, f z.2))
      (wide ⊤ (fun _ => S.patch ×ˢ S.input t))
      (wide ⊤ (fun _ => S.patch ×ˢ S.output t)) := by
    intro u hu
    change ∀ᶠ z : ℕ × Loc d in wide ⊤ (fun _ => S.patch ×ˢ S.input t), (z.1, f z.2) ∈ u
    exact eventually_wide.mpr ((eventually_wide.mp hu).mono fun _ hy _ hx =>
      hy _ ⟨hx.1, mem_image_of_mem _ hx.2⟩)
  have outer := AEst.reindex (against h ht).approx.estimate tend
  simpa only [AAll, enter, f, Word.rev_act_act] using
    AEst.comp (f := fun _ => f) (x := Prod.snd)
      outer pull

public theorem enter_value (h : S.Valid D C) (ht : t ∈ S.legs b) (i)
    {p z} (hp : p ∈ S.patch) (hz : z ∈ S.input t) :
    dist (enter S b t i (p, z)) z ≤ S.tolerance * S.τ i ^ D := by
  rw [dist_eq_norm]
  simpa only [enter, Word.rev_act_act] using
    ((against h ht).approx.small i p hp _ (mem_image_of_mem _ hz)).norm_le

end Reframing

/-! ### Cost of converting to root units -/

variable {S : Stage d}

private def penalty (j : ℕ) (m A : ℝ) : ℝ :=
  j.factorial * 2^j * A * (m^3)^j

private def loss (S : Stage d) (i : ℕ) : ℝ := (S.M / S.τ i)^3

private theorem loss_ge (S : Stage d) (i) : 1 ≤ loss S i :=
  one_le_pow₀ ((one_le_div (S.τ_pos i)).2 ((S.τ_le_one i).trans S.one_le_M))

private theorem depth_le {i n} (hn : n = i ∨ n = i+1) : ‖S.depthL n‖ ≤ loss S i := by
  apply (S.depthL_le n).trans
  unfold loss
  rw [← inv_pow]
  refine pow_le_pow_left₀ (inv_nonneg.2 (S.τ_pos _).le) ?_ _
  rcases hn with rfl | rfl
  · rw [← one_div]
    exact div_le_div_of_nonneg_right S.one_le_M (S.τ_pos _).le
  · rw [S.τ_succ, inv_div]

private theorem cancel (S : Stage d) {A B : ℝ} (ap : 0 ≤ A) (bp : 0 ≤ B)
    (i : ℕ) {j} (hj : j ≤ k) (N : ℕ) :
    j.factorial * (2^j * A * ((S.τ i)⁻¹ * (B * S.τ i ^ boost k N))) * loss S i ^ j
      ≤ penalty j S.M A * B * S.τ i ^ N := by
  have tp := S.τ_pos i
  have adjust : S.τ i ^ boost k N ≤ S.τ i ^ boost j N :=
    pow_le_pow_of_le_one tp.le (S.τ_le_one i) (by unfold boost; omega)
  have ne := pow_pos (pow_pos tp 3) j
  unfold loss penalty
  rw [div_pow, div_pow]
  simp only [boost, pow_add, pow_one, pow_mul] at adjust ⊢
  est [adjust, ap, bp, tp, ne, pow_nonneg (pow_nonneg S.M_pos.le 3) j,
    Nat.cast_nonneg (α := ℝ) j.factorial, pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j]

private theorem mask_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℝ} (ap : 0 ≤ A) (bp : 0 ≤ B) {i j} (hj : j ≤ k)
    {L : E →L[ℝ] E} (hl : ‖L‖ ≤ loss S i)
    {g : E → PC d} {w : PC d → ℝ} (q : E →L[ℝ] PC d) (hq : ‖q‖ ≤ 1)
    {x} (h : q (L x) ∈ tsupport w →
      CBound j w (q (L x)) A ∧ CBound j g (L x) (B * S.τ i ^ boost k N)) :
    CBound j (fun y => w (q (L y)) • S.units i (g (L y))) x
      (penalty j S.M A * B * S.τ i ^ N) := by
  have inner : CBound j (fun y => L y - L x) x (loss S i) := by
    simp only [← map_sub]
    exact (CBound.sub_id.clm L).mono (by rwa [mul_one])
  have tp := S.τ_pos i
  have outer : CBound j (fun z => w (q z) • S.units i (g z)) (L x)
      (2^j * A * ((S.τ i)⁻¹ * (B * S.τ i ^ boost k N))) := by
    by_cases hw : q (L x) ∈ tsupport w
    · obtain ⟨hf, hg⟩ := h hw
      exact (hf.comp_clm hq).smul ((hg.clm (S.unitsL i)).mono
        (mul_le_mul_of_nonneg_right (S.unitsL_le i) hg.nonneg))
    · refine (CBound.zero.mono (by positivity)).congr ?_
      filter_upwards [q.continuous.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hw)] with z hz
      rw [hz, Pi.zero_apply, zero_smul]
  refine (outer.comp' inner).mono ?_
  rw [max_eq_right (loss_ge S i)]
  exact cancel S ap bp i hj N

private theorem mask_decay (hk : 1 ≤ k) {A B ε : ℝ} (ap : 0 ≤ A) (bp : 0 ≤ B)
    {u : Set (PC d)} {g : ℕ → Loc d → PC d}
    (estimate : AAll (S.patch ×ˢ u) g (fun i => S.τ i ^ boost k N))
    (small : ∀ i, ∀ p ∈ S.patch, ∀ z ∈ u,
      CBound 1 (fun z => g i (p, z)) z (B * S.τ i ^ boost k N))
    {w : PC d → ℝ} (sub : tsupport w ⊆ u)
    (reg : ∀ z ∈ u, CBound k w z A)
    {n : ℕ → ℕ} (hn : ∀ i, n i = i ∨ n i = i+1)
    (budget : penalty 1 S.M A * B ≤ ε) :
    S.Decays k N ε (fun i x =>
      let z := S.depth (n i) x.2
      w z • S.units i (g i (x.1, z))) := by
  let f (i) (x : Loc d) :=
    let z := S.depth (n i) x.2
    w z • S.units i (g i (x.1, z))
  constructor
  · change Rate S k N f
    obtain ⟨C, cp, hc⟩ := (AEst.cEst estimate k).bound
    rw [eventually_near] at hc
    obtain ⟨r, rp, hc⟩ := hc
    rw [eventually_wide, eventually_top] at hc
    refine Rate.of_bound rp (A := penalty k S.M A * C) (fun i x hx => ?_)
    let L := (ContinuousLinearMap.id ℝ Param).prodMap (S.depthL (n i))
    have hl : ‖L‖ ≤ loss S i :=
      Stage.op_prod_le (ContinuousLinearMap.norm_id_le.trans (loss_ge S i)) (depth_le (hn i))

    refine mask_bound (w := w) (g := g i) ap cp.le le_rfl hl
      (ContinuousLinearMap.snd ℝ Param (PC d)) (by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
        rw [one_mul, Prod.norm_def y]
        exact le_max_right ..)
      (fun h => ⟨reg _ (sub h), ?_⟩)
    obtain ⟨p, hp, hx⟩ := mem_thickening_iff.mp hx
    have hy := hc i (p, (L x).2) ⟨hp, sub h⟩ (L x) (by
      rw [mem_ball, Prod.dist_eq, mul_one]
      exact max_lt hx (by simpa only [dist_self] using rp))
    rwa [cScaled_one, abs_of_pos (pow_pos (S.τ_pos i) _)] at hy
  · intro i p hp z
    exact (mask_bound (w := w) (g := fun y => g i (p, y)) ap bp hk (depth_le (hn i))
      (ContinuousLinearMap.id ℝ (PC d)) ContinuousLinearMap.norm_id_le
      (fun h => ⟨(reg _ (sub h)).of_le hk, small i p hp _ (sub h)⟩)).mono
      (mul_le_mul_of_nonneg_right budget (pow_nonneg (S.τ_pos i).le _))

/-! ### Choosing cutoffs -/

/-- The purely qualitative requirements on a cutoff:
one near `K`, supported inside `u`, and effectively evaluable. -/
public structure Dye (K u : Set (PC d)) (w : PC d → ℝ) : Prop where
  hot : w =ᶠ[𝓝ˢ K] (fun _ => 1)
  nc : NC.NCOn w univ
  support : tsupport w ⊆ interior u

private theorem compact_bound {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ k f) {u} (hu : IsCompact u) :
    ∃ A ≥ 0, ∀ z ∈ u, CBound k f z A := by
  have tend : Tendsto id (𝓟 u) (𝓝ˢ u) :=
    fun _ h => subset_of_mem_nhdsSet h
  obtain ⟨C, cp, h⟩ := (CEst.fixed_compact hu (fun _ _ => hf.contDiffAt) tend).jet.bound
  simp only [eventually_principal, cScaled_one, id, abs_one, mul_one] at h
  exact ⟨C, cp.le, h⟩

private theorem dye (k : ℕ) {K u : Set (PC d)}
    (hK : IsCompact K) (hu : IsCompact u) (sub : K ⊆ interior u) :
    ∃ w, Dye K u w ∧ ∃ A ≥ 0, ∀ z ∈ u, CBound k w z A := by
  obtain ⟨w, cd, nc, hot, supp, _⟩ := exists_nc_cutoff k hK
    (isOpen_interior.mem_nhdsSet.mpr sub)
  exact ⟨w, ⟨hot, nc, supp⟩, compact_bound cd hu⟩

private theorem budget (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ cap in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioc 0 cap, A * t ≤ ε := by
  have tend : Tendsto (fun t => |A| * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (a := (0:ℝ)) tendsto_id).const_mul |A|
  filter_upwards [tend.eventually (ge_mem_nhds hε)] with cap h
  intro t ht
  exact (mul_le_mul (le_abs_self A) ht.2 ht.1.le (abs_nonneg _)).trans h

/-- Link cutoff is fully on in a neighborhood of this set. -/
@[expose] public def center (r m : ℝ) : Set (PC d) :=
  {z | ‖z.1‖ ≤ (3/2)*r ∧ ‖z.2‖ ≤ (3/2)*r / m}

/-- Seat leg cutoff is fully on in a neighborhood of this set. -/
@[expose] public def rim (buffer : ℝ) (t : SyncBranch d) : Set (PC d) :=
  cthickening (buffer/2) t.dom

public structure Palette (S : Stage d) (W : Paint d) : Prop where
  link : Dye (center S.R S.M) S.strip W.link
  leg (b) : ∀ t ∈ S.legs b, Dye (rim S.buffer t) (S.input t) (W.leg b t)

private theorem pick_link (hk : 1 ≤ k) (N : ℕ)
    {r m ε : ℝ} (hr : 0 < r) (hm : 0 < m) (hε : 0 < ε) :
    ∀ᶠ cap in 𝓝[>] (0 : ℝ), ∀ {S : Stage d}, S.R = r → S.M = m →
      S.Valid (boost k N) 200 → S.tolerance ≤ cap →
      ∃ w, Dye (center S.R S.M) S.strip w ∧
        ∀ W : Paint d, W.link = w → ∀ b, S.Decays k N ε (S.linkError W b) := by
  let u := {z : PC d | ‖z.1‖ ≤ 2*r ∧ ‖z.2‖ ≤ 2*r / m}
  have hK : IsCompact (center (d := d) r m) := by
    simp only [center, ← mem_closedBall_zero_iff]
    exact (isCompact_closedBall ..).prod (isCompact_closedBall ..)
  have hu : IsCompact u := by
    simp only [u, ← mem_closedBall_zero_iff]
    exact (isCompact_closedBall ..).prod (isCompact_closedBall ..)
  have sub : center r m ⊆ interior u := by
    rintro z ⟨a, b⟩
    have lt : 3/2*r < 2*r := by est [hr]
    have bs := b.trans_lt (div_lt_div_of_pos_right lt hm)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [continuous_fst.norm.continuousAt.eventually
      (ge_mem_nhds (a.trans_lt lt)),
      continuous_snd.norm.continuousAt.eventually (ge_mem_nhds bs)] with _ ha hb using ⟨ha, hb⟩

  obtain ⟨w, wd, A, ap, reg⟩ := dye k hK hu sub
  filter_upwards [budget (penalty 1 m A) hε] with cap h
  rintro S rfl rfl v ht
  refine ⟨w, wd, ?_⟩
  rintro W rfl b
  have eq : S.linkError W b = fun i x =>
      let z := S.depth (i+1) x.2
      W.link z • S.units i (along S b i (x.1, z) - S.linkModel z) := by
    funext i x
    simp only [Stage.linkError, along]
    rw [← S.unitsL_coe i, map_sub, S.unitsL_coe, S.units_link, S.units_depth]
  rw [eq]
  exact mask_decay hk ap v.positive.le (v.approx b).estimate (v.approx b).small
    (wd.support.trans interior_subset) reg (fun _ => Or.inr rfl)
    (h S.tolerance ⟨v.positive, ht⟩)

private def stripe (S : Stage d) (b : Bool) (t : SyncBranch d)
    (w : PC d → ℝ) (i : ℕ) (x : Loc d) : PC d :=
  let z := S.depth i x.2
  w z • (S.units i (enter S b t i (x.1, z)) - x.2)

private theorem pick_leg (hk : 1 ≤ k) (N : ℕ)
    {a ε : ℝ} (m : ℝ) (ha : 0 < a) (hε : 0 < ε) {t : SyncBranch d} (hv : t.Valid) :
    ∀ᶠ cap in 𝓝[>] (0 : ℝ), ∀ {S : Stage d}, S.buffer = a → S.M = m →
      S.Valid (boost k N) 200 → S.tolerance ≤ cap → ∀ b, t ∈ S.legs b →
      ∃ w, Dye (rim S.buffer t) (S.input t) w ∧ S.Decays k N ε (stripe S b t w) := by
  have hK : IsCompact (rim a t) := hv.compact.cthickening
  have hu : IsCompact (cthickening a t.dom) := hv.compact.cthickening
  have sub : rim a t ⊆ interior (cthickening a t.dom) :=
    (cthickening_subset_thickening' ha (half_lt_self ha) _).trans
      (isOpen_thickening.subset_interior_iff.mpr (thickening_subset_cthickening ..))
  obtain ⟨w, wd, A, ap, reg⟩ := dye k hK hu sub
  obtain ⟨L, _, hl⟩ := compact_bound (k := 1)
    (t.word.contDiff_act.of_le le_top) hu
  filter_upwards [budget (penalty 1 m A * max 1 L) hε] with cap h
  rintro S rfl rfl v ht b hm
  refine ⟨w, wd, ?_⟩
  have eq : stripe S b t w = fun i x =>
      let z := S.depth i x.2
      w z • S.units i (enter S b t i (x.1, z) - z) := by
    funext i x
    simp only [stripe]
    rw [← S.unitsL_coe i, map_sub, S.unitsL_coe, S.units_depth]
  rw [eq]
  have fee := h S.tolerance ⟨v.positive, ht⟩
  rw [mul_assoc] at fee
  refine mask_decay hk ap ?_ (enter_estimate v hm) ?_
    (wd.support.trans interior_subset) reg (fun _ => Or.inl rfl) fee
  · exact mul_nonneg (zero_le_one.trans (le_max_left ..)) v.positive.le
  intro i p hp z hz
  have use := ((against v hm).approx.small i p hp _
    (mem_image_of_mem _ hz)).comp (hl z hz)
  rw [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, mul_comm _ (max 1 L),
    ← mul_assoc] at use
  simpa only [Word.rev_act_act, enter] using use

private theorem combine {ε : ℝ} (hε : 0 < ε)
    (t : Finset (SyncBranch d)) {g : SyncBranch d → ℕ → Loc d → PC d}
    (h : ∀ j ∈ t, S.Decays k N (ε / (t.card + 1)) (g j)) :
    S.Decays k N ε (fun i x => ∑ j ∈ t, g j i x) := by
  refine ⟨CEst.sum (f := fun j (x : ℕ × Loc d) => g j x.1)
    (.of_forall fun _ => zero_lt_one) (fun j hj => (h j hj).bound), ?_⟩
  intro i p hp z
  refine (CBound.sum (f := fun j z => g j i (p, z)) (fun j hj =>
    (h j hj).small i p hp z)).mono ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by est [hε, Nat.cast_nonneg (α := ℝ) t.card])
    (pow_nonneg (S.τ_pos i).le _)

private theorem pick_side (hk : 1 ≤ k) (N : ℕ)
    {a ε : ℝ} (m : ℝ) (ha : 0 < a) (hε : 0 < ε)
    {T : Set (SyncBranch d)} (hT : SyncReq.Family T) (b : Bool) :
    ∀ᶠ cap in 𝓝[>] (0 : ℝ), ∀ {S : Stage d}, S.buffer = a → S.M = m →
      S.Valid (boost k N) 200 → S.tolerance ≤ cap → S.legs b = T →
      ∃ w : SyncBranch d → PC d → ℝ,
        (∀ t ∈ S.legs b, Dye (rim S.buffer t) (S.input t) (w t)) ∧
        ∀ W : Paint d, W.leg b = w → S.Decays k N ε (S.legError W b) := by
  have pos : 0 < ε / (hT.finite.toFinset.card + 1) := by positivity
  filter_upwards [(eventually_all_finite hT.finite).mpr (fun t ht =>
    pick_leg hk N m ha pos (hT.valid t ht))] with cap h
  rintro S rfl rfl v ht rfl
  choose! w hw dec using fun t hmem => h t hmem rfl rfl v ht b hmem
  refine ⟨w, hw, fun W hW => ?_⟩
  have eq : S.legError W b = fun i x => ∑ t ∈ hT.finite.toFinset, stripe S b t (w t) i x := by
    funext i x
    rw [Stage.legError, hW]
    exact finsum_mem_eq_finite_toFinset_sum _ hT.finite
  rw [eq]
  exact combine hε _ (g := fun t => stripe S b t (w t))
    (fun t ht => dec _ (hT.finite.mem_toFinset.mp ht))

/-- With a tolerance cap fixed before seeing the stage, both the qualitative
and quantitative cutoff requirements can be met. -/
public theorem dyes (hk : 1 ≤ k) (N : ℕ)
    {q : SyncReq d} (hq : q.Valid) {a m ε : ℝ}
    (ha : 0 < a) (hm : 0 < m) (hε : 0 < ε) :
    ∀ᶠ cap in 𝓝[>] (0 : ℝ), ∀ {S : Stage d}, S.req = q → S.buffer = a → S.M = m →
      S.Valid (boost k N) 200 → S.tolerance ≤ cap →
      ∃ W, Palette S W ∧
        (∀ b, S.Decays k N ε (S.linkError W b)) ∧
        (∀ b, S.Decays k N ε (S.legError W b)) := by
  filter_upwards [pick_link (d := d) hk N hq.pos hm hε,
    pick_side hk N m ha hε hq.send false,
    pick_side hk N m ha hε hq.recv true] with cap hl hs hr
  rintro S rfl rfl rfl v ht
  obtain ⟨l, dl, bl⟩ := hl rfl rfl v ht
  obtain ⟨s, ds, bs⟩ := hs rfl rfl v ht rfl
  obtain ⟨r, dr, br⟩ := hr rfl rfl v ht rfl
  let W : Paint d := ⟨l, fun b => bif b then r else s⟩
  refine ⟨W, ⟨dl, ?_⟩, bl W rfl, ?_⟩
  · rintro (_|_)
    · exact ds
    · exact dr
  · rintro (_|_)
    · exact bs W rfl
    · exact br W rfl

/-! ### Agreement and box geometry -/
variable {W : Paint d} {D C i : ℕ} {b : Bool} {t : SyncBranch d} {z : PC d}

private theorem in_center (h : S.Valid D C) (hz : z ∈ S.thinPlus (i+1)) :
    z ∈ center S.R S.M := by
  have u : (5+S.τ (i+1))/4 ≤ 3/2 := by est [S.τ_le_one (i+1)]
  have rp : 0 < S.R := h.req.pos
  refine ⟨hz.1, hz.2.trans ?_⟩
  calc
    _ ≤ S.τ (i+1) * ((3/2)*S.R) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right u rp.le) (S.τ_pos _).le
    _ ≤ _ := by
      rw [S.τ_succ, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity)
        (S.τ_le_one i)) S.M_pos.le

public theorem in_strip (h : S.Valid D C) (hz : z ∈ S.thinPlus (i+1)) :
    z ∈ S.strip := by
  obtain ⟨a, b⟩ := in_center h hz
  have le : 3/2 * S.R ≤ 2*S.R :=
    mul_le_mul_of_nonneg_right (by norm_num) h.req.pos.le
  exact ⟨a.trans le, b.trans (div_le_div_of_nonneg_right le S.M_pos.le)⟩

variable {x : Loc d}

private theorem coat_link (h : S.Valid D C) (w : Palette S W) (b)
    (hx : x.2 ∈ S.thinPlus (i+1)) :
    ∀ᶠ y in 𝓝 x,
      S.units i (along S b i y) = S.units (i+1) y.2 +
        S.linkError W b i (y.1, S.units (i+1) y.2) := by
  have hot := w.link.hot.filter_mono (nhds_le_nhdsSet (in_center h hx))
  filter_upwards [continuous_snd.continuousAt.eventually hot] with y hy
  simp only [Stage.linkError, Stage.depth_units, hy, one_smul, Prod.mk.eta, along,
    add_sub_cancel]

private theorem not_hot (h : S.Valid D C) (w : Palette S W)
    (ht : t ∈ S.legs b) {u} (hu : u ∈ S.legs b) (hne : u ≠ t)
    (hw : W.leg b t z ≠ 0) : W.leg b u z = 0 := by
  have ib (v) (hv : v ∈ S.legs b) (hn : W.leg b v z ≠ 0) : z ∈ S.inBox v :=
    self_subset_cthickening _ (interior_subset
      ((w.leg _ v hv).support (subset_tsupport _ hn)))
  by_contra ne
  exact disjoint_left.mp ((h.spacing.legs b).in_sep hu ht hne) (ib _ hu ne) (ib _ ht hw)

private theorem coat_leg (h : S.Valid D C) (w : Palette S W)
    (ht : t ∈ S.legs b) (hx : x.2 ∈ S.band t i) :
    ∀ᶠ y in 𝓝 x,
      S.units i (enter S b t i y) = S.units i y.2 +
        S.legError W b i (y.1, S.units i y.2) := by
  have hot := (w.leg b t ht).hot.filter_mono (nhds_le_nhdsSet hx.2)
  have hf := (family h.req b).finite
  filter_upwards [continuous_snd.continuousAt.eventually hot] with y hy
  simp only [enter, Stage.legError, Stage.depth_units]
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_eq_single_of_mem t
    (hf.mem_toFinset.mpr ht), hy, one_smul, add_sub_cancel]
  intro u hu ne
  rw [not_hot h w ht (hf.mem_toFinset.mp hu) ne (by rw [hy]; exact one_ne_zero), zero_smul]

private theorem margin (h : S.Valid D C) (hD : 2 ≤ D)
    (cap : S.tolerance ≤ S.R / 16)
    {y} (a : ‖z.1‖ ≤ S.R) (b : ‖z.2‖ ≤ S.τ i * ((5+S.τ i/2)/4*S.R))
    (e : dist y z ≤ S.tolerance * S.τ i ^ D) :
    y ∈ S.thinPlus i := by
  have rp : 0 < S.R := h.req.pos
  have tp := S.τ_pos i
  have le := S.τ_le_one i
  have small := e.trans (mul_le_mul cap
    (pow_le_pow_of_le_one tp.le le hD) (pow_nonneg tp.le _) (by positivity))
  rw [Prod.dist_eq, max_le_iff] at small
  constructor
  · est [a, small.1, tp, le, rp, norm_sub_norm_le y.1 z.1]
  · est [b, small.2, tp, rp, norm_sub_norm_le y.2 z.2]

public theorem along_box (h : S.Valid D C) (hD : 2 ≤ D)
    (cap : S.tolerance ≤ S.R / 16) (b)
    (hp : x.1 ∈ S.patch) (hx : x.2 ∈ S.thinPlus (i+1)) :
    along S b i x ∈ S.thinPlus i := by
  refine margin h hD cap (z := S.linkModel x.2) ?_ ?_ ?_
  · rw [Stage.linkModel, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.2 (pow_nonneg S.M_pos.le _))]
    have le : (3/2:ℝ) ≤ S.M^3 := by est [h.two_le_M]
    have rp : 0 < S.R := h.req.pos
    est [le, hx.1, rp]
  · rw [Stage.linkModel, norm_smul, Real.norm_of_nonneg S.M_pos.le]
    apply (mul_le_mul_of_nonneg_left hx.2 S.M_pos.le).trans
    rw [S.τ_succ, ← mul_assoc, mul_div_cancel₀ _ S.M_pos.ne']
    have rp : 0 < S.R := h.req.pos
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by est [S.τ_pos i, h.two_le_M]) rp.le) (S.τ_pos i).le
  · rw [dist_eq_norm]
    exact ((h.approx b).small i _ hp _ (in_strip h hx)).norm_le

public theorem band_in (h : S.Valid D C) (hx : z ∈ S.band t i) :
    z ∈ S.input t :=
  cthickening_mono (half_le_self (h.positive.le.trans h.buffer)) _ hx.2

public theorem enter_box (h : S.Valid D C) (hD : 2 ≤ D)
    (cap : S.tolerance ≤ S.R / 16) (ht : t ∈ S.legs b)
    (hp : x.1 ∈ S.patch) (hx : x.2 ∈ S.band t i) :
    enter S b t i x ∈ S.thinPlus i := by
  refine margin h hD cap hx.1.1 (hx.1.2.trans ?_)
    (enter_value h ht i hp (band_in h hx))
  have rp : 0 < S.R := h.req.pos
  est [S.τ_pos i, rp]

public theorem painted (h : S.Valid D C) (hD : 2 ≤ D)
    (w : Palette S W) (cap : S.tolerance ≤ S.R / 16) :
    S.Painted W := by
  refine ⟨⟨w.link.nc, w.link.support⟩,
    fun b t ht => ⟨(w.leg b t ht).nc, (w.leg b t ht).support⟩,
    h.thin_plus, fun _ _ => in_strip h, ?_, ?_⟩
  · intro b i p hp z hz
    exact ⟨along_box h hD cap b (x := (p, z)) hp hz,
      (coat_link h w b (x := (p, z)) hz).self_of_nhds⟩
  · intro b i t ht p hp z hz
    exact ⟨band_in h hz, enter_box h hD cap ht (x := (p, z)) hp hz,
      (coat_leg h w ht (x := (p, z)) hz).self_of_nhds⟩

private theorem continuous_of_error {u : Set (PC d)} {f : ℕ → Loc d → PC d}
    {g : Loc d → PC d} {r : ℕ → ℝ}
    (e : AAll (S.patch ×ˢ u) (fun i y => f i y - g y) r)
    (hp : x.1 ∈ S.patch) (hx : x.2 ∈ u) (hg : Continuous g) :
    ContinuousAt (f i) x := by
  have h := AEst.analyticAt e
  rw [eventually_near] at h
  obtain ⟨δ, dpos, h⟩ := h
  rw [eventually_wide, eventually_top] at h
  have here := h i x ⟨hp, hx⟩ x (mem_ball_self (by simpa only [mul_one] using dpos))
  rw [← sub_add_cancel (f i) g]
  exact here.continuousAt.add hg.continuousAt

variable {P : Plant d}

public theorem agree (h : P.toStage.Valid D C) (w : Palette P.toStage W)
    (paint : P.Painting W) (b i)
    (hp : x.1 ∈ P.patch) (hx : x.2 ∈ P.thinPlus i) :
    ∀ᶠ y in 𝓝 x, P.co b i (y.1, P.units i y.2) = ((P.col b i).map b).f y := by
  induction i generalizing x with
  | zero =>
    refine .of_forall fun y => ?_
    rw [paint.zero, Stage.col, Trip.nil_map]
    simp only [Stage.units, Stage.τ_zero, one_pow, one_smul, inv_one, Prod.mk.eta]
    rfl
  | succ i ih =>
    let next (y : Loc d) := (y.1, along P.toStage b i y)
    have cont : ContinuousAt next x := continuous_fst.continuousAt.prodMk
      (continuous_of_error (f := along P.toStage b) (g := fun y => P.linkModel y.2)
        (h.approx b).estimate hp (in_strip h hx) (P.linkL.continuous.comp continuous_snd))
    have m : (next x).2 ∈ P.thinPlus i := (paint.painted.stepLink b i _ hp _ hx).1
    filter_upwards [coat_link h w b hx, cont.eventually (ih (x := next x) hp m)] with y hy hj
    rw [paint.succ, ← hy, Stage.col_succ]
    exact hj

public theorem agree_leg (h : P.toStage.Valid D C) (w : Palette P.toStage W)
    (paint : P.Painting W) (i) (ht : t ∈ P.legs b)
    (hp : x.1 ∈ P.patch) (hx : x.2 ∈ P.band t i) :
    ∀ᶠ y in 𝓝 x, P.coLeg b i (y.1, P.units i y.2) =
      ((P.reach b t i).map b).f (y.1, t.word.act y.2) := by
  let next (y : Loc d) := (y.1, enter P.toStage b t i y)
  have cont : ContinuousAt next x := continuous_fst.continuousAt.prodMk
    (continuous_of_error (enter_estimate h ht) hp (band_in h hx) continuous_snd)
  have m : (next x).2 ∈ P.thinPlus i :=
    (paint.painted.stepLeg b i t ht _ hp _ hx).2.1
  filter_upwards [coat_leg h w ht hx,
    cont.eventually (agree h w paint b i (x := next x) hp m)] with y hy hj
  rw [paint.coLeg, ← hy, Stage.reach_map]
  exact hj

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Column
