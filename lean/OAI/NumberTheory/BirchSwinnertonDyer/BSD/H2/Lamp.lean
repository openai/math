module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Prox
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Threshold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Score

/-!
# Splitting costs at a cut and support on thresholds

`IsExpense.lamp`, `support_ind`, `opt_ind`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
    [Zero X] [Based X] [CAT0 X] [IsCone X]

section
omit [Based X]

theorem Near.plus_sort {x y : X} (h : Near x y) :
    plus (x ⊓ y) (x ⊔ y) = plus x y := by
  rw [plus,plus]
  congr 1
  symm
  apply dist_eq_zero.mp
  have a := dist_mid_sq_le (mid x y) (x ⊓ y) (x ⊔ y)
  have b := dist_sq_sort (mid x y) (mid x y) x y
  rw [dist_comm (x ⊓ y) (x ⊔ y),h.dist_sup_inf] at a
  rw [inf_idem,sup_idem,dist_comm (mid x y) x,dist_mid_left,dist_mid_right] at b
  nlinarith only [a,b]

theorem pair_lamp [Tight X] (x y : X) :
    pair (x ⊓ 0) y + pair (x ⊔ 0) y = pair x y := by
  apply le_antisymm
  · have h := pair_plus y (x ⊓ 0) (x ⊔ 0)
    rw [(near x 0).plus_sort,plus_zero_right] at h
    simpa only [pair_comm y] using h
  · simpa using pair_supermod x 0 y

end

variable [Tight X] [CompleteSpace X]

namespace IsExpense
variable {g : X → WithTop ℝ} {slope : ℝ}

theorem lamp (H : IsExpense g slope) (x : X) :
    g (x ⊓ 0) + g (x ⊔ 0) = g x := by
  apply le_antisymm
  · simpa [H.zero] using H.submod x 0
  · simpa only [(near x 0).plus_sort,plus_zero_right] using H.subadd (x ⊓ 0) (x ⊔ 0)

/-- Points attaining the supporting cost bound. -/
@[expose] def Contact (g : X → WithTop ℝ) (x : X) : Prop :=
  g x = ↑(-pair x (prox g) : ℝ)

theorem contact_prox (H : IsExpense g slope) : Contact g (prox g) := by
  rw [Contact,pair_self]
  exact H.cone.prox_cost

theorem contact_shift (H : IsExpense g slope) {x : X} (hx : Contact g x) (t : ℝ) :
    Contact g (shift t x) := by
  rw [Contact,H.map_shift,hx,pair_shift_left,H.vol_prox,←WithTop.coe_add]
  ring_nf

omit [Loose X] [Based X] [Tight X] [CompleteSpace X] in
theorem contact_scale (H : IsExpense g slope) {x : X} (hx : Contact g x)
    {t : ℝ} (ht : 0 ≤ t) : Contact g (scale t x) := by
  rw [Contact,H.map_scale ht,hx,pair_scale_left ht,Cost.nn_smul_coe ht,mul_neg]

theorem contact_lamp (H : IsExpense g slope) {x : X} (hx : Contact g x) :
    Contact g (x ⊓ 0) ∧ Contact g (x ⊔ 0) := by
  have a := H.cone.support (x ⊓ 0)
  have b := H.cone.support (x ⊔ 0)
  have e : g (x ⊓ 0) + g (x ⊔ 0) = ↑(-pair (x ⊓ 0) (prox g) : ℝ) +
      ↑(-pair (x ⊔ 0) (prox g) : ℝ) := by
    rw [H.lamp,hx,←WithTop.coe_add,←neg_add,pair_lamp]
  exact ⟨le_antisymm ((WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp
      ((add_le_add le_rfl b).trans_eq e)) a,
    le_antisymm ((WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp
      ((add_le_add a le_rfl).trans_eq e)) b⟩

theorem contact_closed (H : IsExpense g slope) : IsClosed {x | Contact g x} := by
  have k : Continuous (fun x : X => (x,(↑(-pair x (prox g) : ℝ) : WithTop ℝ))) :=
    continuous_id.prodMk (WithTop.continuous_coe.comp (by fun_prop))
  have e : {x | Contact g x} = {x | g x ≤ ↑(-pair x (prox g) : ℝ)} := by
    ext x
    exact ⟨fun (h : _ = _) => h.le,fun h => le_antisymm h (H.cone.support x)⟩
  rw [e]
  exact H.lsc.isClosed_epigraph.preimage k

theorem contact_threshold (H : IsExpense g slope) {x : X} (hx : Contact g x) (t : ℝ) :
    Contact g (threshold t x).val := by
  refine H.contact_closed.mem_of_tendsto (tendsto_ramp t x) ?_
  filter_upwards [Filter.eventually_ge_atTop 0] with n hn
  rw [ramp, ← shift_inf]
  exact (H.contact_lamp (H.contact_shift
    (H.contact_lamp (H.contact_scale (H.contact_shift hx _) hn)).1 _)).2

/-- Support equality on every level of the optimizer. -/
theorem support_ind (H : IsExpense g slope) (t : ℝ) :
    g (threshold t (prox g)).val = ↑(-pair (threshold t (prox g)).val (prox g) : ℝ) :=
  H.contact_threshold H.contact_prox t

/-- A level of the optimizer minimizes among indicators at its slope. -/
theorem opt_ind (H : IsExpense g slope) (t : ℝ) (x : X) (hx : IsInd x) :
    let y := (threshold t (prox g)).val
    g y + ↑(t * vol y : ℝ) ≤ g x + ↑(t * vol x : ℝ) := by
  dsimp only
  rw [H.support_ind]
  refine le_trans ?_ (add_le_add (H.cone.support x) le_rfl)
  have k := P2.Score.deg_shift_max (score_l1 (prox g)) t ⟨x,hx⟩
  rw [deg_score,level_score,deg_score,Inds.size_eq_vol,Inds.size_eq_vol] at k
  rw [←WithTop.coe_add,←WithTop.coe_add,WithTop.coe_le_coe,pair_comm _ (prox g),pair_comm x]
  linarith only [k]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.IsExpense
