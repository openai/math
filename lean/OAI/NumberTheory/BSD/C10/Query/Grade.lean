module
public import OAI.NumberTheory.BSD.C10.Scan.Mold
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Prob.Degree.Limits
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.AC.Bundle.Hom

/-- Grade inequality, or supermodularity along a map.
Compare `f.fiber.len_grade`. Also follows from `regret_nonneg`
(`C03.Place.Loss`); direct to avoid extra dependencies. -/
public theorem price_grade {A : AC} {B D : A.Bundle} (f : B ⟶ᵦ D)
    {U : B.Cut} {V : D.Cut} (hU : B.Good U) (hV : D.Good V) :
    B.price U + D.price V ≤
      B.price (U ⊓ f.fiber.comap V) + D.price (f.fiber.map U ⊔ V) := by
  have h := ((D.proj V hV).comp f).price_le U hU
  rwa [comp_fiber, proj_fiber, Obj.Hom.ker_comp, Obj.Cut.ker_proj, Obj.Hom.comp_map,
    D.price_proj_map hV (hU.map f), sup_comm, ← add_sub_assoc, le_sub_iff_add_le] at h

end OAI.NumberTheory.BSD.AC.Bundle.Hom

public section
namespace OAI.NumberTheory.BSD.C10.Mold

open Filter Topology

variable {G : PhaseGroup} {D : Deck G} {X Y : D.A.N.Obj}

/-- Total-degree formula on unpenalized pressure of a mold. -/
theorem tendsto_W (M : Mold D X) (h : (D.A.nb X).Good M.cut) :
    Tendsto (fun t => M.W t 0 - t * len M.cut) atTop (𝓝 (M.d M.cut)) := by
  let B := D.A.nb X
  have ht : Tendsto (fun t => -(M.shift + t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left _ M.shift tendsto_id)
  have hp := (B.closed_D.tendsto_putOn (show B.D.reg M.cut from h)).comp ht
  rw [← zero_add (M.d M.cut)]
  refine (hp.add_const (M.d M.cut)).congr fun t => ?_
  rw [W_zero, Function.comp_apply, Degree.putOn_eq, AC.Bundle.d_D, d]
  dsimp only [B]
  ring

variable (M : Mold D X) (N : Mold D Y) (f : X ⟶ₒ Y)

theorem d_grade (hs : M.shift = N.shift)
    {U V} (hU : (D.A.nb X).Good U) (hV : (D.A.nb Y).Good V) :
    M.d U + N.d V ≤ M.d (U ⊓ (D.A.nG.map f).comap V) +
      N.d ((D.A.nG.map f).map U ⊔ V) := by
  unfold d
  rw [hs]
  conv_lhs => rw [add_add_add_comm, ← mul_add]
  conv_rhs => rw [add_add_add_comm, ← mul_add]
  rw [(D.A.nG.map f).len_grade U V]
  exact add_le_add_left ((D.A.nbMap f).price_grade hU hV) _

/-- Image inequality when shifts differ (installation). -/
theorem d_image {U} (hU : (D.A.nb X).Good U) :
    M.d U ≤ M.d (U ⊓ (D.A.nG.map f).ker) +
      N.d ((D.A.nG.map f).map U) +
      (M.shift - N.shift) * len ((D.A.nG.map f).map U) := by
  let N' : Mold D Y := ⟨N.cut, M.shift⟩
  have g := M.d_grade N' f rfl hU (D.A.nb Y).good_bot
  rw [d_bot, add_zero, Obj.Hom.comap_bot, sup_bot_eq] at g
  refine g.trans_eq ?_
  rw [add_assoc]
  congr 1
  rw [d, d, add_assoc, ← add_mul, add_sub_cancel]

theorem d_subordinate {U} (hU : (D.A.nb X).Good U) (hm : U ≤ M.cut)
    {K : X.Cut} (hk : U ≤ D.A.nG.cut K) (t a : ℝ) :
    M.d U ≤ M.W t (Penalty.one a K) - t * len U := by
  have h := M.le_W hU hm t (Penalty.one a K)
  rwa [Penalty.one_push, Penalty.one_cost, gap_of_le hk, mul_zero, sub_zero,
    ← le_sub_iff_add_le] at h

end OAI.NumberTheory.BSD.C10.Mold
