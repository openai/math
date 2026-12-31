module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Screen.Current
import OAI.NumberTheory.Langlands.BlochKato.SR.Sponsor
import OAI.NumberTheory.Langlands.BlochKato.Value

/-!
# Reserve without ordinary entries
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

namespace Screen.Leased
variable (l : T.Leased)
include l

theorem reserve (q : T.Rig i X) (p : (T.E i).remote.Positive X q) :
    (T.plain i q).HasReserve 0 := by
  obtain ⟨_,_,g⟩ := l
  let P : Plan (T.E i).remote X.lab := ⟨fun _ => .unit, 0, fun _ _ => 0, q⟩
  have e : (T.E i).Sound := g.sound false i
  have v : P.Valid := by
    refine ⟨.zero, fun _ _ => .zero, ?_, fun _ _ => ?_⟩ <;>
      funext x y
    · simp [P,Script.relOnly]
    · simp [P,Script.axisOnly]
  have c : 0 ≤ (T.E i).cost P := by
    apply pay_floor; intro k
    have h : (T.E i).PayLaw := (g.permit false i).toPayLaw
    rw [show P.cell k = ⟨0,q⟩ by simp [Plan.cell,P], ← h.pay_zero X.lab]
    exact h.rig .zero ⟨fun _ _ => le_rfl, fun _ _ _ => rfl⟩ v.relOnly p
  have d : (T.E i).obj P = T.plain i q := by
    have eq : (T.E i).extra P = fun b => (T.E i).remote.value b q := by
      funext b x
      simp [Engine.extra,Engine.ordinary,P,e.toCoreLaw.value_zero]
    change bump _ ((T.E i).extra P) = T.plain i q
    rw [eq]; rfl
  rw [← d]
  exact fun _ _ a b x => le_trans (mul_le_mul_of_nonneg_left c (by positivity))
    ((e.energy.ordinary _ v).reserve a b x)


theorem positive (i : T.I) : (T.E i).remote.Positive (T.Y i) (T.rig i) := by
  obtain ⟨_,_,g⟩ := l
  exact (g.grant false i).positive

theorem pot_reserve (i : T.I) : (T.plain i (T.rig i)).HasReserve 0 :=
  l.reserve _ (l.positive i)

theorem keep_reserve (i : T.I) (a) : (T.keep false i a).HasReserve 0 :=
  l.reserve _ (rig_pos_tens (l.positive i) (rig_pos_zero _ (markers B _ a)))

end Screen.Leased
end OAI.NumberTheory.Langlands.BlochKato.SR
