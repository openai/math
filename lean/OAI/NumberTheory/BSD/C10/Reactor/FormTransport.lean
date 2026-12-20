module
public import OAI.NumberTheory.BSD.C10.Reactor.D
public import OAI.NumberTheory.BSD.C03.Form.Transport
public import OAI.NumberTheory.BSD.C09.Chart.IsoCut
public import OAI.NumberTheory.BSD.Prob.Crop.Basic
import OAI.NumberTheory.BSD.C03.Form.Sub

/-!
# Degree behavior under transporting a form

`L.crops_transport e` and wrappers, to reduce expressions involving
the degree of the form `L.transport e`. Unconditional on regularity.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open HeckeWeil.AR ShaFiniteness Stage Obj

namespace Degree.Crops

variable {P Q : Type*} [RankLat P] [RankLat Q]
  {D : Degree P} {E : Degree Q}
  {f : P → Q} (h : E.Crops f D 0) (h0 : E.d (f ⊥) = 0)
include h h0

theorem d_of_zero (x) : E.d (f x) = D.d x := by
  by_cases hx : D.reg x
  · simpa only [h0, sub_zero, zero_mul, add_zero] using (h.d_eq hx).symm
  · rw [D.d_eq_zero hx, E.d_eq_zero (fun h' => hx (h.reg_iff.mp h'))]

theorem callBetween_of_zero (x y) :
    E.callBetween (f x) (f y) = D.callBetween x y := by
  funext s
  refine congrArg sSup ?_
  ext
  constructor
  · rintro ⟨z, ⟨hz, hl, hu⟩, rfl⟩
    obtain ⟨w, rfl⟩ := h.surj_of hl hu
    refine ⟨w, ⟨h.reg_iff.mp hz, h.le_iff.mp hl, h.le_iff.mp hu⟩, ?_⟩
    dsimp
    rw [h.d_of_zero h0, h.d_of_zero h0, h.len_sub]
  · rintro ⟨z, ⟨hz, hl, hu⟩, rfl⟩
    refine ⟨f z, ⟨h.reg hz, h.mono hl, h.mono hu⟩, ?_⟩
    dsimp
    rw [h.d_of_zero h0, h.d_of_zero h0, h.len_sub]

theorem lawBetween_of_zero (x y) :
    E.lawBetween (f x) (f y) = D.lawBetween x y := by
  rw [Degree.lawBetween, Degree.lawBetween, h.callBetween_of_zero h0]

theorem pressureBetween_of_zero (x y t) (p : Penalty P) :
    E.pressureBetween (f x) (f y) t (p.push f) = D.pressureBetween x y t p := by
  rw [Degree.pressureBetween, Degree.pressureBetween, (h.penalize p).callBetween_of_zero]
  rw [E.d_penalize h.reg_bot, h0, h.cost_eq, Penalty.cost_bot, sub_zero]

end Degree.Crops

namespace AC.Form
variable {A : AC} {X Y : A.G.Obj} (L : A.Form X) (e : X ≅ₒ Y)

theorem extd_transport_cut (x) :
    (L.transport e).D.extd (e.cut x) = L.D.extd x :=
  L.deg_transport_map e x

theorem reg_transport_cut (x) :
    (L.transport e).D.reg (e.cut x) ↔ L.D.reg x := by
  rw [← Degree.extd_ne_bot, ← Degree.extd_ne_bot, L.extd_transport_cut]

theorem crops_transport : (L.transport e).D.Crops e.cut L.D 0 where
  le_iff := e.cut.le_iff_le
  surj _ _ := e.cut.surjective _
  len_eq _ := by rw [map_bot, Cut.len_bot, sub_zero, e.len_cut]
  reg_iff := L.reg_transport_cut e _
  d_eq hx := by
    rw [map_bot, Degree.d_bot, sub_zero, zero_mul, add_zero,
      ← WithBot.coe_eq_coe, ← Degree.extd_eq _ hx,
      ← Degree.extd_eq _ ((L.reg_transport_cut e _).mpr hx),
      L.extd_transport_cut]

private theorem d_tr_bot : (L.transport e).D.d (e.cut ⊥) = 0 := by
  rw [map_bot, Degree.d_bot]

theorem d_transport_cut (x) :
    (L.transport e).D.d (e.cut x) = L.D.d x :=
  (L.crops_transport e).d_of_zero (L.d_tr_bot e) x

theorem callBetween_transport_cut (x y) :
    (L.transport e).D.callBetween (e.cut x) (e.cut y) =
      L.D.callBetween x y :=
  (L.crops_transport e).callBetween_of_zero (L.d_tr_bot e) x y

theorem lawBetween_transport_cut (x y) :
    (L.transport e).D.lawBetween (e.cut x) (e.cut y) = L.D.lawBetween x y :=
  (L.crops_transport e).lawBetween_of_zero (L.d_tr_bot e) x y

theorem pressureBetween_transport_cut (x y t) (p : Penalty X.Cut) :
    (L.transport e).D.pressureBetween (e.cut x) (e.cut y) t (p.push e.cut) =
      L.D.pressureBetween x y t p :=
  (L.crops_transport e).pressureBetween_of_zero (L.d_tr_bot e) x y t p

theorem pressure_transport_cut (t) (p : Penalty X.Cut) :
    (L.transport e).D.pressure t (p.push e.cut) = L.D.pressure t p := by
  simpa only [map_bot, map_top] using! L.pressureBetween_transport_cut e ⊥ ⊤ t p

theorem call_transport : (L.transport e).D.call = L.D.call := by
  simpa only [map_bot, map_top] using! L.callBetween_transport_cut e ⊥ ⊤

theorem law_transport : (L.transport e).D.law = L.D.law := by
  simpa only [map_bot, map_top] using! L.lawBetween_transport_cut e ⊥ ⊤

theorem neutral_transport : (L.transport e).Neutral ↔ L.Neutral := by
  have h : (L.transport e).D.d ⊤ = L.D.d ⊤ := by
    simpa only [map_top] using L.d_transport_cut e ⊤
  rw [← neutral_D, ← neutral_D, Degree.neutral_iff_call,
    Degree.neutral_iff_call, L.call_transport, h]

end AC.Form
end OAI.NumberTheory.BSD
