module

public import OAI.NumberTheory.BSD.Prob.Degree.Call
public import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC
public import OAI.NumberTheory.BSD.Prob.Degree.LawDefs
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
import OAI.NumberTheory.BSD.Prob.Degree.Ops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR

variable {L : Type*} [RankLat L]

/-- D obtained by restricting the domain of E. -/
structure Part (D E : Degree L) : Prop where
  reg {x} : D.reg x → E.reg x
  d {x} : D.reg x → D.d x = E.d x

/-- Restriction with interval calls preserved (when both endpoints retained). -/
structure CallPart (D E : Degree L) : Prop extends D.Part E where
  callBetween {A B} : D.reg A → D.reg B → A ≤ B →
    D.callBetween A B = E.callBetween A B

variable {D E H : Degree L}

namespace Part

theorem refl (D : Degree L) : D.Part D := ⟨id, fun _ => rfl⟩

theorem trans (h : D.Part E) (k : E.Part H) : D.Part H :=
  ⟨fun hx => k.reg (h.reg hx), fun hx => (h.d hx).trans (k.d (h.reg hx))⟩

variable (h : D.Part E) {A B : L}
include h

theorem callBetween_le (ha : D.reg A) (hab : A ≤ B) (s : ℝ) :
    D.callBetween A B s ≤ E.callBetween A B s := by
  refine D.callBetween_le ha hab fun x hx hax hxb => ?_
  rw [h.d ha, h.d hx]
  exact E.le_callBetween (h.reg hx) hax hxb s

theorem call_le (s : ℝ) : D.call s ≤ E.call s :=
  h.callBetween_le D.reg_bot bot_le s

theorem call_eq_of_opt {x : L} {s} (hx : D.reg x) (ho : E.Opt s x) :
    D.call s = E.call s := by
  refine le_antisymm (h.call_le s) ?_
  rw [← ho.eq, ← h.d hx]
  exact D.le_call hx s

theorem regularUSC (he : E.RegularUSC) : D.RegularUSC :=
  RegularUSC.of_eqOn (he.usc.mono fun _ hx => h.reg hx) fun _ hx => h.d hx

theorem interval [Fact (A ≤ B)] (ha : D.reg A) (hb : D.reg B) :
    (D.interval ha hb).Part (E.interval (h.reg ha) (h.reg hb)) where
  reg hx := h.reg hx
  d hx := by rw [D.d_interval hx, E.d_interval (h.reg hx), h.d ha, h.d hx]

theorem addRegular (f hb hs hc) :
    (D.addRegular f hb hs hc).Part (E.addRegular f hb hs hc) where
  reg hx := h.reg hx
  d hx := by rw [D.d_addRegular hx, E.d_addRegular (h.reg hx), h.d hx]

theorem shift (t) : (D.shift t).Part (E.shift t) :=
  h.addRegular _ _ _ _

theorem scale (t) : (D.scale t).Part (E.scale t) where
  reg hx := h.reg hx
  d hx := by rw [d_scale_eq, d_scale_eq, h.d hx]

end Part

namespace CallPart

theorem refl (D : Degree L) : D.CallPart D :=
  ⟨Part.refl D, fun _ _ _ => rfl⟩

theorem trans (h : D.CallPart E) (k : E.CallPart H) : D.CallPart H where
  toPart := h.toPart.trans k.toPart
  callBetween ha hb hab := by
    rw [h.callBetween ha hb hab, k.callBetween (h.reg ha) (h.reg hb) hab]

variable (h : D.CallPart E) {A B : L}
include h

theorem call : D.call = E.call :=
  h.callBetween D.reg_bot D.reg_top bot_le

theorem put : D.put = E.put := by
  funext s; rw [put_eq, put_eq, h.call, h.d D.reg_top]

theorem interval [Fact (A ≤ B)] (ha : D.reg A) (hb : D.reg B) :
    (D.interval ha hb).CallPart (E.interval (h.reg ha) (h.reg hb)) where
  toPart := h.toPart.interval ha hb
  callBetween hx hy hxy := by
    rw [D.callBetween_interval _ _ hx hxy,
      E.callBetween_interval _ _ (h.reg hx) hxy]
    exact h.callBetween hx hy hxy

theorem callOn (hb : D.reg B) : D.callOn B = E.callOn B :=
  h.callBetween D.reg_bot hb bot_le

theorem putBetween (ha : D.reg A) (hb : D.reg B) (hab : A ≤ B) :
    D.putBetween A B = E.putBetween A B := by
  funext t
  rw [Degree.putBetween, Degree.putBetween, h.callBetween ha hb hab, h.d ha, h.d hb]

theorem putOn (hb : D.reg B) : D.putOn B = E.putOn B :=
  h.putBetween D.reg_bot hb bot_le

theorem lawBetween (ha : D.reg A) (hb : D.reg B) (hab : A ≤ B) :
    D.lawBetween A B = E.lawBetween A B :=
  D.lawBetween_congr (h.callBetween ha hb hab)

theorem lawOn (hb : D.reg B) : D.lawOn B = E.lawOn B :=
  D.lawOn_congr (h.callOn hb)

theorem law : D.law = E.law :=
  D.law_congr h.call

theorem shift (t) : (D.shift t).CallPart (E.shift t) where
  toPart := h.toPart.shift t
  callBetween ha hb hab := by
    funext s
    rw [D.callBetween_shift ha hab, E.callBetween_shift (h.reg ha) hab,
      h.callBetween ha hb hab]

theorem scale (t) : (D.scale t).CallPart (E.scale t) where
  toPart := h.toPart.scale t
  callBetween ha hb hab := by
    funext s
    rcases lt_or_ge 0 t with ht | ht
    · rw [D.callBetween_scale ha hab ht, E.callBetween_scale (h.reg ha) hab ht,
        h.callBetween ha hb hab]
    · have k (D : Degree L) (x) : (D.scale t).d x = 0 := by
        rw [d_scale_eq, max_eq_right ht, zero_mul]
      rw [(D.scale t).callBetween_of_flat ha hab hb (k D),
        (E.scale t).callBetween_of_flat (h.reg ha) hab (h.reg hb) (k E)]

end CallPart

namespace Part

open MeasureTheory Filter

variable (h : D.Part E) {F : ShaFiniteness.F L}
include h

theorem simple (hF : D.Simple F) : E.Simple F :=
  ⟨hF.simple, fun t => h.reg (hF.reg t)⟩

theorem layer {t} (ht : D.reg (cut F t)) :
    layer D.d F t = layer E.d F t := by
  rw [HeckeWeil.AR.layer, HeckeWeil.AR.layer, h.d ht, h.d D.reg_top]

theorem regular (hF : D.Regular F) : E.Regular F :=
  ⟨hF.reg.mono fun _ => h.reg, hF.int.congr (hF.reg.mono fun _ => h.layer)⟩

theorem regular_of (hF : E.Regular F) (hr : ∀ᵐ t, D.reg (cut F t)) : D.Regular F :=
  ⟨hr, hF.int.congr (hr.mono fun _ ht => (h.layer ht).symm)⟩

theorem spread (hF : D.Regular F) : D.spread F = E.spread F :=
  integral_congr_ae (hF.reg.mono fun _ => h.layer)

theorem obj (hF : D.Regular F) : D.obj F = E.obj F := by
  rw [Degree.obj, Degree.obj, h.spread hF]

theorem growth {c} (k : E.Growth c) : D.Growth c :=
  fun _ hF => (h.spread hF.regular).trans_le (k _ (h.simple hF))

theorem bound {b} (k : E.Bound b) : D.Bound b :=
  fun _ hF => (h.obj hF.regular).trans_le (k _ (h.simple hF))

theorem finite (k : E.Finite) : D.Finite :=
  (h.bound k.bound).finite

theorem energy_le (k : E.Finite) : D.energy ≤ E.energy :=
  (h.bound k.bound).energy_le

theorem maximizer (k : E.Maximizer F) (hr : D.Regular F) : D.Maximizer F :=
  ⟨hr, (h.obj hr).symm ▸ h.bound k.bound⟩

theorem call_eq_of_ae (k : ∀ᵐ s, ∃ x, D.reg x ∧ E.Opt s x) : D.call = E.call :=
  MeasureTheory.Measure.eq_of_ae_eq
    (k.mono fun _ ⟨_,hx,ho⟩ => h.call_eq_of_opt hx ho) D.continuous_call E.continuous_call

end Part
end OAI.NumberTheory.BSD.Degree
