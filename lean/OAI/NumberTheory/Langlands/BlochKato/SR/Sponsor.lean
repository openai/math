module

public import OAI.NumberTheory.Langlands.BlochKato.Yield
public import OAI.NumberTheory.Langlands.BlochKato.Tone.Chime.AddTone
import OAI.NumberTheory.Langlands.BlochKato.Log
import OAI.NumberTheory.Langlands.BlochKato.PlanRead
import OAI.NumberTheory.Langlands.BlochKato.Script.Products
import OAI.NumberTheory.Langlands.BlochKato.SR.Positive
import OAI.NumberTheory.Langlands.EN.CapAlg

/-!
# Pay transfer for plans with positive readings
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open EN Lab

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {X : Geo finiteKit} {R : Remote B X} {E : Engine B}
  {A C : Lab finiteKit} {Y Z : ALab finiteKit}

theorem rig_pos_zero (R : Remote B X) (Y) : R.Positive Y 0 :=
  fun _ _ => ⟨(caps_zero _ _).capped, emits_zero _ _, emits_zero _ _⟩

theorem rig_pos_tens {q t} (h : R.Positive Y q) (k : R.Positive Z t) :
    R.Positive (Y.prod Z) (R.tens q t) :=
  fun i p => ⟨(h i p).capped.prod (k i p).capped,
    (h i p).emits.prod (k i p).emits, by
      have t := (h i p).nonneg.prod (k i p).nonneg; rw [zero_tens_zero] at t; exact t⟩

theorem by_phase {x y : B.D} (hr : ∀ z, B.age x z = B.age y z)
    (ha : ∀ i p z, B.depth p (B.side i x) z = B.depth p (B.side i y) z) : x = y := by
  apply le_antisymm
  · exact B.le_iff.mpr ⟨fun z => (hr z).le, fun i p z => (ha i p z).le⟩
  · exact B.le_iff.mpr ⟨fun z => (hr z).ge, fun i p z => (ha i p z).ge⟩

theorem by_read {s t : Script B.D A} (hr : ∀ z, s.rel z = t.rel z)
    (ha : ∀ i p z, s.axis i p z = t.axis i p z) : s = t :=
  funext fun x => funext fun y => by_phase (fun z => congrFun (congrFun (hr z) x) y)
    (fun i p z => congrFun (congrFun (ha i p z) x) y)

theorem only_off {s : Script B.D A} (h : s.relOnly = s) : s.axis = 0 := by
  rw [← h,Script.axis_relOnly_read]

theorem by_chime {s : Script B.D Y.lab} (hr : ∀ z, Tone.Chime Y (s.rel z))
    (ha : ∀ i p z, Tone.Chime Y (s.axis i p z)) :
    s.Positive Y where
  nonneg _ _ := B.nonneg_iff.mpr ⟨fun z => (hr z).nonneg _ _, fun i p z => (ha i p z).nonneg _ _⟩
  invariant _ _ _ := by_phase (fun z => (hr z).trans ..) (fun i p z => (ha i p z).trans ..)

theorem pay_push (h : E.PayLaw) (m : Act E.remote A) (v : m.Valid)
    (e : Gate A C) (s : Script B.D C) (q) (hs : m.s = Script.pull e s)
    (hq : E.remote.push e m.rig = q) : E.pay m = E.pay ⟨s,q⟩ := by
  have eq : Script.pull e.symm m.s = s := by
    rw [hs]; funext x y; simp [Script.pull]
  rw [← h.push e v,eq,hq]


theorem pay_floor {P : Plan E.remote A} {c : ℝ} (h : ∀ k, c ≤ E.pay (P.cell k)) :
    c ≤ E.cost P :=
  (P.both.avg_const _).symm.le.trans (P.both.avg_le h)

/-- A positive plan with backed rig. -/
structure Sponsor (E : Engine B) (Y : ALab finiteKit) (P : Plan E.remote Y.lab) : Prop where
  pay : E.PayLaw
  valid : P.Valid
  rig : E.remote.Positive Y P.rig
  rel z : Tone.Chime Y (P.rel.rel z)
  axis i k p z : Tone.Chime Y ((P.axis i k).axis i p z)

namespace Sponsor

variable {P : Plan E.remote Y.lab} (h : Sponsor E Y P)
include h

theorem flagged (k) : E.pay ⟨P.rel,P.rig⟩ ≤ E.pay (P.cell k) := by
  have e : (P.cell k).s.relOnly = P.rel := by
    refine by_read (fun z => ?_) (fun _ _ _ => ?_)
    · rw [Script.rel_relOnly_read,h.valid.cell_rel]
    · rw [Script.axis_relOnly_read,h.valid.axis_rel]
  rw [← e]
  refine h.pay.axes (h.valid.cell k) (by_chime (fun z => ?_) (fun i p z => ?_)) h.rig
  · rw [h.valid.cell_rel]; exact h.rel _
  · rw [h.valid.cell_axis]; exact h.axis ..

theorem plain (k) : E.pay ⟨P.rel,0⟩ ≤ E.pay (P.cell k) := by
  have r : P.rel.Positive Y := by
    refine by_chime h.rel (fun _ _ _ => ?_)
    rw [h.valid.axis_rel]
    exact .zero
  exact (h.pay.rig h.valid.rel r h.valid.relOnly h.rig).trans (h.flagged k)


theorem nonneg (w : P.rel = 0) (k) : 0 ≤ E.pay (P.cell k) := by
  have := h.plain k
  rw [w] at this
  exact (h.pay.pay_zero _).symm.le.trans this

theorem shady (e : Gate Y.lab C) (s : Script B.D C) (q) (o : s.relOnly = s)
    (hs : ∀ z x y, P.rel.rel z x y = s.rel z (e x) (e y))
    (hq : E.remote.push e P.rig = q) :
    E.pay ⟨s,q⟩ ≤ E.cost P := by
  have eq : P.rel = Script.pull e s := by
    refine by_read (fun z => funext fun x => funext fun y => hs z x y) (fun i p z => ?_)
    rw [h.valid.axis_rel,Script.axis_pull,only_off o]
    rfl
  rw [← pay_push h.pay ⟨P.rel,P.rig⟩ h.valid.rel e s q eq hq]
  exact pay_floor h.flagged

theorem naked (π : Y →+ Z) (s : Script B.D Z.lab) (onto : Function.Surjective π)
    (v : s.Valid) (o : s.relOnly = s)
    (hs : ∀ z x y, P.rel.rel z x y = s.rel z (π x) (π y)) :
    E.pay ⟨s,0⟩ ≤ E.cost P := by
  have pn (z) : 0 ≤ s.rel z := by
    intro x y
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    exact (h.rel z).nonneg x y |>.trans_eq (hs z x y)
  obtain ⟨K,f,rfl⟩ := exists_quotient_flag π onto
  rw [← h.pay.pad (m := ⟨s,0⟩) v K.lab]
  refine (pay_push h.pay ⟨P.rel,0⟩ h.valid.rel f.coord _ _ ?_ ?_).ge.trans (pay_floor h.plain)
  · change P.rel = Script.pull f.coord (s.product 0)
    refine by_read (fun z => ?_) (fun i p z => ?_)
    · rw [Script.rel_pull,Script.rel_product]
      have zz : (0 : Script B.D K.lab).rel z = 0 := Script.see_zero (B.readRel z)
      rw [zz,product_eq_proj (v.rel_good z) (pn z)]
      funext x y
      simp only [Tone.pull,ALab.Flag.coord_fst]
      exact hs ..
    · rw [h.valid.axis_rel,Script.axis_pull,Script.axis_product,only_off o]
      have zz : (0 : Script B.D K.lab).axis i p z = 0 := Script.see_zero (B.readAxis i p z)
      rw [zz]
      simp only [Pi.zero_apply,Tone.product_zero_zero]
      rfl
  · funext i p
    exact (push_zero ..).trans (zero_tens_zero ..).symm

end Sponsor
end OAI.NumberTheory.Langlands.BlochKato.SR
