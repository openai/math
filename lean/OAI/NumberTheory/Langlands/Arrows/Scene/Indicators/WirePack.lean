module

public import OAI.NumberTheory.Langlands.Arrows.Scene.PackCuts
public import OAI.NumberTheory.Langlands.WireLens
public import OAI.NumberTheory.Langlands.EN.Em.Direct
public import OAI.NumberTheory.Langlands.PushSup

/-!
# Score coordinates on wires

Generic emitters are precisely bounded scores. Pull and direct are
image with a lower floor, and preimage with an upper ceiling.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Arrows.Scene.Indicators

open Geometry.Langlands

open EN ALab

variable {K : LabelKit} {G : Geo K} [EmSceneTheorem] [Control G] [Split G] [EN.IsCone G]
variable [RecognitionAPI.{0}]
variable {P : Plan K} {hr : RatesOK G P.N} (I : (emScene G P hr).Indicators)
variable {A B : ALab K} (w : P.Wire A) (v : P.Wire B)

/-- Generic emitter as bounded score on the wire register. -/
def packWire (x : Em G A) : Score2 (Sb (I.gen w.row)) :=
  I.pack (x.act hr w.approxGate.symm)

theorem packWire_act_gate (x : Em G (P.label w.row)) :
    I.packWire w (x.act hr w.approxGate) = I.pack x := by
  rw [packWire, Em.act_inv_act]

theorem packWire_wire (X) (x : Em G (P.label X)) :
    I.packWire (P.wire X) x = I.pack x :=
  congrArg (I.pack (X := X)) (Em.ext (push_refl _))

theorem packWire_readWire (u : Sb (I.gen w.row)) :
    I.packWire w (I.lens.readWire w u) = .ind u := by
  rw [Lens.readWire, packWire_act_gate, pack_read]

theorem packWire_le_packWire {x y : Em G A} :
    I.packWire w x ≤ I.packWire w y ↔ x ≤ y :=
  I.pack_le_pack.trans (Em.act_le_act ..)

theorem packWire_c (t : ℝ) : I.packWire w (Em.c G A t) = .constant t := by
  rw [packWire, Em.act_c]
  exact I.pack_anchor t

theorem packWire_shift (x : Em G A) (t : ℝ) :
    I.packWire w (shift x t) = (I.packWire w x).addConst t := by
  rw [packWire, Em.act_shift]; exact I.pack_shift ..

theorem packWire_dilate (x : Em G A) (t : ℝ) :
    I.packWire w (dilate t x) = (I.packWire w x).scale t := by
  rw [packWire, Em.act_dilate]; exact I.pack_dilate ..

theorem packWire_sup (x y : Em G A) :
    I.packWire w (x ⊔ y) = I.packWire w x ⊔ I.packWire w y := by
  rw [packWire, Em.act_sup]; exact I.pack_sup ..

theorem packWire_inf (x y : Em G A) :
    I.packWire w (x ⊓ y) = I.packWire w x ⊓ I.packWire w y := by
  rw [packWire, Em.act_inf]; exact I.pack_inf ..

theorem mean_packWire (x : Em G A) :
    (I.packWire w x).mean = rk x :=
  (I.mean_pack _).trans (Em.rk_act ..)

theorem dist_packWire (x y : Em G A) :
    dist (I.packWire w x) (I.packWire w y) = dist x y :=
  (I.dist_pack ..).trans (Em.dist_act ..)

theorem inRange_packWire (x : Em G A) (a b : ℝ) :
    (I.packWire w x).InRange a b ↔ Em.c G A a ≤ x ∧ x ≤ Em.c G A b := by
  change (Score2.constant a ≤ I.packWire w x ∧ I.packWire w x ≤ .constant b) ↔ _
  rw [← I.packWire_c w, ← I.packWire_c w, packWire_le_packWire, packWire_le_packWire]

theorem bounded_packWire (x : Em G A) : (I.packWire w x).Bounded := by
  obtain ⟨a, b, _, h⟩ := x.bounded
  exact ⟨a, b, (I.inRange_packWire w x a b).mpr h⟩

theorem exists_packWire {F : Score2 (Sb (I.gen w.row))} (h : F.Bounded) :
    ∃ x, I.packWire w x = F := by
  obtain ⟨z, rfl⟩ := I.exists_pack h
  exact ⟨_, I.packWire_act_gate w z⟩

theorem exists_packWire_score {F : Score (Sb (I.gen w.row))} (h : F.Bounded) :
    ∃ x, (I.packWire w x).toScore = F := by
  obtain ⟨x, hx⟩ := I.exists_packWire w (F := ⟨F, h.l2⟩) h
  exact ⟨x, congrArg Score2.toScore hx⟩

theorem packWire_pair (x : Em G A) (y : Em G B) :
    (I.packWire (w.prod v) (x.pair y)).toScore =
      (I.gen.bipIso ..).symm.score ((I.packWire w x).prod (I.packWire v y)) := by
  have h : (x.pair y).act hr (w.prod v).approxGate.symm =
      (emScene G P hr).arrow.pair (x.act hr w.approxGate.symm) (y.act hr v.approxGate.symm) := by
    rw [emScene.pair]
    exact Em.ext (push_prod w.gate.symm v.gate.symm _ _)
  rw [packWire, h]
  exact I.pack_pair ..

theorem emit_iff_packWire (f : Approx P.N A B) (x : Em G A) (y : Em G B) :
    Emit B f.toMap x.state y.state ↔
      ∀ t, (I.gen.map (w.dual v f)).push ((I.packWire v y).ge t) ≤ (I.packWire w x).ge t := by
  -- Cross the gate.
  rw [packWire, packWire, ← I.arr_iff_ge, Plan.Wire.dual_def, emScene.arr_dual,
    ← Em.act_act_inv hr w.approxGate x, ← Em.act_act_inv hr v.approxGate y,
    Em.act_inv_act, Em.act_inv_act, Em.emit_act_iff, Em.state_act, emit_push_iff]
  rfl

theorem packWire_pull (f : Approx P.N A B) (y : Em G B) (a : ℝ) :
    (I.packWire w (y.pull hr f a)).toScore =
      (I.gen.map (w.dual v f)).pushSup (I.packWire v y) (.constant a) := by
  obtain ⟨z, hz⟩ := I.exists_packWire_score w ((I.gen.map (w.dual v f)).bounded_pushSup
    (I.bounded_packWire v y) (Score.bounded_constant a))
  rw [← hz]
  congr 2
  apply eq_of_forall_ge_iff
  intro x
  rw [Em.pull_le, ← I.packWire_le_packWire w (x := z)]
  change _ ↔ (I.packWire w z).toScore ≤ _
  rw [hz, Mor.pushSup_le, ← I.emit_iff_packWire, ← I.packWire_le_packWire w, I.packWire_c]
  exact and_comm

theorem packWire_direct (f : Approx P.N A B) (x : Em G A) (b : ℝ) :
    (I.packWire v (x.direct hr f b)).toScore =
      (I.gen.map (w.dual v f)).pullInf (.constant b) (I.packWire w x) := by
  obtain ⟨z, hz⟩ := I.exists_packWire_score v ((I.gen.map (w.dual v f)).bounded_pullInf
    (Score.bounded_constant b) (I.bounded_packWire w x))
  rw [← hz]
  congr 2
  apply eq_of_forall_le_iff
  intro y
  rw [Em.le_direct, ← I.packWire_le_packWire v (y := z)]
  change _ ↔ _ ≤ (I.packWire v z).toScore
  rw [hz, Mor.le_pullInf, ← I.emit_iff_packWire, ← I.packWire_le_packWire v, I.packWire_c]
  rfl

theorem packWire_act_symm (e : ApproxGate P.N A B) (y : Em G B) :
    (I.packWire w (y.act hr e.symm)).toScore =
      (I.gen.iso (w.isoOfGate v e)).score (I.packWire v y) := by
  apply Score.ext
  funext t
  obtain ⟨a, ha⟩ := exists_lt t
  have h := I.packWire_pull w v e.fwd y a
  rw [Em.pull_of_gate, I.packWire_sup, I.packWire_c] at h
  simpa [ha.not_ge] using! congrArg (fun F => F.ge t) h

theorem packWire_iso (v : P.Wire A) (x : Em G A) :
    (I.packWire v x).toScore = (I.gen.iso (w.iso v)).score (I.packWire w x) := by
  have h := I.packWire_act_symm v w (.refl ..) x
  rw [show x.act hr (ApproxGate.refl ..).symm = x from Em.ext (push_refl _)] at h
  exact h

theorem packWire_inverse (f : A.Hom B) (y : Em G B) (a : ℝ) :
    (I.packWire w (y.inverse f a)).toScore =
      (I.gen.map (w.exact v f)).pushSup (I.packWire v y) (.constant a) :=
  I.packWire_pull w v (.exact _ f) y a

theorem packWire_forward (f : A.Hom B) (x : Em G A) (b : ℝ) :
    (I.packWire v (x.forward f b)).toScore =
      (I.gen.map (w.exact v f)).pullInf (.constant b) (I.packWire w x) :=
  I.packWire_direct w v (.exact _ f) x b

variable {L Q : ALab K} (m : P.Wire L) (q : P.Wire Q) (p : Flag A L Q)
  (x : Em G L) (t : ℝ)

theorem ge_packWire_ker :
    (I.packWire w (x.ker p)).ge t =
      (I.gen.map (w.exact m p.i)).push ((I.packWire m x).ge t) := by
  obtain ⟨a, ha⟩ := exists_lt t
  have h := I.packWire_inverse w m p.i x a
  rw [Em.inverse_i, packWire_sup, packWire_c] at h
  simpa [ha.not_ge] using congrArg (fun F => F.ge t) h

theorem ge_packWire_quot :
    (I.packWire q (x.quot p)).ge t =
      (I.gen.map (m.exact q p.p)).pull ((I.packWire m x).ge t) := by
  have h := I.packWire_forward m q p.p x t
  rw [Em.forward_p, packWire_inf, packWire_c] at h
  simpa using congrArg (fun F => F.ge t) h

theorem gt_packWire_ker :
    (I.packWire w (x.ker p)).gt t =
      (I.gen.map (w.exact m p.i)).push ((I.packWire m x).gt t) := by
  apply tendsto_nhds_unique ((I.packWire w (x.ker p)).tendsto_ge_right t)
  rw [show (I.packWire w (x.ker p)).ge = _ from funext (I.ge_packWire_ker w m p x)]
  exact ((I.gen.map (w.exact m p.i)).continuous_push.tendsto _).comp
    ((I.packWire m x).tendsto_ge_right t)

theorem gt_packWire_quot :
    (I.packWire q (x.quot p)).gt t =
      (I.gen.map (m.exact q p.p)).pull ((I.packWire m x).gt t) := by
  apply tendsto_nhds_unique ((I.packWire q (x.quot p)).tendsto_ge_right t)
  rw [show (I.packWire q (x.quot p)).ge = _ from funext (I.ge_packWire_quot m q p x)]
  exact ((I.gen.map (m.exact q p.p)).continuous_pull.tendsto _).comp
    ((I.packWire m x).tendsto_ge_right t)

end OAI.NumberTheory.Langlands.Arrows.Scene.Indicators
