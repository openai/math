module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Pontoon
public import OAI.NumberTheory.Langlands.LatticeModifications.Mission.Stationary

/-!
# The fixed far crossing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold

open scoped Ac
open LatticeModifications Slot FieldSetup Filter

variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {I : Type} {U : UFrame I} {B : Backdrop} {o : Outpost B}
  {l : g.setup.Scope o.p} {f : Supply.Face}
  {W X : WireSys B.N}

/-- Night crossing and specialization, without dependence on terrain. -/
structure Slip (W : WireSys B.N) (o : Outpost B) where
  sight : ℤ → W.Spec o.sys
  crossing : W.Junction (fun _ : ℤ => o.sys)

namespace Slip

variable (s : Slip W o) (v : Hover l I)

def brig : Pontoon (o := o) (l := l) (a := v.shape) (W := fun _ : I => W) :=
  ⟨v.lift, fun _ => s.sight, fun _ => s.crossing⟩

structure Aligns (tie : W.Spec X) (e : X.Emb o.sys) : Prop where
  valid : s.crossing.Valid Night
  shows {V} (x : W.pred V) : s.crossing.rel x (fun k => (s.sight k).sp x)
  zero {V} (x : W.pred V) : (s.sight 0).sp x = e (tie.sp x)

variable {s} {tie : W.Spec X} {e : X.Emb o.sys}

lemma Aligns.floats (h : s.Aligns tie e) (i) : (s.brig v).Floats i :=
  ⟨h.valid,h.shows⟩

lemma Aligns.docked (h : s.Aligns tie e) (i) :
    (s.brig v).Docked (X := fun _ => X) (fun _ => tie)
      (fun j => .stationary e (v.base j)) i where
  valid := Mission.valid_stationary ..
  site := rfl
  shows x := funext fun _ => h.zero x

variable [VelocityKit.{0}]

def Hot (s : Slip W o) (l : g.setup.Scope o.p) (a : g.setup.QuakeShape) : Prop :=
  ∃ r d, Slot.Supply.{0} r l a ∧ r.admits o.vox d ∧
    ∀ {V} (x : W.pred V), Matin d (V := o.cast V) (fun k => (s.sight k).sp x)

lemma Hot.raises {dc} (hot : s.Hot l v.shape)
    (h : v.Glides U f) (fire : v.Fires U dc) :
    (s.brig v).Raises U dc := by
  obtain ⟨r,d,rs,b,m⟩ := hot
  refine ⟨r,d,rs,b,?_⟩
  filter_upwards [h.floats, fire] with i ff en
  intro V x
  exact ⟨fun _ => rfl,fun k j => (ff.tag k j).trans (ff.tag k 0).symm,en,m x⟩

end Slip
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
