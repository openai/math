module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI
public import OAI.NumberTheory.Langlands.BlochKato.StabilizeAPI
public import OAI.NumberTheory.Langlands.BlochKato.Remote
public import OAI.NumberTheory.Langlands.BlochKato.Surface.Divisor
public import OAI.Analysis.Langlands.Age.Laws
public import OAI.NumberTheory.Langlands.BlochKato.Tone

import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Generic stage geometry on a family with external heat anchors

Low layer of the P9 workshop. We stabilize centered scores using
the external heat. Thus every state, equipped with a finite marker
placement, gives both a centered score (`eval`) and its underlying
score in the raw ambient lattice (`draw`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Combinatorics.Langlands

open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}

/-- Generic setup for stabilization. -/
structure Cart (F : Fam B.D) [Scene F] [Gates F] where
  Ext : Type
  [lat : CompleteLattice Ext]
  [ranked : Ranked Ext]
  [cutOK : CutOK Ext]
  [actSym : MulAction Sym Ext]
  [actGate : MulAction Circuit Ext]
  [rkSym : RankAction Sym Ext]
  [rkGate : RankAction Circuit Ext]
  [compat : Compatible Ext]
  ext : External F Ext
  exact : ext.Exact
  heat : Heat Ext

namespace Cart

open ArithmeticGeometry.Langlands

attribute [instance] lat ranked cutOK actSym actGate rkSym rkGate compat

variable {F : Fam B.D} [Scene F] [Gates F] (C : Cart F)
variable {A : Lab finiteKit}

structure Valid : Prop where
  score : B.score.Sound
  finite : Finite B.Bad
  valid : F.Valid
  localized : F.Localized
  swept : F.Swept
  bare : BareProduct C.Ext
  ext_gate (c : Circuit) (x) : C.ext.inc (c • x) = c • C.ext.inc x
  heat : C.heat.Law

def hom : RankHom C.Ext F.Generic := C.ext.rankHom C.exact

def core : Heat F.Generic := C.heat.map C.hom

def amb : Ambient (Centered F.Generic) := C.core.ambient

@[instance_reducible]
def X : Geo finiteKit := C.amb.stab

abbrev eval (p : Place A) : State C.X A → Centered F.Generic := C.amb.eval p

def draw (p : Place A) (x : State C.X A) : Score2 F.Generic := (C.eval p x).val

/-- Thermal score on external lattice. -/
def temp (p : Place A) (t : Tone A) : Score2 C.Ext :=
  (C.heat.ambient.eval p (t.state _)).val

@[simp] theorem hom_scale : C.hom.scale = 1 := rfl

theorem hom_apply (x) : C.hom x = F.gen (C.ext.inc x) := rfl

@[simp] theorem hom_sym (g : Sym) (x) : C.hom (g • x) = g • C.hom x :=
  C.ext.rankHom_sym C.exact g x

@[simp] theorem mean_draw (p : Place A) (x) : (C.draw p x).mean = 0 :=
  (C.eval p x).mean_zero

namespace Valid

open Langlands

variable {C}

theorem sound (h : C.Valid) : F.Sound := ⟨h.valid⟩

theorem hom_gate (h : C.Valid) (c : Circuit) (x) :
    C.hom (c • x) = c • C.hom x :=
  C.ext.rankHom_circuit C.exact h.ext_gate c x

theorem stabHeat [StabilizeAPI] (h : C.Valid) : C.heat.ambient.StabSpec :=
  (h.heat.ambient h.bare).stabSpec

variable [Fam.SweepAPI]

theorem sweep (h : C.Valid) : F.SweepFacts := by
  have := h.sound
  exact F.sweep h.swept h.localized

theorem amb (h : C.Valid) : C.amb.Law :=
  (C.ext.heat_map C.exact h.ext_gate h.heat).ambient h.sweep.bare

variable [StabilizeAPI]

theorem stab (h : C.Valid) : C.amb.IsStabilization C.X C.eval := h.amb.stabSpec
theorem cone (h : C.Valid) : IsCone C.X := h.amb.cone
theorem swap (h : C.Valid) : Swap C.X := h.amb.swap

variable (h : C.Valid) {A' : Lab finiteKit}
include h

theorem dist_draw (p : Place A) (x y) : dist (C.draw p x) (C.draw p y) = dist x y :=
  h.stab.dist_eval p x y

theorem isometry_draw (p : Place A) : Isometry (C.draw p) :=
  Isometry.of_dist_eq (h.dist_draw p)

theorem draw_on (p : Place A) (x) : On p.wires (C.draw p x) :=
  let h0 := h.stab.on p x
  ⟨h0.1,
    fun g hg => congrArg Centered.val (h0.2.1 g hg),
    fun c hc => congrArg Centered.val (h0.2.2 c hc)⟩

theorem draw_zero (p : Place A) : C.draw p 0 = 0 :=
  congrArg Centered.val (h.stab.zero _ p)

theorem draw_anchor (p : Place A) (t) :
    C.draw p (anchor C.X A t) = (C.core.line p.wires t).val :=
  congrArg Centered.val (h.stab.anchor _ p t)

theorem draw_interp (p : Place A) (x y t) :
    C.draw p (interp x y t) = interp (C.draw p x) (C.draw p y) t :=
  (h.isometry_draw p).interp x y t

theorem draw_dilate (p : Place A) (r x) : C.draw p (dilate r x) = dilate r (C.draw p x) := by
  have := h.cone
  exact (h.isometry_draw p).dilate (h.draw_zero p) r x

theorem draw_sends {p q : Place A} {c : Circuit} (hp : p.Sends q c) (x) :
    c • C.draw p x = C.draw q x :=
  congrArg Centered.val (h.stab.sends hp x)

theorem draw_push (p : Place A') (e : Gate A A') (x) :
    C.draw p (push e x) = C.draw (p.trans e.toEquiv.symm) x :=
  congrArg Centered.val (h.stab.push p e x)

theorem draw_tens (p : Place A) (q : Place A') (d) (x y) :
    C.draw (p.prod q d) (x ⊗ₑ y) = C.draw p x + C.draw q y :=
  congrArg Centered.val (h.stab.tens p q d x y)

end Valid
end Cart
end OAI.NumberTheory.Langlands.BlochKato
