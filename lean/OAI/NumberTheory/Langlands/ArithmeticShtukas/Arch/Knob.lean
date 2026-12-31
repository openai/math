module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Service
public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.AbelEnd

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open DG LatticeModifications Emission PIT Supply Filter
open scoped Ac

/-! Year-level raw keys specifying each packed play on W; input ring E
is the active unit shelf before packing, though any ring is permitted. -/

open _root_.CategoryTheory
@[expose] section

variable {K : Ac.{0}} [Tensor K] {I J : Type} {S : Theme I}

/-- Keys for packed playing. -/
structure Knob (x : Years K S) (E : Type) where
  play (i : I) : E → (x i).bench.Arr ((x i).wires (tUnit K)) ((x i).wires (tUnit K))
  close (i a) : (x i).bench.s.Supports (x i).regionSeed (play i a)

namespace Knob
variable {x : Years K S} {E : Type} (k : Knob x E)

@[instance_reducible] def pull (f : J → I) : Knob (x.pull f) E where
  play j := k.play (f j)
  close _ := k.close _

def note (f : I → E) : Note x where
  voice i := k.play i (f i)
  supported i := k.close i _

structure Full [Ring E] : Prop where
  onto (i a) : (x i).bench.s.Supports (x i).regionSeed a → ∃ b, k.play i b = a
  unit (i) : k.play i 1 = aid _
  seq (i a b) : k.play i (b * a) = k.play i a ≫ₐ k.play i b
  add (i a b) : k.play i (a+b) = k.play i a + k.play i b

theorem full_pull [Ring E] (f : J → I) (h : k.Full) : (k.pull f).Full :=
  ⟨fun j => h.onto (f j), fun j => h.unit (f j), fun j => h.seq (f j), fun j => h.add (f j)⟩

end Knob

variable {x : Years K S} {E : Type} [Ring E] (k : Knob x E)

theorem note_ext {a b : Note x} (h : ∀ i, a.voice i = b.voice i) : a = b := by
  cases a
  cases b
  cases funext h
  rfl

theorem Knob.Full.surj {k : Knob x E} (h : k.Full) : Function.Surjective k.note := by
  intro a
  choose f hf using fun i => h.onto i (a.voice i) (a.supported i)
  exact ⟨f,note_ext hf⟩

variable [Serre.Available.{0}]

abbrev warmObj (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records) :=
  (x.venue U c F m).C.triCat.pack (W x U c F m)

abbrev sound (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records)
    (a : Note x) : Mor (warmObj x U c F m) (warmObj x U c F m) :=
  (x.venue U c F m).C.triCat.packMor (chant x U c F m a)

def Knob.ring {U c p s F m} (h : Service x U c p s F m) (hk : k.Full) :
    (I → E) →+* Mor (warmObj x U c F m) (warmObj x U c F m) where
  toFun f := sound x U c F m (k.note f)
  map_add' a b := Mor.untri_inj
    (h.sum (a := k.note a) (b := k.note b) (d := k.note (a+b)) (fun i => hk.add i (a i) (b i)))
  map_mul' a b := Mor.untri_inj
    (h.seq (a := k.note b) (b := k.note a) (d := k.note (a*b)) (fun i => hk.seq i (b i) (a i)))
  map_one' := by
    rw [show k.note 1 = Rest x from note_ext hk.unit]
    exact Mor.untri_inj h.unit
  map_zero' := by
    have u := h.sum (a := k.note 0) (b := k.note 0) (d := k.note (0+0))
      (fun i => hk.add i 0 0)
    rw [zero_add] at u
    exact Mor.untri_inj ((add_eq_left.mp u.symm))

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
