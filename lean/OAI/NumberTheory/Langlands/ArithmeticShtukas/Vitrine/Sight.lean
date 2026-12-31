module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Glass
public import OAI.NumberTheory.Langlands.LatticeModifications.LowGadget

/-!
# Even rectangles from flat-wire observations only

Suppose we can inspect a physical gadget (`Gadget`) on our slots:
all wire cuts, cylinders, all arrows including on battery
wires, whiskering. Can this fail to specify the **rectangle**
operation on a pair of arbitrary physical cuts? These cuts may
themselves have nonflat quotient objects. We prove: as soon as it
has our amplifier to a viewer, *no*.

Observable formula `Row`: note only involves porthole, which
already determines the entire width AA calculus. All dependence
on physical products in it is thus on wires, whiskers and
cylinders only.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

open CategoryTheory.Langlands

open scoped Ac
open LatticeModifications

open WireSys Filter

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]

def head {F : AF N C} (p : Porthole F) (E : N) {X} (u : Sb (F X)) :
    Sb (F (E ⊗ₒ X)) :=
  p.sys.ten.lcyl E u

def Row {F : AF N C} (p : Porthole F) {X Y : N} (u : Sb (F X)) (v : Sb (F Y))
    (w : Sb (F (X ⊗ₒ Y))) : Prop :=
  ∀ (E Z : N) (f : Mor (F Z) (F (E ⊗ₒ X))), f.range = head p E u →
    head p E w = (F.map (tAssoc ..).hom).push
      ((p.active.map f (aid (F Y))).push (head p Z v))

namespace Glass

variable {a : Armor} {v : a.View} {F : AF a.B.N C} {p : Porthole F}
  (g : Glass v p) {X Y : a.B.N}

/-- After padding by any sufficiently large aggregate of slots,
every physical cut is the image of a physical wire arrow. -/
theorem cut_cover (u : Sb (F X)) :
    ∀ᶠ i in g.book.tails,
      ∃ Z : a.B.N, ∃ f : Mor (F Z) (F (g.pack.bat i ⊗ₒ X)),
        f.range = head p (g.pack.bat i) u := by
  let r : Sb ((a.eye v).eval X) := g.amp.base u
  obtain ⟨Y, z, hp⟩ := (a.backlit v).cover r.obj
  apply (g.full.eventually_spin (z ≫ₐ r.incl)).mono
  rintro i ⟨f, hf⟩
  refine ⟨_, f, g.amp.close_injective i ?_⟩
  erw [head, g.amp.close_lcyl, ← Mor.push_top, ← Amplifier.spin_push, hf,
    g.amp.close_top, Mor.seq_push, Mor.push_top, hp.range, Mor.push_top, Sb.range_incl]

include g in
theorem unique_row {u : Sb (F X)} {v : Sb (F Y)} {w w' : Sb (F (X ⊗ₒ Y))}
    (h : Row p u v w) (k : Row p u v w') :
    w = w' := by
  obtain ⟨i, Z, f, hf⟩ := (g.cut_cover u).exists
  apply g.amp.base.injective
  rw [← g.amp.close_lcyl i, ← g.amp.close_lcyl i]
  exact congrArg _ ((h _ _ _ hf).trans (k _ _ _ hf).symm)

end Glass

variable [TauDepth C] [SemTensor C] [ProfileTensor C]

theorem head_rect (G : Gadget N C) (E : N) {X} (u : Sb (G.ev X)) :
    head G.c.port E u = G.rectangle ⊤ u :=
  (G.braid _ _).2

theorem row_rect (G : Gadget N C) {X Y} (u : Sb (G.ev X)) (v : Sb (G.ev Y)) :
    Row G.c.port u v (G.rectangle u v) := by
  intro E Z f hf
  erw [head_rect] at hf
  erw [head_rect, head_rect, G.push_rectangle, Mor.push_top, hf, Mor.aid_push, G.assoc_rectangle]

/-- Observable rectangle formula, e.g. with `G` the actual-width
speaker's gadget and `g` its glass from the credential. -/
theorem row_iff {a : Armor} {view : a.View} (G : Gadget a.B.N C) (g : Glass view G.c.port)
    {X Y} (u : Sb (G.ev X)) (v : Sb (G.ev Y)) (w : Sb (G.ev (X ⊗ₒ Y))) :
    Row G.c.port u v w ↔ w = G.rectangle u v :=
  ⟨fun h => g.unique_row h (row_rect G u v), fun h => h.symm ▸ row_rect G u v⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine
