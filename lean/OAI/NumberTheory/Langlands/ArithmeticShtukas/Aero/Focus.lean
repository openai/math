module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Feed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pickup
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Lens
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core

/-!
# Wire readings on bare Studio eyes

An eye here is the width-test location. Its wire activates to the
meal at the plate of that location. Through that comparison we translate
a successful read at the eye to the naked-wire sensor condition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications Pair Illum PIT Cuisine Emission
open _root_.CategoryTheory Supply
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {f : Starlight} {I : Type} {U : UFrame I}
variable [Serre.Available.{0}]
variable {F : Supply.Face} {m : f.records I} {c : Seal.Mode}

local notation "O" => f.bare U F m c
local notation "L" => Years.lamp (f.years I) m

variable [DG.Db.Law]
variable {a : (f.bare U F m c).Scope} (b : StarFinder f U F m c)

abbrev box (i : a.Eye) := ((O).plate i.p).box

omit [DG.Db.Law] in
lemma width (i : a.Eye) : ((O).plate i.p).tag.width = i.w := by
  change 0 + 0 + i.w = _
  simp only [zero_add]

/-- Identification with meal, from the StarFinder row isomorphism. -/
abbrev rice (i : a.Eye) : IsoA (f.see U (b.lens.wire i)) (meal U L (box i)) :=
  (StarFinder.rowIso b.bound _ _ i.live).symm

local notation "g" => b.focus.gauge

theorem reading {i : a.Eye} {J : (O).C.ac} (u : Mor (O).seed J)
    {Z : Sb (meal U L (box i))} {V : Sb (b.lens.wire i)}
    (comp : (f.see U).sub V = (rice b i).hom.pull Z)
    (reads : ∃ j : ((g).atEye i.p).obj J ≅ (g).ink.up.obj Z.quot,
      ((g).atEye i.p).map u ≫ j.hom =
        (b.ready.step _ _ i.live).hom ≫ (g).ink.up.map Z.proj) :
    Reading (b.lens.album a) i u V := by
  obtain ⟨pos, ker⟩ := pickup b.ready (show (g).view.Exact from AF.Exact.id _)
    i.live u Z reads
  refine ⟨pos, ?_⟩
  rw [comp, Mor.ker_seq]
  change ((b.snapIso _ _ i.live).inv).pull (((g).Γ i.p).map u).ker = _
  rw [ker, ← Mor.seq_pull]
  have eq : (b.snapIso _ _ i.live).inv ≫ₐ (b.ready.snap _ _ i.live).hom = (rice b i).hom := by
    change (_ ≫ₐ (b.ready.snap _ _ i.live).inv) ≫ₐ _ = _
    rw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
    rfl
  rw [eq]
  congr 1
  exact AF.id_sub _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
