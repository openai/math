module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Decode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SubobjectComplete

/-!
# Wiring margin tests

A description of the kernel of wiring-to-star-section solely by
wiring margin tests for each spoke individually.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw.Sheet
open SharedCat P2 P4

variable {C : Context} (D : Sheet C) (M : FAb) (a : Spokes)
variable {i : ℝ}

/-- Lower a rectangle at an axis by a tick,
testing only when the result is still a sheet. -/
def Drop (i : ℝ) (x : Tick) (E : Sheet C) : Prop :=
  E.box = D.box.update i (D i - x.pole)

lemma Drop.le {D E : Sheet C} {x} (h : D.Drop i x E) : E ≤ D := by
  change E.box ≤ D.box
  rw [h,Box.update_le_self]
  exact sub_le_self _ x.nonneg

/-- Pairwise vanishing subobject at a spoke. -/
def van (w : Spoke) (i j : ℝ) : Subobject (D.W.obj M.obj) :=
  ⨅ x, ⨅ y, ⨅ _ : w.profile.Qual x y, ⨅ E, ⨅ F,
    ⨅ e : D.Drop i x E, ⨅ f : D.Drop j y F,
      imageSubobject ((inc e.le).app M.obj) ⊔ imageSubobject ((inc f.le).app M.obj)

/-- Sum over leaves. -/
def trims : Subobject (D.W.obj M.obj) :=
  ⨆ i ∈ leaves a, D.van M (a.spoke i) i a.root

/-- Presentation law at a star. Wiring onto the regular cap,
with kernel specified rectangle-wise by individual spoke tests. -/
def Presented : Prop :=
  imageSubobject (D.trigger a M) = (D.wide a M).cap 0 ∧
  kernelSubobject (D.trigger a M) = D.trims M a

/-- Our goal, comfortably more uniform than needed. -/
def Broadly (C : Context) (a : Spokes) : Prop :=
  ∃ r, ∀ D : Sheet C, (∀ i ∈ a.face, r ≤ D.width i) → ∀ M, D.Presented M a

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
