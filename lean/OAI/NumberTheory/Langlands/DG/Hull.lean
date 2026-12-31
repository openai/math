module

public import OAI.NumberTheory.Langlands.DG.Morita
public import OAI.NumberTheory.Langlands.DG.First
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.TriCat.Stable
import OAI.NumberTheory.Langlands.DG.StableDiag
import OAI.NumberTheory.Langlands.DG.DGCat.PiStable

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-!
The stable envelope and Morita fundamental theorem: API.
-/

open CategoryTheory

/-- Generation by a family as stable category (no summand closure). -/
def DGCat.Generates (D : DGCat) [Stable D] {I : Type*} (X : I → D.Obj) : Prop :=
  ∀ ⦃p : D.Obj → Prop⦄, D.triCat.Stable p → (∀ i, p (X i)) → ∀ d, p d

namespace Hull

/-- Stable envelope data. -/
structure Data (K : Shape) where
  cat : DGCat.{0}
  [stable : Stable cat]
  ι : Diag K cat

attribute [instance] Data.stable

/-- Good stable envelope. -/
structure Good {K : Shape} (H : Data K) : Prop where
  mono : H.ι.barMap.Mono
  gen : H.cat.Generates H.ι.ob
  universal : H.ι.barMap.Morita

instance (K : Shape) : Nonempty (Data K) := by
  let C : Empty → DGCat.{0} := Empty.elim
  let : ∀ i, Stable (C i) := fun i => i.elim
  obtain ⟨z,_⟩ := Stable.zero (C := K ⤇ DGCat.pi C)
  exact ⟨⟨DGCat.pi C, z⟩⟩

/-- A total choice of stable envelope, good if possible. -/
def pick (K : Shape) : Data K := Classical.epsilon Good

end Hull

def DGCat.Obj.QFF {C : DGCat.{0}} {D : DGCat} (F : Enh C D) : Prop :=
  ∀ X Y, (F.first (X := X) (Y := Y)).QuasiIso

theorem Strict.QFF.enh {C : DGCat.{0}} {D : DGCat} {F : Strict C D} (h : F.QFF) :
    F.enh.QFF := by
  intro X Y
  rw [show F.enh.first (X := X) (Y := Y) = F.map from Chain.ext F.enh_first]
  exact h X Y

/-- Fundamental Morita theorem. -/
class MoritaLaw : Prop where
  /-- Quasi-fully-faithful and generating implies a Morita equivalence. -/
  morita {C D : DGCat.{0}} [Stable D] (F : Enh C D)
    (h : F.QFF) (g : D.Generates F.ob) : F.barMap.Morita
  /-- Every shape is Morita equivalent to the bar of a stable category. -/
  envelope (K : Shape) : ∃ H : Hull.Data K, Hull.Good H

theorem DGCat.Obj.QFF.pre [MoritaLaw] {C D : DGCat.{0}} [Stable D]
    {F : Enh C D} (h : F.QFF) (g : D.Generates F.ob)
    (T : DGCat) [Stable T] : (F.pre T).QEquiv :=
  (MoritaLaw.morita F h g).pull T

theorem Strict.QFF.pre [MoritaLaw] {C D : DGCat.{0}} [Stable D]
    {F : Strict C D} (h : F.QFF) (g : D.Generates F.obj)
    (T : DGCat) [Stable T] : (F.enh.pre T).QEquiv :=
  h.enh.pre g T

namespace Shape
variable (K : Shape)

/-- The small stable envelope of a shape. -/
def hull : DGCat.{0} := (Hull.pick K).cat

instance : Stable K.hull := (Hull.pick K).stable

/-- Universal diagram. -/
def ι : Diag K K.hull := (Hull.pick K).ι

variable [MoritaLaw]

theorem hull_good : Hull.Good (Hull.pick K) :=
  Classical.epsilon_spec (MoritaLaw.envelope K)

theorem hull_mono : K.ι.barMap.Mono := K.hull_good.mono

theorem hull_gen : K.hull.Generates K.ι.ob := K.hull_good.gen

theorem hull_morita : K.ι.barMap.Morita := K.hull_good.universal

/-- Universal property of the stable envelope. -/
theorem hull_trivFib (T : DGCat) [Stable T] : (K.ι.pre T).TrivFib :=
  ⟨K.ι.barMap.pull_fib K.hull_mono T, K.hull_morita.pull T⟩

end Shape
end OAI.NumberTheory.Langlands.DG
