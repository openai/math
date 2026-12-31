module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Play
public import OAI.NumberTheory.Langlands.LAG.Group
public import OAI.NumberTheory.Langlands.GeoTate

/-! # The inverse system of compact groups -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Field F] [NumberField F]

open LAG
namespace RoomTopology
variable {V : Type} [AddCommGroup V] [Module ℂ V]

scoped instance : TopologicalSpace (Module.End ℂ V) := coordTopology ℂ _
scoped instance : CompatibleTopology ℂ (Module.End ℂ V) := ⟨rfl⟩
scoped instance : T2Space (Module.End ℂ V) :=
  CompatibleTopology.t2Space ℂ _
scoped instance [FiniteDimensional ℂ V] : IsTopologicalGroup (Module.End ℂ V)ˣ :=
  CompatibleTopology.isTopologicalGroup ℂ _

end RoomTopology
open scoped RoomTopology

variable [PeriodRings] (ι : QpBar p ≃+* ℂ)

def Original (X : FRep ℂ (AbsGal F)) : Prop :=
  Eligible (X.map ι.symm.toRingHom)

abbrev Slot (F : Type) [Field F] [NumberField F] :=
  {X : FRep ℂ (AbsGal F) // Original ι X}

variable {ι}

def Cyclo (s : Slot ι ℚ) : Prop :=
  s.1.Iso ((FRep.tateLine ℚ p 1).map ι.toRingHom)

abbrev Box (s : Slot ι F) :=
  (Module.End ℂ s.1)ˣ

variable (ι) in
structure Window where
  I : Type
  [finite : Finite I]
  x : I → Slot ι ℚ

attribute [instance] Window.finite

namespace Window
open LAG

variable (w : Window ι)

def Good : Prop := ∃ i, (w.x i).1 = (FRep.tateLine ℚ p 1).map ι.toRingHom

abbrev Room := (i : w.I) → Box (w.x i)

def orbit : (AbsGal ℚ) →* w.Room :=
  MonoidHom.pi fun i => (w.x i).1.ρ.toHomUnits

def monodromy : Subgroup w.Room :=
  zClosureGroup ℂ w.orbit.range

inductive Weighting
  | weighted
  | bare

def host : Weighting → Subgroup w.Room
| .weighted => w.monodromy
| .bare => w.monodromy ⊓ (⨅ (i : w.I) (_ : Cyclo (w.x i)), (Pi.evalMonoidHom _ i).ker)

def MaxForm (b : Weighting) (H : Subgroup w.Room) : Prop :=
  Maximal (fun H => H ≤ w.host b ∧ IsCompact (H : Set w.Room)) H

end Window
open Window

variable (ι) in
structure Folio (b : Weighting) where
  H (w : Window ι) (h : w.Good) : Subgroup w.Room
  form (w : Window ι) (h : w.Good) : w.MaxForm b (H w h)
  restrict {I : Type} [Finite I] (w : Window ι) (h : w.Good)
    (f : I → w.I) (hi : Function.Injective f) (hf : ({I := I, x := w.x ∘ f} : Window ι).Good)
    (g : w.Room) (hg : g ∈ H w h) :
    (fun i => g (f i)) ∈ H _ hf

section
variable (ι) (G : Type) [Group G] [TopologicalSpace G]

structure Display where
  act (s : Slot ι ℚ) : G →ₜ* Box s
  separates (g : G) : (∀ s, act s g = 1) → g = 1

variable {ι G} (D : Display ι G)

def Display.pack (w : Window ι) : G →ₜ* w.Room where
  toMonoidHom := MonoidHom.pi fun i => (D.act (w.x i)).toMonoidHom
  continuous_toFun := continuous_pi fun i => (D.act (w.x i)).continuous

def Display.Framed (b : Weighting) : Prop :=
  ∀ w : Window ι, w.Good → w.MaxForm b (D.pack w).range

def Display.Models {b : Weighting} (P : Folio ι b) : Prop :=
  ∀ w h, (D.pack w).range = P.H w h

end

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]

variable (ι G) in
structure Wall extends Display ι G where
  mark (s : Slot ι ℚ) : s.1.OpenKer → ∀ g,
    (act s g).val = s.1.ρ (GalCompact.gal G g)
  see {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    (t : Slot ι F) : KF G e →ₜ* Box t
  respect {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    (t : Slot ι F) (s : Slot ι ℚ)
    (f : t.1.Hom (s.1.galRes e)) (k : KF G e) (v : t.1) :
    f ((see e t k).val v) = (act s k).val (f v)

namespace Wall
variable (D : Wall ι G)

abbrev row (e : ClosureHom ℚ F) (t : Slot ι F) : FRep ℂ (KF G e) :=
  .of ((Units.coeHom _).comp (D.see e t).toMonoidHom)

open Classical in
def label : Label p G where
  row e X := if h : Original ι (X.map ι.toRingHom) then D.row e ⟨_, h⟩ else 0

end Wall
