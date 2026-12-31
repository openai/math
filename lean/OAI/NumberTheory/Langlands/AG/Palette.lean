module

public import OAI.NumberTheory.Langlands.AG.ColoringBasic
public import OAI.NumberTheory.Langlands.AG.SpaceResidue

/-!
# The envelope and its palette version

The envelope chooses at most one branch to highlight at each geometric
point. Palettes also label this chosen branch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open Space CategoryTheory

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
  {X Z : Space k} {f : Z ⟶ X} {α : Type}

namespace Coloring

def Single (c : Coloring f (Option α) A) : Prop :=
  ∀ ⦃B⦄ (φ : A ⟶ B) (p : PrimeSpectrum B)
    (z z' : Z B) (h h'), c.color φ z h p ≠ none → c.color φ z' h' p ≠ none →
    Z.map (toResidue p) z = Z.map (toResidue p) z'

lemma Single.map {c : Coloring f (Option α) A} (h : c.Single) (φ : A ⟶ B) :
    (c.map φ).Single := fun _ ψ p z z' hz hz' =>
  h (φ ≫ ψ) p z z' (by rwa [X.map_comp]) (by rwa [X.map_comp])

end Coloring

def palette (f : Z ⟶ X) (α : Type) : Space k where
  obj A := { x : colors f (Option α) A // (colors.read x).Single }
  map φ x := ⟨(colors f (Option α)).map φ x.1, by rw [colors.read_map]; exact x.2.map φ⟩
  map_id _ := Subtype.ext ((colors ..).map_id _)
  map_comp _ _ _ := Subtype.ext ((colors ..).map_comp ..)

abbrev envelope (f : Z ⟶ X) := palette f Unit

namespace palette

def read (x : palette f α A) := colors.read x.1

def write (h : Colorable f) (c : Coloring f (Option α) A) (hc : c.Single) : palette f α A :=
  ⟨colors.write h c, by rwa [colors.read_write]⟩

lemma colorable (x : palette f α A) : Colorable f := colors.colorable x.val

lemma read_injective : Function.Injective (read : palette f α A → _) :=
  fun _ _ h => Subtype.ext (colors.read_injective h)

@[simp] lemma read_write (h : Colorable f) (c : Coloring f (Option α) A) (hc) :
    read (write h c hc) = c := colors.read_write ..

lemma single (x : palette f α A) : (read x).Single := x.2

@[simp] lemma write_read (h : Colorable f) (x : palette f α A) :
    write h (read x) (single x) = x := read_injective (read_write ..)

@[simp] lemma read_map (φ : A ⟶ B) (x : palette f α A) :
    read ((palette f α).map φ x) = (read x).map φ :=
  colors.read_map ..

def inclusion (f : Z ⟶ X) (α : Type) : palette f α ⟶ colors f (Option α) :=
  ⟨fun x => x.val, fun _ _ => rfl⟩

def proj (f : Z ⟶ X) (α : Type) : palette f α ⟶ X :=
  inclusion f α ≫ colors.proj ..

def lift (h : Colorable f) {Y : Space k} (g : ∀ {A}, Y A → Coloring f (Option α) A)
    (hg : ∀ {A B} (φ : A ⟶ B) x, g (Y.map φ x) = (g x).map φ)
    (hs : ∀ {A} (x : Y A), (g x).Single) :
    Y ⟶ palette f α where
  app x := write h (g x) (hs x)
  naturality _ _ := read_injective (by rw [read_write,read_map,read_write,hg])

/-- The locus where a color occurs. -/
def support (f : Z ⟶ X) (a : α) : Set (palette f α).Pt :=
  { y | ∃ A, ∃ x : palette f α A, ∃ p, point x p = y ∧
    ∃ z h, (read x).color (𝟙 A) z h p = some a }

end palette

def envelope.proj (f : Z ⟶ X) : envelope f ⟶ X := palette.proj f Unit

def envelope.support (f : Z ⟶ X) : Set (envelope f).Pt := palette.support f ()

end OAI.NumberTheory.Langlands.AG
