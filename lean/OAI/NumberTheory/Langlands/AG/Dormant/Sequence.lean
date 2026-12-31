module

public import OAI.NumberTheory.Langlands.AG.EStamp.StampOps
public import OAI.NumberTheory.Langlands.AG.EQC.Preadditive

/-! # Exactness notation and stamp twists -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space CategoryTheory

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}
  {L M N : EQC G}

def Onto (f : M ⟶ N) :=
  ∀ ⦃A⦄ (x : X A), Function.Surjective (f.hom.app x)

/-- Right exact pair -/
structure Last (f : L ⟶ M) (g : M ⟶ N) : Prop where
  exact ⦃A⦄ (x : X A) : Function.Exact (f.hom.app x) (g.hom.app x)
  onto : Onto g

structure Short (f : L ⟶ M) (g : M ⟶ N) : Prop extends Last f g where
  inj ⦃A⦄ (x : X A) : Flat (ofPoint x) → Function.Injective (f.hom.app x)

/-- Module vanishes -/
def Van (M : EQC G) := ∀ ⦃A⦄ (x : X A), Subsingleton (M.val.obj x)

/-- Support condition (for finite modules). -/
def Held (M : EQC G) (s : Set X.Pt) :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ (_ : IsField A) (x : X A) (p : PrimeSpectrum A),
    point x p ∉ s → Subsingleton (M.val.obj x)

/-- Multiplication by a section. -/
def times (s : EStamp G) (M : EQC G) : M.tensor s.L.sheaf ⟶ M :=
  EQC.tensorHom (𝟙 M) s.e ≫ (EQC.tensorRid _).hom

/-- The module is a line modulo a stamp. -/
def Slice (M : EQC G) (L : ELine G) (s : EStamp G) :=
  ∃ g : L.sheaf ⟶ M, Last (times s L.sheaf) g

variable {a : Y ⟶ X} (u : GD.Map H G a) {f : L ⟶ M} {g : M ⟶ N}

lemma Onto.pull (h : Onto f) : Onto ((EQC.pull u).map f) := fun _ x => h (a.app x)

lemma Last.pull (h : Last f g) : Last ((EQC.pull u).map f) ((EQC.pull u).map g) :=
  ⟨fun _ x => h.exact (a.app x), h.onto.pull _⟩

lemma Van.pull (h : Van M) : Van ((EQC.pull u).obj M) := fun _ x => h (a.app x)

lemma Held.pull {s t} (h : Held M s) (e : ptMap a ⁻¹' s ⊆ t) :
    Held ((EQC.pull u).obj M) t := by
  intro A fld x p ht
  apply h fld (a.app x) p
  intro hs
  exact ht (e (by simpa [ptMap_point]))

lemma times_pull (s : EStamp G) :
    (EQC.pull u).map (times s M) = times (s.pull u) ((EQC.pull u).obj M) := rfl

lemma Slice.pull {L : ELine G} {s : EStamp G} (h : Slice M L s) :
    Slice ((EQC.pull u).obj M) (L.pull u) (s.pull u) :=
  let ⟨_,e⟩ := h
  ⟨_,e.pull u⟩

end OAI.NumberTheory.Langlands.AG.Dormant
