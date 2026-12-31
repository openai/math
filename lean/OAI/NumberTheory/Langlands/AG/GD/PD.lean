module

public import OAI.NumberTheory.Langlands.AG.GD.Tile
public import OAI.NumberTheory.Langlands.AG.GD.Airy

/-!
# A proper-descent test for equivariant positivity

For the P4 pressure bound.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD

open Set _root_.CategoryTheory Space

set_option autoImplicit false

variable {k : Type} [Field k] {X Y Z : Space k} {G : GD X} {H : GD Y}
  {f : Y ⟶ X} {F : Map H G f}

/-- Real effective combinations of lines with simultaneous nonvanishing. -/
inductive FinLit (G : GD X) (S : Set X.Pt) : EPicR G → Prop
| scaled {v : EPicR G} {U : Set X.Pt} {t : ℝ} :
    EPicR.Shade v U → S ⊆ U → 0 ≤ t → FinLit G S (t • v)
| add {v w} : FinLit G S v → FinLit G S w → FinLit G S (v+w)

/-- Through a proper cartesian witness over x.

The property needn't hold at every y above x: we only require the witness
meets x, and each section nonzero on the whole preimage of x. Thus one
can test on a favorable subvariety of the total space.
Here “proper” only asks for universally closed. -/
def PD (H : GD Y) (f : Y ⟶ X) (x : X.Pt) (v : EPicR H) : Prop :=
  ∃ (Z : Space k) (I : GD Z) (g : Z ⟶ Y) (D : Map I H g),
    D.Cart ∧ UniversallyClosed g ∧ Charted Z ∧
    x ∈ range (ptMap (g ≫ f)) ∧
    I.FinLit (ptMap (g ≫ f) ⁻¹' {x}) (EPicR.pull D v)

/-- At every object-point. -/
def PEff (G : GD X) (v : EPicR G) : Prop :=
  ∀ x, G.PD (𝟙 X) x v

namespace FinLit

variable {S : Set X.Pt} {v : EPicR G}

lemma atom {U : Set X.Pt} (d : EPicR.Shade v U) (h : S ⊆ U) :
    G.FinLit S v := by
  simpa only [one_smul] using scaled d h zero_le_one

lemma zero : G.FinLit S 0 :=
  atom .zero (subset_univ S)

lemma smul (h : G.FinLit S v) {t : ℝ} (ht : 0 ≤ t) :
    G.FinLit S (t • v) := by
  induction h with
  | scaled d s q => rw [smul_smul]; exact scaled d s (mul_nonneg ht q)
  | add _ _ i j => rw [smul_add]; exact i.add j

end FinLit

lemma PD.smul {x : X.Pt} {v} (h : H.PD f x v) {t : ℝ} (ht : 0 ≤ t) : H.PD f x (t • v) := by
  obtain ⟨Z,I,g,D,c,u,z,m,l⟩ := h
  exact ⟨Z,I,g,D,c,u,z,m, by rw [map_smul]; exact l.smul ht⟩

lemma PEff.smul {v} (h : G.PEff v) {t : ℝ} (ht : 0 ≤ t) : G.PEff (t • v) :=
  fun x => (h x).smul ht

class PDAPI (k : Type) [Field k] : Prop where
  of_lit {X Y : Space k} {G : GD X} {H : GD Y} {f : Y ⟶ X} {F : Map H G f}
      {x : X.Pt} {v : EPicR G} :
    H.TileBase → F.Cart → UniversallyClosed f → x ∈ range (ptMap f) →
    (∀ y, ptMap f y = x →
      ∃ U, EPicR.Shade
            (EPicR.pull (H.redMap (H.hull {y})) (EPicR.pull F v)) U ∧
          ∀ p, ptMap (Y.red (H.hull {y})).ι p = y → p ∈ U) →
    G.PD (𝟙 X) x v
  pb {X Y X' Y' : Space k} {H : GD Y} {H' : GD Y'}
      {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : Y' ⟶ Y} {u : X' ⟶ X}
      (D : Map H' H g) {x' : X'.Pt} {v} :
    Charted Y → Charted Y' → IsPullback g f' f u →
    H.PD f (ptMap u x') v → H'.PD f' x' (EPicR.pull D v)
  add {X Y : Space k} {H : GD Y} {f : Y ⟶ X} {x : X.Pt} {v w} :
    H.TileBase → H.PD f x v → H.PEff w → H.PD f x (v+w)
  zero {X Y : Space k} {H : GD Y} {f : Y ⟶ X} {x : X.Pt} :
    Charted Y → x ∈ range (ptMap f) → H.PD f x 0
  uniform {X Y : Space k} {G : GD X} {H : GD Y} {f : Y ⟶ X} {F : Map H G f} {A v} :
    G.TileBase → Charted Y → F.Cart → UniversallyClosed f → G.Tile A → H.PEff v →
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ range (ptMap f), H.PD f x (EPicR.pull F (b • A) - v)
  norm {X Y : Space k} {G : GD X} {H : GD Y} {f : Y ⟶ X} {F : Map H G f} {x : X.Pt} {v} :
    G.TileBase → G.Airy → F.Cart → UniversallyClosed f → G.Tiled →
    H.PD f x (EPicR.pull F v) → v ∈ G.weakAt x

variable [PDAPI k]

lemma PEff.zero (cx : Charted X) : G.PEff 0 :=
  fun x => PDAPI.zero cx ⟨x,ptMap_id x⟩

lemma PEff.add {v w} (hv : G.PEff v) (hw : G.PEff w) (b : G.TileBase) : G.PEff (v+w) :=
  fun x => PDAPI.add b (hv x) hw

lemma PEff.pull {v} (h : G.PEff v) (F : Map H G f) (cx : Charted X) (cy : Charted Y) :
    H.PEff (EPicR.pull F v) :=
  fun _ => PDAPI.pb F cx cy (.id_vert _) (h _)

end OAI.NumberTheory.Langlands.AG.GD
