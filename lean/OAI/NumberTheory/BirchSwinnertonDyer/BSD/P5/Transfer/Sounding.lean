module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Sea
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Panel.Literal

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P4 Wide Depth P3.Vol CategoryTheory Panel
open scoped ENNReal

variable {I J V : Type} {T : Profile I} {h : V → ℝ} {s : Sea T h}
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {x : Caps s} {k l k' l' : Cut T}

/-- Wide system over the sea. -/
structure Sounding (C : Type*) [Category* C] [Preadditive C] [CostCat C]
    (s : Sea T h) where
  wide : I → Wide V C
  frame : ∀ i, (wide i).Frame
  tame : Wide.Frame.Tame (tameSys C) h T frame

namespace Sounding
variable (X : Sounding C s)

abbrev reindex (e : J → I) : Sounding C (s.reindex e) :=
  ⟨_,_,X.tame.reindex e⟩
def High (x : Caps s) : Prop := ∀ i, (X.wide i).High (x.pole i)

theorem High.reindex {X : Sounding C s} (hx : X.High x) (e : J → I) :
    (X.reindex e).High (x.reindex e) :=
  fun _ => hx _

abbrev band (v : s.Channel) (i : I) := (X.wide i).band (v i)

theorem tame_band (v : s.Channel) : Band.Tame (tameSys C) T (X.band v) :=
  X.tame.obj.band (s.place v).moderate

abbrev bandObj (v : s.Channel) (k l : Cut T) (i : I) :=
  (X.band v i).B (k i) (l i)

abbrev B (v : s.Channel) (k l : Cut T) :=
  dot T (X.bandObj v k l)

abbrev secObj (x : Caps s) (i : I) :=
  (X.wide i).E (x.pole i)

abbrev E (x : Caps s) :=
  dot T (X.secObj x)

/-! Band transitions -/

variable (v : s.Channel)
def tr (hk : k' ≤ k) (hl : l' ≤ l) : X.B v k l ⟶ X.B v k' l' :=
  dotMap _ ((X.tame_band v).here.tr k.moderate l.moderate k'.moderate l'.moderate
    (fun i => Int.cast_le.mpr (hk i)) (fun i => Int.cast_le.mpr (hl i)))

theorem tr_cell (hk : k' ≤ k) (hl : l' ≤ l) (i) :
    (X.tr v hk hl).cell i =
    (X.band v i).tr (Int.cast_le.mpr (hk i)) (Int.cast_le.mpr (hl i)) := rfl

theorem tr_refl (k l) : X.tr v (le_refl k) (le_refl l) = 𝟙 _ :=
  Hom.cell_ext (by simp [tr_cell])

/-! Section readings -/

def read (l) (hx : X.High x) (hk : ∀ i, (k i : ℝ) ≤ - x.pole i (v i)) :
    X.E x ⟶ X.B v k l :=
  dotMap _ (X.tame.obj.here.read (s.place v).moderate x.small k.moderate l.moderate hx hk)

theorem read_cell (l) (hx : X.High x) (hk : ∀ i, (k i : ℝ) ≤ - x.pole i (v i)) (i) :
    (X.read v l hx hk).cell i =
    (X.wide i).read (v i) (l i) (hx i) (hk i) := rfl

@[reassoc] theorem read_tr (hx : X.High x) (hk : ∀ i, (k i : ℝ) ≤ - x.pole i (v i))
    (h : k' ≤ k) (g : l' ≤ l) :
    X.read v l hx hk ≫ X.tr v h g =
    X.read v l' hx (fun i => (Int.cast_le.mpr (h i)).trans (hk i)) :=
  Hom.cell_ext (by intro; rw [Hom.cell_comp,tr_cell,read_cell,read_cell]; exact Data.read_tr ..)

abbrev readA (hx : X.High x) (l) : X.E x ⟶ X.B s.arch (-x.a) l :=
  X.read s.arch l hx (fun i => (x.arch_neg i).le)

abbrev readG (hx : X.High x) (l) : X.E x ⟶ X.B s.giant (-x.g) l :=
  X.read s.giant l hx (fun i => (x.giant_neg i).le)


end Sounding

/-- Coefficient + scalar interface (Betti rows). -/
structure Glass (B : Type) (X Z : Sounding C s) where
  beta : B → ∀ i, X.band s.arch i ⟶ Z.band s.arch i
  tame (b) : Band.MapTame (tameSys C) T (beta b)
  fits (b i) : (beta b i).Fits 1

namespace Glass
variable {B : Type} {X Z : Sounding C s} (G : Glass B X Z)

abbrev reindex (e : J → I) : Glass B (X.reindex e) (Z.reindex e) :=
  ⟨fun b j => G.beta b (e j),fun b => (G.tame b).reindex e,fun _ _ => G.fits _ _⟩

def color (b : B) (k l) : X.B s.arch k l ⟶ Z.B s.arch k l :=
  dotMap _ ((G.tame b).here.app k.moderate l.moderate k.moderate l.moderate
    (fun _ => (G.fits _ _).refl _) (fun _ => (G.fits _ _).refl _))

theorem color_cell (b k l i) :
    (G.color b k l).cell i =
    (G.beta b i).app ((G.fits _ _).refl (k i)) ((G.fits _ _).refl (l i)) := rfl

@[reassoc] theorem tr_color (b) (hk : k' ≤ k) (hl : l' ≤ l) :
    X.tr s.arch hk hl ≫ G.color b k' l' =
    G.color b k l ≫ Z.tr s.arch hk hl :=
  Hom.cell_ext (by simp [Sounding.tr_cell,color_cell])

def peek (hx : X.High x) (l) (b : B) : X.E x ⟶ Z.B s.arch (-x.a) l :=
  X.readA hx l ≫ G.color b _ _

theorem peek_cell (hx : X.High x) (l b i) :
    (G.peek hx l b).cell i =
    (X.wide i).read (s.arch i) (l i) (hx i) (x.arch_neg i).le ≫
      (G.beta b i).app ((G.fits _ _).refl _) ((G.fits _ _).refl _) :=
  Hom.cell_comp ..

end Glass
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
