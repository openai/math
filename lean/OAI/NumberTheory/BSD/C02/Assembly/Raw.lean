module
public import OAI.NumberTheory.BSD.C02.Assembly.Diorama
public import OAI.NumberTheory.BSD.C02.Boreal.Climate

/-!
Raw model geometry before rebasing and recognition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil AR G Ent

variable {F : NF} {s : Ent.Scale} {d : F.Pl → Diorama s}
variable {S : Stage F.wt}

/-- Shear via recoding. -/
def RawEmit {G : Frame} (r : Recode (frame s) G)
    {W : Web G} {A B : Reg s} (x : W (r A)) (f : Value A B) (y : W (r B)) : Prop :=
  r.map (Gate.shear f).up ▷ᵍ r.zip A B ▷ᵍ (x ⊗ᵍ y) = r.zip A B ▷ᵍ (x ⊗ᵍ y)

/-- Raw pictures of the positive local models. -/
abbrev RawPictures (d : F.Pl → Diorama s) {D : Set ℝ} (c : Climate s S D) :=
  ∀ v (i : (d v).I), (d v).Pt i → S.Y v (c.r ((d v).lab i))

variable {D : Set ℝ} {c : Climate s S D}

/-- The model is represented in centered spaces. -/
structure RawAccurate (a : RawPictures d c) (v : F.Pl) : Prop where
  center (i) (x) : Center (a v i x)
  dist_sq {i} (x y : (d v).Pt i) : dist (a v i x) (a v i y) ^ 2 = (d v).sq x y
  anchor (i) {t : ℝ} (ht : 0 ≤ t) : a v i ((d v).anc i t) = c.localLine v _ t
  shear {i j} {x : (d v).Pt i} {y : (d v).Pt j} {f} (h : (d v).shear x y f) :
    RawEmit c.r (a v i x) f (a v j y)

structure Request.RawAnswer (r : Request d) (a : RawPictures d c)
    (V : Set F.Pl) (x : S.X (c.r r.lab)) : Prop where
  center : Center x
  price : S.h x ≤ ↑r.price
  size_sq : size x ^ 2 ≤ r.mass
  lower (v : F.Pl) (hv : v ∈ V) (h : ℝ) (hh : 0 < h) :
    RawEmit c.r (S.R v (dil h x)) (Value.id _) 0
  emits (v : F.Pl) (hv : v ∈ V) (h : ℝ) (hh : 0 < h) (i y f) (hy : r.tests v h i y f) :
    RawEmit c.r (S.R v (dil h x)) f (a v i y)

def Raw (goals : Set (Set (Request d))) (V : Set F.Pl) (S : Stage F.wt) : Prop :=
  ∃ (c : Climate s S (Set.Ici 0)) (a : RawPictures d c),
    (∀ v ∈ V, RawAccurate a v) ∧
    ∀ g ∈ goals, ∃ r ∈ g, ∃ x, r.RawAnswer a V x

end OAI.NumberTheory.BSD.C02
