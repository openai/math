module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Support


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix

open CategoryTheory Filter
open scoped ENNReal Topology
open BSDSpec Laurent Volumes

variable {P : Plaza} {L : Alphabet P}
variable {k : Type} [RCLike k] {B : Board L k}

/-! ### Paired terms -/

/-- Direct sum diagram. -/
structure TwoPieces (X Y Z : B.C) where
  fst : Z ⟶ X
  snd : Z ⟶ Y
  inl : X ⟶ Z
  inr : Y ⟶ Z
  inl_fst : inl ≫ fst = 𝟙 _
  inl_snd : inl ≫ snd = 0
  inr_fst : inr ≫ fst = 0
  inr_snd : inr ≫ snd = 𝟙 _
  total : fst ≫ inl + snd ≫ inr = 𝟙 _

/-- Binary biproducts, specified to have product balls. -/
structure Layout (B : Board L k) where
  sum : B.C → B.C → B.C
  legs X Y : TwoPieces X Y (sum X Y)
  ball X Y r : balls (sum X Y) r =
    pull (spaceMap (legs X Y).fst) (balls X r) ⊓ pull (spaceMap (legs X Y).snd) (balls Y r)

/-- Reference (pairing) differential. -/
def basic (R : ZMod 2 → B.C) : Grid B R where
  a _ := 0
  b _ := 0
  c _ := 0
  p _ := 𝟙 _
  aa _ := by simp
  ab _ := by simp
  pa _ := by simp
  pb _ := by simp

namespace Layout

variable (S : Layout B) {X Y X' Y' : B.C} {R : ZMod 2 → B.C}

def mat (a : X ⟶ X') (b : Y ⟶ X') (c : X ⟶ Y') (d : Y ⟶ Y') :
    S.sum X Y ⟶ S.sum X' Y' :=
  ((S.legs _ _).fst ≫ a + (S.legs _ _).snd ≫ b) ≫ (S.legs _ _).inl +
  ((S.legs _ _).fst ≫ c + (S.legs _ _).snd ≫ d) ≫ (S.legs _ _).inr

def diag (f : X ⟶ X') (g : Y ⟶ Y') : S.sum X Y ⟶ S.sum X' Y' :=
  ((S.legs _ _).fst ≫ f) ≫ (S.legs _ _).inl +
  ((S.legs _ _).snd ≫ g) ≫ (S.legs _ _).inr

def term (R : ZMod 2 → B.C) (j) := S.sum (R (j-1)) (R j)

def d0 (F : Grid B R) : S.term R 0 ⟶ S.term R 1 :=
  S.mat (F.a 1) (F.p 0) (F.b 1) (F.c 0)

def d1 (F : Grid B R) : S.term R 1 ⟶ S.term R 0 :=
  S.mat (F.a 0) (F.p 1) (F.b 0) (F.c 1)

end Layout

/-! ### Proxy (the general case) -/

section

open Real (exp)

variable {M N X Y : B.C}

/-- The ball of the finite model inside the actual term, thickened with a small ambient ball. -/
def thick (u : M ⟶ X) (T a : ℝ) : Test (space X) :=
  plus (push (spaceMap u) (balls M (exp (a*T)))) (balls X (exp (-4*T)))

/-- A box in the target finite model, testing volumes at two scales in the cycle sequence.
`a < b`, `d` an edge of the complex, `u,v` the finite model inclusions. -/
def box (u : M ⟶ X) (v : N ⟶ Y) (d : X ⟶ Y) (T a b : ℝ) : Test (space N) :=
  balls N (exp (24*T)) ⊓ pull (spaceMap v)
    (plus (thick v T a) (push (spaceMap d) (thick u T b)))

/-- Log volume proxy for the box: cost to shrink down to a small ball. -/
def price (u : M ⟶ X) (v : N ⟶ Y) (d : X ⟶ Y) (T a b : ℝ) : ℝ :=
  (cap (box u v d T a b) (balls N (exp (-2*T)))).toReal

end

variable {W : Type} {R : W → ZMod 2 → B.C}

/-- Fences on all lanes. -/
abbrev Net (R : W → ZMod 2 → B.C) := ∀ j, Fence (fun i => R i j)

namespace Net

variable (A : Net R)

/-- Common supports for the blocks of the perturbation landing in each lane. -/
def Supports (F : ∀ i, Grid B (R i)) : Prop :=
  ∀ j,
    (A (j+1)).Catches (fun i => (F i).a j) ∧
    (A (j+1+1)).Catches (fun i => (F i).b j) ∧
    (A (j+1)).Catches (fun i => (F i).c j) ∧
    (A j).Catches (fun i => (F i).p j - 𝟙 _)

variable (S : Layout B)

def inc (i : W) (n : ℕ) (j : ZMod 2) :
    S.term (fun k => (A k).obj i n) j ⟶ S.term (R i) j :=
  S.diag ((A (j-1)).inc i n) ((A j).inc i n)

/-- Alternating price (`+` at *target* degree zero). -/
def alt (i : W) (n : ℕ) (F : Grid B (R i)) (a b : ℝ) : ℝ :=
  price (A.inc S i n 1) (A.inc S i n 0) (S.d1 F) (2^n) a b -
  price (A.inc S i n 0) (A.inc S i n 1) (S.d0 F) (2^n) a b

def score (i : W) (n : ℕ) (F : Grid B (R i)) : ℝ :=
  A.alt S i n F 0 8 + A.alt S i n F 8 16 - A.alt S i n F 0 16

def proxy (F : ∀ i, Grid B (R i)) (n : ℕ) (i : W) : ℝ :=
  A.score S i n (F i) - A.score S i n (basic _)

end Net

/-! ### Haar torsion (the finite Banach case) -/

/-- The Haar contraction for a periodic complex. Use origins on the
terms and cycles given by the Haar data; take the alternating defect
for the two cycle sequences. -/
def Contraction (H : Haar (page L))
    {X Y : (page L).Δ} (d : X ⟶ Y) (d' : Y ⟶ X) (v : ℝ) : Prop :=
  ∃ (U V : (page L).Δ) (a : U ⟶ X) (b : X ⟶ V)
    (c : V ⟶ Y) (e : Y ⟶ U),
    LCSES a b ∧ LCSES c e ∧ b ≫ c = d ∧ e ≫ a = d' ∧
    v = H.defect a b - H.defect c e

def Contracted (S : Layout B) (H : Haar (page L)) {R} (F : Grid B R) (v : ℝ) : Prop :=
  Contraction H (spaceMap (S.d0 F)) (spaceMap (S.d1 F)) v

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix
