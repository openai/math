module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Approx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OverBan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.BanSlice.SliceStable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs


@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex
open Filter _root_.CategoryTheory CategoryTheory P3.Vol Ban Probe RAb P3.Precision BanSlice _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped ENNReal Topology

variable {P : Probe} [P.Saturated] {W X Y : Ban ℝ P}
variable {d : ℕ} {U : P.C}

abbrev Zone (d : ℕ) := Fin d → ℝ

def Triangular (g : Zone d → Zone d) : Prop :=
  ∀ x y i, (∀ j < i, x j = y j) → g x i - x i = g y i - y i

def Edge (J : ℕ) (g : Zone d → Zone d) (x y : Zone d) : Prop :=
  dist y (g x) ≤ Real.exp (-J : ℝ)

def rate (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-s))

/-- Interpreting a weight with a specific allowance function. -/
def Light {C : Type*} [Category* C] [Preadditive C] [CostCat C] {X Y : C}
    (G : Growth) (size weight : ℝ) (f : X ⟶ Y) : Prop :=
  ∀ s : ℝ, 1 ≤ s → ocost f (weight + G (size+s)) ≤ rate s

structure Ballet (W : Ban ℝ P) (d : ℕ) where
  region : Set (Zone d)
  isOpen : IsOpen region
  step : ℕ → ∀ {U : P.C}, (W.over U ⟶ W.over U) → (Zone d → Zone d) → Prop
  ident : ∀ J U, step J (𝟙 (W.over U)) id
  triangular : ∀ {J} {U} {m : W.over U ⟶ W.over U} {g},
    step J m g → Triangular g
  lipschitz : ∀ r > (0 : ℝ), ∃ L ≥ (0 : ℝ),
    ∀ {J} {U} {m : W.over U ⟶ W.over U} {g}, step J m g →
      ∀ x y : Zone d, ‖x‖ ≤ r → ‖y‖ ≤ r → dist (g x) (g y) ≤ L * dist x y
  tours : ∀ S ⊆ region, IsCompact S →
    ∃ T ⊆ region, IsCompact T ∧
      ∀ {J} {U} {m : W.over U ⟶ W.over U} {g}, step J m g → Set.MapsTo g S T
  tame : ∃ G : Growth, ∀ {J} {U} {m : W.over U ⟶ W.over U} {g},
    step J m g → Light G J 0 m

variable (B : Ballet W d)

/-- Restriction of a mask from a step. -/
def Token (J : ℕ) (m : W.over U ⟶ W.over U) : Prop :=
  ∃ (V : P.C) (a : U ⟶ V) (p : W.over V ⟶ W.over V), ∃ g,
    B.step J p g ∧ m = p.res a

def Split (J : ℕ) (log_terms ε : ℝ) (m : W.over U ⟶ W.over U) : Prop :=
  ∀ {V} (a : V ⟶ U), ∃ (Z : P.C) (b : Z ⟶ V),
    P.loss b ≤ ENNReal.ofReal ε ∧
    ∃ (I : Type) (_ : Fintype I) (p : I → (W.over Z ⟶ W.over Z)),
      (Fintype.card I : ℝ) ≤ Real.exp log_terms ∧
      m.res (b ≫ a) = ∑ i, p i ∧
      ∀ i, Token B J (p i)

def Assembled (m : W.over U ⟶ W.over U) : Prop :=
  ∃ G : Growth, ∀ ε > (0 : ℝ), ∀ᶠ J in atTop, Split B J (G J) ε m

structure Equation (W : Ban ℝ P) where
  X : Ban ℝ P
  Y : Ban ℝ P
  f : X ⟶ Y
  observe : X ⟶ W
  contract : (X.ball 1).image observe.hom ≤ W.ball 1

def Equation.feasible (E : Equation W) (n : ℕ) : W.obj.Part :=
  (E.X.ball 1 ⊓ (E.Y.ball (Real.exp (-n : ℝ))).preimage E.f.hom).image E.observe.hom +
    W.ball (Real.exp (-n : ℝ))

/-- Transport at one edge. -/
def Bridge (G : Growth) (size : ℝ) (n : ℕ) (E F : Equation W)
    (S : E.X.Space) (T : F.Y.Space) (m : W.over U ⟶ W.over U) : Prop :=
  ∃ (a : E.X.over U ⟶ F.X.over U) (b : E.Y.over U ⟶ F.Y.over U),
    Light G size 0 a ∧ Light G size 0 b ∧
    a ≫ F.observe.over U = E.observe.over U ≫ m ∧
    Light G size (-n)
      (S.ι.over U ≫ (a ≫ F.f.over U - E.f.over U ≫ b) ≫ T.π.over U)

/-- With J polylogarithmic, this can equally serve in "weight at size uₙ". -/
def size (n J : ℕ) := ell n + J

def Transit (G : Growth) (n J : ℕ) {D : Set (Zone d)} (E : D → Equation W)
    (δ : ℝ) : Prop :=
  (∀ x, Light G (size n J) 0 (E x).f) ∧
  ∃ (S : ∀ x, (E x).X.Space) (T : ∀ x, (E x).Y.Space),
    (∀ x, (S x).quot.rank ≤ ENNReal.ofReal δ) ∧
    (∀ x, (T x).rank ≤ ENNReal.ofReal δ) ∧
    ∀ {U} {m : W.over U ⟶ W.over U} {g}, B.step J m g →
      ∀ x y : D, Edge J g x y →
        Bridge G (size n J) n (E x) (E y) (S x) (T y) m

abbrev Logs := Poly (fun n : ℕ => ell n)

def Levels (j : ℕ → ℕ) : Prop := Tendsto j atTop atTop ∧ Logs (fun n => j n)

def Valid (K : Zone d → W.Space) : Prop :=
  ∀ D ⊆ B.region, IsCompact D →
    ∃ E : ℕ → ℕ → D → Equation W,
      (∀ x : D, Approx (K x) atTop (fun k n => (E k n x).feasible n)) ∧
      ∀ᶠ k in atTop, ∃ (j : ℕ → ℕ) (G : Growth), Levels j ∧
        ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, Transit B G n (j n) (E k n) δ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex
