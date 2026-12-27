module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Pointed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Germs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Zephyr

open CategoryTheory Limits Opposite Filter Laurent Ports
open scoped ENNReal

variable {C D : Type} [SmallCategory C] [SmallCategory D]

abbrev Pre (C : Type) [SmallCategory C] := Cᵒᵖ ⥤ Type

/-- Common terminology (for probes, reduced finite-entropy sheaves
constituting the pointed tests, and the saturated sites). -/
structure Atmos (C : Type) [SmallCategory C] where
  silent {U V : C} (f : U ⟶ V) : Prop
  loss {U V : C} (f : U ⟶ V) : ℝ≥0∞

def sat (S : TestSite) : Atmos S.T where
  silent := S.silent
  loss := S.loss

def quiet (Q : QuietSource) : Atmos Q.C where
  silent {_ V} f := ∃ g, g ≫ Q.inc V = f
  loss {U V} f := ENNReal.ofReal (Q.δ V - Q.δ U + Q.δ (Q.fiber f).pt)

namespace Atmos
variable (A : Atmos C)

def cost {U : C} (p : ∀ {V}, (V ⟶ U) → Prop) : ℝ≥0∞ :=
  ⨅ V, ⨅ f : V ⟶ U, ⨅ (_ : p f), A.loss f

/-- Covers have the silencers and stably zero cost. -/
def Topology (J : GrothendieckTopology C) : Prop :=
  ∀ U (s : Sieve U), s ∈ J U ↔
    (∀ V (f : V ⟶ U), A.silent f → s f) ∧
    ∀ V (f : V ⟶ U), A.cost (fun g => s (g ≫ f)) = 0

/-- A reduced sheaf (of sets). -/
def Light (J : GrothendieckTopology C) (X : Pre C) : Prop :=
  Presheaf.IsSheaf J X ∧
  ∀ U, A.silent (𝟙 U) → Nonempty (Unique (X.obj (op U)))

/-- The zero section criterion (for a reduced presheaf, without
having to choose the unique global section). -/
def IsZero (X : Pre C) {U : C} (x : X.obj (op U)) : Prop :=
  ∀ f : U ⟶ U, A.silent f → X.map f.op x = x

def entropy (X : Pre C) : ℝ≥0∞ :=
  ⨆ U, ⨆ x : X.obj (op U), A.cost (fun f => A.IsZero X (X.map f.op x))

/-- A reduced sheaf of finite entropy. -/
def Finite (J : GrothendieckTopology C) (X : Pre C) : Prop :=
  A.Light J X ∧ A.entropy X < ∞

end Atmos

/-! ### Choosing the pointed tests -/

/-- Probe analogue of `PointedSites`. -/
def ProbeSites : Prop :=
  ∀ (Q : QuietSource) (u : Ultrafilter ℕ), (u : Filter ℕ) ≤ atTop →
    ∃ S, Nonempty (Q.Builds u S)

/-- A category of pointed tests from a probe category.
Deliberately no identification of specific implementations:
only universal properties. -/
structure Reel (Q : QuietSource) (J : GrothendieckTopology Q.C) where
  D : Type
  [cat : SmallCategory D]
  [limits : HasFiniteLimits D]
  [pointed : HasZeroObject D]
  [zero : HasZeroMorphisms D]

  /-- A full subcategory presentation. -/
  read : D ⥤ Pre Q.C
  faithful : read.Faithful
  full : read.Full
  finite (X) : (quiet Q).Finite J (read.obj X)

  /-- The reduced representables. -/
  j : Q.C ⥤ D
  gen (U) : (read.obj (j.obj U)).obj (op U)
  natural {U V} (f : U ⟶ V) :
    (read.obj (j.obj V)).map f.op (gen V) = (read.map (j.map f)).app _ (gen U)
  represent (U) (X : Pre Q.C) :
    (quiet Q).Light J X →
    Function.Bijective (fun g : read.obj (j.obj U) ⟶ X => g.app _ (gen U))

namespace Reel
attribute [instance] cat limits pointed zero

variable {Q : QuietSource} {J : GrothendieckTopology Q.C} (R : Reel Q J)

def δ (X : R.D) : ℝ :=
  ((quiet Q).entropy (R.read.obj X)).toReal

def atm : Atmos R.D where
  silent f := f = 0
  loss {X Y} f := ENNReal.ofReal (R.δ Y - R.δ X + R.δ (kernel f))

end Reel

/-- Any small collection of finite entropy sheaves can be included;
furthermore we can close under a family of operations (e.g.
relabelings under dimension-preserving symmetries). -/
def Reels : Prop :=
  ∀ (Q : QuietSource), (∃ J, (quiet Q).Topology J) ∧
    ∀ (J : GrothendieckTopology Q.C), (quiet Q).Topology J →
    ∀ (I K : Type) (sample : I → Pre Q.C) (twist : K → Pre Q.C → Pre Q.C),
      (∀ i, (quiet Q).Finite J (sample i)) →
      (∀ k X, (quiet Q).Finite J X → (quiet Q).Finite J (twist k X)) →
      ∃ R : Reel Q J, (∀ i, ∃ X, R.read.obj X = sample i) ∧
        ∀ k X, ∃ Y, R.read.obj Y = twist k (R.read.obj X)

/-! ### Comparison functors -/

/-- Density, and local lifting (unique modulo silencers).
Formulated by refinements at arbitrarily small loss. -/
structure Breeze (A : Atmos C) (B : Atmos D) (F : C ⥤ D) : Prop where
  unique {X Y : D} (a b : X ⟶ Y) : B.silent a → B.silent b → a = b
  silent {U V : C} (f : U ⟶ V) : A.silent f → B.silent (F.map f)
  loss {U V : C} (f : U ⟶ V) : B.loss (F.map f) = A.loss f
  dense (X : D) (ε) : 0 < ε → ∃ U, ∃ f : F.obj U ⟶ X, B.loss f < ε
  lift {U V} (a : F.obj U ⟶ F.obj V) (ε) : 0 < ε →
    ∃ W, ∃ f : W ⟶ U, A.loss f < ε ∧
      ∃ g : W ⟶ V, F.map f ≫ a = F.map g
  detect {U V : C} (f g : U ⟶ V) : F.map f = F.map g →
    ∀ ε, 0 < ε → ∃ W, ∃ h : W ⟶ U, A.loss h < ε ∧
      (h ≫ f = h ≫ g ∨ A.silent (h ≫ f) ∧ A.silent (h ≫ g))

/-- The pointed tests satisfy the hypotheses in `PointedSites`.
We get the comparison at probe level, including preservation of dimension. -/
def Counterpart : Prop :=
  ∀ (Q : QuietSource) (J : GrothendieckTopology Q.C), (quiet Q).Topology J →
    ∀ (R : Reel Q J),
      (∀ X, 0 ≤ R.δ X) ∧
      (∀ X Y (_ : X ≅ Y), R.δ X = R.δ Y) ∧
      (∀ X Y, R.δ (X ⨯ Y) = R.δ X + R.δ Y) ∧
      (∀ X Y (f : X ⟶ Y), 0 ≤ R.δ Y - R.δ X + R.δ (kernel f)) ∧
      (∀ U, R.δ (R.j.obj U) = Q.δ U) ∧
      Breeze (quiet Q) R.atm R.j

/-- The comparison applies also to the (possibly scaled) ultrapower sites
by a termwise comparison functor. -/
def Ascends {S T : TestSite} (F : C ⥤ D)
    (s : S.T ≃ (ℕ → C))
    (joinS : ∀ {U V}, (∀ n, s U n ⟶ s V n) → (U ⟶ V))
    (t : T.T ≃ (ℕ → D))
    (joinT : ∀ {X Y}, (∀ n, t X n ⟶ t Y n) → (X ⟶ Y)) : Prop :=
  ∃ G : S.T ⥤ T.T, Breeze (sat S) (sat T) G ∧
    ∃ h : ∀ U n, t (G.obj U) n = F.obj (s U n),
      ∀ U V (a : ∀ n, s U n ⟶ s V n),
        G.map (joinS a) =
          joinT (fun n => eqToHom (h U n) ≫ F.map (a n) ≫ eqToHom (h V n).symm)

/-- The comparison on the saturated sites of `Q` and `D`. -/
def Saturate : Prop :=
  ∀ (Q : QuietSource) (J : GrothendieckTopology Q.C), (quiet Q).Topology J →
    ∀ (R : Reel Q J) (u : Ultrafilter ℕ) (S T : TestSite)
      (s : Q.Builds u S) (t : Ultrapower R.D R.δ u T),
      Ascends R.j s.seq s.join t.seq t.join

/-- It is possible to keep comparing on the exponential precision sites. -/
def Precision : Prop :=
  (∀ (P : Plaza) (L : Alphabet P) (i : Disk.Index), Nonempty (Disk.Lens L i)) ∧
  ∀ (P Q : Plaza) (L : Alphabet P) (M : Alphabet Q)
    (i : Disk.Index) (s : Disk.Lens L i) (t : Disk.Lens M i)
    (F : L.S.T ⥤ M.S.T), Breeze (sat L.S) (sat M.S) F →
    Ascends F s.seq s.join t.seq t.join

/-! ### Consequences for sheaves -/

/-- The relative cost of the first condition against the second.
Think predicates on sections of a sheaf: two subobjects, or two
presheaf predicates. Only need stability under restriction. -/
def relative (S : TestSite) (X : Pre S.T)
    (p q : ∀ U, X.obj (op U) → Prop) : ℝ≥0∞ :=
  ⨆ U, ⨆ x : X.obj (op U), ⨆ (_ : p U x), S.cost (fun f => q _ (X.map f.op x))

def Stable (X : Pre C) (p : ∀ U, X.obj (op U) → Prop) : Prop :=
  ∀ U V (f : V ⟶ U) x, p U x → p V (X.map f.op x)

abbrev Reduced (S : TestSite) (X : Pre S.T) := (sat S).Light S.J X

/-- The restriction and cost comparison. Includes the preservation parts
even on not-necessarily-reduced sheaves. -/
structure Restricts (S T : TestSite) (F : S.T ⥤ T.T) : Prop where
  cost (U) (s : Sieve (F.obj U)) :
    T.cost (fun f => s f) = S.cost (fun f => s (F.map f))
  cover (U) (s : Sieve (F.obj U)) :
    s ∈ T.J _ ↔ s.functorPullback F ∈ S.J _

  sheaf (X : Pre T.T) : Presheaf.IsSheaf T.J X → Presheaf.IsSheaf S.J (F.op ⋙ X)
  hom (X Y : Pre T.T) : Presheaf.IsSheaf T.J Y →
    Function.Bijective (fun h : X ⟶ Y => F.op.whiskerLeft h)

  reduced (X) : Reduced T X → Reduced S (F.op ⋙ X)
  recover (Y) : Reduced S Y → ∃ X, Reduced T X ∧ Nonempty (F.op ⋙ X ≅ Y)

  entropy (X) : Reduced T X → (sat T).entropy X = (sat S).entropy (F.op ⋙ X)
  rel (X p q) : Stable X p → Stable X q →
    relative T X p q = relative S (F.op ⋙ X)
      (fun U => p (F.obj U)) (fun U => q (F.obj U))

def Comparison : Prop :=
  ∀ (S T : TestSite) (F : S.T ⥤ T.T), Breeze (sat S) (sat T) F → Restricts S T F

/-! ### Application to port determinant inputs -/

variable {P : Plaza}

/-- On the same underlying Δ. No comparison of privacy fields or labels.
Instead: matching sections and Banach structures, with entropy and cost
preserved. -/
structure Vent (L M : Alphabet P) (F : L.S.T ⥤ M.S.T) where
  sec (X U) : Sec L X U ≃+ Sec M X (F.obj U)
  restrict (X) {U V} (a : V ⟶ U) (x : Sec L X U) :
    sec X V (res L a x) = res M (F.map a) (sec X U x)
  natural {X Y : P.Δ} (f : X ⟶ Y) (U) (x : Sec L X U) :
    sec Y U (readout L f x) = readout M f (sec X U x)

  entropy (X) : L.S.entropy (L.F.obj X) = M.S.entropy (M.F.obj X)

  gauge {k : Type} [RCLike k] {X} : BanGauge L k X ≃ BanGauge M k X
  scalar {k : Type} [RCLike k] {X} (G : BanGauge L k X) :
    G.scalar = (gauge G).scalar
  ball {k : Type} [RCLike k] {X} (G : BanGauge L k X) (r U) (x : Sec L X U) :
    G.ball r x ↔ (gauge G).ball r (sec X U x)
  cost {k : Type} [RCLike k] {X Y} (G : BanGauge L k X) (H : BanGauge L k Y)
      (f : X ⟶ Y) :
    mapCost G H f = mapCost (gauge G) (gauge H) f

/-- The Banach inputs can be read on the target site. -/
def Wind : Prop :=
  ∀ (P : Plaza) (L : Alphabet P) (T : TestSite)
    (F : L.S.T ⥤ T.T), Breeze (sat L.S) (sat T) F →
    ∃ (M : Alphabet P) (h : T = M.S), Nonempty (Vent L M (h ▸ F))

/-- Change of site and comparison. -/
def Change : Prop :=
  ProbeSites ∧ Reels ∧ Counterpart ∧ Saturate ∧ Precision ∧ Comparison ∧ Wind

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Zephyr
