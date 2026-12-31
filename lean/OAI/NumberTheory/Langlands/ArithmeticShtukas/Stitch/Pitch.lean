module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Lots
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Zoom
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Defs
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Last

/-!
# Numerical scenario for replay
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

open CategoryTheory UpperHalfPlane Filter Topology
open ArithmeticGeometry.Langlands.Slot LatticeModifications Replay Sweep Detect

variable {G W : Type} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {C H : Bool → RatSlot}


/-! ## Screen economics assumptions -/

section
abbrev Query (C : Bool → RatSlot) := Σ i, (C i).Act

def Charged (f : Query C → ℝ) : Prop :=
  ∀ i, IsCharge (fun X => f ⟨i,X⟩)

def Bounded (f : Query C → ℝ) (k : ℝ) : Prop :=
  ∀ i X, |f ⟨i,X⟩| ≤ k * ((C i).P I).mass X

/-- Base screen (query both sides simultaneously). -/
structure Economy (S : Orbit.Screen W (Query C)) : Prop where
  mass (i X) : S.m ⟨i,X⟩ = ((C i).P I).mass X
  charged (σ w) : Charged (S.pin σ w)

/-- The floor choices we need. -/
def Floor (f : ℝ) : Prop := f = -3/4+1/32 ∨ f = -1/4+1/32

/-- Nebula comprising destination partner and colors. -/
structure Trailer (Y : RatSlot) (f : ℝ) where
  P : Partner Y f
  colors : Colors Y
  cost : ℝ
  pos : 0 < cost

structure Colorful (S : Orbit.Screen W (Query C)) {i : Bool} {f : ℝ} (e : Trailer (C i) f) : Prop where
  rectangle : e.P.Rectangular
  display (ζ) : ((C i).P I).Display ((C i).P I) (e.colors.act ζ)
  good (r) : r ∈ S.span → ∀ w k, 0 < k → S.size (r w) ≤ k →
    e.P.Good (fun X => r w ⟨i,X⟩) (e.cost * k)
  colors (σ : Equiv.Perm ℕ) : ∃ ζ, ∀ X w τ,
    S.pin (τ * σ) w ⟨i,(e.colors.act ζ).obj X⟩ = S.pin τ w ⟨i,X⟩

/-- Strong supply at either stage slot: near-extremizer on narrow object,
up to sign. -/
def Strong {Y X : RatSlot} (α : X.Act ⥤ Y.Act) : Prop :=
  ∀ (r : Y.Act → ℝ), IsCharge r → (∀ V, |r V| ≤ (Y.P I).mass V) →
    ∀ ε, 0 < ε →
      ∃ δ, 0 < δ ∧
        ((∃ V, (1-δ) * (Y.P I).mass V < |r V|) →
          ∃ (A : X.Act) (φ : ℝ), φ ∈ Set.Icc (-1/2) (1/2) ∧
            (X.P I).Icc (φ-ε) (φ+ε) A ∧
            (X.P I).mass A ∈ Set.Icc (1/2) 1 ∧
            (X.P I).mass A - |r (α.obj A)| ≤ ε)

end

/-! ## Isometry payments -/

section
/-- A tangent payment. For testing isometry of weight translation,
approach aperture zero on contact from slot i to j. Needed at all weights. -/
def Tangent (t : Climate G W) (S : Orbit.Screen W (Query C))
    (α : ∀ i, (H i).Act ⥤ (C i).Act) (i j : Bool) (U : Set G) : Prop :=
  ∃ (bar : W → W), t.Average U bar ∧
    ∀ X : (H i).Act, ∃ Y : ℕ → (H j).Act,
      (∀ ε, 0 < ε → ∀ᶠ n in atTop,
        ((H j).P I).mass (Y n) ≤ (1+ε) * ((H i).P I).mass X) ∧
      ∀ σ w, Tendsto
        (fun n => S.pin σ w ⟨j,(α j).obj (Y n)⟩) atTop
        (𝓝 (S.pin σ (bar w) ⟨i,(α i).obj X⟩))

def Tangents (t : Climate G W) (S : Orbit.Screen W (Query C))
    (α : ∀ i, (H i).Act ⥤ (C i).Act) : Prop :=
  ∀ᶠ g in 𝓝 (1 : G), ∀ U ∈ 𝓝 g, ∀ i, Tangent t S α i (!i) U

end

/-! ## Local sweep fee -/

section
structure Fare (X : RatSlot) where
  port : Port X
  carry : Carry X

variable {X Y : RatSlot} {B : Grid} {n : ℕ}

structure Regular (fx : Fare X) (fy : Fare Y) (E : Edge B X Y n)
    (C ε : ℝ) : Prop where
  exactS : TriCat.Exact E.S
  exactL : TriCat.Exact E.L
  glove : Glove B fx.carry fy.carry E.S ε
  seed (j : ℕ) : j ≤ n → X.Q.Sends (Y.P (B.gap j)) E.L (1/1024)
  carry (c : ℝ) : fy.carry (E.L.obj '' Coals _ c)
  cost : ∃ D : ℝ, 0 < D ∧ Advance B n fx.port fy.port C D ε E.β ∧
    ∀ V, (Y.P I).mass (E.L.obj V) ≤ D * X.Q.mass V

structure Ready (fx : Fare X) (fy : Fare Y) (E : Edge B X Y n)
    (a : Bow X.Act) (C ε : ℝ) : Prop where
  glove : Glove B fx.carry fx.carry a.T ε
  cost : ∃ D : ℝ, 0 < D ∧ Launch B n fy.port C D E.S (bowMiss X a)
  source : (X.P I).Sends (X.P I) a.A 0
  charge : ∀ V, ‖(X.P I).Z (a.T.obj V)-(X.P I).Z V‖ ≤ ε * (X.P I).mass V

/-- Quick rule for a bow, applicable to a family of candidate readings
once mass and drift checks are passed. -/
def Sparks (F : Set (X.Act → ℝ)) (a : Bow X.Act) (C ε : ℝ) (k : ℕ) : Prop :=
  ∀ f ∈ F,
    (∀ V, |f V| ≤ (X.P I).mass V) →
    (∀ V, |f (a.T.obj V) - f V| ≤ ε * (X.P I).mass V) →
      Signal.Quick (X.P I) a ε C k f

def post {Z : RatSlot} (α : Y.Act ⥤ Z.Act)
    (E : Edge B X Y n) : Edge B X Z n where
  S := E.S ⋙ α
  L := E.L ⋙ α
  β := Functor.whiskerRight E.β α

def postTags {Z : RatSlot} (α : Y.Act ⥤ Z.Act)
    {S : X.Act ⥤ Y.Act} (T : Tags S) : Tags (S ⋙ α) where
  Tag := T.Tag
  tap j := Functor.whiskerRight (T.tap j) α

/-- Assets at the last edge. -/
def Credits {f} (e : Trailer Y f) (rx : Carry X) (E : Edge B X Y 0)
    (tags : ℕ → Tags E.S) : Prop :=
  ∃ (O : Ore E) (F : Film E e.P e.colors), F.Local ∧ Resolves O f rx ∧
    Cameras O F tags id

def Last {Z : RatSlot} (α : Y.Act ⥤ Z.Act) {f} (e : Trailer Z f)
    (rx : Carry X) : (n : ℕ) → (E : Edge B X Y n) → (tags : ℕ → Tags E.S) → Prop
  | 0 => fun E T => Credits e rx (post α E) (fun m => postTags α (T m))
  | _+1 => fun _ _ => True

end

/-! ## Aperture menu and payout -/

section
/-- A row of tags for each trial size N (not depending on aperture). -/
structure Row (G W : Type) where
  J : Type
  [finite : Fintype J]
  lots : Lots G W J

attribute [instance] Row.finite

/-- Aperture sample. -/
structure Shot (r : ℕ → Row G W) (B : Grid) (X Y : RatSlot) (n : ℕ) where
  E : Edge B X Y n
  b : Bow X.Act
  tap (N : ℕ) : (r N).J → (E.S ⟶ E.S)
  packs (N : ℕ) (V : X.Act) : Pack (E.S.obj V) (r N).J

variable {r : ℕ → Row G W} {B : Grid} {X Y : RatSlot} {n : ℕ}

def Shot.tags (s : Shot r B X Y n) (N : ℕ) : Tags s.E.S where
  Tag := (r N).J
  tap := s.tap N

structure Menu (G W : Type) (B : Grid) (X Y : RatSlot) (n : ℕ) where
  r : ℕ → Row G W
  z : Zoom
  shot : ℕ → Shot r B X Y n
  deg : ℕ

/-- Polynomial pay at one booked weight for a pair of readings. -/
structure Tips (M : Menu G W B X Y n)
    (x : W → X.Act → ℝ) (y : W → Y.Act → ℝ) (w : W) : Prop where
  bow (V) : M.z.tipped M.deg (fun i => x w ((M.shot i).b.T.obj V)) (x w V)
  tags (V N j) : M.z.tipped M.deg (fun i => y w (((M.shot i).packs N V).obj j))
    ((M.r N).lots.share j * x ((M.r N).lots.avg j w) V)

structure Stable (M : Menu G W B X Y n)
    (t : Climate G W) (l : G → ℝ) (V U : Set G) : Prop where
  tap (i N A j) :
    ((M.shot i).packs N A).proj j ≫ ((M.shot i).packs N A).incl j =
      ((M.shot i).tap N j).app A
  fits (N) : Lots.Fits t U (M.r N).lots
  sharp (δ : ℝ) (hp : 0 < δ) : ∀ᶠ N in atTop, Lots.Sharp l V N δ (M.r N).lots

end

/-! ## Numerical scenario for replay -/

section
/-- Qualification needed at the last slot for replay obstruction. -/
abbrev License := ∀ (Y : RatSlot) (f : ℝ), Partner Y f → Prop

def Obstructs (p : License) : Prop :=
  ∀ (R : Route) (s : Show R) (P : Partner (R.X 0) R.f)
    (h : Colors (R.X 0)) (c C : ℝ), p _ _ P →
    Signals s → Program s C → Finale s P h c C → False

def stage (α : ∀ i, (H i).Act ⥤ (C i).Act) (r : Orbit.Reading W (Query C)) (i : Bool) :
    W → (H i).Act → ℝ :=
  fun w V => r w ⟨i,(α i).obj V⟩

def entrants (α : ∀ i, (H i).Act ⥤ (C i).Act) (S : Orbit.Screen W (Query C))
    (K : Set W) (i : Bool) :
    Set ((H i).Act → ℝ) :=
  {F | ∃ r ∈ S.span, ∃ w ∈ K, stage α r i w = F}

structure Pitch (p : License) (t : Climate G W) (l : G → ℝ) where
  C : Bool → RatSlot
  S : Orbit.Screen W (Query C)
  economy : Economy S
  w₀ : W
  last (i : Bool) (h : i = true) (f : ℝ) (hf : Floor f) : Trailer (C i) f
  license (i e f hf) : p _ _ (last i e f hf).P
  color (i e f hf) : Colorful S (last i e f hf)

  B : Grid
  H : Bool → RatSlot
  fee (i) : ℕ → Fare (H i)
  α (i) : (H i).Act ⥤ (C i).Act
  exact (i) : TriCat.Exact (α i)
  gap (i n) : ((H i).P (B.gap n)).Display ((C i).P (B.gap n)) (α i)
  strong (i) : Strong (α i)
  lens (i) : LensLaw B (H i)
  lensLast (i) : LensLaw B (C i)

  tangent : Tangents t S α

  K : Set W
  booked : t.Booked w₀ K
  V : Set G
  room : V ∈ 𝓝 1
  cost : ℝ
  large : 16 ≤ cost
  order (i : Bool) (n : ℕ) (hn : n < dawn B) (k : ℕ) (hk : 0 < k)
      (ε : ℝ) (hp : 0 < ε) (hε : ε ≤ 1) (f : ℝ) (hf : Floor f) (U : Set G) (hu : U ∈ 𝓝 1) :
    let j := !i
    ∃ M : Menu G W B (H i) (H j) n,
      Stable M t l V U ∧
      (∀ σ w, w ∈ K → Tips M (stage α (S.pin σ) i) (stage α (S.pin σ) j) w) ∧
      ∀ a, let s := M.shot a
        Regular (fee i (n+1)) (fee j n) s.E cost ε ∧
        Ready (fee i (n+1)) (fee j n) s.E s.b cost ε ∧
        Sparks (entrants α S K i) s.b cost ε k ∧
        ∀ e, Last (α j) (last j e f hf) (fee i (n+1)).carry n s.E s.tags

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
