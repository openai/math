module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Site
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Analysis.SpecialFunctions.Exp


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Volumes

open CategoryTheory Limits Laurent
open scoped ENNReal

open Filter Topology Opposite

/-- The category of reduced sheaves (as in `Laurent.Alphabet`).
A presentation up to equivalence; convenient for strict constructions
in our own presentation. -/
structure Display (S : TestSite) where
  Δ : Type 1
  [cat : LargeCategory Δ]
  [ab : Abelian Δ]
  limits : HasLimits Δ
  colimits : HasColimits Δ
  F : Δ ⥤ S.Sh
  full : F.Full
  faithful : F.Faithful
  reduced (X) : S.Reduced (F.obj X)
  onto (G) : S.Reduced G → ∃ X, Nonempty (F.obj X ≅ G)
  lim : PreservesLimits F
  colim : PreservesColimits F
  entropy_zero (X) : S.entropy (F.obj X) = 0 ↔ IsZero X
  entropy_iso {X Y} (e : X ≅ Y) : S.entropy (F.obj X) = S.entropy (F.obj Y)
  entropy_exact (E : ShortComplex Δ) (h : E.ShortExact) :
    S.entropy (F.obj E.X₂) = S.entropy (F.obj E.X₁) + S.entropy (F.obj E.X₃)

attribute [instance] Display.cat Display.ab

variable {S : TestSite} {D : Display S}
variable {X Y Z : D.Δ} {U V : S.T}

/-! ### Gauges -/

abbrev Sec (X : D.Δ) (U : S.T) := (D.F.obj X).obj.obj (op U)

abbrev act (f : X ⟶ Y) (x : Sec X U) : Sec Y U :=
  (D.F.map f).hom.app (op U) x

abbrev res (a : V ⟶ U) (x : Sec X U) : Sec X V :=
  (D.F.obj X).obj.map a.op x

/-- Predicates on sections, ordered pointwise. -/
abbrev Test (X : D.Δ) := ∀ U, Sec X U → Prop

def whole (X : D.Δ) : Test X := fun _ _ => True
def point (X : D.Δ) : Test X := fun _ x => x = 0

def locally (A : Test X) : Test X :=
  fun U x => ∃ s ∈ S.J U, ∀ V (a : V ⟶ U), s a → A V (res a x)

def union {I : Type} (A : I → Test X) : Test X :=
  locally (fun U x => ∃ i, A i U x)

def neg (A : Test X) : Test X := fun U x => A U (-x)

def plus (A B : Test X) : Test X :=
  locally (fun U z => ∃ x y, A U x ∧ B U y ∧ x + y = z)

def push (f : X ⟶ Y) (A : Test X) : Test Y :=
  locally (fun U y => ∃ x, A U x ∧ act f x = y)

def pull (f : X ⟶ Y) (B : Test Y) : Test X :=
  fun U x => B U (act f x)

/-- Valid pointed subset. -/
structure Valid (A : Test X) : Prop where
  zero (U : S.T) : A U 0
  restrict {U V : S.T} (a : V ⟶ U) (x : Sec X U) : A U x → A V (res a x)
  locality : locally A ≤ A

def cost (x : Sec X U) (A : Test X) : ℝ≥0∞ :=
  S.cost (fun a => A _ (res a x))

def cap (A B : Test X) : ℝ≥0∞ :=
  ⨆ U, ⨆ x : Sec X U, ⨆ (_ : A U x), cost x B

abbrev Balls (X : D.Δ) := ℝ → Test X

structure Gauge (B : Balls X) : Prop where
  part (r) : Valid (B r)
  nonpos (r) : r ≤ 0 → B r = point X
  negative (r) : neg (B r) = B r
  add (r s) : 0 ≤ r → 0 ≤ s → plus (B r) (B s) ≤ B (r+s)
  exhaust : union B = whole X
  sep {U : S.T} (x : Sec X U) : (∀ r > 0, B r U x) → x = 0
  complete {U : S.T} (x : ℕ → Sec X U) (r : ℕ → ℝ) :
    (∀ n, 0 ≤ r n) → Summable r → (∀ n, B (r n) U (x (n+1) - x n)) →
      ∃ y, ∀ n : ℕ, ∀ t > ∑' k, r (n+k), B t U (y - x n)

/-- Also satisfies the growth condition. -/
structure Good (B : Balls X) : Prop extends Gauge B where
  finite : ∀ t > 0, ∀ s > 0, cap (B t) (B s) ≠ ⊤
  growth : ∀ s > 0, ∀ ε > 0, ∀ᶠ t in atTop, cap (B t) (B s) ≤ ENNReal.ofReal (ε*t)

def LC (X : D.Δ) : Prop := ∃ B : Balls X, Good B

def closureTest (B : Balls X) (A : Test X) : Test X :=
  fun U x => ∀ r > 0, plus A (B r) U x

/-- Banach object. Extends Gauge by real-scalar multiplication
(with ball compatibility) and right-closed balls. -/
structure Ban (B : Balls X) (σ : ℝ →+* End X) : Prop extends Gauge B where
  scale (c : ℝ) (r) : B r ≤ pull (σ c) (B (‖c‖ * r))
  closed (r) {U : S.T} (x : Sec X U) : B r U x ↔ ∀ s > r, B s U x

def dimension (B : Balls X) : ℝ≥0∞ :=
  ⨅ b : ℝ, ⨅ (_ : 0 < b), cap (B 1) (B (Real.exp (-b))) / ENNReal.ofReal b

def FiniteBan (X : D.Δ) : Prop :=
  ∃ (B : Balls X) (σ : ℝ →+* End X), Ban B σ ∧ dimension B ≠ ⊤

/-! ### Log volume -/

def gain (B : Balls X) (v : Test X → EReal) (x : Sec X U) (offSet : Set ℝ) : EReal :=
  ⨅ s, ⨅ (_ : 0 < s), ⨅ (_ : s ∉ offSet), (cost x (B s) : EReal) + v (B s)

structure Volume (B : Balls X) (v : Test X → EReal) : Prop where
  ball : ∀ t > 0, v (B t) ≠ ⊥ ∧ v (B t) ≠ ⊤
  negative (A) : Valid A → v (neg A) = v A
  unions {I : Type} [Nonempty I] (A : I → Test X) :
    (∀ i, Valid (A i)) → v (union A) = ⨆ i, v (A i)
  positive (A) : Valid A →
    (v A ≠ ⊥ ↔ ∀ U (x : Sec X U), cost x A ≠ ⊤)
  padding (A T) : Valid A → Valid T → v T ≠ ⊥ →
    (cap A T : EReal) + v T ∈ Set.Icc (v A) (v (plus A (neg T)))
  off_countable {U : S.T} (x : Sec X U) (c : Set ℝ) :
    c.Countable → gain B v x ∅ = gain B v x c
  sup_gain (A) : Valid A →
    v A = ⨆ U, ⨆ x : Sec X U, ⨆ (_ : A U x), gain B v x ∅

structure Combines (f : X ⟶ Y) (g : Y ⟶ Z)
    (u : Test X → EReal) (v : Test Y → EReal) (w : Test Z → EReal) : Prop where
  fiber (A) : Valid A → v A ≤ w (push g A) + u (pull f A)
  sum (A T) : Valid A → Valid T → w (push g A) + u T ≤ v (plus A (push f T))

def translate (v : Test X → EReal) (a : ℝ) (A : Test X) : EReal := v A + a

/-- Abbreviate short exactness of a pair. -/
def SES {C : Type*} [Category* C] [Abelian C] {M N O : C}
    (f : M ⟶ N) (g : N ⟶ O) : Prop :=
  ∃ h : f ≫ g = 0, (ShortComplex.mk f g h).ShortExact

/-- Short exact in Δ on locally compact terms (thus short exact
on the underlying sheaves too). -/
def LCSES (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  LC X ∧ LC Y ∧ LC Z ∧ SES f g

def entropy (X : D.Δ) : ℝ≥0∞ := S.entropy (D.F.obj X)

/-- Results on volumes, determinants, Fubini and compatibility;
plus criteria used to interpret the determinant theorems.

`vol` chooses the origin (for each object). Defined everywhere for
convenience; specified only on LC objects and valid tests. Similarly
only `logDet` on isomorphisms and `defect` on short exact sequences,
of LC objects. -/
structure Haar (D : Display S) where
  vol {X : D.Δ} : Test X → EReal
  /-- Target origin minus transport of source origin. -/
  logDet {X Y : D.Δ} (f : X ⟶ Y) : ℝ
  /-- Middle origin minus combination of outer ones. -/
  defect {X Y Z : D.Δ} (f : X ⟶ Y) (g : Y ⟶ Z) : ℝ

  -- Haar theorem
  /-- The Haar volumes are precisely the translates of `vol`,
  when restricted to valid tests. This includes existence:
  in particular, `vol` is one. See also the next two fields. -/
  volumes {X : D.Δ} (B : Balls X) (h : Good B) (v) :
    Volume B v ↔ ∃ a, ∀ A, Valid A → v A = translate vol a A
  tendsto_zero {X : D.Δ} (B : Balls X) (h : Good B) (A) :
    Valid A → vol A ≠ ⊥ →
      Tendsto (fun t => cap (B t) A) (𝓝[>] 0) (𝓝 0)
  exhaustion {I : Type} [Preorder I] [Nonempty I]
      {X : D.Δ} (B : Balls X) (h : Good B) (r) (A : I → Test X) :
    (∀ i, Valid (A i)) → Monotone A → union A = whole X →
      Tendsto (fun i => cap (B r) (A i)) atTop (𝓝 0)

  -- Criteria
  lc_iso {X Y : D.Δ} (e : X ≅ Y) : LC X → LC Y
  lc_kernel {X Y : D.Δ} (f : X ⟶ Y) : LC X → LC Y → LC (kernel f)
  lc_coimage {X Y : D.Δ} (f : X ⟶ Y) : LC X → LC Y → LC (cokernel (kernel.ι f))
  lc_sum {X Y : D.Δ} : LC X → LC Y → LC (X ⊞ Y)
  closed_image {X Y : D.Δ} (f : X ⟶ Y) (B : Balls Y) (h : Good B) :
    closureTest B (push f (whole X)) = push f (whole X) ↔ LC (cokernel f)
  finite (X : D.Δ) :
    entropy X ≠ ⊤ ↔ LC X ∧ vol (point X) ≠ ⊥ ∧ vol (whole X) ≠ ⊤
  finite_iff_lc {X : D.Δ} (B : Balls X) (σ) (h : Ban B σ) :
    dimension B ≠ ⊤ ↔ LC X
  good_ban {X : D.Δ} (B : Balls X) (σ) (h : Ban B σ) : LC X → Good B

  -- Transport, zero normalization, Fubini
  transport {X Y : D.Δ} (f : X ⟶ Y) (i : IsIso f) (h : LC X) (A : Test X) :
    Valid A → vol (push f A) = vol A + logDet f
  normalized (X : D.Δ) : IsZero X → vol (whole X) = 0
  fubini {X Y Z : D.Δ} (f : X ⟶ Y) (g : Y ⟶ Z) (s : LCSES f g) (x y z : ℝ) :
    Combines f g (translate vol x) (translate vol y) (translate vol z) ↔
      y = x + z - defect f g

  -- Compatibility
  comp {X Y Z : D.Δ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    LC X → IsIso f → IsIso g → logDet (f ≫ g) = logDet f + logDet g
  unit_left {X Y Z : D.Δ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    LCSES f g → IsZero X → defect f g = -logDet g
  unit_right {X Y Z : D.Δ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    LCSES f g → IsZero Z → defect f g = logDet f
  natural {R T : ShortComplex D.Δ} (e : R ⟶ T) :
    LCSES R.f R.g → LCSES T.f T.g → IsIso e.τ₁ → IsIso e.τ₂ → IsIso e.τ₃ →
      defect T.f T.g - defect R.f R.g = logDet e.τ₂ - logDet e.τ₁ - logDet e.τ₃
  symmetry {X Y Z : D.Δ} (f : X ⟶ Y) (g : Y ⟶ Z) (j : Z ⟶ Y) (p : Y ⟶ X) :
    LCSES f g → LCSES j p → f ≫ p = 𝟙 X → j ≫ g = 𝟙 Z →
      defect f g = defect j p
  /-- Rebracketing on a three-grade flag (X, A, B from bottom up). -/
  assoc {X Y Z A V B : D.Δ}
      (i : X ⟶ Y) (j : Y ⟶ Z) (q : Y ⟶ A) (p : Z ⟶ V) (a : A ⟶ V) (b : V ⟶ B) :
    LCSES i q → LCSES j (p ≫ b) → LCSES (i ≫ j) p → LCSES a b →
    q ≫ a = j ≫ p →
      defect i q + defect j (p ≫ b) = defect (i ≫ j) p + defect a b
  /-- Calculate rows then columns or vice versa in a commutative
  three-by-three (`R T W` the short exact rows). -/
  grid {R T W : ShortComplex D.Δ} (i : R ⟶ T) (j : T ⟶ W) :
    LCSES R.f R.g → LCSES T.f T.g → LCSES W.f W.g →
    LCSES i.τ₁ j.τ₁ → LCSES i.τ₂ j.τ₂ → LCSES i.τ₃ j.τ₃ →
      defect T.f T.g - defect R.f R.g - defect W.f W.g =
        defect i.τ₂ j.τ₂ - defect i.τ₁ j.τ₁ - defect i.τ₃ j.τ₃

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Volumes
