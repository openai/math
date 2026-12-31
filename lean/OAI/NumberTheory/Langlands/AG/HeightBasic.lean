module

public import OAI.NumberTheory.Langlands.AG.Eval
public import OAI.NumberTheory.Langlands.AG.VDivBare
public import OAI.NumberTheory.Langlands.AG.SmoothDefs

/-!
# Vertical heights

Core definitions for Paper 4 geometry. Heights are real-valued assignments
on valuation points with generic point avoiding the special fiber.
The Verdant condition is a local min-of-orders presentation after rational
shift and scaling.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y Z : Space k}
variable {G : GD X} {H : GD Y} {I : GD Z}
variable {t : Parameter G} {u : Parameter H} {v : Parameter I}
variable {f : X ⟶ Y}

/-- Value-preserving extension. Field map included for convenience. -/
structure ValEnv.Ext (A B : ValEnv k) where
  r : A.R ⟶ B.R
  j : A.K ⟶ B.K
  comm (x) : B.ι (r x) = j (A.ι x)
  val {x} : x ≠ 0 → B.val (j x) = A.val x

def Parameter.over (t : Parameter G) (f : Y ⟶ X) : Parameter (GD.discrete Y) where
  val y := t.val (f.app y)
  map φ y := by rw [t.map, f.naturality]
  inv e := congrArg (fun y => t.val (f.app y)) (e.src.symm.trans e.tgt)

lemma Parameter.over_away (t : Parameter G) (f : Y ⟶ X) :
    (t.over f).Away t f := fun _ _ h => h

/-- Raw height. No equivariance required here or in `Verdant`. -/
abbrev VHeight (t : Parameter G) :=
  ∀ (A : ValEnv k), {x : X A.R // t.val x ≠ 0} → ℝ

namespace VHeight

def pull (a : t.Away u f) : VHeight u →ₗ[ℝ] VHeight t where
  toFun h A x := h A ⟨f.app x.1, a.ne A x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev over (h : VHeight t) (f : Y ⟶ X) : VHeight (t.over f) :=
  pull (t.over_away f) h

def scalar (t : Parameter G) : VHeight t := fun A x => A.val (A.ι (t.val x.1))

/-- Value-preserving base change compatibility, and zero away from the
special fiber. -/
structure Regular (h : VHeight t) : Prop where
  ext {A B : ValEnv k} (e : A.Ext B) (x : X A.R) (hx hx') :
    h A ⟨x, hx⟩ = h B ⟨X.map e.r x, hx'⟩
  unit {A : ValEnv k} (x : X A.R) (hx) : IsUnit (t.val x) → h A ⟨x, hx⟩ = 0

/-- Minimum order equals the given finite number, treating zero as having
infinite order. -/
def MinVal (A : ValEnv k) {ι : Type} (g : ι → A.R) (z : ℝ) : Prop :=
  (∀ i, g i ≠ 0 → z ≤ A.val (A.ι (g i))) ∧
  ∃ i, g i ≠ 0 ∧ z = A.val (A.ι (g i))

/-- Presented by a list of functions. -/
def ByList (h : VHeight t) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (s : ι → (QC.unit X).Sec),
    ∀ A x hx, MinVal A (fun i => (s i).eval x) (h A ⟨x, hx⟩)

/-- After clearing denominators and shifting by order of parameter. -/
def Listed (h : VHeight t) : Prop :=
  ∃ n m : ℕ, 0 < n ∧ ByList (n • h + m • scalar t)

/-- Étale locally listed. -/
structure Verdant (h : VHeight t) : Prop where
  regular : h.Regular
  loc (p : X.Pt) : ∃ (Y : Space k) (f : Y ⟶ X),
    Etale f ∧ p ∈ Set.range (ptMap f) ∧ Listed (h.over f)

/-- Evaluation of an integral vertical divisor. -/
def ofDiv (t : Parameter G) : VDiv t →+ VHeight t where
  toFun d A x := VDiv.eval A x.1 x.2 d
  map_zero' := by funext A x; exact map_zero (VDiv.eval A x.1 x.2)
  map_add' _ _ := by funext A x; exact map_add (VDiv.eval A x.1 x.2) ..

def ofDivR (t : Parameter G) : VDivR t →ₗ[ℝ] VHeight t where
  toFun d A x := VDivR.eval A x.1 x.2 d
  map_add' _ _ := by funext A x; exact map_add (VDivR.eval A x.1 x.2) ..
  map_smul' _ _ := by funext A x; exact map_smul (VDivR.eval A x.1 x.2) ..

/-- Represented by a (non-equivariant) rational vertical divisor. -/
def Represented (h : VHeight t) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ d, ofDiv t.bare d = n • h

lemma ofDivR_of (d : VDiv t) :
    ofDivR t (RealCoeff.of d) = ofDiv t d := by
  funext A x
  exact VDivR.eval_of A x.2 d

lemma ofDiv_scalar :
    ofDiv t (VDiv.scalar t) = scalar t := by
  funext A x
  exact VDiv.eval_scalar A x.2

lemma ofDivR_scalar :
    ofDivR t (VDivR.scalar t) = scalar t := by
  funext A x
  exact VDivR.eval_scalar A x.2

lemma ofDiv_pull (a : GD.Map G H f) (b : t.Away u f) (d : VDiv u) :
    ofDiv t (VDiv.pull a b d) = pull b (ofDiv u d) := by
  funext A x
  exact VDiv.eval_pull A x.2 ..

lemma ofDivR_pull (a : GD.Map G H f) (b : t.Away u f) (d : VDivR u) :
    ofDivR t (VDivR.pull a b d) = pull b (ofDivR u d) := by
  funext A x
  exact VDivR.eval_pull A x.2 ..

lemma ofDiv_barePull (b : t.Away u f) (d : VDiv u) :
    ofDiv t.bare (VDiv.barePull b d) = pull b (ofDiv u d) :=
  ofDiv_pull _ _ _

lemma ofDivR_barePull (b : t.Away u f) (d : VDivR u) :
    ofDivR t.bare (VDivR.barePull b d) = pull b (ofDivR u d) :=
  ofDivR_pull _ _ _

lemma ofDiv_bare (d : VDiv t) :
    ofDiv t.bare (VDiv.bare d) = ofDiv t d :=
  ofDiv_barePull _ _

lemma ofDivR_bare (d : VDivR t) :
    ofDivR t.bare (VDivR.bare d) = ofDivR t d :=
  ofDivR_barePull _ _

lemma represented_ofDiv (d : VDiv t) : Represented (ofDiv t d) :=
  ⟨1, Nat.one_pos, VDiv.bare d, (ofDiv_bare d).trans (one_smul ℕ _).symm⟩

lemma represented_ofDivR {d : VDivR t} (hd : RealCoeff.Rational d) :
    Represented (ofDivR t d) := by
  obtain ⟨n, hn, e, he⟩ := hd
  refine ⟨n, hn, VDiv.bare e, (ofDiv_bare e).trans ?_⟩
  rw [← ofDivR_of, ← he, map_nsmul]

lemma Represented.pull {h : VHeight u} (hh : h.Represented) (a : t.Away u f) :
    Represented (pull a h) := by
  obtain ⟨n, hn, d, he⟩ := hh
  let b : t.Away u.bare f := a
  exact ⟨n, hn, _, (ofDiv_barePull b d).trans
    ((congrArg (VHeight.pull b) he).trans (map_nsmul (VHeight.pull a) n h))⟩

lemma pull_comp {g : Y ⟶ Z} (a : t.Away u f) (b : u.Away v g) (h : VHeight v) :
    pull (a.comp b) h = pull a (pull b h) := rfl

lemma pull_inf (a : t.Away u f) (h h' : VHeight u) :
    pull a (h ⊓ h') = pull a h ⊓ pull a h' := rfl

lemma regular_zero : Regular (0 : VHeight t) := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

lemma Regular.all₂ {h h' : VHeight t} (a : Regular h) (b : Regular h')
    (g : ℝ → ℝ → ℝ) (hg : g 0 0 = 0) :
    Regular (t := t) fun A x => g (h A x) (h' A x) where
  ext e x hx hx' := congr (congrArg g (a.ext e x hx hx')) (b.ext e x hx hx')
  unit _ _ h := by rw [a.unit _ _ h, b.unit _ _ h, hg]

lemma Regular.add {h h' : VHeight t} (a : Regular h) (b : Regular h') :
    Regular (h + h') := a.all₂ b (· + ·) (add_zero _)

lemma Regular.inf {h h' : VHeight t} (a : Regular h) (b : Regular h') :
    Regular (h ⊓ h') := a.all₂ b (· ⊓ ·) (inf_idem _)

lemma Regular.smul {h : VHeight t} (a : Regular h) (s : ℝ) :
    Regular (s • h) := a.all₂ a (fun r _ => s • r) (smul_zero _)

lemma Regular.map {h : VHeight t} (a : Regular h)
    {A B : ValEnv k} (e : A.Ext B) {x y} (he : X.map e.r x = y) (hx hy) :
    h A ⟨x, hx⟩ = h B ⟨y, hy⟩ := by subst y; exact a.ext e x hx hy

lemma Regular.pull {h : VHeight u} (b : h.Regular) (a : t.Away u f) :
    Regular (pull a h) where
  ext e x _ _ := b.map e (f.naturality _ x).symm _ _
  unit x _ hx := b.unit _ _ (a x hx)

end VHeight

end OAI.NumberTheory.Langlands.AG
