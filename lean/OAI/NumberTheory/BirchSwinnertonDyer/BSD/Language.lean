module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VI
public import Mathlib.Data.Matrix.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Linear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Beat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Aug
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cone

/-! # VI: the initial object and suspension -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate.VI

variable {R S : Type} [CommRing R] [CommRing S] {a b : VI R}

def empty : (⟨0⟩ : VI R) ⟶ a :=
  ⟨0, 0, by ext i j; exact Fin.elim0 i⟩

instance : Subsingleton ((⟨0⟩ : VI R) ⟶ a) :=
  ⟨fun _ _ => Hom.ext (Matrix.ext fun _ j => Fin.elim0 j)⟩

section Mat

variable (s : ℕ) {m n p : ℕ}

def plusMat (A : Matrix (Fin m) (Fin n) R) : Matrix (Fin (s+m)) (Fin (s+n)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 0 0 A)

lemma plusMat_one : plusMat s (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [plusMat, Matrix.reindex_apply, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

lemma plusMat_mul (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    plusMat s (A * B) = plusMat s A * plusMat s B := by
  simp only [plusMat, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.one_mul]

lemma plusMat_bc (A : Matrix (Fin m) (Fin n) R) (f : R →+* S) :
    (plusMat s A).map f = plusMat s (A.map f) := by
  unfold plusMat
  change Matrix.reindex _ _ ((Matrix.fromBlocks 1 0 0 A).map f) = _
  rw [Matrix.fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]

end Mat

/-- Suspension, prepending `s` new coordinates. -/
@[instance_reducible] def plus (s : ℕ) : VI R ⥤ VI R where
  obj a := ⟨s + a.rank⟩
  map g := ⟨plusMat s g.mat, by
    obtain ⟨n, hn⟩ := g.split
    exact ⟨plusMat s n, (plusMat_mul ..).symm.trans (by rw [hn, plusMat_one])⟩⟩
  map_id _ := Hom.ext (plusMat_one _)
  map_comp _ _ := Hom.ext (plusMat_mul ..)

lemma bc_plus (f : R →+* S) (s : ℕ) (g : a ⟶ b) :
    (bc f).map ((plus s).map g) = (plus s).map ((bc f).map g) :=
  Hom.ext (plusMat_bc ..)

end BSD.Plate.VI

/-!
# Rational VI matrix language
-/

namespace BSD.P6.PathMark.Crown

open Plate Paint

/-- A free presheaf on VI. We allow an arbitrary encoding of indices for
ease of use at the chain level. -/
structure Fan (F : Type) [CommRing F] where
  Cell : Type
  width : Cell → VI F
  Idx : VI F → Type
  repr : ∀ a, Idx a ≃ (Σ c, a ⟶ width c)

variable {F : Type} [CommRing F] {a b c : VI F}

namespace Fan

@[instance_reducible] def of {α : Type} (w : α → VI F) : Fan F :=
  ⟨α, w, fun _ => _, fun _ => Equiv.refl _⟩

abbrev Val (P : Fan F) (a : VI F) := Free (P.Idx a)

variable (P : Fan F)

abbrev Idx.cell {P : Fan F} (i : P.Idx a) : P.Cell := (P.repr a i).1

abbrev Idx.mat {P : Fan F} (i : P.Idx a) : a ⟶ P.width i.cell := (P.repr a i).2

abbrev mkIdx (t : P.Cell) (f : a ⟶ P.width t) : P.Idx a :=
  (P.repr a).symm ⟨t, f⟩

@[simp] lemma mkIdx_self (i : P.Idx a) : P.mkIdx i.cell i.mat = i :=
  (P.repr a).symm_apply_apply _

@[simp] lemma repr_mkIdx (t) (f : a ⟶ P.width t) :
    P.repr a (P.mkIdx t f) = ⟨t, f⟩ :=
  (P.repr a).apply_symm_apply _

@[simp] lemma cell_mkIdx (t) (f : a ⟶ P.width t) : (P.mkIdx t f).cell = t :=
  congrArg Sigma.fst (P.repr_mkIdx ..)

lemma apply_mkIdx {α : Sort*} (g : (i : P.Cell) → (a ⟶ P.width i) → α)
    (t) (f : a ⟶ P.width t) :
    g (P.mkIdx t f).cell (P.mkIdx t f).mat = g t f :=
  congrArg (fun p => g p.1 p.2) (P.repr_mkIdx ..)

def pre (f : a ⟶ b) (i : P.Idx b) := P.mkIdx i.cell (f ≫ i.mat)

@[simp] lemma pre_mkIdx (f : a ⟶ b) (t) (g : b ⟶ P.width t) :
    P.pre f (P.mkIdx t g) = P.mkIdx t (f ≫ g) :=
  P.apply_mkIdx (fun t g => P.mkIdx t (f ≫ g)) ..

@[simp] lemma cell_pre (f : a ⟶ b) (i : P.Idx b) :
    (P.pre f i).cell = i.cell := P.cell_mkIdx ..

def pull (f : a ⟶ b) : P.Val b →ₗ[ℚ] P.Val a :=
  Free.map (P.pre f)

@[simp] lemma pull_dot (f : a ⟶ b) (i : P.Idx b) :
    P.pull f (dot i) = dot (P.pre f i) :=
  Free.map_dot ..

@[simp] lemma pull_id (x : P.Val a) : P.pull (𝟙 a) x = x := by
  induction x using Free.ind <;> simp [*, pre]

lemma pull_comp (f : a ⟶ b) (g : b ⟶ c) (x : P.Val c) :
    P.pull (f ≫ g) x = P.pull f (P.pull g x) := by
  induction x using Free.ind <;> simp [*]
  rw [pre, pre.eq_1 P g, pre_mkIdx, Category.assoc]

def one (t : P.Cell) : P.Val (P.width t) :=
  dot (P.mkIdx t (𝟙 _))

@[simp] lemma pull_one (t) (f : a ⟶ P.width t) :
    P.pull f (P.one t) = dot (P.mkIdx t f) := by
  simp [one]

lemma dot_eq (i : P.Idx a) :
    dot i = P.pull i.mat (P.one i.cell) := by simp

/-- Forget the matrices. -/
def bare : P.Val a →ₗ[ℚ] Free P.Cell :=
  Free.map Idx.cell

@[simp] lemma bare_dot (i : P.Idx a) :
    P.bare (dot i) = dot i.cell :=
  Free.map_dot ..

@[simp] lemma bare_one (t) : P.bare (P.one t) = dot t := by simp [one]

@[simp] lemma bare_pull (f : a ⟶ b) (x : P.Val b) :
    P.bare (P.pull f x) = P.bare x := by
  induction x using Free.ind <;> simp [*]

/-- Supported over a set of cells. -/
def On (H : P.Cell → Prop) (x : P.Val a) : Prop :=
  ∀ i, x i ≠ 0 → H i.cell

namespace On

variable {P} {H K : P.Cell → Prop} {x y : P.Val a}

lemma mono (h : P.On H x) (f : ∀ t, H t → K t) : P.On K x :=
  fun i hi => f _ (h i hi)

lemma zero : P.On H (0 : P.Val a) := by simp [On]

lemma add (h : P.On H x) (k : P.On H y) : P.On H (x+y) := by
  intro i hi
  by_cases hx : x i = 0
  · exact k i (by simpa [hx] using hi)
  · exact h i hx

lemma smul (h : P.On H x) (c : ℚ) : P.On H (c • x) :=
  fun i hi => h i fun he => hi (by simp [he])

lemma dot {i : P.Idx a} (h : H i.cell) : P.On H (dot i) := by
  classical
  intro j hj
  by_cases e : i = j
  · rwa [← e]
  · simp [Paint.dot, e] at hj

lemma one {t} (h : H t) : P.On H (P.one t) := dot (by simpa)

lemma ind (h : P.On H x) {p : P.Val a → Prop}
    (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (c : ℚ) x, p x → p (c • x))
    (atom : ∀ i : P.Idx a, H i.cell → p (Paint.dot i)) : p x :=
  Free.supportInd x zero add smul fun i hi => atom i (h i (Finsupp.mem_support_iff.mp hi))

lemma pull (h : P.On H x) (f : b ⟶ a) : P.On H (P.pull f x) := by
  apply h.ind
  · rw [map_zero]; exact zero
  · intro _ _ h₁ h₂; rw [map_add]; exact add h₁ h₂
  · intro _ _ h₁; rw [map_smul]; exact smul h₁ _
  · intro i hi; rw [pull_dot]; exact dot (by simpa)

end On
end Fan

/-- Operator (natural in the argument, shifted along a fixed functor `s`). -/
structure Operator (P Q : Fan F) (s : VI F ⥤ VI F) where
  app {a : VI F} : P.Val a →ₗ[ℚ] Q.Val (s.obj a)
  natural {a b : VI F} (f : a ⟶ b) (x) : app (P.pull f x) = Q.pull (s.map f) (app x)

abbrev unshifted : VI F ⥤ VI F where
  obj a := a
  map f := f

abbrev Op (P Q : Fan F) (s : VI F ⥤ VI F := unshifted) :=
  Operator P Q s

namespace Operator

variable {P Q : Fan F} {s : VI F ⥤ VI F} (f : Op P Q s)

lemma natural₀ (f : Op P Q) (g : a ⟶ b) (x) :
    f.app (P.pull g x) = Q.pull g (f.app x) :=
  f.natural ..

abbrev row (t : P.Cell) : Q.Val (s.obj (P.width t)) :=
  f.app (P.one t)

lemma app_dot (i : P.Idx a) :
    f.app (dot i) = Q.pull (s.map i.mat) (f.row i.cell) :=
  (congrArg f.app (P.dot_eq i)).trans (f.natural ..)

lemma bare_dot (i : P.Idx a) :
    Q.bare (f.app (dot i)) = Q.bare (f.row i.cell) := by
  rw [app_dot, Q.bare_pull]

lemma app_mkIdx (t : P.Cell) (g : a ⟶ P.width t) :
    f.app (dot (P.mkIdx t g)) = Q.pull (s.map g) (f.row t) := by
  rw [← P.pull_one, natural]

def ofRow (r : (t : P.Cell) → Q.Val (s.obj (P.width t))) : Op P Q s where
  app := Free.lift (fun i => Q.pull (s.map i.mat) (r i.cell))
  natural g x := by
    induction x using Free.ind with
    | atom i =>
      rw [P.pull_dot, Fan.pre, Free.lift_dot, Free.lift_dot, ← Q.pull_comp, ← s.map_comp]
      exact P.apply_mkIdx (fun t h => Q.pull (s.map h) (r t)) ..
    | _ => simp [*]

@[simp] lemma ofRow_row (r : (t : P.Cell) → Q.Val (s.obj (P.width t))) (t) :
    (ofRow r).row t = r t := by
  dsimp [row, Fan.one, ofRow]
  rw [Free.lift_dot]
  refine (P.apply_mkIdx (fun t g => Q.pull (s.map g) (r t)) ..).trans ?_
  rw [s.map_id, Q.pull_id]

lemma on {H : P.Cell → Prop} {K : Q.Cell → Prop} {x : P.Val a}
    (hx : P.On H x) (h : ∀ t, H t → Q.On K (f.row t)) :
    Q.On K (f.app x) := by
  apply hx.ind
  · rw [map_zero]; exact .zero
  · intro _ _ h₁ h₂; rw [map_add]; exact h₁.add h₂
  · intro _ _ h₁; rw [map_smul]; exact h₁.smul _
  · intro i hi; rw [app_dot]; exact (h _ hi).pull _

end Operator

structure Draft (F : Type) [CommRing F] extends Fan F where
  deg : Cell → ℤ
  δ : Op toFan toFan
  square {a : VI F} (x : toFan.Val a) : δ.app (δ.app x) = 0
  deg_δ t : toFan.On (fun i => deg i = deg t - 1) (δ.row t)

end BSD.P6.PathMark.Crown


open scoped Classical

namespace BSD.P6.PathMark

namespace Beat

variable {m : ℤ} (B : Beat m)

/-- Reuse the star label, at the unit cell. -/
def low (x : B.X) := if x = B.star then (0 : ℤ) else B.wt x

def head (x y z : B.X) : ℚ :=
  if z = B.star then (if x = y then 1 else 0) else B.q x y z

def sign (x : B.X) : ℚ := if x = B.star then -1 else 1

end Beat

namespace Crown

open Plate
variable {R : Type} [CommRing R] {T : Dia (VI R)} {d : ℤ}

/-- Corner attaching map, in rank zero, since there's only one matrix. -/
@[instance_reducible] def corner (z : T.Intro (-d)) :
    (Dia.of ⟨0⟩).raise d ⟶ᵈ T :=
  .quick₀ (fun _ => z.word.map fun i => ⟨i, VI.empty⟩)
    (fun _ => z.word_deg.map fun i h => show 0 + d = T.deg i + 0 by rw [h]; omega)
    (by
      rw [Dia.δ_raise, show (Dia.of _).δ = 0 from rfl, smul_zero, DMat.zero_seq]
      funext _
      rw [DMat.seq_apply, Word.bind_map]
      have l {a b : VI R} (g : a ⟶ b) : VI.empty ≫ g = VI.empty := Subsingleton.elim _ _
      simp only [l]
      exact (congrArg (fun w => w.map fun i =>
        (⟨i, VI.empty⟩ : Σ i, (⟨0⟩ : VI R) ⟶ T.X i)) z.word_closed).symm)

def coeff {D E : Dia (VI R)} {k : ℤ} (f : D.Hom E k) (i : D.I) (j : E.I) : ℚ :=
  (f.mat i).run (fun p => if p.1 = j then 1 else 0)

/-- Label in the double cone, with star put on the top cell.
Concrete sum convention. -/
def badge {α β : Type} {m : ℤ} (B : Beat m) (crit : B.X → β) (x : B.X) :
    (Unit ⊕ α) ⊕ β :=
  if x = B.star then .inl (.inl ()) else .inr (crit x)

/-- All coefficients integral; as in spreading chains, certain normalizations
of the critical entries and the augmentation are by powers of a single scalar
`M`. `crit` uses the *star* for the unit label. -/
structure Certificate (r : ℕ) (m : ℤ) {T : Dia (VI R)} {d : ℤ}
    (t : T.Coda 0) (z : T.Intro (-d)) where
  B : Beat m
  M : ℤ
  M_ne_zero : M ≠ 0
  D : Dia (VI R)
  rank i : (D.X i).rank ≤ r
  slope i : 2 * (r : ℤ) ≤ D.deg i + 2 * (D.X i).rank
  width i : D.deg i ≤ 2*m - 1
  crit : B.X → D.I
  deg_crit x : D.deg (crit x) = 2 * B.low x
  rank_crit x : ((D.X (crit x)).rank : ℤ) = r - B.low x
  injective_crit : Function.Injective crit
  range_crit i : D.deg i + 2 * (D.X i).rank = 2 * r → ∃ x, crit x = i
  coda : D.Coda 0
  val : coda.val (crit B.star) = 1
  f : (corner z).cone ⟶ᵈ D
  fetch : coda.fetch ((corner z).ι ≫ᵈ f) = M ^ m.toNat • t
  L y : (f.cone.map (VI.plus (B.wt y).toNat)).Hom D (2 * B.wt y)
  entry x y w : B.wt x = B.wt y + B.low w →
    coeff (L y) (badge B crit x) (crit w) =
      (M : ℚ) ^ (B.wt y).toNat * B.sign x * B.head x y w

end Crown

end BSD.P6.PathMark

/-!
# Rational VI endpoint

In contrast to the certificate, we allow large diagrams (and a "zone"
of interest in such a diagram) and don't clear denominators here. We
work over the function field.
-/

namespace BSD.P6.PathMark.Crown

open Plate Paint

structure Request (F : Type) [CommRing F] (r : ℕ) (m : ℤ) where
  T : Draft F
  rank i : (T.width i).rank = r
  degrees i : 0 ≤ T.deg i ∧ T.deg i ≤ 2*m - 2
  t : T.Cell → ℚ
  deg_t i : t i ≠ 0 → T.deg i = 0
  closed_t i : Free.lift t (T.bare (T.δ.row i)) = 0
  z : T.Val ⟨0⟩
  deg_z : T.On (fun i => T.deg i = 2*m - 2) z
  closed_z : T.δ.app z = 0

variable {F : Type} [CommRing F] {r : ℕ} {m : ℤ}

/-- The critical diagram over the function field. -/
structure Cargo (u : Request F r m) where
  B : Beat m
  C : Draft F
  zone : C.Cell → Prop
  zone_δ i : zone i → C.On zone (C.δ.row i)
  rank i : zone i → (C.width i).rank ≤ r
  slope i : zone i → 2 * (r : ℤ) ≤ C.deg i + 2 * (C.width i).rank
  width i : zone i → C.deg i ≤ 2*m - 1
  crit : B.X → C.Cell
  zone_crit x : zone (crit x)
  deg_crit x : C.deg (crit x) = 2 * B.low x
  rank_crit x : ((C.width (crit x)).rank : ℤ) = r - B.low x
  injective_crit : Function.Injective crit
  range_crit i : zone i → C.deg i + 2 * (C.width i).rank = 2 * r → ∃ x, crit x = i
  coda i : zone i → C.bare (C.δ.row i) (crit B.star) = 0
  f : Op u.T.toFan C.toFan
  deg_f i : C.On (fun j => zone j ∧ C.deg j = u.T.deg i) (f.row i)
  chain_f i : C.δ.app (f.row i) = f.app (u.T.δ.row i)
  fetch i : C.bare (f.row i) (crit B.star) = u.t i
  h : C.Val ⟨0⟩
  deg_h : C.On (fun i => zone i ∧ C.deg i = 2*m - 1) h
  δ_h : C.δ.app h = f.app u.z
  L y : Op C.toFan C.toFan (VI.plus (B.wt y).toNat)
  deg_L y i : zone i →
    C.On (fun j => zone j ∧ C.deg j = C.deg i - 2 * B.wt y) ((L y).row i)
  chain_L y i : zone i → C.δ.app ((L y).row i) = (L y).app (C.δ.row i)
  L_f y i : (L y).app (f.row i) = 0
  k y : C.Val ((VI.plus (B.wt y).toNat).obj ⟨0⟩)
  deg_k y : C.On (fun i => zone i ∧ C.deg i = 2*m - 2 * B.wt y) (k y)
  δ_k y : C.δ.app (k y) = (L y).app h
  entry x y w : x ≠ B.star → B.wt x = B.wt y + B.low w →
    C.bare ((L y).row (crit x)) (crit w) = B.head x y w
  entry_k y w : m = B.wt y + B.low w →
    C.bare (k y) (crit w) = - B.head B.star y w

def Filled (F : Type) [CommRing F] (r : ℕ) (m : ℤ) : Prop :=
  ∀ u : Request F r m, Nonempty (Cargo u)

end BSD.P6.PathMark.Crown

end OAI.NumberTheory.BirchSwinnertonDyer
