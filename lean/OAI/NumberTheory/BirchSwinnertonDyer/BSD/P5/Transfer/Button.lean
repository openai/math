module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Tone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LaunchInk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over

/-!
# Template buttons

Carry an atomic operation for every admitted coefficient, compatible
with forward Betti at the infinite place. Pass to template coefficients
and in particular the Gaussian regular representation. Its matrix
entries supply scalar operations on LA and Y together.

* Tinge of Betti matrix units also on spots.
* Two kinds of button: fixed (diagonal) or turning (two colours).
* Construct the corresponding atoms of Prism.
* Splitting on spots ⇒ splitting on the port.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer

open P4 OpenPort Invariant _root_.CategoryTheory CategoryTheory BSD.Bound Depth P3.Vol Log

variable {I : Type} {C : Context} {d : Port} {x y : Braid C}

lemma Sweet.pm_spot {f : x.pool.wide ⟶ y.pool.wide}
    (h : Sweet d f) (hf : f.Over (block C)) (v : places d) :
    PMInk C (x.pool.LA v.val) (y.pool.LA v.val) (h.linker.spot v) :=
  PMInk.staticMap (Ink.litMap (local_over v.val C x.over_frame y.over_frame h.lifts hf))

lemma Braid.tinge_col (x : Braid C) (d : Port) (A : Coeff) (i : A.ι) :
    Tinge ((x.cards A d).col i) :=
  ⟨((x.copy d A).cs i).pm_spot ((Ribbon.bettiCol_over x.valid A i).mono x.axes), x.pm_col d A i⟩

lemma Braid.tinge_row (x : Braid C) (d : Port) (A : Coeff) (i : A.ι) :
    Tinge ((x.cards A d).row i) :=
  ⟨((x.copy d A).rs i).pm_spot ((Ribbon.bettiRow_over x.valid A i).mono x.axes), x.pm_row d A i⟩

abbrev signPair : Shape := .fin 2

def swapPair : Matrix signPair signPair ℤ :=
  !![0, 1; 1, 0]

lemma swap_sq : swapPair * swapPair = 1 := by
  change !![(0 : ℤ), 1; 1, 0] * !![0, 1; 1, 0] = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Regular representation of the binary Gaussian quotient. -/
abbrev regular : Coeff := .invol signPair swapPair swap_sq

def eye (χ : ℤˣ) : regular.ι :=
  if χ = 1 then (0 : Fin 2) else (1 : Fin 2)

lemma eye_signature (s χ : ℤˣ) :
    regular.signature s (eye χ) (eye 1) = if s = χ then 1 else 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or χ with rfl | rfl <;>
    simp [eye] <;> rfl

lemma lit_betti (d : Port) (A : Coeff) : Entry d.S (.template A) := by
  intro p hp
  exact A.kTrivial_template.goodAt (fun e =>
    hp ((Subtype.ext e : p = ⟨2, Nat.prime_two⟩).symm ▸ d.guarded.two_mem))

structure Button (d : Port) (x y : Braid C) where
  coeff {Y : Primary} (r : Entry d.S Y) : Linker d (x.prim Y).pool (y.prim Y).pool
  tint {Y : Primary} (r : Entry d.S Y) : Tinge (coeff r)
  square {Y : Primary} (r : Entry d.S Y) :
    (coeff r).spot (apex d) ≫ (y.curve Y).wet =
      (x.curve Y).wet ≫ (coeff (lit_betti d Y.obj)).spot (apex d)

@[reducible] def Braid.col (x : Braid C) {d : Port} (v : places d) (A : Coeff) (i : A.ι) :=
  ((x.cards A d).col i).spot v

@[reducible] def Braid.row (x : Braid C) {d : Port} (v : places d) (A : Coeff) (i : A.ι) :=
  ((x.cards A d).row i).spot v

namespace Braid
variable {v : places d} {A : Coeff}

lemma col_ext {Z} {f g : wetL (x.betti A).pool v.val ⟶ Z}
    (e : ∀ i, x.col v A i ≫ f = x.col v A i ≫ g) : f = g := by
  have k : ∑ i, x.row v A i ≫ x.col v A i = 𝟙 _ := (x.cards A d).complete v
  rw [← Category.id_comp f, ← Category.id_comp g, ← k]
  simp only [Preadditive.sum_comp, Category.assoc, e]

@[reassoc]
lemma col_row (x : Braid C) (v : places d) (A : Coeff) (i j : A.ι) :
    x.col v A i ≫ x.row v A j = if i = j then 𝟙 _ else 0 :=
  (x.cards A d).orth v i j

end Braid

namespace Button
variable (f : Button d x y)

attribute [reassoc] square

@[reducible] def tread (v : places d) (A : Coeff) :
    wetL (x.betti A).pool v.val ⟶ wetL (y.betti A).pool v.val :=
  (f.coeff (lit_betti d A)).spot v

@[reducible] def scalar (χ : ℤˣ) : Linker d x.bare.pool y.bare.pool :=
  ((x.cards regular d).col (eye 1)).comp
    ((f.coeff (lit_betti d regular)).comp ((y.cards regular d).row (eye χ)))

lemma pale (χ : ℤˣ) : Tinge (f.scalar χ) :=
  (x.tinge_col d regular _).comp ((f.tint _).comp (y.tinge_row d regular _))

/-- A fixed button acts diagonally under *every* template. -/
structure Diagonal : Prop where
  col (v : places d) (A : Coeff) (i : A.ι) :
    x.col v A i ≫ f.tread v A = (f.scalar 1).spot v ≫ y.col v A i

/-- A turning button splits under every template by colour. -/
structure Turning : Prop where
  split (v : places d) (A : Coeff) (i j : A.ι) :
    x.col v A i ≫ f.tread v A ≫ y.row v A j =
      ∑ χ, A.signature χ j i • (f.scalar χ).spot v

attribute [reassoc] Diagonal.col

variable {f} {Y : Primary}

namespace Diagonal
variable (h : f.Diagonal)

include h in
@[reassoc] lemma row (v : places d) (A : Coeff) (j : A.ι) :
    f.tread v A ≫ y.row v A j = x.row v A j ≫ (f.scalar 1).spot v := by
  apply Braid.col_ext
  intro i
  rw [h.col_assoc, Braid.col_row, Braid.col_row_assoc]
  split <;> simp

abbrev shade (Y : Primary) (_ : Unit) : Shades Y := 1

@[reducible] def prism (r : Entry d.S Y) : Prism Y (shade Y) d x y where
  coeff := f.coeff r
  tint := f.tint r
  scalar _ := f.scalar 1
  pale _ := f.pale 1
  square j := by
    simp only [shade, Fintype.sum_unique, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, _root_.ite_true]
    rw [Braid.factoring, Braid.factoring, f.square_assoc, Category.assoc]
    exact congrArg _ (h.row (apex d) Y.obj j)

end Diagonal

namespace Turning
variable (h : f.Turning)

include h in
lemma row (v : places d) (A : Coeff) (j : A.ι) :
    f.tread v A ≫ y.row v A j =
      ∑ i, x.row v A i ≫ ∑ χ, A.signature χ j i • (f.scalar χ).spot v := by
  apply Braid.col_ext
  intro k
  rw [h.split, Preadditive.comp_sum, Finset.sum_eq_single k]
  · rw [Braid.col_row_assoc, ite_eq_left rfl, Category.id_comp]
  · intro i _ e
    rw [Braid.col_row_assoc, ite_eq_right (Ne.symm e), Limits.zero_comp]
  · simp

@[reducible] def prism (r : Entry d.S Y) : Prism Y Y.obj.signature d x y where
  coeff := f.coeff r
  tint := f.tint r
  scalar := f.scalar
  pale := f.pale
  square j := by
    rw [Braid.factoring, f.square_assoc]
    change _ ≫ f.tread (apex d) Y.obj ≫ y.row (apex d) Y.obj j = _
    rw [h.row]
    simp only [Preadditive.comp_sum, Preadditive.comp_zsmul, Braid.factoring_assoc]

end Turning

variable {d : I → Port} {x y : I → Braid C} {f : ∀ i, Button (d i) (x i) (y i)}
  {n a b : I → ℝ} {η : ℝ}

def Glows (a b : I → ℝ) (η : ℝ) (f : ∀ i, Button (d i) (x i) (y i)) : Prop :=
  ∀ {Y : Primary} (r : ∀ i, Entry (d i).S Y), Lustre a b η (fun i => (f i).coeff (r i))

lemma Glows.pale (g : Glows a b η f) (ha : Lin (reach d) a)
    (hx : Firm d x) (hy : Firm d y) (χ : ℤˣ) :
    Lustre a b η (fun i => (f i).scalar χ) :=
  .pre (.fixed (hx.col regular (eye 1)))
    ((g (fun i => lit_betti (d i) regular)).post (.fixed (hy.row regular (eye χ))) ha)

lemma fixed (hx : Firm d x) (hy : Firm d y)
    (h : ∀ i, (f i).Diagonal)
    (g : Glows 0 0 0 f)
    (m : Mint n (fun i => ((f i).scalar 1).spot (base (d i))))
    (r : ∀ i, Entry (d i).S Y) :
    Static n (fun i => (h i).prism (r i)) :=
  ⟨g r, fun _ => g.pale (.const ..) hx hy 1, fun _ => m⟩

lemma tune (hx : Firm d x) (hy : Firm d y)
    (h : ∀ i, (f i).Turning)
    (g : Glows a b η f)
    (m : ∀ χ, Silver n a b (fun i => ((f i).scalar χ).spot (base (d i))))
    (r : ∀ i, Entry (d i).S Y) :
    Tone n a b η (fun i => (h i).prism (r i)) :=
  ⟨(m 1).lo, g r, g.pale (m 1).lo hx hy, m⟩

end Button

/-! ## Retractions -/

section
variable {P : Probe} [P.Saturated] {W : Lat P} {A B D : Ocean W}

lemma wetProj_ext {Z} {f g : wetY d A ⟶ Z}
    (e : ∀ v : places d, wetProj d A v ≫ f = wetProj d A v ≫ g) : f = g := by
  have k : ∑ v : places d, (PMCat.static _).map (litSec A _ _ (apex d).property v) ≫
      wetProj d A v = 𝟙 (wetY d A) := by
    rw [← (PMCat.static _).map_id, ← litSec_proj, Functor.map_sum]
    exact Finset.sum_congr rfl fun _ _ => (Functor.map_comp ..).symm
  rw [← Category.id_comp f, ← Category.id_comp g, ← k]
  simp only [Preadditive.sum_comp, Category.assoc, e]

def Retracts (s : Linker d A B) (r : Linker d B A) : Prop :=
  ∀ v, s.spot v ≫ r.spot v = 𝟙 _

lemma Retracts.port {s : Linker d A B} {r : Linker d B A}
    (h : Retracts s r) : s.port ≫ r.port = 𝟙 _ := by
  apply wetProj_ext
  intro v
  rw [← (s.comp r).nat, Category.comp_id]
  change (_ ≫ _) ≫ _ = _
  rw [h, Category.id_comp]

lemma Retracts.comp {s : Linker d A B} {r : Linker d B A}
    {s' : Linker d B D} {r' : Linker d D B}
    (h : Retracts s r) (k : Retracts s' r') :
    Retracts (s.comp s') (r'.comp r) := by
  intro v
  change (_ ≫ _) ≫ _ ≫ _ = _
  rw [Category.assoc, ← Category.assoc (s'.spot v), k, Category.id_comp, h]

end

variable {Y : Primary} {z : Braid C} {A A' B B' : Type} [Fintype A] [Fintype A']
  [Fintype B] [Fintype B'] {m : A → Shades Y} {m' : A' → Shades Y}
  {n : B → Shades Y} {n' : B' → Shades Y}

/-- Used on prisms with singleton palettes. -/
structure RollsBack (s : Prism Y m d x y) (r : Prism Y n d y x) : Prop where
  coeff : Retracts s.coeff r.coeff
  scalar (a b) : Retracts (s.scalar a) (r.scalar b)

lemma RollsBack.comp {s : Prism Y m d x y} {s' : Prism Y m' d y z}
    {r : Prism Y n d y x} {r' : Prism Y n' d z y}
    (h : RollsBack s r) (k : RollsBack s' r') :
    RollsBack (s.comp s') (r'.comp r) :=
  ⟨h.coeff.comp k.coeff, fun a b => (h.scalar a.1 b.2).comp (k.scalar a.2 b.1)⟩

lemma Button.rollback {s : Button d x y} {r : Button d y x}
    (a : s.Diagonal) (b : r.Diagonal)
    (k : ∀ {Y : Primary} (q : Entry d.S Y), Retracts (s.coeff q) (r.coeff q))
    (q : Entry d.S Y) :
    RollsBack (a.prism q) (b.prism q) := by
  refine ⟨k _, fun _ _ v => ?_⟩
  change (s.scalar 1).spot v ≫ y.col v regular (eye 1) ≫ r.tread v regular ≫ x.row v regular (eye 1) = _
  rw [← Category.assoc, ← a.col, Category.assoc, ← Category.assoc (s.tread v regular), k,
    Category.id_comp, Braid.col_row, ite_eq_left rfl]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
