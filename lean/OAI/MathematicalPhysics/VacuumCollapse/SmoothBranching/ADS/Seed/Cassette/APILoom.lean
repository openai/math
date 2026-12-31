module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.APIHierarchy
import Mathlib.Tactic.Module

/-!
# Tensorial transfer for angular equations

In using the Bondi–Sachs hierarchy we need several relations respected by
the equations: change of frame, evaluation of converging series, agreement
of low-order coefficients, evaluation in a smooth-function algebra. This
file gives one argument by naturality.

Suppose we relate some scalar fields in algebra `A` to some scalar
fields in algebra `B`. We need this relation to preserve the ring
operations. Taking an angular derivative should send related scalars
to related vectors (with an allowed change of frame throughout).
Under mild linearity assumptions the resulting relations on tensors
are automatically respected by all the differential polynomials.

See `AngRel` and the lemmas of that namespace.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace LoomFast

-- Reduce instance search in the nested-array lemmas.

attribute [scoped instance 1100] AddCommGroup.toAddCommMonoid

@[reducible] scoped instance (priority := 1100) {A : Type} [CommRing A] [Algebra ℝ A] :
    Module ℝ A := inferInstance

@[reducible] scoped instance (priority := 1101)
    {E : Type} [AddCommGroup E] [Module ℝ E] : Module ℝ (Row E) := inferInstance

@[reducible] scoped instance (priority := 1101)
    {E : Type} [AddCommGroup E] [Module ℝ E] : SMul ℝ E := inferInstance

end LoomFast

open scoped LoomFast

/-! ## Basic frame operations -/

section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {F : Type}
  {O : Two ℝ} {R : E → F → Prop} {x : Row E} {y : Row F}

/-- Rotated components. -/
def faceRow (O : Two ℝ) (x : Row E) : Row E :=
  fun i => O 0 i • x 0 + O 1 i • x 1

lemma rowsRel_iff : rowsRel O R x y ↔ ∀ i, R (faceRow O x i) (y i) := Iff.rfl

lemma faceRow_rd (x : Row E) : faceRow rd x = x := by
  funext i
  fin_cases i <;> simp [faceRow, rd]

lemma rowsRel_rd : rowsRel rd R x y ↔ ∀ i, R (x i) (y i) := by rw [rowsRel_iff, faceRow_rd]

lemma faceRow_mm (O P : Two ℝ) (x : Row E) :
    faceRow P (faceRow O x) = faceRow (mm O P) x := by
  funext i
  simp only [faceRow, mm, outer, innerR, dotR, sumD, flp]
  module

lemma faceRow_restore (hO : OrthB O) (x : Row E) :
    faceRow (flp O) (faceRow O x) = x := by
  rw [faceRow_mm, hO.2, faceRow_rd]

lemma faceRow_zero (O : Two ℝ) : faceRow O (0 : Row E) = 0 := by
  funext; simp [faceRow]

lemma faceRow_add (O : Two ℝ) (x y : Row E) :
    faceRow O (x + y) = faceRow O x + faceRow O y := by
  funext
  simp only [faceRow, Pi.add_apply, smul_add]
  exact add_add_add_comm ..

lemma faceRow_smul (O : Two ℝ) (s : ℝ) (x : Row E) :
    faceRow O (s • x) = s • faceRow O x := by
  funext
  simp only [faceRow, Pi.smul_apply]
  module

lemma faceRow_flp (O : Two ℝ) (x : Two E) (i j) :
    faceRow O (faceRow O (flp x) i) j = faceRow O (faceRow O x j) i := by
  simp only [faceRow, flp, Pi.add_apply, Pi.smul_apply]
  module

lemma faceRow_sumD (hO : OrthB O) (x : Two E) :
    sumD (rows (faceRow O) (faceRow O x)) = sumD x := by
  let y := faceRow O x
  change sumD (rows (faceRow O) y) = _
  conv_rhs => rw [← faceRow_restore hO x]
  change _ = sumD (faceRow (flp O) y)
  simp only [rows, faceRow, flp, Pi.add_apply, Pi.smul_apply, sumD]
  abel

lemma faceRow_diag (hO : OrthB O) (e : E) (i j) :
    faceRow O (faceRow O (fun m n => if m = n then e else 0) i) j =
      if i = j then e else 0 := by
  simp only [faceRow, Pi.add_apply, Pi.smul_apply, Fin.isValue, one_ne_zero, zero_ne_one,
    ↓reduceIte, smul_zero,
    add_zero, zero_add, smul_smul, ← add_smul]
  change mm (flp O) O j i • e = _
  rw [hO.1]
  by_cases h : i = j
  · simp [rd, h]
  · simp [rd, h, Ne.symm h]

lemma OrthB.rd_orth : OrthB rd := by
  constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    simp [mm, outer, innerR, dotR, sumD, flp, rd]

lemma rowsRel.flp {x : Two E} {y : Two F} (h : rowsRel O (rowsRel O R) x y) :
    rowsRel O (rowsRel O R) (flp x) (flp y) := by
  simp only [rowsRel_iff] at h ⊢
  intro i j; rw [faceRow_flp]; exact h j i

end

/-! ## Linear relations and closure -/

section

variable {E E' : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

structure IsLinRel (R : E → E' → Prop) : Prop where
  zero : R 0 0
  add ⦃x x' y y'⦄ : R x x' → R y y' → R (x+y) (x'+y')
  smul (s : ℝ) ⦃x x'⦄ : R x x' → R (s • x) (s • x')

namespace IsLinRel

variable {R : E → E' → Prop} (h : IsLinRel R) {O : Two ℝ}
include h

lemma neg {x x'} (hx : R x x') : R (-x) (-x') := by simpa using h.smul (-1) hx

lemma sub {x x' y y'} (hx : R x x') (hy : R y y') : R (x-y) (x'-y') :=
  sub_eq_add_neg x y ▸ sub_eq_add_neg x' y' ▸ h.add hx (h.neg hy)

lemma face (O : Two ℝ) {x : Row E} {x' : Row E'}
    (hx : ∀ i, R (x i) (x' i)) (i) : R (faceRow O x i) (faceRow O x' i) :=
  h.add (h.smul _ (hx 0)) (h.smul _ (hx 1))

lemma restore (hO : OrthB O) {x : Row E} {x' : Row E'}
    (hx : rowsRel O R x x') (i) : R (x i) (faceRow (flp O) x' i) :=
  faceRow_restore hO x ▸ h.face _ (rowsRel_iff.mp hx) i

lemma row : IsLinRel (rowsRel O R) where
  zero := by rw [rowsRel_iff, faceRow_zero]; exact fun _ => h.zero
  add _ _ _ _ hx hy := by
    rw [rowsRel_iff, faceRow_add]; exact fun i => h.add (hx i) (hy i)
  smul s _ _ hx := by
    rw [rowsRel_iff, faceRow_smul]; exact fun i => h.smul s (hx i)

lemma trace (hO : OrthB O) {x : Two E} {x' : Two E'}
    (hx : rowsRel O (rowsRel O R) x x') : R (sumD x) (sumD x') :=
  faceRow_sumD hO x ▸ h.add (hx 0 0) (hx 1 1)

end IsLinRel
end

/-! ## Maps on relations -/

variable {O : Two ℝ}

section

variable {E E' F F' G G' : Type}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]
  {R : E → E' → Prop} {S : F → F' → Prop} {T : G → G' → Prop}

/-- Transfer by a linear-on-domain map. No need for linearity if
we only care about unchanged frames. -/
structure Compares (O : Two ℝ) (R : E → E' → Prop) (S : F → F' → Prop)
    (f : E → F) (f' : E' → F') : Prop where
  app ⦃x x'⦄ : R x x' → S (f x) (f' x')
  lin : O ≠ rd → ∀ ⦃x x' y y'⦄, R x x' → R y y' →
    ∀ s t : ℝ, f (s • x + t • y) = s • f x + t • f y

namespace Compares

variable {f : E → F} {f' : E' → F'}

lemma comp {g : F → G} {g' : F' → G'} (hg : Compares O S T g g') (hf : Compares O R S f f') :
    Compares O R T (fun x => g (f x)) (fun x => g' (f' x)) where
  app _ _ hx := hg.app (hf.app hx)
  lin h _ _ _ _ hx hy s t := by
    rw [hf.lin h hx hy s t]
    exact hg.lin h (hf.app hx) (hf.app hy) s t

lemma rows [AddCommGroup E'] [Module ℝ E']
    (hf : Compares O R S f f') (hr : IsLinRel R) (ho : OrthB O) :
    Compares O (rowsRel O R) (rowsRel O S) (rows f) (rows f') where
  app x x' hx := by
    by_cases h : O = rd
    · subst O
      rw [rowsRel_rd] at *
      exact fun i => hf.app (hx i)
    intro i
    simp only [Cassette.rows]
    rw [← hf.lin h (hr.restore ho hx 0) (hr.restore ho hx 1)]
    exact hf.app (hx i)
  lin h _ _ _ _ hx hy s t :=
    funext fun i => hf.lin h (hr.restore ho hx i) (hr.restore ho hy i) s t

lemma flp :
    Compares O (rowsRel O (rowsRel O R)) (rowsRel O (rowsRel O R)) flp flp :=
  ⟨fun _ _ h => h.flp, fun _ _ _ _ _ _ _ _ _ => rfl⟩

lemma trace [AddCommGroup E'] [Module ℝ E'] (hr : IsLinRel R) (ho : OrthB O) :
    Compares O (rowsRel O (rowsRel O R)) R sumD sumD where
  app _ _ hx := hr.trace ho hx
  lin _ _ _ _ _ _ _ _ _ := by
    simp only [sumD, Pi.add_apply, Pi.smul_apply, smul_add]
    exact add_add_add_comm ..

end Compares

structure BiCompares (O : Two ℝ) (R : E → E' → Prop) (S : F → F' → Prop)
    (T : G → G' → Prop) (f : E → F → G) (f' : E' → F' → G') : Prop where
  left ⦃y y'⦄ : S y y' → Compares O R T (fun x => f x y) (fun x => f' x y')
  right ⦃x x'⦄ : R x x' → Compares O S T (f x) (f' x')

namespace BiCompares

variable {f : E → F → G} {f' : E' → F' → G'}
  (hf : BiCompares O R S T f f')

include hf

lemma app {x x' y y'} (hx : R x x') (hy : S y y') : T (f x y) (f' x' y') :=
  (hf.right hx).app hy

lemma flip : BiCompares O S R T (fun y x => f x y) (fun y x => f' x y) :=
  ⟨hf.right, hf.left⟩

lemma post {H H' : Type} [AddCommGroup H] [Module ℝ H]
    {U : H → H' → Prop} {g : G → H} {g' : G' → H'}
    (hg : Compares O T U g g') :
    BiCompares O R S U (fun x y => g (f x y)) (fun x y => g' (f' x y)) where
  left _ _ h := hg.comp (hf.left h)
  right _ _ h := hg.comp (hf.right h)

lemma row_r [AddCommGroup F'] [Module ℝ F'] (hs : IsLinRel S) (ho : OrthB O) :
    BiCompares O R (rowsRel O S) (rowsRel O T) (fun x => rows (f x)) (fun x => rows (f' x)) where
  right _ _ h := (hf.right h).rows hs ho
  left _ _ hy := {
    app := fun _ _ hx => ((hf.right hx).rows hs ho).app hy
    lin := fun h _ _ _ _ hx hx' s t =>
      funext fun i => (hf.left (hs.restore ho hy i)).lin h hx hx' s t
  }

lemma row_l [AddCommGroup E'] [Module ℝ E'] (hr : IsLinRel R) (ho : OrthB O) :
    BiCompares O (rowsRel O R) S (rowsRel O T)
      (fun x y i => f (x i) y) (fun x y i => f' (x i) y) :=
  (hf.flip.row_r hr ho).flip

variable [AddCommGroup E'] [Module ℝ E'] [AddCommGroup F'] [Module ℝ F']

lemma outer (hr : IsLinRel R) (hs : IsLinRel S) (ho : OrthB O) :
    BiCompares O (rowsRel O R) (rowsRel O S) (rowsRel O (rowsRel O T)) (outer f) (outer f') :=
  (hf.row_r hs ho).row_l hr ho

lemma dot [AddCommGroup G'] [Module ℝ G']
    (hr : IsLinRel R) (hs : IsLinRel S) (ht : IsLinRel T) (ho : OrthB O) :
    BiCompares O (rowsRel O R) (rowsRel O S) T (dotR f) (dotR f') :=
  (hf.outer hr hs ho).post (.trace ht ho)

end BiCompares
end

/-! ## Angular transfer -/

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] [Ang A] [Ang B]

/-- A change of frame and a compatible relation on scalars, preserved
by angular differentiation. When the change is nontrivial we require
linearity on the left, on the domain of the relation. -/
structure AngRel (O : Two ℝ) (r : A → B → Prop) : Prop where
  orth : OrthB O
  real (s : ℝ) : r (algebraMap ℝ A s) (algebraMap ℝ B s)
  add ⦃a b a' b'⦄ : r a b → r a' b' → r (a+a') (b+b')
  mul ⦃a b a' b'⦄ : r a b → r a' b' → r (a*a') (b*b')
  linear : O ≠ rd → ∀ ⦃a b a' b'⦄, r a b → r a' b' →
    ∀ s t : ℝ, ang (s • a + t • a') = s • ang a + t • ang a'
  ang ⦃a b⦄ : r a b → rowsRel O r (ang a) (ang b)

namespace AngRel

variable {r : A → B → Prop}

local notation "R" => rowsRel O r
local notation "S" => rowsRel O (rowsRel O r)
local notation "T" => rowsRel O (rowsRel O (rowsRel O r))

lemma of_id
    (real : ∀ s : ℝ, r (algebraMap ℝ A s) (algebraMap ℝ B s))
    (add : ∀ ⦃a b a' b'⦄, r a b → r a' b' → r (a+a') (b+b'))
    (mul : ∀ ⦃a b a' b'⦄, r a b → r a' b' → r (a*a') (b*b'))
    (ang : ∀ ⦃a b⦄, r a b → ∀ i, r (Ang.ang a i) (Ang.ang b i)) :
    AngRel rd r :=
  ⟨.rd_orth, real, add, mul, fun h => (h rfl).elim, fun _ _ h => rowsRel_rd.mpr (ang h)⟩

variable (h : AngRel O r)
include h

lemma zero : r 0 0 := by simpa using h.real 0
lemma one : r 1 1 := by simpa using h.real 1
lemma two : r 2 2 := by simpa only [map_ofNat] using h.real 2
lemma three : r 3 3 := by simpa only [map_ofNat] using h.real 3
lemma half : r half half := h.real _

lemma lin : IsLinRel r where
  zero := h.zero
  add := h.add
  smul s _ _ hx := by rw [Algebra.smul_def, Algebra.smul_def]; exact h.mul (h.real s) hx

lemma row : IsLinRel R := h.lin.row
lemma block : IsLinRel S := h.row.row
lemma triple : IsLinRel T := h.block.row

lemma compares_ang : Compares O r R Ang.ang Ang.ang := ⟨h.ang, h.linear⟩

lemma compares_angR : Compares O R S angR angR :=
  Compares.flp.comp (h.compares_ang.rows h.lin h.orth)

lemma compares_angB : Compares O S T angB angB :=
  Compares.flp.comp (h.compares_angR.rows h.row h.orth)

lemma compares_angT : Compares O T (rowsRel O T) angT angT :=
  Compares.flp.comp (h.compares_angB.rows h.block h.orth)

lemma compares_mul : BiCompares O r r r (· * ·) (· * ·) where
  left _ _ hy := ⟨fun _ _ hx => h.mul hx hy,
    fun _ _ _ _ _ _ _ _ _ => by rw [add_mul, smul_mul_assoc, smul_mul_assoc]⟩
  right _ _ hx := ⟨fun _ _ hy => h.mul hx hy,
    fun _ _ _ _ _ _ _ _ _ => by rw [mul_add, mul_smul_comm, mul_smul_comm]⟩

lemma timesRow : BiCompares O r R R (· • ·) (· • ·) :=
  h.compares_mul.row_r h.lin h.orth
lemma timesBlock : BiCompares O r S S (· • ·) (· • ·) :=
  h.timesRow.row_r h.row h.orth
lemma timesTriple : BiCompares O r T T (· • ·) (· • ·) :=
  h.timesBlock.row_r h.block h.orth

lemma dotRT : BiCompares O R T S (dotR (· • ·)) (dotR (· • ·)) :=
  h.timesBlock.dot h.lin h.block h.block h.orth

lemma compares_innerR : BiCompares O R R r innerR innerR :=
  h.compares_mul.dot h.lin h.lin h.lin h.orth
lemma compares_contract : BiCompares O S S r contract contract :=
  h.compares_innerR.dot h.row h.row h.lin h.orth

lemma divR {x y} (hx : R x y) : r (divR x) (divR y) :=
  h.lin.trace h.orth (h.compares_angR.app hx)
lemma divB {x y} (hx : S x y) : R (divB x) (divB y) :=
  h.row.trace h.orth (h.compares_angB.app hx)

lemma mv {x y v w} (hx : S x y) (hv : R v w) : R (mv x v) (mv y w) :=
  (h.compares_innerR.row_l h.row h.orth).app hx hv

lemma mm {x y v w} (hx : S x y) (hv : S v w) : S (mm x v) (mm y w) :=
  (h.compares_innerR.outer h.row h.row h.orth).app hx hv.flp

lemma contract {x y v w} (hx : S x y) (hv : S v w) : r (contract x v) (contract y w) :=
  h.compares_contract.app hx hv

lemma testAng {x y v w} (hx : S x y) (hv : S v w) : R (testAng x v) (testAng y w) :=
  (h.compares_contract.row_l h.block h.orth).app (h.compares_angB.app hx) hv

lemma rd : S rd rd := by
  unfold Cassette.rd
  simp only [rowsRel_iff]
  intro i j
  rw [faceRow_diag h.orth]
  split
  · exact h.one
  · exact h.zero

lemma adjB {x y} (hx : S x y) : S (adjB x) (adjB y) :=
  h.block.sub (h.timesBlock.app (h.lin.trace h.orth hx) h.rd) hx

lemma detB {x y} (hx : S x y) : r (detB x) (detB y) :=
  h.mul h.half (h.lin.trace h.orth (h.mm hx (h.adjB hx)))

lemma symB {x y} (hx : S x y) : S (symB x) (symB y) :=
  h.timesBlock.app h.half (h.block.add hx hx.flp)

lemma tf {x y v w} (hx : S x y) (hv : S v w) : S (tf x v) (tf y w) :=
  h.block.sub (h.timesBlock.app (h.detB hx) (h.symB hv))
    (h.timesBlock.app (h.mul h.half (h.contract (h.adjB hx) (h.symB hv))) (h.symB hx))

lemma raise {x y v w} (hx : S x y) (hv : S v w) : S (raise x v) (raise y w) :=
  h.mm (h.adjB hx) (h.mm hv (h.adjB hx))

lemma rows_flp {x y} (hx : T x y) : T (rows flp x) (rows flp y) :=
  (Compares.flp.rows h.block h.orth).app hx

lemma diffConn {x y} (hx : S x y) : T (diffConn x) (diffConn y) :=
  let u := h.compares_angB.app hx
  (h.dotRT.row_l h.row h.orth).app (h.adjB hx)
    (h.timesTriple.app h.half (h.triple.sub (h.triple.add u.flp (h.rows_flp u.flp)) u))

lemma gauss {x y} (hx : S x y) : r (gauss x) (gauss y) :=
  let g := h.diffConn hx
  h.mul h.half (h.contract (h.adjB hx)
    (h.block.sub (h.block.add h.rd (h.block.trace h.orth (h.compares_angT.app g)))
      ((h.compares_contract.outer h.block h.block h.orth).app g.flp (h.rows_flp g.flp))))

lemma strain {x y v w} (hx : S x y) (hv : R v w) : S (strain x v) (strain y w) :=
  h.block.sub (h.symB (h.compares_angR.app hv)) (h.dotRT.app hv (h.diffConn hx))

lemma divSphere {x y v w} (hx : S x y) (hv : S v w) : R (divSphere x v) (divSphere y w) :=
  h.row.sub (h.divB (h.mm (h.adjB hx) hv))
    (h.timesRow.app h.half (h.testAng hx (h.raise hx hv)))

/-! ### Right hand sides -/

lemma tors {a a' b b'} (ha : r a a') (hb : R b b') :
    R (tors a b) (tors a' b') :=
  h.row.add hb (h.ang ha)

lemma packF {a a' b b'} (ha : R a a') (hb : r b b') :
    r (packF a b) (packF a' b') :=
  h.lin.add (h.lin.neg hb) (h.mul h.half (h.divR ha))

lemma wind {a a' b b'} (ha : S a a') (hb : R b b') :
    S (wind a b) (wind a' b') :=
  h.block.add (h.strain ha hb)
    ((h.compares_mul.outer h.lin h.lin h.orth).app hb hb)

lemma rhsB {a a' b b'} (ha : S a a') (hb : S b b') :
    r (rhsB a b) (rhsB a' b') :=
  h.mul h.half (h.contract (h.raise ha hb) hb)

lemma rhsZ {a a' b b' c c'} (ha : S a a') (hb : S b b') (hc : r c c') :
    R (rhsZ a b c) (rhsZ a' b' c') :=
  h.row.sub (h.row.neg (h.divSphere ha hb)) (h.timesRow.app h.two (h.ang hc))

lemma rhsQ {a a' b b' c c' d d'} (ha : S a a') (hb : r b b') (hc : R c c') (hd : R d d') :
    R (rhsQ a b c d) (rhsQ a' b' c' d') :=
  h.timesRow.app hb (h.mv (h.adjB ha) (h.row.add hc hd))

lemma rhsY {a a' b b' c c'} (ha : S a a') (hb : r b b') (hc : R c c') :
    r (rhsY a b c) (rhsY a' b' c') :=
  h.mul (h.lin.neg (h.mul h.half hb))
    (h.lin.sub (h.gauss ha) (h.contract (h.adjB ha) (h.wind ha hc)))

lemma rhsT {a a' b b' c c' d d' e e' f f'} (ha : S a a') (hb : S b b') (hc : r c c')
    (hd : r d d') (he : R e e') (hf : S f f') :
    S (rhsT a b c d e f) (rhsT a' b' c' d' e' f') :=
  h.block.add (h.block.add (h.block.neg (h.timesBlock.app hd hb))
    (h.timesBlock.app (h.contract (h.raise ha hb) hf) ha))
    (h.timesBlock.app hc (h.tf ha (h.wind ha he)))

lemma rhsH {a a' b b' c c' d d' e e'} (ha : S a a') (hb : S b b') (hc : R c c')
    (hd : r d d') (he : S e e') :
    S (rhsH a b c d e) (rhsH a' b' c' d' e') :=
  h.timesBlock.app h.two (h.tf ha
    (h.block.sub (h.block.add he (h.timesBlock.app hd hb)) (h.strain ha (h.mv ha hc))))

lemma littleC {a a'} (ha : S a a') :
    R (littleC a) (littleC a') :=
  h.timesRow.app h.half (h.divB ha)

lemma rhsMass {a a'} (ha : S a a') :
    r (rhsMass a) (rhsMass a') :=
  h.lin.neg (h.mul h.half (h.contract ha ha))

lemma jLin {a a'} (ha : R a a') :
    R (jLin a) (jLin a') :=
  h.row.sub (h.row.add (h.ang (h.divR ha)) ha)
    (h.divB (h.tf h.rd (h.compares_angR.app ha)))

lemma jQuad {a a' b b'} (ha : S a a') (hb : S b b') :
    R (jQuad a b) (jQuad a' b') :=
  h.row.sub (h.row.sub
    (h.timesRow.app (h.mul (h.mul h.three h.half) h.half) (h.ang (h.contract ha hb)))
    (h.divB (h.mm ha hb))) (h.timesRow.app h.half (h.testAng ha hb))

variable {u : Edge A} {v : Edge B}

lemma rhsJ (hu : Edge.Match O r u v) : R (rhsJ u) (rhsJ v) :=
  h.row.add (h.row.add (h.ang hu.n) (h.jLin (h.littleC hu.C_))) (h.jQuad hu.C_ hu.t)

lemma H2 (hu : Edge.Match O r u v) : S u.H2 v.H2 :=
  h.timesBlock.app (h.mul (h.mul h.half h.half) (h.contract hu.C_ hu.C_)) h.rd

lemma b2 (hu : Edge.Match O r u v) : r u.b2 v.b2 :=
  h.lin.neg (h.mul (h.mul (h.mul (h.mul h.half h.half) h.half) h.half)
    (h.contract hu.C_ hu.C_))

lemma T1 (hu : Edge.Match O r u v) : S u.T1 v.T1 :=
  h.block.sub (h.block.add (h.timesBlock.app (h.mul h.half h.half) hu.C_)
    (h.timesBlock.app (h.mul h.half (h.contract hu.C_ hu.t)) h.rd))
    (h.tf h.rd (h.compares_angR.app (h.littleC hu.C_)))

end AngRel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette
