module
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Radix
public import OAI.NumberTheory.HeckeWeil.EN.Value

/-!
# Operations on tape labels
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Tape

open Filter OAI.NumberTheory.HeckeWeil OAI.NumberTheory.HeckeWeil.Ent NumberField
open scoped Classical

variable {M : WeightPlan}
variable (F : Type) [Field F] [NumberField F] (d : Dim M)
variable (K : Type) [Field K] [NumberField K] (e : Dim M)
variable {G : Type} [Field G] [NumberField G] {r : Dim M}

/-- An operation on vectors. -/
abbrev Op := ∀ i, Vec F d i →+ Vec K e i

/-- Internal matrices over the integers of the field. -/
abbrev Mat := ∀ i, Matrix (e.idx i) (d.idx i) (𝓞 F)

section
variable {F d} {i : ℕ}

lemma encode_ker (N : Modulus) {x : Vec F d i} (h : encode F d N i x = 0) :
    ∃ y, x = N.val i • y := by
  choose y hy using fun j => Tile.code_ker (x := x j) (congrFun h j)
  exact ⟨y, funext hy⟩

lemma encode_surjective (N : Modulus) : Function.Surjective (encode F d N i) :=
  fun x => ⟨_, encode_read x⟩

lemma cell_smul_eq_zero {N : Modulus} {m : ℕ} (h : N.val i ∣ m)
    (x : Cell F d N i) : m • x = 0 := by
  funext j k
  change m • x j k = 0
  rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff _ (N.val i) _).mpr h, zero_mul]

/-- Max archimedean norm. -/
def mag (x : Vec F d i) := ‖fun j => Tile.arch F (x j)‖

lemma mag_le {x : Vec F d i} {a : ℝ} (ha : 0 ≤ a) :
    mag x ≤ a ↔ ∀ j (σ : F →+* ℂ), ‖σ (x j)‖ ≤ a := by
  simp only [mag, pi_norm_le_iff_of_nonneg ha, Tile.norm_arch_le]

lemma mag_nonneg (x : Vec F d i) : 0 ≤ mag x := norm_nonneg _

end

namespace Op

def id : Op F d F d := fun _ => AddMonoidHom.id _

def scalar (a : ℕ → ℕ) : Op F d F d := fun i => a i • id F d i

variable {F K d e}

def comp (B : Op K e G r) (A : Op F d K e) : Op F d G r :=
  fun i => (B i).comp (A i)

def ofMatrix (C : Mat F d e) : Op F d F e :=
  fun i => {
    toFun := (C i).mulVec
    map_zero' := Matrix.mulVec_zero _
    map_add' := Matrix.mulVec_add _
  }

variable (A : Op F d K e)

/-- Action bounded by `exp (n * (a + o(1)))`. -/
def Bound (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in limFilter, ∀ x,
    mag (A i x) ≤ Real.exp (n i * (a + ε)) * mag x

/-- Read literals, then apply and reduce to target modulus. -/
def eval (N N' : Modulus) : Value (label F d N) (label K e N') :=
  fun i x => encode K e N' i (A i (read x))

lemma eval_add (B : Op F d K e) (N N' : Modulus) :
    eval (A + B) N N' = eval A N N' + eval B N N' :=
  funext fun _ => funext fun _ => map_add _ _ _

lemma eval_id (N : Modulus) :
    eval (id F d) N N = Value.id _ :=
  funext fun _ => funext fun _ => encode_read _

lemma eval_encode {N N' : Modulus} {i : ℕ} (h : N'.val i ∣ N.val i) (x : Vec F d i) :
    A.eval N N' i (encode F d N i x) = encode K e N' i (A i x) := by
  obtain ⟨y, hy⟩ := encode_ker N (x := read (encode F d N i x) - x)
    (by rw [map_sub, encode_read, sub_self])
  unfold eval
  rw [← sub_eq_zero, ← map_sub, ← map_sub, hy, map_nsmul, map_nsmul,
    cell_smul_eq_zero h]

/-- Reduction as a group hom; junk value zero if target modulus does not divide source. -/
def reduce (N N' : Modulus) (i : ℕ) : Cell F d N i →+ Cell K e N' i :=
  if h : N'.val i ∣ N.val i then
    { toFun := A.eval N N' i
      map_zero' := by simpa only [map_zero] using A.eval_encode h 0
      map_add' := by
        rintro x y
        obtain ⟨x, rfl⟩ := encode_surjective N x
        obtain ⟨y, rfl⟩ := encode_surjective N y
        rw [← map_add, eval_encode A h, eval_encode A h, eval_encode A h, map_add, map_add] }
  else 0

lemma reduce_apply {N N' : Modulus} {i : ℕ} (h : N'.val i ∣ N.val i)
    (x : Cell F d N i) :
    A.reduce N N' i x = A.eval N N' i x := by rw [reduce, dite_eq_left h]; rfl

lemma reduce_encode {N N' : Modulus} {i : ℕ} (h : N'.val i ∣ N.val i) (x : Vec F d i) :
    A.reduce N N' i (encode F d N i x) = encode K e N' i (A i x) := by
  rw [reduce_apply A h, eval_encode A h]

lemma reduce_scalar (a : ℕ → ℕ) (N : Modulus) (i : ℕ) (x : Cell F d N i) :
    (scalar F d a).reduce N N i x = a i • x := by
  rw [reduce_apply _ dvd_rfl]
  change encode _ _ _ _ (a i • read x) = _
  rw [map_nsmul, encode_read]

end Op

/-- Digit map from tape. -/
def digit (N : Modulus) (p : Nat.Primes) (b : ℝ) :=
  (Op.id F d).eval N (radix p b)

variable {F d e}

/-- Entrywise archimedean bound. -/
def Mat.Bound (C : Mat F d e) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in limFilter, ∀ (σ : F →+* ℂ) j k,
    ‖σ (C i j k)‖ ≤ Real.exp (n i * (a + ε))

end OAI.NumberTheory.BSD.RADCOM.Tape
