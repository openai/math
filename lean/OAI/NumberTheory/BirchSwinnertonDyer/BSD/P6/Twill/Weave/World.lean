module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.Weave.Pitch

/-!
# The archimedean image of de Rham columns
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
namespace Weave

open _root_.CategoryTheory CategoryTheory Patch Common _root_.Matrix Matrix
open Module hiding Finite
open Nat (Primes)
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : EC ℚ} {A : AV ℚ} {p : Primes} {S : Finset Primes}
variable {ρ : RepMat Γ I ℤ} {e : ℤ} {y : E.cofShape → ℤ}
variable {v : Basis I ℂ (I → ℂ)} {ν : I → Γ →* ℂ}
local notation "Ω" => AlgebraicClosure ℚ
variable (w : Weave E A ρ)

variable (Y : Basis I ℤ A.cof.plus) (b : Basis I ℚ A.Lie)

def bright : Matrix A.cofShape I ℂ := of fun a i => (Y i).val a

local notation "c" => A.cof.conj.castInt ℂ

/-- Data for the archimedean step of the recognition criterion.

Write Δ = 2πi. `C` are de Rham columns in the model on dual Lie.
`β` is **Δ times** their Betti realizations.
The first displayed condition in the existential characterizes them:
J(v,βᵢ) = Cᵢ(per(v)). This uses the alternating form J to identify the
dual on the Betti side (so in our application it has to be the *same*
form we use for de Rham realization over ℚₚ).
`X` is a choice of dual frame, and `T` specifies the coordinates
of β⁻ with respect to X. (In the application X will consist of rational
minus vectors; in the criterion X need not a priori be a minus basis.)
-/
def Shaded (J : Matrix A.cofShape A.cofShape ℂ) (C T : Matrix I I ℂ) : Prop :=
  cᵀ * J * c = -J ∧
    ∃ β X : Matrix A.cofShape I ℂ,
      J * β = (A.perMatrix b)ᵀ * C ∧
      (bright Y)ᵀ * J * X = 1 ∧ β - c * β = X * (T + T)

omit [DecidableEq I] in
lemma pitch_eq : A.pitch b Y = A.perMatrix b * bright Y := by
  ext i k
  exact (congrFun (A.perMatrix_mulVec_int b (Y k).val) i).symm

omit [Fintype I] [DecidableEq I] in
lemma bright_conj : c * bright Y = bright Y := by
  ext a k
  have := congrArg (fun x => ((x a : ℤ) : ℂ))
    ((A.cof.mem_plus _).mp (Y k).property)
  simpa [mul_apply,bright,mulVec,dotProduct] using this

lemma Shaded.pitch {Y : Basis I ℤ A.cof.plus} {b : Basis I ℚ A.Lie}
    {J : Matrix A.cofShape A.cofShape ℂ} {C T : Matrix I I ℂ}
    (r : Shaded Y b J C T) :
    (A.pitch b Y)ᵀ * C = T := by
  obtain ⟨jc,β,X,hβ,hX,hT⟩ := r
  rw [pitch_eq,transpose_mul,Matrix.mul_assoc,← hβ,← Matrix.mul_assoc]
  let M := (bright Y)ᵀ * J
  have mc : M * c = -M := by
    unfold M
    nth_rw 1 [← bright_conj Y]
    rw [transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc _ J,jc, Matrix.mul_neg]
  have hx := congrArg (M * ·) hT
  rw [Matrix.mul_sub, ← Matrix.mul_assoc,mc,Matrix.neg_mul,sub_neg_eq_add,
    ← Matrix.mul_assoc M X,hX,Matrix.one_mul] at hx
  ext i k
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [two_mul,two_mul]; exact congrArg (fun U => U i k) hx

local notation "inc" => Int.castRingHom ℂ
local notation "ℓ" => E.luff.castInt ℂ
local notation "ω" => E.perMatrix E.readingBasis 0
local notation "τ" => E.cof.conj.castInt ℂ

variable (h : Loom E p S ρ y e v ν)
include h

/-- Calculate the complex realization on the EC factor, scaled by Δ as above.
Here x will be the Kato-sampling input in *half* coordinates (so 2x = x₂).
This lemma computes the realization and its projection together. -/
lemma compass {x : E.cofShape → ℂ}
    (hx : E.brace (inc ∘ y) x = 1)
    (cx : τ *ᵥ x = (-e : ℂ) • x) :
    ∃ k : E.cofShape → ℂ,
      ℓ *ᵥ k = ω ∧
        k - (e : ℂ) • (τ *ᵥ k) = E.readingPeriod y • (x+x) := by
  let a := inc ∘ y
  have cy : τ *ᵥ a = (e : ℂ) • a := h.vane.cast ℂ
  have period : ω ⬝ᵥ a = E.readingPeriod y :=
    congrFun (E.perMatrix_mulVec_int E.readingBasis y) 0
  refine ⟨(ω ⬝ᵥ a) • x - (ω ⬝ᵥ x) • a, ?_, ?_⟩
  · rw [mulVec_sub,mulVec_smul,mulVec_smul]
    funext i
    let v : E.cofShape → ℂ := Pi.single i 1
    have hh := E.brace_triangle a x v
    rw [hx,one_smul,E.brace_comm a v] at hh
    have hx := congrArg (ω ⬝ᵥ ·) hh
    simpa [EC.brace,v,mul_comm,sub_eq_add_neg] using hx.symm
  rw [mulVec_sub,mulVec_smul,mulVec_smul,cx,cy,smul_sub,smul_comm (e:ℂ),
    smul_comm (e:ℂ) (_ ⬝ᵥ _),smul_smul (e:ℂ),smul_smul (e:ℂ), mul_neg,
    h.vane.sq,period]
  simp only [neg_smul,one_smul,smul_neg,smul_add]; abel

omit h

def ladder (I : Type) [DecidableEq I] (x : E.cofShape → ℂ) : Matrix (I × E.cofShape) I ℂ :=
  of fun a i => if a.1 = i then x a.2 else 0

lemma ladder_map (M : Matrix I I ℂ) (N : Matrix E.cofShape E.cofShape ℂ) (x) :
    kronecker M N * ladder I x = ladder I (N *ᵥ x) * M := by
  ext ⟨i,a⟩ j
  simp [mul_apply,Fintype.sum_prod_type, ladder,kroneckerMap_apply,
    _root_.mul_assoc, ← Finset.mul_sum, mulVec,dotProduct]
  exact mul_comm ..

lemma ladder_pair (x y : E.cofShape → ℂ) :
    (ladder I x)ᵀ * ladder I y = (x ⬝ᵥ y) • 1 := by
  ext i j; simp [mul_apply,Fintype.sum_prod_type,ladder,one_apply,dotProduct, eq_comm]

local notation "D₀" => w.D.castInt ℂ
local notation "F₀" => w.F.castInt ℂ

include h in
lemma bright_split : D₀ * bright (w.plus h) = ladder I (inc ∘ y) := by
  ext ⟨i,a⟩ j
  change w.frame ℂ (inc ∘ (w.plus h j).val) (i,a) = _
  rw [frame_map]; simp [frame_plus,ladder]

lemma split_period :
    w.silkC b * A.perMatrix b = (ladder I ω)ᵀ * D₀ := by
  ext i a
  change (((row b (w.proj i)).map qbarComplex) * A.perMatrix b) 0 a = _
  rw [row, ← GS.NatHom.perMatrix_geoMat]
  simp [mul_apply,Fintype.sum_prod_type,ladder,D]

variable (d : Matrix I I ℤ)
local notation "d₀" => d.castInt ℂ

/-- Same pairing as `cross`, on complex Betti spaces. -/
def bridge : Matrix A.cofShape A.cofShape ℂ :=
  D₀ᵀ * kronecker d₀ ℓ * D₀

lemma bridge_ladder (x) :
    w.bridge d * (F₀ * ladder I x) =
      D₀ᵀ * (ladder I (ℓ *ᵥ x) * d₀) := by
  rw [bridge,Matrix.mul_assoc, ← Matrix.mul_assoc D₀,DF_cast,Matrix.one_mul,
    Matrix.mul_assoc, ladder_map]

lemma cc_split :
    D₀ * c = kronecker ((ρ qbarConj).castInt ℂ) τ * D₀ := by
  rw [← castInt_mul,w.twist_conj,castInt_mul]
  congr 1
  ext; exact Int.cast_mul _ _

variable {d}

lemma bridge_cc (hd : Pattern ρ d) :
    cᵀ * w.bridge d * c = -w.bridge d := by
  rw [bridge, ← Matrix.mul_assoc cᵀ, ← Matrix.mul_assoc cᵀ, ← transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [cc_split, transpose_mul, Matrix.mul_assoc]
  have f : (kronecker ((ρ qbarConj).castInt ℂ) τ)ᵀ * kronecker d₀ ℓ *
      kronecker ((ρ qbarConj).castInt ℂ) τ = -kronecker d₀ ℓ := by
    change kronecker ((ρ qbarConj).castInt ℂ)ᵀ τᵀ * _ * _ = _
    have neg : τᵀ * ℓ * τ = -ℓ := by
      simpa using congrArg (Matrix.castInt (R := ℂ)) E.luff_conj
    unfold kronecker
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hd.inv_cast,neg]
    ext; simp
  rw [← Matrix.mul_assoc _ _ D₀, ← Matrix.mul_assoc _ _ D₀]
  rw [Matrix.mul_assoc] at f
  rw [f,Matrix.neg_mul,Matrix.mul_neg]

include h

lemma cc_ladder (x) :
    c * (F₀ * ladder I x) =
      F₀ * ladder I ((e : ℂ) • (τ *ᵥ x)) := by
  have z : (ρ qbarConj).castInt ℂ = (e : ℂ) • 1 := by
    rw [h.conj]; ext; simp [Matrix.intCast_apply,one_apply]
  conv_lhs => rw [← Matrix.one_mul (c * _),← w.FD_cast,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D₀,cc_split,Matrix.mul_assoc,
    ← Matrix.mul_assoc D₀, DF_cast,Matrix.one_mul,ladder_map,z,
    Matrix.mul_smul,Matrix.mul_one]
  congr 1
  ext; simp [ladder]

lemma dual_ladder (x) (hx : E.brace (inc ∘ y) x = (1 : ℂ)) :
    (bright (w.plus h))ᵀ * w.bridge d * (F₀ * ladder I x) = d₀ := by
  rw [Matrix.mul_assoc,bridge_ladder, ← Matrix.mul_assoc, ← transpose_mul,
    bright_split, ← Matrix.mul_assoc, ladder_pair, ← EC.brace,hx,one_smul,Matrix.one_mul]

omit h in
lemma bridge_eternity {k} (hk : ℓ *ᵥ k = ω) :
    w.bridge d * (F₀ * ladder I k) =
      (A.perMatrix b)ᵀ * ((w.silkC b)ᵀ * d₀) := by
  rw [bridge_ladder,hk, ← Matrix.mul_assoc (A.perMatrix b)ᵀ, ← transpose_mul,
    split_period, transpose_mul,transpose_transpose,Matrix.mul_assoc]

omit h in
lemma Pattern.udet (hd : Pattern ρ d) (T : Type) [CommRing T] :
    IsUnit (d.castInt T).det :=
  (Int.castRingHom T).map_det d ▸ hd.unit.map _

local notation "Ωy" => E.readingPeriod y

lemma shading (hd : Pattern ρ d) (Q : Matrix I I ℂ) {x}
    (hx : E.brace (inc ∘ y) x = 1)
    (cx : τ *ᵥ x = (-e : ℂ) • x) :
    Shaded (w.plus h) b (w.bridge d)
      ((w.silkC b)ᵀ * d₀ * Q) (d₀ * (Ωy • Q)) := by
  obtain ⟨k,hk,m⟩ := compass h hx cx
  refine ⟨w.bridge_cc hd, F₀ * ladder I k * Q,
    F₀ * ladder I x * d₀⁻¹, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc,w.bridge_eternity b hk,Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc,w.dual_ladder h _ hx,Matrix.mul_nonsing_inv _ (hd.udet _)]
  rw [← Matrix.mul_assoc,w.cc_ladder h, ← Matrix.sub_mul,← Matrix.mul_sub,
    ← Matrix.mul_add, ← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ d₀⁻¹, Matrix.nonsing_inv_mul _ (hd.udet _),
    Matrix.mul_one]
  have sub : ladder I k - ladder I ((e : ℂ) • (τ *ᵥ k)) =
      (Ωy+Ωy) • ladder I x := by
    ext ⟨i,a⟩ j
    by_cases t : i=j
    · simpa [ladder,t,add_mul,mul_add] using congrFun m a
    · simp [ladder,t]
  rw [sub,Matrix.mul_smul,Matrix.smul_mul, ← Matrix.mul_smul,
    add_smul]

omit h
variable (d)

def shadeOver (q : Matrix I I Ω) : Matrix I I Ω :=
  (w.silk b)ᵀ * d.castInt Ω * q

lemma shadeOver_map (q) {T : Type} [CommRing T] (f : Ω →+* T) :
    (w.shadeOver b d q).map f =
      ((w.silk b).map f)ᵀ * d.castInt T * q.map f := by
  rw [shadeOver,Matrix.map_mul,Matrix.map_mul,cast_map]; rfl

variable {d}

include h

/-- From the algebraic input matrix, produce algebraic de Rham columns
and their Betti data. `q` are the coefficients on elliptic de Rham
lines in splitting coordinates, `eig` gives
minus projections for the columns against the character basis. -/
lemma shadeFrame (hd : Pattern ρ d) {q : Matrix I I Ω}
    (L : I → ℂ)
    (eig : ∀ i, Ωy • (q.map qbarComplex *ᵥ v i) = L i • v i)
    (x₂ : E.cofShape → ℤ)
    (hx : E.brace y x₂ = 2)
    (cx : E.cof.conj *ᵥ x₂ = (-e) • x₂) :
    ∃ T : Matrix I I ℂ,
      Shaded (w.plus h) b (w.bridge d) ((w.shadeOver b d q).map qbarComplex) T ∧
      T.det = d.det * ∏ i, L i := by
  let x := (2:ℂ)⁻¹ • (inc ∘ x₂)
  have hx' : E.brace (inc ∘ y) x = 1 := by
    rw [EC.brace_smul_right, ← E.map_brace,hx]
    norm_num
  have cx' : τ *ᵥ x = (-e : ℂ) • x := by
    rw [mulVec_smul, smul_comm (- (e:ℂ))]
    congr 1
    funext a
    simpa [mulVec,dotProduct] using
      congrArg (fun v => (v a : ℂ)) cx
  refine ⟨d₀ * (Ωy • q.map qbarComplex), ?_, ?_⟩
  · change Shaded _ _ _ ((w.shadeOver b d q).map qbarComplex.toRingHom) _
    rw [w.shadeOver_map]
    exact w.shading b h hd _ hx' cx'
  rw [columns_det v _ d₀ L]
  · congr 1; exact ((inc).map_det d).symm
  intro i
  rw [← mulVec_mulVec,smul_mulVec,eig,mulVec_smul]

end Weave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill
