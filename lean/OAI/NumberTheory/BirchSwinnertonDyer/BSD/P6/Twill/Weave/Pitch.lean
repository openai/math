module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PerMatrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Keel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeRank

/-!
# Betti-plus columns and cocycles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Twill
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

lemma twist_conj :
    w.D * A.cof.conj = kronecker (ρ qbarConj) E.cof.conj * w.D := by
  let q : Primes := ⟨2,Nat.prime_two⟩
  apply castInt_injective ℤ_[q]
  rw [castInt_mul,castInt_mul,← A.cof.act_conj,w.twist_D]
  congr 1
  change kronecker _ (E.cof.act q qbarConj) = _
  rw [E.cof.act_conj]
  ext ⟨i,a⟩ ⟨k,b⟩
  exact (Int.cast_mul _ _).symm

lemma frame_int (x) : w.frame ℤ x = w.D *ᵥ x := by
  rw [frame_apply]
  congr 1

variable (h : Loom E p S ρ y e v ν)
include h

lemma frame_conj (x i) :
    (fun a => w.frame ℤ (A.cof.conj *ᵥ x) (i,a)) =
      e • (E.cof.conj *ᵥ fun a => w.frame ℤ x (i,a)) := by
  rw [frame_int,mulVec_mulVec,twist_conj, ← mulVec_mulVec,← frame_int,h.conj]
  funext a
  simp [mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.intCast_apply,mul_assoc,Finset.mul_sum]

lemma mem_plus (x) :
    x ∈ A.cof.plus ↔ ∀ i, E.cof.conj *ᵥ (fun a => w.frame ℤ x (i,a)) =
      e • (fun a => w.frame ℤ x (i,a)) := by
  have he : e * e = 1 := by simpa using h.vane.sq ℤ
  rw [P4.Coeff.mem_plus]
  constructor
  · intro hx i
    have := w.frame_conj h x i
    rw [hx] at this
    conv_rhs => rw [this,smul_smul,he,one_smul]
  · intro hx
    apply (w.frame ℤ).injective
    funext ⟨i,a⟩
    have := w.frame_conj h x i
    rw [hx i,smul_smul,he,one_smul] at this
    exact congrFun this a

def realMap : (I → ℤ) →ₗ[ℤ] A.cof.plus where
  toFun x := ⟨(w.frame ℤ).symm (fun t => x t.1 * y t.2), by
    rw [w.mem_plus h,(w.frame ℤ).apply_symm_apply]
    intro i
    change E.cof.conj *ᵥ (x i • y) = e • (x i • y)
    rw [mulVec_smul,h.vane.conj,smul_comm]⟩
  map_add' x v := Subtype.ext (by
    refine Eq.trans ?_ ((w.frame ℤ).symm.map_add
      (fun t => x t.1 * y t.2) (fun t => v t.1 * y t.2))
    apply congrArg (w.frame ℤ).symm
    exact funext fun t => add_mul (x t.1) (v t.1) (y t.2))
  map_smul' r x := Subtype.ext (by
    refine Eq.trans ?_ ((w.frame ℤ).symm.map_smul r (fun t => x t.1 * y t.2))
    apply congrArg (w.frame ℤ).symm
    exact funext fun t => _root_.mul_assoc r (x t.1) (y t.2))

lemma frame_realMap (x) :
    w.frame ℤ (w.realMap h x).val = fun t => x t.1 * y t.2 :=
  (w.frame ℤ).apply_symm_apply _

lemma real_bij : Function.Bijective (w.realMap h) := by
  constructor
  · intro x t eq
    have hh := congrArg (fun v => w.frame ℤ v.val) eq
    rw [frame_realMap,frame_realMap] at hh
    funext i; apply h.vane.injective ℤ; funext a
    simpa using congrFun hh (i,a)
  · intro z
    have aux i : ∃ t, (fun a => w.frame ℤ z.val (i,a)) = (t : ℤ) • y := by
      have eq := (w.mem_plus h _).mp z.property i
      exact h.vane.spans (IsRegular.of_ne_zero (by norm_num : (2:ℤ) ≠ 0)) eq
    choose x hx using aux
    refine ⟨x,Subtype.ext <| (w.frame ℤ).injective ?_⟩
    rw [frame_realMap]; funext ⟨i,a⟩; exact congrFun (hx i).symm a

/-- The real lattice basis: one copy of y per block. -/
def plus : Basis I ℤ A.cof.plus :=
  (Pi.basisFun ℤ I).map (.ofBijective _ (w.real_bij h))

lemma frame_plus (k i a) :
    w.frame ℤ (w.plus h k).val (i,a) = if i=k then y a else 0 := by
  rw [plus,Basis.map_apply,LinearEquiv.ofBijective_apply,frame_realMap]
  simp [Pi.single_apply]

include w in
lemma exists_lie_basis : Nonempty (Basis I ℚ A.Lie) := by
  have r : finrank ℚ A.Lie = Fintype.card I := by
    rw [A.finrank_lie, ← A.finrank_realLattice_av,A.realPlus.finrank_eq,
      finrank_eq_card_basis (w.plus h)]
  exact ⟨(finBasisOfFinrankEq _ _ r).reindex (Fintype.equivFin I).symm⟩

variable (b : Basis I ℚ A.Lie)

/-- Rows are Lie projections in bases b and the reading basis. -/
def row {T : Type} [CommRing T] [Algebra ℚ T] (u : A.HomOver E.toGS T) :
    Matrix (Fin 1) I T :=
  LinearMap.toMatrix (A.lieBasisOver T b) (E.lieBasisOver T E.readingBasis) u.lie

def silk : Matrix I I Ω := of fun i => row b (w.proj i) 0

def silkC : Matrix I I ℂ := (w.silk b).map qbarComplex

omit h
lemma row_apply {T : Type} [CommRing T] [Algebra ℚ T]
    (u : A.HomOver E.toGS T) (x : A.LieOver T) :
    E.readingOver T (u.lie x) =
      (row b u *ᵥ (A.lieBasisOver T b).equivFun x) 0 :=
  (congrFun (LinearMap.toMatrix_mulVec_repr (A.lieBasisOver T b)
    (E.lieBasisOver T E.readingBasis) u.lie x) 0).symm

lemma row_map {T B : Type} [CommRing T] [CommRing B] [Algebra ℚ T] [Algebra ℚ B]
    (u : A.HomOver E.toGS T) (f : T →ₐ[ℚ] B) :
    row b (u.mapOver f) = (row b u).map f :=
  u.mapOver_lie_matrix ..

variable (v)

lemma columns_det (X Y : Matrix I I ℂ) (L : I → ℂ)
    (hXY : ∀ i, X *ᵥ v i = L i • (Y *ᵥ v i)) :
    X.det = Y.det * ∏ i, L i := by
  let e := Pi.basisFun ℂ I
  let V := e.toMatrix v
  have eq : X * V = Y * V * diagonal L := by
    ext k i
    rw [mul_diagonal,mul_comm]
    exact congrFun (hXY i) k
  have ne : V.det ≠ 0 := (e.isUnit_det v).ne_zero
  have := congrArg Matrix.det eq
  rw [det_mul,det_mul,det_mul,det_diagonal,mul_right_comm] at this
  exact mul_right_cancel₀ ne this

variable {v} {d : Matrix I I ℤ}

/-- The invariant unimodular form on the tensoring lattice. -/
structure Pattern (ρ : RepMat Γ I ℤ) (d : Matrix I I ℤ) : Prop where
  unit : IsUnit d.det
  symm : dᵀ = d
  inv (g : Γ) : (ρ g)ᵀ * d * ρ g = d

include h in
lemma pattern : ∃ d, Pattern ρ d := by
  obtain ⟨d,a,b,c⟩ := h.form
  exact ⟨d,a,b,c⟩

lemma Pattern.inv_cast (hd : Pattern ρ d) (g : Γ) (T : Type) [CommRing T] :
    ((ρ g).castInt T)ᵀ * d.castInt T * (ρ g).castInt T = d.castInt T := by
  change (ρ g)ᵀ.castInt _ * _ * _ = _
  rw [← castInt_mul,← castInt_mul,hd.inv]

lemma Pattern.dual (hd : Pattern ρ d) (g : Γ) (T : Type) [CommRing T] :
    ((ρ g⁻¹).castInt T)ᵀ * d.castInt T = d.castInt T * (ρ g).castInt T := by
  conv_rhs => lhs; rw [← hd.inv_cast g⁻¹]
  rw [Matrix.mul_assoc,← castInt_mul, ← map_mul, inv_mul_cancel, map_one,
    castInt_one,Matrix.mul_one]

include h

lemma duple (hd : Pattern ρ d) (i g) :
    ((ρ g⁻¹).castInt ℂ)ᵀ *ᵥ (d.castInt ℂ *ᵥ v i) =
      ν i g • (d.castInt ℂ *ᵥ v i) := by
  rw [mulVec_mulVec, hd.dual, ← mulVec_mulVec,h.eigen,mulVec_smul]

end Weave
end BSD.P6.Twill

/-! ## Tate form and cocycles on the twist -/

namespace BSD.P6.Twill
namespace Weave

open _root_.CategoryTheory CategoryTheory Patch Common _root_.Matrix Matrix
open Module hiding Finite
open Nat (Primes)
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : EC ℚ} {A : AV ℚ} {p : Primes} {S : Finset Primes}
variable {ρ : RepMat Γ I ℤ} {e : ℤ} {y : E.cofShape → ℤ}
variable {v : Basis I ℂ (I → ℂ)} {ν : I → Γ →* ℂ}
local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
variable (w : Weave E A ρ)

variable (d : Matrix I I ℤ)

/-- Alternating form pulled back to A. -/
def cross (p : Primes) : Matrix A.cofShape A.cofShape ℤ_[p] :=
  (w.D.castInt _ )ᵀ * kronecker (d.castInt _) (E.luff.castInt _) * w.D.castInt _

variable {d} (hd : Pattern ρ d) (p)
include hd

lemma kron_inv (g : Γ) :
    let B := kronecker (d.castInt R) (E.luff.castInt R)
    (tensor E p ρ g)ᵀ * B * tensor E p ρ g = (cyc ℚ p g : R) • B := by
  change kronecker ((ρ g).castInt R)ᵀ (E.cof.act p g)ᵀ * kronecker _ _ *
    kronecker ((ρ g).castInt R) (E.cof.act p g) = _
  unfold kronecker
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hd.inv_cast,E.luff_act]
  ext; simp only [Matrix.smul_apply,kroneckerMap_apply]
  rw [mul_smul_comm]

lemma cross_inv : P4.Coeff.CrossZ p A.cof A.cof (w.cross d p) := by
  intro g
  rw [cross,← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,w.twist_D]
  rw [transpose_mul]
  simp only [Matrix.mul_assoc,w.twist_D]
  rw [← Matrix.mul_assoc _ _ (w.D.castInt R), ← Matrix.mul_assoc _ _ (w.D.castInt R),
    ← Matrix.mul_assoc _ _ (tensor E p ρ g),kron_inv p hd,Matrix.smul_mul,Matrix.mul_smul]

lemma cross_alt : (w.cross d p)ᵀ = -w.cross d p := by
  have alt : (kronecker (d.castInt R) (E.luff.castInt R))ᵀ =
      -kronecker (d.castInt R) (E.luff.castInt R) := by
    change kronecker (dᵀ.castInt R) (E.luff.castInt R)ᵀ = _
    rw [hd.symm,E.luff_cast_transpose]
    ext; simp [kronecker]
  rw [cross,transpose_mul,transpose_mul,transpose_transpose,alt,
    Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]

lemma cross_unit : IsUnit (w.cross d p).det := by
  let B := kronecker (d.castInt R) (E.luff.castInt R)
  have u : IsUnit B.det := by
    have ucast {J : Type} [Fintype J] [DecidableEq J] (M : Matrix J J ℤ) (h : IsUnit M.det) :
        IsUnit (M.castInt R).det :=
      (Int.castRingHom R).map_det M ▸ h.map _
    unfold B kronecker; rw [det_kronecker]
    exact ((ucast d hd.unit).pow _).mul ((ucast E.luff (by rw [E.det_luff]; exact isUnit_one)).pow _)
  apply Matrix.isUnit_det_of_right_inverse (B := w.F.castInt R * B⁻¹ * (w.F.castInt R)ᵀ)
  simp only [cross, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (w.D.castInt R),DF_cast,Matrix.one_mul,← Matrix.mul_assoc _ B⁻¹,
    Matrix.mul_nonsing_inv _ u,Matrix.one_mul,← transpose_mul,FD_cast,transpose_one]

omit hd
variable {p} (h : Loom E p S ρ y e v ν)

include h

lemma quiet : Quiet S (tensor E p ρ) 1 := by
  intro q hq g hg
  change kronecker _ _ = _
  rw [h.ready.quiet q hq g hg,h.eligible.ready.quiet q hq g hg,castInt_one]
  exact one_kronecker_one

include w in
lemma action_one {q} (hq : q ∉ S) {g} (hg : g ∈ (ratPlace q).inertia) :
    A.cof.act p g = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply (w.frame R).injective
  rw [w.frame_act,quiet h q hq g hg,one_mulVec,one_mulVec]

include w in
lemma small : A.cof.Small S p := by
  intro q hq g hg
  rw [MonoidHom.mem_ker]
  apply LinearMap.ext; intro x
  change A.cof.act p g *ᵥ x = x
  rw [w.action_one h hq hg,one_mulVec]

omit h
variable {z : I → Γ → I × E.cofShape → ℤ_[p]}
variable (s : ∀ i, Relative S (tensor E p ρ) (z i))

lemma unframe_act (g x) :
    (w.frame R).symm (tensor E p ρ g *ᵥ x) =
      A.cof.act p g *ᵥ ((w.frame R).symm x) := by
  apply (w.frame R).injective
  rw [LinearEquiv.apply_symm_apply,frame_act,LinearEquiv.apply_symm_apply]

include s in
lemma rel_unframe (l) : Relative S (A.cof.act p) (fun g => (w.frame R).symm (z l g)) where
  continuous := continuous_const.matrix_mulVec (s l).continuous
  law g t := by simp only [(s l).law g t,map_add,act_eq,w.unframe_act]
  quiet q hq g hg := by simp only [(s l).quiet q hq g hg,map_zero]
  arch := by rw [(s l).arch,map_zero]

def colsZ (l : I) : (A.cof.matRep p).toCRep.Z1 :=
  ⟨_, (w.rel_unframe s l).continuous,(w.rel_unframe s l).law⟩

def cols (l : I) : (A.cof.matRep p).V.Z1 :=
  (A.cof.matRep p).inc.Z1 (w.colsZ s l)

lemma cols_apply (l g) :
    w.cols s l g = (algebraMap R K) ∘ ((w.frame R).symm (z l g)) :=
  rfl

lemma cols_frame (l g) :
    w.frame K (w.cols s l g) = algebraMap R K ∘ (z l g) := by
  rw [cols_apply,frame_map,LinearEquiv.apply_symm_apply]

lemma cols_arch (l) : w.cols s l qbarConj = 0 := by
  apply (w.frame K).injective
  rw [cols_frame,(s l).arch,map_zero]
  exact funext fun _ => map_zero _

include h in
lemma eyelet_key (l g) :
    A.keyPlus p (w.plus h l) g =
      algebraMap R K ∘ ((w.frame R).symm (eyelet ρ y l g)) := by
  let c : A.cofShape → R := Int.castRingHom R ∘ (w.plus h l).val
  have hc : w.frame R c = fun t => if t.1 = l then (y t.2 : R) else 0 := by
    rw [frame_map]
    funext ⟨i,a⟩; simp [frame_plus]
  have hc' : A.cof.inc K (w.plus h l).val = algebraMap R K ∘ c :=
    funext fun _ => (map_intCast _ _).symm
  rw [eyelet,post,act_eq, ← hc,map_sub,w.unframe_act,LinearEquiv.symm_apply_apply]
  erw [AV.keyPlus_apply,hc']
  funext t
  rw [Function.comp_apply,Pi.sub_apply,Pi.sub_apply,map_sub,RingHom.map_mulVec]
  rfl

include h

abbrev keys := A.keys p (w.plus h) (w.cols s)

lemma gain (hi : LinearIndependent K (w.keys h s)) :
    Yield S ρ y z (A.cof.Mag S p (w.keys h s)) :=
  ⟨A.cof,w.frame R,_,w.small h,w.frame_act p,w.eyelet_key h,w.cols_apply s,hi,rfl⟩

end Weave
end BSD.P6.Twill

end OAI.NumberTheory.BirchSwinnertonDyer
