module

public import Mathlib.RingTheory.Nilpotent.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LogJet
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Slide.Residues


namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

namespace BSD.P5.Joint

namespace Slide
open IsNilpotent hiding pow_succ
open Finset

variable {R : Type*} [Ring R] [Module ℚ R]

private theorem der_exp (D : R →+ R) (hd : ∀ a b, D (a*b) = D a*b + a*D b)
    {x : R} (hx : IsNilpotent x) (hc : Commute x (D x)) : D (exp x) = D x * exp x := by
  have ho : D 1 = 0 := by simpa using (hd 1 1).symm
  have p (i : ℕ) : D (x^(i+1)) = (i+1:ℕ) • (D x * x^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, hd, ih, smul_mul_assoc, mul_assoc, ← pow_succ,
        (hc.pow_left (i+1)).eq, succ_nsmul _ (i+1)]
  obtain ⟨k,hk⟩ := hx
  conv_rhs => rw [exp_eq_sum hk]
  rw [exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ k) hk),
    map_sum, sum_range_succ', pow_zero, map_rat_smul D _ (1 : R), ho, smul_zero,
    add_zero, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_rat_smul, p, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_smul_comm]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

theorem conj_z {x z j : R} (hx : IsNilpotent x) (hz : x*z - z*x = j)
    (hj : Commute x j) : SemiconjBy (exp x) z (z + j) := by
  let D : R →+ R := ⟨⟨fun a => a*z - z*a, by simp⟩, by intros; noncomm_ring⟩
  change D x = j at hz
  subst j
  rw [SemiconjBy, add_mul, add_comm, ← sub_eq_iff_eq_add]
  exact der_exp D (by intros; dsimp [D]; noncomm_ring) hx hj

theorem semiconj_exp {x y t : R} (hx : IsNilpotent x) (hy : IsNilpotent y) (h : SemiconjBy t x y) :
    SemiconjBy t (exp x) (exp y) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l,hl⟩ := hy
  rw [exp_eq_sum (pow_eq_zero_of_le (le_max_left k l) hk),
    exp_eq_sum (pow_eq_zero_of_le (le_max_right k l) hl),
    SemiconjBy, mul_sum, sum_mul]
  exact sum_congr rfl (fun i _ => (h.pow_right i).smul_right _)

theorem conj_u {x u f : R} (hx : IsNilpotent x) (hf : IsNilpotent f)
    (hc : Commute x f) (hu : x*u = u*(x-f)) :
    SemiconjBy (exp x) (1 - u * exp f) (1 - u) := by
  refine SemiconjBy.sub_right (Commute.one_right _) ?_
  rw [SemiconjBy, ← mul_assoc, ← semiconj_exp (hc.isNilpotent_sub hx hf) hx hu.symm,
    sub_eq_add_neg, exp_add_of_commute hc.neg_right hx hf.neg,
    mul_assoc u, mul_assoc, exp_neg_mul_exp_self hf, mul_one]

/-- Finite logarithm in 1+n. -/
def Log (n : R) : R :=
  ∑ k ∈ range (nilpotencyClass n), (((-1:ℚ)^(k+1)) * (k:ℚ)⁻¹) • n^k

theorem commute_Log {x n : R} (h : Commute x n) : Commute x (Log n) := by
  rw [Log, Commute, SemiconjBy, mul_sum, sum_mul]
  exact sum_congr rfl (fun i _ => (h.pow_right i).smul_right _)

theorem nil_Log {n : R} (hn : IsNilpotent n) : IsNilpotent (Log n) := by
  apply Commute.isNilpotent_sum
  · intro i _
    by_cases hi : i = 0
    · simp [hi]
    exact (hn.pow_of_pos hi).smul _
  · exact fun i j _ _ => (((Commute.refl n).pow_pow _ _).smul_right _).smul_left _

section
open Common.Hodge Polynomial
variable {A : Type*} [CommRing A]
-- Re-record the elementary derivative identity from Common.Hodge.Log.
private lemma deriv_partial (h : NatUnits A) (f : A[X]) (n : ℕ) :
    f * derivative (logJet (n+1) f) =
      derivative f - (-1)^n * (f - 1)^n * derivative f := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : (-1 : A[X])^(n+1+1) * Ring.inverse ((n+1 : ℕ) : A[X]) =
        C ((-1 : A)^(n+1+1) * Ring.inverse ((n+1 : ℕ) : A)) := by
      rw [map_mul, map_pow, map_neg, map_one, map_inverse_natCast h]
    rw [logJet_succ, map_add, mul_add, ih, hi, derivative_C_mul, derivative_pow,
      Nat.add_sub_cancel, derivative_sub, derivative_one, sub_zero]
    rw [mul_assoc (C _), ← mul_assoc (C _), ← map_mul, mul_assoc _ (Ring.inverse _),
      Ring.inverse_mul_cancel _ (h _ (Nat.succ_ne_zero n)), mul_one,
      map_pow, map_neg, map_one]
    ring


variable [Algebra ℚ A]

private theorem aux {n : A} {k : ℕ} (hn : n^k = 0) :
    exp (logJet k (1 + n)) = 1 + n := by
  let f : A[X] := 1 + C n * X
  have hf : (f - 1)^k = 0 := by simp [f, mul_pow, ← map_pow, hn]
  let x := logJet (k+1) f
  have dx : f * derivative x = derivative f := by
    rw [deriv_partial (natUnits ℚ), hf, mul_zero, zero_mul, sub_zero]
  have hx : IsNilpotent x := by
    have : f - 1 ∣ x := by simpa [x] using dvd_logJet_sub (Nat.succ_pos k) f
    obtain ⟨g,hg⟩ := this
    exact ⟨k, by rw [hg, mul_pow, hf, zero_mul]⟩
  have de : derivative (exp (-x)) = -derivative x * exp (-x) := by
    rw [← _root_.map_neg]
    exact der_exp derivative.toAddMonoidHom (fun _ _ => derivative_mul) hx.neg (Commute.all ..)
  have d : derivative (f * exp (-x)) = 0 := by
    rw [derivative_mul, de, ← mul_assoc f, mul_neg, dx, neg_mul, add_neg_cancel]
  have : IsAddTorsionFree A := by
    constructor
    intro m hm a b h
    change m • a = m • b at h
    rw [nsmul_eq_mul, nsmul_eq_mul] at h
    exact (natUnits ℚ m hm).mul_left_cancel h
  have e : evalRingHom 1 (f * exp (-x)) = evalRingHom 0 (f * exp (-x)) := by
    rw [eq_C_of_derivative_eq_zero d]; simp
  rw [map_mul, map_mul] at e
  have hp : NatUnits A[X] := (natUnits ℚ).map (C (R := A))
  conv_rhs at e => rw [hx.neg.map_exp, _root_.map_neg, map_logJet hp]
  have hz : evalRingHom 0 f = 1 := by simp [f]
  rw [hz, logJet_one_right, neg_zero, exp_zero, mul_one] at e
  have ho : evalRingHom 1 f = 1 + n := by simp [f]
  have e' : evalRingHom 1 (exp x) = evalRingHom 1 f := by
    conv_lhs => rw [← one_mul (evalRingHom _ _)]; lhs; rw [← e]
    rw [mul_assoc, ← map_mul (evalRingHom _) (exp (-x)), hx.exp_neg_mul_exp_self, map_one, mul_one]
  rw [hx.map_exp, map_logJet hp, ho, logJet_eq (Nat.le_succ k) (by simpa)] at e'
  exact e'

private theorem aux' {n : A} {k : ℕ} (hn : n^k = 0) :
    exp (∑ i ∈ range k, (((-1:ℚ)^(i+1)) * (i:ℚ)⁻¹) • n^i) = 1 + n := by
  convert aux hn using 2
  rw [logJet, add_sub_cancel_left]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Algebra.smul_def, map_mul, map_pow, _root_.map_neg, map_one, ← Ring.inverse_eq_inv,
    map_inverse_natCast (NatUnits.field ℚ)]


private theorem descend (f : A →+* R) (hf : Function.Injective f) (a : A)
    (hn : IsNilpotent (f a)) : exp (Log (f a)) = 1 + f a := by
  have hc : nilpotencyClass a = nilpotencyClass (f a) := by
    unfold nilpotencyClass
    simp_rw [← map_pow, map_eq_zero_iff f hf]
  have ha : IsNilpotent a := ⟨_,hf (by rw [map_pow,map_zero]; exact pow_nilpotencyClass hn)⟩
  have e : exp (Log a) = 1 + a := aux' (pow_nilpotencyClass ha)
  have h := congrArg f e
  rw [(nil_Log ha).map_exp] at h
  simpa only [Log, hc, map_sum, map_rat_smul, map_pow, map_add, map_one] using h

end

open scoped IsMulCommutative in
theorem exp_Log {n : R} (hn : IsNilpotent n) : exp (Log n) = 1 + n := by
  let : Algebra ℚ R := Algebra.ofModule smul_mul_assoc mul_smul_comm
  let A := Algebra.adjoin ℚ {n}
  have : IsMulCommutative A := Algebra.isMulCommutative_adjoin ℚ (by simp)
  let a : A := ⟨n,Algebra.subset_adjoin rfl⟩
  exact descend A.val.toRingHom Subtype.val_injective a hn

end Slide
end BSD.P5.Joint
end
end

/-! Differentiation implements the nilpotent translation. -/

@[expose] public section
noncomputable section

namespace BSD.P5.Joint

variable {A R : Type*} [Ring A] [Algebra ℂ A] [Ring R]
variable {M : Mask} {F : A} {L : ℂ}

local instance : Module ℚ A := Module.restrictScalars _ ℂ _

namespace Mask
open Slide IsNilpotent

def n (M : Mask) (F : A) (i : M.roots) :=
  i.val⁻¹ • ((F - algebraMap ℂ A i.val) * M.e F i)

def J (M : Mask) (L : ℂ) (F : A) (i : M.roots) :=
  L⁻¹ • Log (M.n F i)

lemma commute_J (L : ℂ) {b : A} (hb : Commute b F) (i : M.roots) :
    Commute b (M.J L F i) :=
  (commute_Log (((hb.sub_right (Commute.symm (Algebra.commutes i.val b))).mul_right
    (M.commute hb i)).smul_right _)).smul_right _

namespace Kills

variable (h : M.Kills F) (i : M.roots)
include h

lemma n_nil : IsNilpotent (M.n F i) := (h.nil i).smul _
lemma J_nil (L) : IsNilpotent (M.J L F i) := (nil_Log (h.n_nil i)).smul _

lemma exp_J (l : L ≠ 0) :
    algebraMap ℂ A i.val * exp (L • M.J L F i) * M.e F i = F * M.e F i := by
  rw [J, smul_inv_smul₀ l, exp_Log (h.n_nil i), ← Algebra.smul_def, n,
    smul_add, smul_inv_smul₀ (M.nz i), add_mul, mul_assoc, (h.idem i).eq, sub_mul,
    Algebra.smul_def,mul_one,add_sub_cancel]

lemma J_zero (s : M.P.Separable) (L) : M.J L F i = 0 := by
  have t : Log (0 : A) = 0 := Finset.sum_eq_zero (fun k _ => by
    cases k <;> simp)
  rw [J,n,sub_mul,h.eigen s i,← Algebra.smul_def,sub_self,smul_zero,t,smul_zero]

end Kills
end Mask

namespace Slide
open IsNilpotent

structure Media (L : ℂ) (A R : Type*) [Ring A] [Algebra ℂ A] [Ring R] where
  nz : L ≠ 0
  g : A →+* R
  z : R
  U : R
  D : R
  cz a : Commute (g a) z
  cu a : Commute (g a) U
  cd a : Commute (g a) D
  dz : D*z - z*D = 1
  du : D*U = U*D - U*g (algebraMap ℂ A L)

namespace Media
variable (m : Media L A R) (h : M.Kills F) (i : M.roots)

def d (F : A) := 1 - m.U * m.g F
abbrev scalar (x : ℂ) := algebraMap ℂ A x
def dx (x : ℂ) := m.d (scalar x)

structure Passage (M : Mask) (F : A) where
  t : M.roots → R
  r : M.roots → R
  fwd i : SemiconjBy (t i) (m.d F) (m.dx i.val)
  back i : SemiconjBy (r i) (m.dx i.val) (m.d F)
  diag i : t i * r i = m.g (M.e F i)
  off {i j} : i ≠ j → t j * r i = 0
  total : ∑ i, r i * t i = 1
  coeff {b} : Commute b F → ∀ i, Commute (m.g b) (t i)
  var i : SemiconjBy (t i) m.z (m.z + m.g (M.J L F i))

section

def x (F : A) (i : M.roots) := m.g (M.J L F i) * m.D

lemma commute_x {b : A} (hb : Commute b F) : Commute (m.g b) (m.x F i) :=
  ((Mask.commute_J L hb i).map m.g).mul_right (m.cd b)

include h
lemma nil : IsNilpotent (m.x F i) :=
  (m.cd _).isNilpotent_mul_right ((h.J_nil i L).map m.g)

variable [Module ℚ R]

lemma z_exp :
    SemiconjBy (exp (m.x F i)) m.z (m.z + m.g (M.J L F i)) :=
  conj_z (m.nil h i) (by
    rw [x, mul_assoc, (m.cz _).symm.left_comm, ← mul_sub,m.dz,mul_one])
    ((m.commute_x i (M.commute_J L (.refl _) i).symm).symm)

def substitute (L : ℂ) (F : A) (i : M.roots) : A :=
  scalar i.val * exp (L • M.J L F i)

lemma d_exp :
    SemiconjBy (exp (m.x F i)) (m.d (substitute L F i)) (m.dx i.val) := by
  have hf := (h.J_nil i L).smul L
  have c := (M.commute_J L (.refl F) i).symm.smul_left L
  rw [d, substitute, map_mul, hf.map_exp, ← mul_assoc]
  refine conj_u (m.nil h i) (hf.map m.g) ((m.commute_x i c).symm) ?_
  rw [(m.cu _).symm.eq,((m.commute_x i (Algebra.commutes i.val F))).symm.left_comm,mul_assoc]
  congr 1
  rw [x,mul_assoc,m.du,← mul_sub,(m.cu _).left_comm,mul_sub (m.g _), ← map_mul,
    ← Algebra.commutes L, ← Algebra.smul_def]

omit h [Module ℚ R] in
lemma d_g {a b c} (ha : SemiconjBy a b c) :
    SemiconjBy (m.g a) (m.d b) (m.d c) :=
  SemiconjBy.sub_right (Commute.one_right _)
    (SemiconjBy.mul_right (m.cu a) (ha.map m.g))

omit [Module ℚ R] in
lemma sub_comm : Commute (M.e F i) (substitute L F i) := by
  have hf := (h.J_nil i L).smul L
  exact Commute.mul_right (Commute.symm (Algebra.commutes _ _))
    (semiconj_exp hf hf ((M.commute_J L (M.commute (.refl F) i).symm i).smul_right _))

lemma commute_exp {b : A} (hb : Commute b F) : Commute (m.g b) (exp (m.x F i)) :=
  semiconj_exp (m.nil h i) (m.nil h i) (m.commute_x i hb)

def make (h : M.Kills F) : m.Passage M F where
  t i := exp (m.x F i) * m.g (M.e F i)
  r i := m.g (M.e F i) * exp (-m.x F i)
  fwd i := (m.d_exp h i).mul_left (m.d_g (by
    rw [SemiconjBy,← (M.commute (.refl F) i).eq,substitute,h.exp_J i m.nz]))
  back i := by
    apply SemiconjBy.mul_left (y := m.d (substitute L F i))
    · exact m.d_g (by rw [SemiconjBy,(sub_comm (L := L) h i).eq,substitute,h.exp_J i m.nz])
    · let u : Rˣ := ⟨_,_,(m.nil h i).exp_mul_exp_neg_self,(m.nil h i).exp_neg_mul_exp_self⟩
      exact SemiconjBy.units_inv_symm_left (a := u) (m.d_exp h i)
  diag i := by
    rw [← mul_assoc,mul_assoc (exp _),← map_mul,(h.idem i).eq,
      ← (m.commute_exp h i (M.commute (.refl F) i).symm).eq,mul_assoc,
      (m.nil h i).exp_mul_exp_neg_self,mul_one]
  off {i j} g := by
    rw [← mul_assoc,mul_assoc (exp _),← map_mul,h.off g.symm,map_zero,mul_zero,zero_mul]
  total := by
    refine Eq.trans ?_ (show ∑ i, m.g (M.e F i) = 1 by rw [← map_sum,h.total,map_one])
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc,← mul_assoc (exp _),(m.nil h i).exp_neg_mul_exp_self,one_mul,
      ← map_mul,(h.idem i).eq]
  coeff hb i := (m.commute_exp h i hb).mul_right ((M.commute hb i).map _)
  var i := (m.z_exp h i).mul_left (m.cz _)

end

/-- Blockwise nilpotent translation. -/
def pass (h : M.Kills F) : m.Passage M F :=
  letI : Module ℚ R := Module.compHom R (m.g.comp ((algebraMap ℂ A).comp (algebraMap ℚ ℂ)))
  m.make h

end Media

open _root_.CategoryTheory CategoryTheory Limits Preadditive

variable {C : Type*} [Category* C] [Abelian C] {O K H : C}

structure Readout (m : Media L A (End O)) (κ : ℂ → Type) [∀ x, Fintype (κ x)]
    (point : ∀ x, κ x → ℂ) (a : A →+* End K) where
  ev (x : ℂ) (k : κ x) : O ⟶ K
  coeff x k b : m.g b ≫ ev x k = ev x k ≫ a b
  var x k : m.z ≫ ev x k = ev x k ≫ a (algebraMap ℂ A (point x k))
  residue x : Residues (End.coeHom (m.dx x)) (ev x)

namespace Readout

variable {m : Media L A (End O)} {κ : ℂ → Type} [∀ x, Fintype (κ x)]
  {point : ∀ x, κ x → ℂ} {a : A →+* End K}

variable (r : Readout m κ point a) (p : m.Passage M F)

def chart : Charting (m.d F) (fun i => a (M.e F i)) (fun i => κ i.val) where
  diagonal i := m.dx i.val
  to_ i := p.t i
  fro i := p.r i
  sq_to := p.fwd
  sq_fro := p.back
  total := p.total
  off h := p.off h
  ev i := r.ev i.val
  diag i k := by rw [← Category.assoc,← End.mul_def,p.diag,r.coeff]
  residues i := r.residue i.val

end Readout

/-- Residue coordinates, including action of the variable. -/
structure Stageplay (M : Mask) (F : A) (L : ℂ)
    (κ : ℂ → Type) [∀ x, Fintype (κ x)] (point : ∀ x, κ x → ℂ)
    (a : A →+* End K) (g : A →+* End O) (z : End O) (q : O ⟶ H)
    extends Seats H (fun ik : Σ i : M.roots, κ i.val => a (M.e F ik.1)) where
  coeff {b : A} {c : H ⟶ H} : Commute b F → g b ≫ q = q ≫ c →
    ∀ i, c ≫ proj i = proj i ≫ a b
  var {c : H ⟶ H} : z ≫ q = q ≫ c →
    ∀ i k, c ≫ proj ⟨i,k⟩ = proj ⟨i,k⟩ ≫ a (algebraMap ℂ A (point i.val k) + M.J L F i)

variable {κ : ℂ → Type} [∀ x, Fintype (κ x)]
  {point : ∀ x, κ x → ℂ} {a : A →+* End K} {q : O ⟶ H}

def Readout.stageplay {m : Media L A (End O)} (r : Readout m κ point a) (p : m.Passage M F)
    (s : IsSES (m.d F) q) : Stageplay M F L κ point a m.g m.z q where
  toSeats := (r.chart p).seats s
  coeff {b c} hb h := by
    have := s.epi
    rintro ⟨i,k⟩
    rw [← cancel_epi q,← Category.assoc,← h,Category.assoc,Charting.proj,
      Charting.proj_assoc]
    change _ ≫ p.t i ≫ r.ev _ k = (p.t i ≫ r.ev _ k) ≫ _
    rw [← Category.assoc,← End.mul_def,← (p.coeff hb i).eq,End.mul_def,
      Category.assoc,r.coeff,Category.assoc]
  var {c} h i k := by
    have := s.epi
    rw [← cancel_epi q,← Category.assoc,← h,Category.assoc,Charting.proj,
      Charting.proj_assoc]
    change _ ≫ p.t i ≫ r.ev _ k = (p.t i ≫ r.ev _ k) ≫ _
    erw [← Category.assoc,← End.mul_def,p.var,End.mul_def,
      Category.assoc,add_comp,r.var,r.coeff,← comp_add,← map_add,Category.assoc]
    rfl

end Slide
end BSD.P5.Joint

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
