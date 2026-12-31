module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Glass.Cup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Glass.Ram
import Mathlib.Algebra.CharP.Lemmas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitRing.BasicAlgebra

/-!
# Residue levels on the spectral coefficient extension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Glass

/-! ## Spectral projectors -/

section

open Film

namespace Cup

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {W : Type*} [CommRing W] {O : Type} [CommRing O]
  (b : Frame O) (P : CellCuts E W)


def cuts (b : Frame O) (P : CellCuts E W) : CellCuts E (Cup W O) where
  proj c := push O (P.proj c)
  proj_top x := ext b fun i => by rw [part_push,P.proj_top]
  proj_bot x := ext b fun i => by rw [part_push,P.proj_bot,map_zero]
  proj_proj c d x := ext b fun i => by rw [part_push,part_push,part_push,P.proj_proj]
  sum_proj h x := ext b fun i => by simp only [map_sum,part_push]; exact P.sum_proj h _
  prod_disjoint := by
    classical
    intro ι s c d x hx h
    let term i j := sap O (part b j (x i)) * oil W (b.unit j)
    have ex (i) : x i = ∑ j, term i j := unfold_eq b _
    simp_rw [ex]
    rw [Finset.prod_sum,map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    let q i := if hi : i ∈ s then p i hi else Classical.arbitrary _
    have e : (∏ i ∈ s.attach, term i (p i i.property)) = ∏ i ∈ s, term i (q i) := by
      rw [← Finset.prod_attach s]
      exact Finset.prod_congr rfl (fun i _ => by simp [q])
    rw [e]
    unfold term
    rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod,push_pair]
    have each (i) (hi : i ∈ s) :
        P.proj (c i) (part b (q i) (x i)) = part b (q i) (x i) := by
      rw [← part_push,hx i hi]
    rw [P.prod_disjoint s each h,map_zero,zero_mul]

lemma part_proj (c) (x) (i) :
    part b i ((cuts b P).proj c x) = P.proj c (part b i x) :=
  part_push ..

end Cup

end

/-!
## The uniformizer criterion in the residue coefficient extension

If S carries a Frobenius automorphism lifting Frobenius modulo p, then S⊗O is
reduced modulo the uniformizer: a positive power of this automorphism agrees
with Frobenius (raised to that power) modulo the uniformizer.
-/

section

open Film

variable {p e : ℕ} [Fact p.Prime] {S : Type 1} [CommRing S]
    {O : Type} [CommRing O] {u : O}


variable [Algebra ℤ_[p] S]

instance : Algebra ℤ_[p] (Cup S O) :=
  ((sap O).comp (algebraMap ℤ_[p] S)).toAlgebra

namespace Ram
variable (h : Ram p e u)
include h

lemma dvd_p : oil S u ∣ (p : Cup S O) :=
  (dvd_pow_self _ h.pos.ne').trans (h.power _).1

lemma regular (b : Frame O) (hp : IsLeftRegular (p : S)) : IsLeftRegular (oil S u) := by
  obtain ⟨v,hv⟩ := h.dvd_p (S := S)
  intro x y hxy
  apply Cup.sap_regular b hp
  beta_reduce
  rw [map_natCast, hv, mul_comm (oil S u), mul_assoc, mul_assoc]
  exact congrArg (v * ·) hxy

/-- An inverse modulo p suffices. -/
lemma radical (ψ : S →+* S) (hψ : ∀ x, (p : S) ∣ (ψ x)^p - x)
    (x : Cup S O) (hx : oil S u ∣ x^p) :
    oil S u ∣ x := by
  let I := Ideal.span {oil S u}
  let f := Ideal.Quotient.mk I
  have eq (y) : oil S u ∣ y ↔ f y = 0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  rw [eq]
  cases subsingleton_or_nontrivial (Cup S O ⧸ I)
  · exact Subsingleton.elim ..
  have : CharP (Cup S O ⧸ I) p := by
    rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast f]
    exact (eq _).mp h.dvd_p
  have inv (s) : f (sap O (ψ s)) ^ p = f (sap O s) := by
    rw [← sub_eq_zero, ← map_pow, ← map_sub, ← eq, ← map_pow, ← map_sub]
    apply h.dvd_p.trans
    simpa only [map_natCast] using map_dvd (sap O) (hψ s)
  have iter (s) (i : ℕ) : f (sap O ((ψ ^ i) s)) ^ p^i = f (sap O s) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', pow_mul]
      change (f (sap O (ψ _)) ^ p) ^ _ = _
      rwa [inv]
  obtain ⟨n,hn,fix⟩ := h.periodic (oil S)
  let m := Cup.map O (ψ ^ n)
  have ok (y) : f (m y) ^ p^n = f y := by
    induction y using Cup.induction with
    | pair s a =>
      have ha := (eq _).mp (fix a)
      rw [map_sub, map_pow, sub_eq_zero] at ha
      unfold m
      rw [map_mul,Cup.map_sap,Cup.map_oil,map_mul,mul_pow,iter,ha,map_mul]
    | add x y ix iy => rw [map_add,map_add,map_add,add_pow_char_pow,ix,iy]
  rw [← ok x, ← map_pow, ← map_pow, ← eq]
  have := map_dvd m (hx.trans (pow_dvd_pow x (Nat.le_self_pow hn.ne' p)))
  rw [show m (oil S u) = _ from Cup.map_oil ..] at this
  exact this

omit h in
lemma cancel {A : Type*} [Monoid A] {a b c : A} (h : IsLeftRegular a) :
    a*b ∣ a*c ↔ b ∣ c := by
  constructor
  · rintro ⟨x,hx⟩; rw [mul_assoc] at hx; exact ⟨_,h hx⟩
  · exact fun hd => mul_dvd_mul_left _ hd

lemma step (b : Frame O) (hp : IsLeftRegular (p : S))
    (ψ : S →+* S) (hψ : ∀ x, (p : S) ∣ (ψ x)^p - x)
    {n : ℕ} {x : Cup S O} (hx : oil S u ^ n ∣ x)
    (high : oil S u ^ (p*n+1) ∣ x^p) :
    oil S u ^ (n+1) ∣ x := by
  have reg := h.regular b hp
  obtain ⟨y,rfl⟩ := hx
  rw [pow_succ,mul_comm p,pow_mul,mul_pow,cancel ((reg.pow n).pow p)] at high
  rw [pow_succ,cancel (reg.pow n)]
  exact h.radical ψ hψ y high

end Ram

end

/-! ## Levels -/

open Film DigitRing

variable {p e : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {u : O}
    {A : Type 1} [NormedCommRing A] [NormedAlgebra (Cp p) A]
    [NormPowClass A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A]

local notation "W" => DigitRing p A
local notation "S" => Residue p A

/-- Residue level: uniformizer-adic divisibility after digitwise residue. -/
def level (u : O) (n : ℕ) : Ideal (Cup W O) :=
  Ideal.comap (Cup.map O residue) (Ideal.span {oil S u ^ n})

namespace level

lemma mem (n) (x : Cup W O) :
    x ∈ level u n ↔ oil S u ^ n ∣ Cup.map O residue x :=
  Ideal.mem_span_singleton

lemma init (x : Cup W O) : x ∈ level u 0 := by simp [mem]

lemma mono {m n} (h : m ≤ n) {x : Cup W O} (hx : x ∈ level u n) :
    x ∈ level u m := by
  rw [mem] at *
  exact (pow_dvd_pow _ h).trans hx

lemma mul {m n} {x y : Cup W O} (hx : x ∈ level u m) (hy : y ∈ level u n) :
    x*y ∈ level u (m+n) := by
  rw [mem] at *
  rw [pow_add,map_mul]
  exact mul_dvd_mul hx hy

variable [DigitRing.Laws p A]

private lemma lift : ∃ ψ : S →+* S, ∀ x, (p : S) ∣ (ψ x)^p - x := by
  let g : W →+* S := residue.comp phi.symm.toRingHom
  have h : RingHom.ker residue ≤ RingHom.ker g := by
    intro x hx
    change residue (phi.symm x) = 0
    rw [residue_eq_zero]
    intro k
    have t := (residue_eq_zero _).mp hx k
    have e := depth_phi_zpow k 1 (phi.symm x)
    rw [zpow_one, RingEquiv.apply_symm_apply] at e
    rw [e] at t
    exact pos_of_mul_pos_right t bot_le
  refine ⟨residue.liftOfSurjective residue_surjective ⟨g,h⟩, fun y => ?_⟩
  obtain ⟨x,rfl⟩ := residue_surjective y
  rw [← RingHom.comp_apply, RingHom.liftOfSurjective_comp]
  change (p : S) ∣ (residue (phi.symm x))^p - residue x
  have d := map_dvd residue (phi_mod (phi.symm x))
  rw [map_natCast,map_sub,RingEquiv.apply_symm_apply,map_pow] at d
  exact (dvd_sub_comm ..).mp d


lemma push (b : Frame O) (f : W →ₗ[AinfC p] W) {x : Cup W O} {n}
    (hx : x ∈ level u n) :
    Cup.push O f.toAddMonoidHom x ∈ level u n := by
  rw [mem] at *
  obtain ⟨y,hy⟩ := hx
  obtain ⟨z,rfl⟩ := Cup.map_surjective residue_surjective y
  let t := x - oil W (u^n) * z
  have hz : Cup.map O residue t = 0 := by
    unfold t
    rw [map_sub, map_mul, Cup.map_oil,map_pow,hy,sub_self]
  have hz' : Cup.map O residue (Cup.push O f.toAddMonoidHom t) = 0 := by
    refine Cup.ext b fun i => ?_
    rw [Cup.part_map,Cup.part_push,map_zero,residue_eq_zero]
    have hi : residue (Cup.part b i t) = 0 := by rw [← Cup.part_map,hz,map_zero]
    intro k; exact lt_of_lt_of_le ((residue_eq_zero _).mp hi k) (depth_map_le k f _)
  unfold t at hz'
  rw [map_sub,map_sub,sub_eq_zero,Cup.push_oil_mul,map_mul,Cup.map_oil,map_pow] at hz'
  exact ⟨_,hz'⟩

variable (h : Ram p e u) (b : Frame O)
include h

omit [DigitRing.Laws p A] in
lemma prime : (p : Cup W O) ∈ level u e := by
  rw [mem,map_natCast]
  exact (h.power _).1

include b

lemma shift (x : Cup W O) (n) :
    oil W u * x ∈ level u (n+1) ↔ x ∈ level u n := by
  rw [mem,mem,map_mul,Cup.map_oil,pow_succ']
  exact Ram.cancel (h.regular b Residue.p_regular.1)


lemma root (x : Cup W O) (n)
    (hx : x ∈ level u n) (high : x^p ∈ level u (p*n+1)) :
    x ∈ level u (n+1) := by
  rw [mem] at *
  rw [map_pow] at high
  obtain ⟨ψ,hψ⟩ := lift (p := p) (A := A)
  exact h.step b Residue.p_regular.1 ψ hψ hx high

lemma critical (x : Cup W O) (n) :
    x ∈ level u (e*n) ↔ ∀ i, 0 < depth n (Cup.part b i x) := by
  have eq (y : Cup S O) : (oil S u ^ e)^n ∣ y ↔ (p : Cup S O)^n ∣ y :=
    ⟨fun d => (pow_dvd_pow_of_dvd (h.power _).2 n).trans d,
      fun d => (pow_dvd_pow_of_dvd (h.power _).1 n).trans d⟩
  rw [mem,pow_mul,eq, ← map_natCast (sap O), ← map_pow,Cup.dvd_iff b]
  simp only [Cup.part_map,dvd_residue]

end level

end Glass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
