module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Singer
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Structure calculations in the finite GL₂
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Auto Auto.GL2

variable {q : Nat.Primes}

local notation "k" => ZMod q
local notation "G" => GL2 k
local notation "K" => AlgebraicClosure k
local notation "ι" => algebraMap k K

namespace Singer

private def spec (g : G) (x y : K) : Prop :=
  ι g.mat.trace = x+y ∧ ι g.mat.det = x*y

open Polynomial in
private lemma exists_spec (g : G) : ∃ x y : K, spec g x y := by
  obtain ⟨x,h⟩ := IsAlgClosed.exists_aeval_eq_zero K
    (C 1 * X ^ 2 + C (-g.mat.trace) * X + C g.mat.det) (by
      rw [degree_quadratic one_ne_zero]; norm_num)
  simp at h
  exact ⟨x,_,(add_sub_cancel _ _).symm,by linear_combination h⟩

variable {n g : GL2 (ZMod q)} {x y : AlgebraicClosure (ZMod q)}

private lemma spec.ne (h : spec g x y) : x ≠ 0 ∧ y ≠ 0 := by
  rw [← mul_ne_zero_iff,← h.2,det_mat]
  exact (map_ne_zero _).mpr g.det.ne_zero

private lemma spec.pow (h : spec g x y) (j : ℕ) :
    spec (g^j) (x^j) (y^j) := by
  constructor
  · have sqM : g.mat * g.mat = g.mat.trace • g.mat - g.mat.det • (1 : Matrix _ _ k) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;>
        ring
    induction j using Nat.twoStepInduction with
    | zero => norm_num [mat_one]; exact map_ofNat _ _
    | one => simpa using h.1
    | more j h0 h1 =>
      rw [pow_succ] at h1
      rw [pow_succ,pow_succ (n := j),mul_assoc,mat_mul,mat_mul,sqM,
        mul_sub,mul_smul_comm,mul_smul_comm,mul_one,← mat_mul,Matrix.trace_sub,
        Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,map_sub,
        map_mul,map_mul,h.1,h.2,h0,h1]
      ring
  · rw [det_mat,map_pow,Units.val_pow_eq_pow_val,map_pow,← det_mat,h.2,mul_pow]

private lemma spec.unique (h : spec g x y) {a b : K} (h' : spec g a b) :
    x = a ∧ y = b ∨ x = b ∧ y = a := by
  have ht := h.1.symm.trans h'.1
  have e : (x - a)*(x - b) = 0 := by
    linear_combination x * ht + h.2 - h'.2
  rw [mul_eq_zero,sub_eq_zero,sub_eq_zero] at e
  rcases e with rfl|rfl
  · left; exact ⟨rfl,add_left_cancel ht⟩
  · right; rw [add_comm a] at ht; exact ⟨rfl,add_left_cancel ht⟩

private lemma spec.frob (h : spec g x y) :
    spec g (x ^ q.val) (y ^ q.val) :=
  ⟨by rw [← add_pow_char,← h.1,← map_pow,ZMod.pow_card],
    by rw [← mul_pow,← h.2,← map_pow,ZMod.pow_card]⟩

private lemma spec.lower (h : spec g x y) (hx : x^q.val ≠ x) : g 1 0 ≠ 0 := by
  intro e
  have e' : spec g (ι (g 0 0)) (ι (g 1 1)) := by
    simp [spec,Matrix.trace_fin_two,Matrix.det_fin_two,e]
  apply hx
  rcases h.unique e' with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rw [← map_pow,ZMod.pow_card]

private lemma witness (hn : Singer n) :
    ∃ ζ : K, IsPrimitiveRoot ζ (q.val^2-1) ∧ spec n ζ (ζ^q.val) := by
  obtain ⟨ζ,h,t,d⟩ := hn
  exact ⟨ζ,h,t,d.trans (pow_succ' ..)⟩

private lemma sep (hx : IsPrimitiveRoot x (q.val^2-1)) : x^q.val ≠ x := by
  have h := q.prop.two_le
  intro e
  have hh : q.val + 1 < q.val^2 := by nlinarith
  have : q.val = 1 := hx.pow_inj (by omega) (by omega) (by rwa [pow_one])
  omega

lemma lower_left (hn : Singer n) : n 1 0 ≠ 0 := by
  obtain ⟨ζ,h,s⟩ := hn.witness
  exact s.lower (sep h)

private lemma col_ext (hn : Singer n) {a b : G}
    (ha : Commute a n) (hb : Commute b n) (h : ∀ i, a i 0 = b i 0) : a = b := by
  ext i j
  fin_cases j
  · exact h i
  · have e : (a*n) i 0 = (b*n) i 0 := by
      rw [ha.eq,hb.eq,mul_apply,mul_apply,h,h]
    rw [mul_apply,mul_apply,h,add_right_inj] at e
    exact mul_right_cancel₀ hn.lower_left e

private def col (g : G) : {v : Fin 2 → k // v ≠ 0} :=
  ⟨fun i => g i 0, by
    intro h
    have h' (i) : g i 0 = 0 := congrFun h i
    exact g.det.ne_zero (by simp [det_eq,h'])⟩

private lemma spec.scalar (h : spec g x y) (z : kˣ) (e : g = scalar z) : x = ι z := by
  subst g
  have h' : spec (scalar z) (ι z) (ι z) := by
    simp [spec,Matrix.trace_fin_two,Matrix.det_fin_two]
  exact (h.unique h').elim And.left And.left

lemma order_dvd (hn : Singer n) : q.val^2-1 ∣ orderOf n := by
  obtain ⟨ζ,h,s⟩ := hn.witness
  apply h.dvd_of_pow_eq_one
  rw [(s.pow _).scalar 1 (by rw [pow_orderOf_eq_one,map_one]),Units.val_one,map_one]

private lemma col_bij (hn : Singer n) :
    Function.Bijective (fun i : Fin (orderOf n) => col (n^i.val)) ∧
      orderOf n = q.val^2-1 := by
  have inj : Function.Injective (fun i : Fin (orderOf n) => col (n^i.val)) := by
    intro i j h
    apply Fin.ext
    exact pow_injOn_Iio_orderOf (x := n) i.isLt j.isLt
      (hn.col_ext ((Commute.refl n).pow_left _) ((Commute.refl n).pow_left _)
        (congrFun (congrArg Subtype.val h)))
  rw [Fintype.bijective_iff_injective_and_card]
  have h := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin, Ne, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_fun, ZMod.card] at h ⊢
  have e := le_antisymm h (Nat.le_of_dvd (orderOf_pos n) hn.order_dvd)
  exact ⟨⟨inj,e⟩,e⟩

lemma order (hn : Singer n) : orderOf n = q.val^2-1 := hn.col_bij.2

lemma transitive (hn : Singer n) {v : Fin 2 → k} (hv : v ≠ 0) :
    ∃ j : ℕ, ∀ i, (n^j) i 0 = v i := by
  have bij := hn.col_bij.1
  obtain ⟨i,h⟩ := bij.2 ⟨v,hv⟩
  exact ⟨_,congrFun (congrArg Subtype.val h)⟩

lemma centralizer (hn : Singer n) (h : Commute g n) : ∃ j : ℕ, n^j = g := by
  obtain ⟨j,hj⟩ := hn.transitive (col g).prop
  exact ⟨j,hn.col_ext ((Commute.refl n).pow_left _) h hj⟩

lemma factor (hn : Singer n) (g : G) :
    ∃ (j : ℕ) (b : G), b 1 0 = 0 ∧ g = n^j * b := by
  obtain ⟨j,hj⟩ := hn.transitive (col g).prop
  change ∀ i, _ = g i 0 at hj
  exact ⟨j,_,by rw [mul_apply,← hj,← hj,← mul_apply,inv_mul_cancel]; rfl,
    (mul_inv_cancel_left (n^j) g).symm⟩

lemma period (hn : Singer n) : n^(q.val+1) = scalar n.det := by
  obtain ⟨j,e⟩ := hn.centralizer (scalar_commute n.det n)
  obtain ⟨ζ,h,s⟩ := hn.witness
  have ord := hn.order.trans h.eq_orderOf
  have hp : 0 < orderOf ζ := ord ▸ orderOf_pos n
  rw [← e,pow_eq_pow_iff_modEq,ord,Nat.ModEq]
  refine pow_injOn_Iio_orderOf (x := ζ) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) ?_
  dsimp only
  rw [pow_mod_orderOf,pow_mod_orderOf,(s.pow j).scalar _ e,← det_mat,s.2,pow_succ']

private def companion (t : k) (d : kˣ) : G :=
  GL2.of 0 (-d) 1 t (by simp)

private lemma to_companion (hl : g 1 0 ≠ 0) :
    IsConj g (companion g.mat.trace g.det) := by
  symm
  rw [isConj_iff]
  refine ⟨GL2.of 1 (g 0 0) 0 (g 1 0) (by simpa using hl), ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply,companion,Matrix.trace_fin_two,det_eq] <;> ring

private lemma spec.conj (hs : spec g x y) (hl : g 1 0 ≠ 0)
    {g' : G} (hs' : spec g' x y) (hl' : g' 1 0 ≠ 0) : IsConj g g' := by
  refine (to_companion hl).trans ?_
  have ht := (ι).injective (hs.1.trans hs'.1.symm)
  have hd := (ι).injective (hs.2.trans hs'.2.symm)
  rw [det_mat,det_mat] at hd
  rw [ht,Units.ext hd]
  exact (to_companion hl').symm

private lemma resolve (hn : Singer n) (hne : x ≠ 0) (hx : x^q.val = x) :
    ∃ z : kˣ, ι z = x := by
  have hq := q.prop.two_le
  have : NeZero (q.val-1) := ⟨by omega⟩
  obtain ⟨ζ,h,s⟩ := hn.witness
  have hp : IsPrimitiveRoot (ι n.det) (q.val-1) := by
    rw [← det_mat,s.2,← pow_succ']
    exact h.pow (hn.order ▸ orderOf_pos n) (by simpa using Nat.sq_sub_sq q.val 1)
  have he : x^(q.val-1) = 1 :=
    mul_right_cancel₀ hne (by rw [← pow_succ,Nat.sub_add_cancel (by omega),hx,one_mul])
  obtain ⟨j,-,ej⟩ := hp.eq_pow_of_pow_eq_one he
  exact ⟨n.det^j,by rw [Units.val_pow_eq_pow_val,map_pow,ej]⟩

/-- Every class is upper-triangular or conjugate into the nonsplit torus. -/
lemma classes (hn : Singer n) (g : G) :
    (∃ b : G, b 1 0 = 0 ∧ IsConj g b) ∨
    (∃ j : ℕ, ¬ (q.val+1) ∣ j ∧ IsConj g (n^j)) := by
  by_cases hl : g 1 0 = 0
  · left; exact ⟨_,hl,IsConj.refl _⟩
  obtain ⟨x,y,s⟩ := exists_spec g
  by_cases hx : x^q.val = x
  · left
    have hy : y^q.val = y :=
      add_left_cancel (a := x) (by rw [← s.1,s.frob.1,hx])
    obtain ⟨z,rfl⟩ := hn.resolve s.ne.1 hx
    obtain ⟨w,rfl⟩ := hn.resolve s.ne.2 hy
    let a : G := GL2.of z 0 1 w (by simp)
    refine ⟨swap * a * swap⁻¹, by simp [a,mul_apply],
      (s.conj hl (g' := a) ?_ (by simp [a])).trans (isConj_iff.mpr ⟨_,rfl⟩)⟩
    simp [spec,a,Matrix.trace_fin_two,Matrix.det_fin_two]
  · right
    obtain ⟨e,f⟩ := (s.frob.unique s).resolve_left (fun h => hx h.1)
    obtain ⟨ζ,h,sn⟩ := hn.witness
    have pos : 0 < q.val^2-1 := hn.order ▸ orderOf_pos n
    have : NeZero (q.val^2-1) := ⟨pos.ne'⟩
    have he : x^(q.val^2-1) = 1 :=
      mul_right_cancel₀ s.ne.1 (by
        rw [← pow_succ,Nat.sub_add_cancel (by omega),sq,pow_mul,e,f,one_mul])
    obtain ⟨j,-,ej⟩ := h.eq_pow_of_pow_eq_one he
    have snj := sn.pow j
    rw [← pow_mul ζ,mul_comm q.val,pow_mul,ej,e] at snj
    have hl' := snj.lower hx
    refine ⟨_,?_,s.conj hl snj hl'⟩
    rintro ⟨a,rfl⟩
    exact hl' (by rw [pow_mul,hn.period,← map_pow,scalar_apply]; rfl)

lemma orbit (hn : Singer n) {v w : Fin 2 → k} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ j : ℕ, (n^j).mat.mulVec v = w := by
  obtain ⟨a,ha⟩ := hn.transitive hv
  obtain ⟨b,hb⟩ := hn.transitive hw
  obtain ⟨j,hj⟩ := hn.centralizer
    (((Commute.refl n).pow_left b).mul_left (((Commute.refl n).pow_left a).inv_left))
  have e : (n^a).mat.mulVec (Pi.single 0 1) = v := by
    rw [Matrix.mulVec_single_one]
    exact funext ha
  exact ⟨j,by rw [← e,Matrix.mulVec_mulVec,← mat_mul,hj,inv_mul_cancel_right,
    Matrix.mulVec_single_one]; exact funext hb⟩

local notation "M" => Matrix (Fin 2) (Fin 2) k

lemma nonsingular (hn : Singer n) {A : M} (hA : A ≠ 0)
    {m : M} (h : A * n.mat = m * A) : A.det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  apply hA
  have p (j : ℕ) : A.mulVec ((n^j).mat.mulVec v) = 0 := by
    induction j with
    | zero => rwa [pow_zero,mat_one,Matrix.one_mulVec]
    | succ j ih =>
      rw [pow_succ',mat_mul,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h,
        ← Matrix.mulVec_mulVec,ih,Matrix.mulVec_zero]
  have allv (w) : A.mulVec w = 0 := by
    by_cases hw : w = 0
    · rw [hw,Matrix.mulVec_zero]
    obtain ⟨j,rfl⟩ := hn.orbit hv hw
    exact p j
  exact Matrix.ext_of_mulVec_single fun i => by rw [allv,Matrix.zero_mulVec]

private def rev (g : G) : G :=
  mk g.mat.transpose (by rw [Matrix.det_transpose,det_mat]; exact g.det.isUnit)

private lemma balance (hn : Singer n) (g : G) :
    ∃ b : G, b*n = rev n*b ∧ b*g = rev g*b := by
  let s (x : k × k × k) : M := !![x.1,x.2.1; x.2.1,x.2.2]
  let f (a : G) (x) := (s x * a.mat) 0 1 - (s x * a.mat) 1 0
  obtain ⟨u,v,hne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x => (f n x,f g x)) (by
    simp only [Fintype.card_prod,ZMod.card]
    simpa [mul_assoc] using Nat.mul_lt_mul_of_pos_left q.prop.one_lt
      (Nat.mul_pos q.prop.pos q.prop.pos))
  let A := s u - s v
  have hA : A ≠ 0 := by
    intro h
    have z (i j) := Matrix.ext_iff.mpr (sub_eq_zero.mp h) i j
    exact hne (Prod.ext (z 0 0) (Prod.ext (z 0 1) (z 1 1)))
  have h {a : G} (ha : f a u = f a v) : A * a.mat = a.mat.transpose * A := by
    have ht : A.transpose = A := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    suffices (A * a.mat).transpose = A * a.mat by
      rw [← this, Matrix.transpose_mul,ht]
    dsimp only [f] at ha
    dsimp only [A]
    rw [sub_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination -ha
    · linear_combination ha
  exact ⟨mk A (isUnit_iff_ne_zero.mpr (hn.nonsingular hA (h (congrArg Prod.fst e)))),
    mat_injective (h (congrArg Prod.fst e)), mat_injective (h (congrArg Prod.snd e))⟩

/-- Anti-homomorphism taking each element to a conjugate by the nonsplit torus. -/
lemma gelfand (hn : Singer n) :
    ∃ s : G → G, (∀ a b, s (a*b) = s b * s a) ∧
      ∀ a, ∃ j : ℕ, s a * n^j = n^j * a := by
  obtain ⟨b,hb,-⟩ := hn.balance n
  refine ⟨fun a => b⁻¹ * rev a * b,fun a c => ?_,fun a => ?_⟩
  · have e : rev (a*c) = rev c * rev a := mat_injective (Matrix.transpose_mul ..)
    simp [e,mul_assoc]
  · obtain ⟨c,hc,h⟩ := hn.balance a
    have hh : Commute (b⁻¹*c) n := by
      apply mul_left_cancel (a := b)
      rw [← mul_assoc, mul_inv_cancel_left,hc,← mul_assoc b,hb,mul_assoc,mul_inv_cancel_left]
    obtain ⟨j,hj⟩ := hn.centralizer hh
    exact ⟨j,by rw [hj,mul_assoc,mul_inv_cancel_left,mul_assoc,mul_assoc,h]⟩

end Singer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
