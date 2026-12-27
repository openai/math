module
import Mathlib.Algebra.CharP.Lemmas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Common

/-- Locally nilpotent additive operator. -/
def Smolder {A : Type*} [AddCommGroup A] (t : AddMonoid.End A) : Prop :=
  ∀ x : A, ∃ n : ℕ, (t ^ n) x = 0

namespace Smolder

variable {A : Type*} [AddCommGroup A] {t : AddMonoid.End A} (h : Smolder t)

/-- Induction from zero by inverse images. -/
@[elab_as_elim]
lemma induction (h : Smolder t) {P : A → Prop}
    (zero : P 0) (step : ∀ x, P (t x) → P x) (x : A) : P x := by
  obtain ⟨n,hn⟩ := h x
  induction n generalizing x with
  | zero => rw [show x = 0 from hn]; exact zero
  | succ n ih =>
    rw [pow_succ] at hn
    exact step x (ih (t x) hn)

lemma mul_op (s t : AddMonoid.End A) (x : A) : (s*t) x = s (t x) := rfl
lemma diff (s : AddMonoid.End A) (x : A) : (s-1) x = s x - x := rfl
lemma add_op (s t : AddMonoid.End A) (x : A) : (s+t) x = s x + t x := rfl

lemma diff_pow (s : AddMonoid.End A) {p : ℕ} (hp : Nat.Prime p) (a : ℕ)
    (x : A) (hx : p • x = 0) :
    ((s-1)^(p^a)) x = (s^(p^a)) x - x := by
  obtain ⟨r,e⟩ := (Commute.one_right (s-1)).exists_add_pow_prime_pow_eq hp a
  rw [sub_add_cancel, one_pow, mul_one, mul_assoc] at e
  rw [e, add_op, add_op, mul_op, AddMonoid.End.one_apply,
    AddMonoid.End.natCast_apply, ← map_nsmul, hx, map_zero, add_zero, add_sub_cancel_right]

lemma of_prime_power (s : AddMonoid.End A) {p : ℕ} (hp : Nat.Prime p)
    (hA : ∀ x : A, ∃ k : ℕ, p^k • x = 0) {a : ℕ} (hs : s^(p^a) = 1) :
    Smolder (s-1) := by
  intro x
  obtain ⟨k,hk⟩ := hA x
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_smul] at hk
    exact ⟨0,hk⟩
  | succ k ih =>
    rw [pow_succ, mul_smul] at hk
    obtain ⟨i,hi⟩ := ih (p • x) hk
    rw [map_nsmul] at hi
    use p^a+i
    rw [pow_add,mul_op,diff_pow s hp a _ hi, hs]
    simp

lemma sum_op {ι : Type*} (S : Finset ι) (f : ι → AddMonoid.End A) (x : A) :
    (∑ i ∈ S, f i) x = ∑ i ∈ S, f i x :=
  map_sum (AddMonoidHom.eval x) f S

abbrev Im (t : AddMonoid.End A) := t.range
abbrev K (t : AddMonoid.End A) := t.ker

lemma im {x : A} : x ∈ Im t ↔ ∃ y, t y = x := Iff.rfl
lemma inK {x : A} : x ∈ K t ↔ t x = 0 := Iff.rfl

lemma multiple_in_range (s : AddMonoid.End A) {n : ℕ}
    (hN : ∑ i ∈ Finset.range n, s^i = 0) (k : ℕ) (x : A) :
    n^k • x ∈ Im ((s-1)^k) := by
  let q := QuotientAddGroup.mk' (s-1).range
  have e (y : A) : q (s y) = q y := by
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨y,rfl⟩
  have f (y : A) (i : ℕ) : q ((s^i) y) = q y := by
    induction i with
    | zero => rfl
    | succ i ih => rwa [pow_succ',mul_op,e]
  have g (y : A) : n • y ∈ Im (s-1) := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    have t := congrArg q (DFunLike.congr_fun hN y)
    rw [sum_op,map_sum] at t
    change q (n • y) = 0
    simp only [f] at t
    simpa using t
  induction k with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    obtain ⟨y,hy⟩ := im.mp ih
    obtain ⟨z,hz⟩ := im.mp (g y)
    apply im.mpr; use z
    rw [pow_succ,mul_op,hz,map_nsmul,hy,←mul_smul,pow_succ']

/-- Infinite-height subgroup. -/
def deep (t : AddMonoid.End A) := ⨅ n : ℕ, Im (t ^ n)

lemma mem_deep {x : A} : x ∈ deep t ↔ ∀ n : ℕ, x ∈ Im (t ^ n) := AddSubgroup.mem_iInf

lemma anti : Antitone (fun n : ℕ => Im (t ^ n)) := by
  intro n m h x hx
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y,rfl⟩ := im.mp hx
  rw [pow_add,mul_op]
  exact ⟨_,rfl⟩

lemma maps_im_pow (n : ℕ) {x : A} (hx : x ∈ Im (t ^ n)) :
    t x ∈ Im (t ^ n) := by
  refine anti (Nat.le_succ _) ?_
  obtain ⟨y,rfl⟩ := im.mp hx
  beta_reduce
  rw [pow_succ']
  exact ⟨y,rfl⟩

lemma maps_deep {x : A} (hx : x ∈ deep t) : t x ∈ deep t :=
  mem_deep.mpr fun n => maps_im_pow _ (mem_deep.mp hx n)

lemma in_im_of_deep {x : A} (hx : x ∈ deep t) : x ∈ Im t :=
  pow_one t ▸ mem_deep.mp hx 1

variable [Finite (K t)]

lemma finite_layers (n : ℕ) : Finite (K (t ^ n)) := by
  induction n with
  | zero =>
    have : Subsingleton (K (t ^ 0)) := ⟨fun x y => Subtype.ext
      ((inK.mp x.property).trans (inK.mp y.property).symm)⟩
    infer_instance
  | succ n ih =>
    let f : K (t ^ (n+1)) →+ K (t ^ n) :=
      (t.domRestrict (K (t ^ (n+1)))).codRestrict _ fun x =>
        (show K (t ^ (n+1)) ≤ K ((t ^ n) * t) by rw [pow_succ]) x.property
    rw [f.finite_iff_finite_ker_range]
    refine ⟨?_, by infer_instance⟩
    let g (x : f.ker) : K t := ⟨x.val.val, Subtype.ext_iff.mp x.property⟩
    exact Finite.of_injective g fun _ _ h =>
      let e := Subtype.ext_iff.mp h
      Subtype.ext (Subtype.ext e)

include h

lemma stabilizes : ∃ m : ℕ, Im (t^m) ≤ deep t := by
  classical
  let := Fintype.ofFinite (K t)
  have aux (x : K t) : ∃ n : ℕ, x.val ∈ Im (t^n) → x.val ∈ deep t := by
    by_cases hx : x.val ∈ deep t
    · exact ⟨0,fun _ => hx⟩
    rw [mem_deep] at hx
    push Not at hx
    obtain ⟨n,hn⟩ := hx
    exact ⟨n,fun h' => (hn h').elim⟩
  choose d hd using aux
  let m := Finset.univ.sup d
  use m
  intro x
  induction x using h.induction with
  | zero => exact fun _ => AddSubgroup.zero_mem _
  | step x ih =>
    intro hx
    have htx := ih (maps_im_pow _ hx)
    rw [mem_deep]
    intro n
    let k := max n m
    obtain ⟨y,hy⟩ := im.mp (mem_deep.mp htx (k+1))
    rw [pow_succ',mul_op] at hy
    have hz : (t^k) y ∈ Im (t^k) := ⟨_,rfl⟩
    let z : K t := ⟨x - (t^k) y, inK.mpr (by rw [map_sub,hy,sub_self])⟩
    have hz' := hd z (anti (show d z ≤ m from Finset.le_sup (Finset.mem_univ z))
      (AddSubgroup.sub_mem _ hx (anti (le_max_right ..) hz)))
    rw [← sub_add_cancel x ((t^k) y)]
    exact AddSubgroup.add_mem _ (mem_deep.mp hz' n) (anti (le_max_left ..) hz)

lemma deep_surj_pow {x : A} (hx : x ∈ deep t) (k : ℕ) :
    ∃ y ∈ deep t, (t ^ k) y = x := by
  obtain ⟨m,hm⟩ := h.stabilizes
  obtain ⟨y,hy⟩ := im.mp (mem_deep.mp hx (k+m))
  rw [pow_add,mul_op] at hy
  exact ⟨_,hm ⟨_,rfl⟩,hy⟩

lemma deep_surj {x : A} (hx : x ∈ deep t) : ∃ y ∈ deep t, t y = x := by
  simpa only [pow_one] using h.deep_surj_pow hx 1

lemma finite_quotient : Finite (A ⧸ deep t) := by
  obtain ⟨m,hm⟩ := h.stabilizes
  have := finite_layers (t := t) m
  apply Finite.of_surjective
    (QuotientAddGroup.mk' (deep t) ∘ (K (t ^ m)).subtype)
  rintro ⟨x⟩
  obtain ⟨y,hy,e⟩ := h.deep_surj_pow (hm (im.mpr ⟨x,rfl⟩)) m
  refine ⟨⟨x - y, inK.mpr (by rw [map_sub,e,sub_self])⟩, ?_⟩
  have hy' : QuotientAddGroup.mk' _ y = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hy
  change QuotientAddGroup.mk' _ (x-y) = _
  rw [map_sub,hy',sub_zero]; rfl

omit h
variable {s : AddMonoid.End A} (hn : Smolder (s-1))
  (B : A →+ QModZ.Dual A) (hb : ∀ x y, B (s x) (s y) = B x y)

include hb

lemma adj (x y : A) : B ((s-1) x) y = - B (s x) ((s-1) y) := by
  rw [diff,diff,map_sub,AddMonoidHom.sub_apply,map_sub,hb,neg_sub]

variable [Finite (K (s-1))]
include hn

lemma deep_left (y : A) : ∀ x ∈ deep (s-1), B x y = 0 := by
  induction y using hn.induction with
  | zero => exact fun _ _ => map_zero _
  | step y ih =>
    intro x hx
    obtain ⟨z,hz,rfl⟩ := hn.deep_surj hx
    have hsz := AddSubgroup.add_mem _ hx hz
    rw [diff,sub_add_cancel] at hsz
    rw [adj B hb,ih _ hsz,neg_zero]

lemma deep_right (x : A) : ∀ y ∈ deep (s-1), B x y = 0 :=
  deep_left hn B.flip (fun _ _ => hb _ _) x

variable (hr : ∀ y, (∀ x, B x y = 0) → y ∈ deep (s-1))

include hr

/-- Perfect pairing modulo the infinite-height subgroup. -/
lemma represent (χ : QModZ.Dual A) (hχ : deep (s-1) ≤ χ.ker) :
    ∃ y, χ = B.flip y := by
  let D := deep (s-1)
  have : Finite (A ⧸ D) := hn.finite_quotient
  let C : (A ⧸ D) →+ QModZ.Dual A :=
    QuotientAddGroup.lift D B fun x hx => DFunLike.ext _ _ fun y => deep_left hn B hb y x hx
  let f : (A ⧸ D) →+ QModZ.Dual (A ⧸ D) :=
    QuotientAddGroup.lift D C.flip fun y hy =>
      DFunLike.ext _ _ (by rintro ⟨x⟩; exact deep_right hn B hb x y hy)
  have : Bijective f := by
    rw [Nat.bijective_iff_injective_and_card,QModZ.card_dual,injective_iff_map_eq_zero]
    refine ⟨?_,rfl⟩
    rintro ⟨y⟩ e
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hr y fun x => DFunLike.congr_fun e (x : A ⧸ D))
  obtain ⟨⟨y⟩,e⟩ := this.2 (QuotientAddGroup.lift D χ hχ)
  exact ⟨y,DFunLike.ext _ _ fun x : A => DFunLike.congr_fun e.symm (x : A ⧸ D)⟩

omit hb hr [Finite (K (s-1))] in
lemma onto : Surjective s := by
  intro x
  induction x using hn.induction with
  | zero => exact ⟨0,map_zero _⟩
  | step x ih =>
    obtain ⟨y,hy⟩ := ih
    use x-y
    rw [map_sub,hy,diff,sub_sub_cancel]

/-- Orthogonal of invariants = differences. -/
lemma orthogonal (x : A) :
    (∀ y, s y = y → B x y = 0) ↔ x ∈ Im (s-1) := by
  constructor
  · intro hx
    refine (QModZ.mem_range_iff ..).mpr ?_
    intro χ hχ
    have hχ' : deep (s-1) ≤ χ.ker := by
      intro z hz
      obtain ⟨z,rfl⟩ := in_im_of_deep hz
      exact DFunLike.congr_fun hχ z
    obtain ⟨y,rfl⟩ := represent hn B hb hr χ hχ'
    have hy : (s-1) y ∈ deep (s-1) := by
      apply hr
      intro w
      obtain ⟨w,rfl⟩ := hn.onto w
      rw [← neg_eq_zero, ← adj B hb]
      exact DFunLike.congr_fun hχ w
    obtain ⟨z,hz,e⟩ := hn.deep_surj hy
    have eyz : s (y-z) = y-z := by rw [← sub_eq_zero, ← diff,map_sub,e,sub_self]
    have := hx (y-z) eyz
    rwa [map_sub,deep_right hn B hb x z hz,sub_zero] at this
  · intro hm y hy
    obtain ⟨z,rfl⟩ := im.mp hm
    rw [adj B hb,diff,hy,sub_self,map_zero,neg_zero]

end Smolder

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
