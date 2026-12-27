module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Shoal.Shoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Smolder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QModZ.Fraction

/-!
# Polynomial coordinates on Selmer duals

Abstractly: a p-primary group with an operator `wind`, intended
to have finite order dividing `n` and to be the inverse of the shift.
We evaluate polynomials at this operator; the transposed action thus
uses the contragredient shift.

For prime-power order and a one-dimensional socle the dual is cyclic.
Indeed choose a character detecting the socle. Its translates separate
points, hence arbitrary characters are sums of these with p-adic
coefficients (extend along the embedding into finitely many copies
of Q/Z). This directly implements the Nakayama argument we need.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial Function

namespace BSD.P8
open Common Smolder QModZ Shoal

structure Rotor (p : Nat.Primes) (A : Type*) [AddCommGroup A] where
  wind : AddMonoid.End A
  primary (x : A) : ∃ k : ℕ, p.val ^ k • x = 0

namespace Rotor

variable {p : Nat.Primes} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  {k : ℕ} {x : A}
  (r : Rotor p A)

def weigh (a : ℤ_[p]) (x : A) : A :=
  (PadicInt.toZModPow (r.primary x).choose a).val • x

theorem weigh_eq (hx : p.val ^ k • x = 0) (a : ℤ_[p]) {n : ℕ}
    (he : PadicInt.toZModPow k a = n) : r.weigh a x = n • x := by
  let l := (r.primary x).choose
  let m := min l k
  have hm : addOrderOf x ∣ p.val ^ m := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    unfold m
    rcases min_choice l k with h | h
    · rw [h]; exact (r.primary x).choose_spec
    · rwa [h]
  have step (i : ℕ) (hi : m ≤ i) (b : ℕ) (hb : PadicInt.toZModPow i a = b) :
      PadicInt.toZModPow m a = b := by
    rw [← PadicInt.zmod_cast_comp_toZModPow m i hi, RingHom.comp_apply, hb, map_natCast]
  apply nsmul_eq_nsmul_iff_modEq.mpr
  apply Nat.ModEq.of_dvd hm
  rw [← ZMod.natCast_eq_natCast_iff]
  exact (step l (min_le_left ..) _ (ZMod.natCast_zmod_val _).symm).symm.trans
    (step k (min_le_right ..) n he)

theorem weigh_val (hx : p.val ^ k • x = 0) (a : ℤ_[p]) :
    r.weigh a x = (PadicInt.toZModPow k a).val • x :=
  r.weigh_eq hx a (ZMod.natCast_zmod_val _).symm

def mass (a : ℤ_[p]) : AddMonoid.End A where
  toFun := r.weigh a
  map_zero' := by simp [weigh]
  map_add' x y := by
    obtain ⟨k,hx⟩ := r.primary x
    obtain ⟨l,hy⟩ := r.primary y
    have hx' : p.val ^ (k+l) • x = 0 := by rw [add_comm,pow_add,mul_smul,hx,smul_zero]
    have hy' : p.val ^ (k+l) • y = 0 := by rw [pow_add,mul_smul,hy,smul_zero]
    have hxy : p.val ^ (k+l) • (x+y) = 0 := by rw [smul_add,hx',hy',add_zero]
    rw [r.weigh_val hx',r.weigh_val hy',r.weigh_val hxy,smul_add]

def scalar : ℤ_[p] →+* AddMonoid.End A where
  toFun := r.mass
  map_zero' := by
    ext x
    obtain ⟨k,hx⟩ := r.primary x
    change r.weigh 0 x = 0
    rw [r.weigh_eq hx 0 (n := 0) (by simp), zero_smul]
  map_one' := by
    ext x
    obtain ⟨k,hx⟩ := r.primary x
    change r.weigh 1 x = x
    rw [r.weigh_eq hx 1 (n := 1) (by simp), one_smul]
  map_add' a b := by
    ext x
    obtain ⟨k,hx⟩ := r.primary x
    change r.weigh (a+b) x = r.weigh a x + r.weigh b x
    rw [r.weigh_val hx a,r.weigh_val hx b,←add_smul]
    exact r.weigh_eq hx _ (by simp)
  map_mul' a b := by
    ext x
    obtain ⟨k,hx⟩ := r.primary x
    change r.weigh (a*b) x = r.weigh a (r.weigh b x)
    have hx' : p.val ^ k • r.weigh b x = 0 := by rw [r.weigh_val hx,smul_comm,hx,smul_zero]
    rw [r.weigh_val hx' a,r.weigh_val hx b,←mul_smul]
    exact r.weigh_eq hx _ (by simp)

theorem scalar_natural (s : Rotor p B) (g : A →+ B) (a : ℤ_[p]) (x : A) :
    g (r.scalar a x) = s.scalar a (g x) := by
  change g (r.weigh a x) = s.weigh a (g x)
  obtain ⟨k,hx⟩ := r.primary x
  have hy : p.val ^ k • g x = 0 := by rw [←map_nsmul,hx,map_zero]
  rw [r.weigh_val hx,s.weigh_val hy,map_nsmul]

def turn : RingOf p →+* AddMonoid.End A :=
  eval₂RingHom' r.scalar r.wind (fun a => DFunLike.ext _ _ fun x =>
    (r.scalar_natural r r.wind a x).symm)

theorem turn_C (a : ℤ_[p]) : r.turn (C a) = r.scalar a := eval₂_C ..

theorem turn_X : r.turn X = r.wind := eval₂_X ..

def walls : Ideal (RingOf p) := RingHom.ker r.turn

def orbit (w : Dual A) : RingOf p →+ Dual A where
  toFun f := w.comp (r.turn f)
  map_zero' := by ext; simp
  map_add' f g := by ext; simp; exact map_add _ _ _

theorem orbit_apply (w : Dual A) (f : RingOf p) (x : A) :
    r.orbit w f x = w (r.turn f x) := rfl

theorem orbit_mul (w : Dual A) (f g : RingOf p) (x : A) :
    r.orbit w (f*g) x = r.orbit w f (r.turn g x) := by
  rw [orbit_apply,map_mul,mul_op,orbit_apply]

def Guides (w : Dual A) : Prop := Surjective (r.orbit w)

def Cycled : Prop := ∃ w, r.Guides w

variable {r} {w : Dual A} {f : RingOf p}

theorem Guides.zero_iff (hw : r.Guides w) :
    r.orbit w f = 0 ↔ f ∈ r.walls := by
  rw [walls,RingHom.mem_ker]
  constructor
  · intro hf
    ext x
    refine QModZ.eq_zero (fun v => ?_)
    obtain ⟨g,rfl⟩ := hw v
    rw [←orbit_mul,mul_comm,orbit_mul,hf]; rfl
  · intro hf
    ext x
    rw [orbit_apply,hf]; exact map_zero _

theorem Guides.card (hw : r.Guides w) :
    Nat.card (RingOf p ⧸ r.walls) = Nat.card A := by
  have : r.walls.toAddSubgroup = (r.orbit w).ker :=
    AddSubgroup.ext (fun _ => hw.zero_iff.symm)
  change Nat.card (RingOf p ⧸ r.walls.toAddSubgroup) = _
  rw [this,Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hw).toEquiv]
  cases finite_or_infinite A with
  | inl h => exact card_dual A
  | inr h =>
    have : Infinite (Dual A) := by
      by_contra! h
      have hinj : Injective (AddMonoidHom.eval : A →+ Dual (Dual A)) := by
        rw [injective_iff_map_eq_zero]
        exact fun a ha => QModZ.eq_zero (fun _ => DFunLike.congr_fun ha _)
      have := Finite.of_injective _ hinj
      exact _root_.not_finite A
    simp

theorem Cycled.card (h : r.Cycled) : Nat.card (RingOf p ⧸ r.walls) = Nat.card A :=
  let ⟨_,hw⟩ := h
  hw.card

theorem Cycled.surjective_iff (h : r.Cycled) :
    Surjective (r.turn f) ↔ ∀ g, f * g ∈ r.walls → g ∈ r.walls := by
  obtain ⟨w,hw⟩ := h
  simp_rw [← hw.zero_iff]
  have step (g) : r.orbit w (f*g) = dual (r.turn f) (r.orbit w g) := by
    ext
    rw [mul_comm,orbit_mul]; rfl
  simp_rw [step]
  constructor
  · intro h _ hg
    exact dual_injective _ h (hg.trans (map_zero _).symm)
  · intro h x
    apply (mem_range_iff _ x).mpr
    intro v hv
    obtain ⟨g,rfl⟩ := hw v
    rw [h _ hv]; rfl

structure Slice (r : Rotor p A) (s : Rotor p B) (i : B →+ A) (f : RingOf p) : Prop where
  comm (x : B) : i (s.wind x) = r.wind (i x)
  inj : Injective i
  exact : Function.Exact i (r.turn f)

namespace Slice

variable {s : Rotor p B} {i : B →+ A} (h : r.Slice s i f)
include h

theorem natural (g : RingOf p) (x : B) : i (s.turn g x) = r.turn g (i x) := by
  induction g using Polynomial.induction_on with
  | C => rw [turn_C,turn_C,scalar_natural s r]
  | add g g' ih ih' => rw [map_add,map_add,add_op,map_add,ih,ih',add_op]
  | monomial a n ih =>
    rw [pow_succ',←mul_assoc,mul_comm _ X,mul_assoc,map_mul,map_mul r.turn,turn_X,turn_X,
      mul_op,mul_op,h.comm,ih]

theorem project (g : RingOf p) :
    dual i (r.orbit w g) = s.orbit (dual i w) g := by
  ext x
  rw [dual_apply,orbit_apply,orbit_apply,dual_apply,h.natural]

theorem guides (hw : r.Guides w) : s.Guides (dual i w) := by
  intro u
  obtain ⟨v,rfl⟩ := dual_surjective _ h.inj u
  obtain ⟨g,rfl⟩ := hw v
  exact ⟨_,(h.project _).symm⟩

theorem cycled (hc : r.Cycled) : s.Cycled :=
  let ⟨_,hw⟩ := hc
  ⟨_,h.guides hw⟩

theorem walls (hc : r.Cycled) : s.walls = ad r.walls f := by
  obtain ⟨w,hw⟩ := hc
  have step (g) : r.orbit w (f*g) = dual (r.turn f) (r.orbit w g) := by
    ext
    rw [mul_comm,orbit_mul]; rfl
  ext g
  rw [← (h.guides hw).zero_iff,←h.project,
    dual_exact _ _ h.exact,mem_ad]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨b,rfl⟩ := hw v
    rw [←step] at hv
    exact ⟨g - f*b,hw.zero_iff.mp (by rw [map_sub,hv,sub_self]),_,sub_add_cancel _ _⟩
  · rintro ⟨a,ha,b,rfl⟩
    rw [map_add,hw.zero_iff.mpr ha,zero_add,step]
    exact ⟨_,rfl⟩

end Slice

def sub (r : Rotor p A) (f : RingOf p) : Rotor p (K (r.turn f)) where
  wind := (r.wind.domRestrict (K (r.turn f))).codRestrict _ fun x => by
    change r.turn f (r.wind x.val) = 0
    rw [←turn_X,←mul_op,←map_mul,mul_comm,map_mul,mul_op,inK.mp x.property,map_zero]
  primary x := by
    obtain ⟨k,hk⟩ := r.primary x.val
    exact ⟨_,Subtype.ext hk⟩

theorem sub_slice (r : Rotor p A) (f : RingOf p) :
    r.Slice (r.sub f) (K (r.turn f)).subtype f := by
  refine ⟨fun _ => rfl,Subtype.val_injective,fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩,?_⟩⟩
  rintro ⟨x,rfl⟩; exact x.property

theorem Cycled.card_kernel (hc : r.Cycled) (f : RingOf p) :
    Nat.card (RingOf p ⧸ ad r.walls f) = Nat.card (K (r.turn f)) := by
  rw [← (r.sub_slice f).walls hc,((r.sub_slice f).cycled hc).card]

private theorem price (p : Nat.Primes) (v : Dual QModZ) :
    ∃ a : ℤ_[p], ∀ k : ℕ, ∀ y : QModZ, p.val ^ k • y = 0 →
      v y = (PadicInt.toZModPow k a).val • y := by
  have base (k : ℕ) : padicStep k (1 : ℤ_[p]) = generator (p.val ^ k) := by
    simpa [padicStep_apply] using ofZMod_intCast_smul (p.val ^ k) 1
  obtain ⟨a,ha⟩ := exists_padicStep (p := p) (fun k => v (padicStep k (1 : ℤ_[p])))
    (by
      have e : generator 1 = 0 := by simp
      rw [base,pow_zero,e,map_zero]) (fun k => by rw [←map_nsmul,padicStep_succ])
  refine ⟨a,fun k y hy => ?_⟩
  rw [← mem_torsion,torsion_eq] at hy
  obtain ⟨i,rfl⟩ := hy
  rw [←base,map_zsmul,←ha,smul_comm _ i]
  congr 1
  rw [padicStep_apply,padicStep_apply,←map_nsmul,map_one,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

private theorem guides_detects {n : ℕ}
    (h : ∀ x, (∀ i : Fin n, w ((r.wind ^ i.val) x) = 0) → x = 0) :
    r.Guides w := by
  let trace : A →+ (Fin n → QModZ) := AddMonoidHom.pi (fun i => w.comp (r.wind ^ i.val))
  have ht : Injective trace := (injective_iff_map_eq_zero trace).mpr
    (fun x hx => h x (fun i => congrFun hx i))
  intro v
  obtain ⟨V,rfl⟩ := dual_surjective _ ht v
  let part (i : Fin n) := V.comp (AddMonoidHom.single _ i)
  choose a ha using fun i => price p (part i)
  use ∑ i : Fin n, C (a i) * X ^ i.val
  ext x
  rw [orbit_apply,map_sum,sum_op,map_sum]
  calc
    _ = ∑ i, part i (trace x i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_mul,turn_C,map_pow,turn_X,mul_op]
      let y := (r.wind ^ i.val) x
      obtain ⟨k,hk⟩ := r.primary y
      change w (r.weigh (a i) y) = part i (w y)
      rw [r.weigh_val hk,map_nsmul,ha i k (w y) (by rw [←map_nsmul,hk,map_zero])]
    _ = V (trace x) := (map_sum V (fun i => Pi.single i (trace x i)) Finset.univ).symm.trans
      (congrArg V (Finset.univ_sum_single _))
    _ = _ := rfl

private theorem detects_fixed (hw : ∀ x, r.wind x = x → p.val • x = 0 → w x = 0 → x = 0)
    (hx : r.wind x = x) (he : w x = 0) : x = 0 := by
  obtain ⟨k,hk⟩ := r.primary x
  induction k generalizing x with
  | zero => simpa using hk
  | succ k ih =>
    rw [pow_succ,mul_smul] at hk
    refine hw x hx (ih ?_ ?_ hk) he
    · rw [map_nsmul,hx]
    · rw [map_nsmul,he,smul_zero]

theorem guides_of_detects {n : ℕ} (h : PP p n) (hs : r.wind ^ n = 1)
    (hw : ∀ x, r.wind x = x → p.val • x = 0 → w x = 0 → x = 0) :
    r.Guides w := by
  have sm : Smolder (r.wind - 1) := by
    obtain ⟨k,rfl⟩ := h
    exact Smolder.of_prime_power _ p.2 r.primary hs
  apply guides_detects (n := n)
  intro x
  induction x using sm.induction with
  | zero => exact fun _ => rfl
  | step x ih =>
    intro hx
    have he : w x = 0 := hx ⟨0,h.pos⟩
    apply detects_fixed hw _ he
    rw [← sub_eq_zero, ← diff]
    apply ih
    intro i
    rw [diff,map_sub,map_sub,hx,sub_zero,←mul_op,←pow_succ]
    rcases (show i.val + 1 ≤ n from i.isLt).eq_or_lt with e | lt
    · rw [e,hs]; exact he
    · exact hx ⟨_,lt⟩

end Rotor
end BSD.P8

end OAI.NumberTheory.BirchSwinnertonDyer
