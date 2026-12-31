module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.BaseDense
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Crystal

/-!
# Prism input for comparison

Record just the algebraic properties needed of the Fontaine prism.
At p-adic level n it presents O/pⁿ and fits into a similar presentation for
V/pⁿ whenever V is a valuation subring of an algebraically closed field.
-/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open Inf

variable {p : ℕ} [Fact p.Prime] {V : Type} [CommRing V]

abbrev red (n : ℕ) (x : ℤ_[p] →+* V) := Red ((p : ℤ_[p])^n) x

abbrev rm (n : ℕ) (x : ℤ_[p] →+* V) := Red.mk ((p : ℤ_[p])^n) x

lemma rm_surj (n) (x : ℤ_[p] →+* V) : Function.Surjective (rm n x) := Red.surj _ _

lemma rm_zero (n) (x : ℤ_[p] →+* V) (a) : rm n x a = 0 ↔ (p : V)^n ∣ a := by
  rw [Red.mk_eq_zero, map_pow, map_natCast]

lemma red_p (n) (x : ℤ_[p] →+* V) : (p : red n x)^n = 0 := by
  have t := (rm_zero n x _).mpr dvd_rfl
  rwa [map_pow, map_natCast] at t

lemma red_nil (n) (x : ℤ_[p] →+* V) : IsNilpotent (p : red n x) :=
  ⟨n, red_p ..⟩

def reduceC (p : ℕ) [Fact p.Prime] (n : ℕ) : IntC p →+* red n (coeff p) :=
  (inc_lift (red_nil n (coeff p)) (rm n (coeff p))).choose

lemma reduce_inc (n) (x : Inte p) : reduceC p n (inc p x) = rm n (coeff p) x :=
  (inc_lift (red_nil n (coeff p)) (rm n (coeff p))).choose_spec x

lemma reduce_surj (p : ℕ) [Fact p.Prime] (n) : Function.Surjective (reduceC p n) := by
  intro a
  obtain ⟨x,rfl⟩ := rm_surj n (coeff p) a
  exact ⟨_, reduce_inc n x⟩

lemma reduce_zero (n) (x : IntC p) :
    reduceC p n x = 0 ↔ (p : IntC p)^n ∣ x := by
  have h {x : IntC p} (d : (p : IntC p)^n ∣ x) : reduceC p n x = 0 := by
    simpa only [map_pow, map_natCast, red_p, zero_dvd_iff] using map_dvd (reduceC p n) d
  refine ⟨fun e => ?_, h⟩
  obtain ⟨y,d⟩ := inc_approx x (p^n) (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  rw [map_pow, map_natCast] at d
  have t := h d
  rw [map_sub, e, sub_eq_zero, reduce_inc, eq_comm, rm_zero] at t
  have s := map_dvd (inc p) t
  rw [map_pow, map_natCast] at s
  simpa using dvd_add d s

abbrev over (u : Inte p →+* V) := u.comp (coeff p)

abbrev redMap (u : Inte p →+* V) (n) : red n (coeff p) →+* red n (over u) :=
  Red.push _ _ u (fun _ => rfl) dvd_rfl

abbrev redDown {m n : ℕ} (h : m ≤ n) (x : ℤ_[p] →+* V) : red n x →+* red m x :=
  Red.push _ _ (.id _) (fun _ => rfl) (pow_dvd_pow _ h)

lemma down_rm {m n : ℕ} (h : m ≤ n) (x : ℤ_[p] →+* V) (a) :
    redDown h x (rm n x a) = rm m x a := rfl

lemma down_surj {m n : ℕ} (h : m ≤ n) (x : ℤ_[p] →+* V) :
    Function.Surjective (redDown h x) := by
  intro a
  obtain ⟨b,rfl⟩ := rm_surj m x a
  exact ⟨_, down_rm h x b⟩

lemma down_zero {m n : ℕ} (h : m ≤ n) (x : ℤ_[p] →+* V) (a) :
    redDown h x a = 0 ↔ (p : red n x)^m ∣ a := by
  constructor
  · obtain ⟨b,rfl⟩ := rm_surj _ _ a
    rw [down_rm, rm_zero]
    intro d
    simpa using map_dvd (rm n x) d
  · intro d
    simpa only [map_pow, map_natCast, red_p, zero_dvd_iff] using map_dvd (redDown h x) d

lemma down_nil {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) (x : ℤ_[p] →+* V) :
    IsNilpotent (RingHom.ker (redDown h x)) := by
  have k : RingHom.ker (redDown h x) ≤ Ideal.span {(p : red n x)} :=
    fun _ e => Ideal.mem_span_singleton.mpr
      ((dvd_pow_self _ (Nat.ne_zero_of_lt hm)).trans ((down_zero h x _).mp e))
  refine ⟨n, le_bot_iff.mp ((Ideal.pow_right_mono k n).trans ?_)⟩
  rw [Ideal.span_singleton_pow, red_p, Ideal.span_singleton_eq_bot.mpr rfl]

lemma red_regular [IsDomain V] (hp : (p : V) ≠ 0) {m n : ℕ} (hm : m < n)
    (x : ℤ_[p] →+* V) (a : red n x)
    (d : (p : red n x)^(m+1) ∣ p*a) : (p : red n x)^m ∣ a := by
  rw [← down_zero hm] at d
  obtain ⟨b,rfl⟩ := rm_surj _ _ a
  rw [map_mul, map_natCast, down_rm, ← map_natCast (rm (m+1) x), ← map_mul,
    rm_zero, pow_succ', mul_dvd_mul_iff_left hp] at d
  rwa [← down_zero hm.le, down_rm, rm_zero]

lemma reduce_down {m n : ℕ} (h : m ≤ n) :
    (redDown h _).comp (reduceC p n) = reduceC p m := by
  refine inc_ext (red_nil ..) _ _ fun x => ?_
  rw [RingHom.comp_apply, reduce_inc, down_rm, reduce_inc]

structure Prism (p : ℕ) [Fact p.Prime] where
  B : Type
  [ring : CommRing B]
  σ : ℤ_[p] →+* B
  θ : B →+* IntC p
  ξ : B
  surj : Function.Surjective θ
  ker (x) : θ x = 0 ↔ ξ ∣ x
  reg : IsLeftRegular ξ
  lift {A T : Type} [CommRing A] [CommRing T] (f : B →+* A)
    (hn : IsNilpotent (p : A)) (q : T →+* A) (qs : Function.Surjective q)
    (qn : IsNilpotent (RingHom.ker q)) :
    ∃! h : B →+* T, q.comp h = f
  atVal {V : Type} [CommRing V] [IsDomain V]
    (u : Inte p →+* V) (hv : ∀ a b : V, a ∣ b ∨ b ∣ a)
    (hp : (p : V) ≠ 0) (root : ∀ a : V, ∃ b, b ^ p = a) (n : ℕ) :
    ∃ (W : Type) (_ : CommRing W) (g : B →+* W) (t : W →+* red n (over u)),
      t.comp g = (redMap u n).comp ((reduceC p n).comp θ) ∧
      Crystal ((p : ℤ_[p])^n) (over u) (g.comp σ) t (g ξ)

attribute [instance] Prism.ring

lemma crystal_of_lift {W : Type} [CommRing W] (n) (x : ℤ_[p] →+* V)
    (σ : ℤ_[p] →+* W) (θ : W →+* red n x) (ξ : W)
    (s : Function.Surjective θ) (z : θ ξ = 0)
    (k : ∀ a, θ a = 0 → ∃ b, (p : W)^n ∣ a - ξ*b)
    (r : ∀ a, (p : W)^n ∣ ξ*a → (p : W)^n ∣ a)
    (lift : ∀ {A T : Type} [CommRing A] [CommRing T] (f : W →+* A)
      (_ : IsNilpotent (p : A)) (q : T →+* A) (_ : Function.Surjective q)
      (_ : IsNilpotent (RingHom.ker q)), ∃! h : W →+* T, q.comp h = f) :
    Crystal ((p : ℤ_[p])^n) x σ θ ξ where
  base := DFunLike.congr_fun (nil_ext (red_nil n x) (θ.comp σ) ((rm n x).comp x))
  surj := s
  ker := by
    rw [map_pow, map_natCast]
    apply le_antisymm
    · intro a h
      obtain ⟨b,c,e⟩ := k a h
      exact Ideal.mem_span_pair.mpr ⟨b,c, by rw [mul_comm b, mul_comm c, ← e]; abel⟩
    · rw [Ideal.span_le]
      rintro _ (rfl|rfl)
      · exact z
      · change θ _ = _
        rw [map_pow, map_natCast, red_p]
  regular a := by rw [map_pow, map_natCast]; exact r a
  lifts q y f qs qn ys _ := by
    rw [map_pow, map_natCast] at ys
    obtain ⟨h,eh,H⟩ := lift (f.comp θ)
      ⟨n, by rw [← map_natCast q, ← map_pow, ys, map_zero]⟩ q qs qn
    refine ⟨h,⟨DFunLike.congr_fun (nil_ext ⟨n,ys⟩ (h.comp σ) y), DFunLike.congr_fun eh⟩,
      fun g e => H g (RingHom.ext e.2)⟩

namespace Prism

variable (c : Prism p)

abbrev theta (n : ℕ) := (reduceC p n).comp c.θ

lemma θ_ξ : c.θ c.ξ = 0 := (c.ker _).mpr dvd_rfl

lemma crystal (n : ℕ) :
    Crystal ((p : ℤ_[p])^n) (coeff p) c.σ (c.theta n) c.ξ := by
  refine crystal_of_lift _ _ _ _ _ ((reduce_surj p n).comp c.surj)
    (by rw [RingHom.comp_apply, c.θ_ξ, map_zero]) ?_ ?_ c.lift
  · intro a ha
    obtain ⟨x,hx⟩ := (reduce_zero n _).mp ha
    obtain ⟨b,rfl⟩ := c.surj x
    obtain ⟨y,e⟩ := (c.ker (a - p^n*b)).mp (by
      rw [map_sub, map_mul, map_pow, map_natCast, hx, sub_self])
    exact ⟨y,b, by rw [← e, sub_sub_cancel]⟩
  · rintro a ⟨b,e⟩
    have h := congrArg c.θ e
    rw [map_mul, c.θ_ξ, zero_mul, map_mul, map_pow, map_natCast] at h
    have hp : (p : IntC p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    obtain ⟨d,rfl⟩ := (c.ker _).mp ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hp))
    exact ⟨d, c.reg (e.trans (mul_left_comm ..))⟩

end Prism
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
