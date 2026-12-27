module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Hit.Interpolate
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Algebra.Order.Ring.Archimedean
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hilbert argument: a specialization filter

Pass to the ultrapower of ℚ, with the subring of elements of bounded
denominator and the subring of finite elements, and apply the interpolation
lemma. For a polynomial satisfying `Thin`, the discreteness of the
resulting grid lets us choose parameters approaching zero in each
p-adic completion while avoiding fibers with rational roots.
See [the interpolation argument](Interpolate.lean) for the connection
to `OAI.NumberTheory.RankCircuits.XL.EC.Ballast`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial Filter

namespace BSD.Modular.Switch.Hit

open Topology

namespace Seq

def num (n : ℕ) : ℕ := (n+1).factorial
def den (n : ℕ) : ℕ := num n + 1
def test (j : ℚ) (n : ℕ) : ℚ := (den n : ℚ)⁻¹ * j

abbrev U : Filter ℕ := hyperfilter ℕ

end Seq

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Hit.Seq

/-- Twice-asymptotic specialization parameter. -/
def sample : Filter ℚ :=
  atTop.bind fun j : ℕ => U.map (test (num j))

theorem eventually_sample {p : ℚ → Prop} :
    (∀ᶠ t in sample, p t) ↔ ∀ᶠ j in atTop, ∀ᶠ n in U, p (test (num j) n) := Iff.rfl

instance : sample.NeBot := by
  constructor
  intro e
  have : ∀ᶠ _ in sample, False := by rw [e]; simp
  obtain ⟨_,h⟩ := (eventually_sample.mp this).exists
  exact h.exists.choose_spec

theorem hyper_atTop : U ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite

theorem mono_num : StrictMono num :=
  fun _ _ h => Nat.factorial_lt_of_lt (by simp) (by omega)

theorem mono_den : StrictMono den :=
  fun _ _ h => Nat.succ_lt_succ (mono_num h)

theorem sample_cofinite : sample ≤ cofinite := by
  intro s hs
  change ∀ᶠ t in sample, t ∈ s
  rw [eventually_sample]
  apply Eventually.of_forall
  intro j
  have hj : (num j : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hi : Function.Injective (test (num j)) := by
    intro x y h
    unfold test at h
    exact mono_den.injective (by exact_mod_cast inv_injective (mul_right_cancel₀ hj h))
  exact (hi.tendsto_cofinite.mono_left hyperfilter_le_cofinite) hs

theorem sample_padic (p : ℕ) [hp : Fact p.Prime] :
    Tendsto (fun t : ℚ => (t : ℚ_[p])) sample (𝓝 0) := by
  have hn : Tendsto (fun n => (num n : ℚ_[p])) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℚ_[p]))
      Padic.norm_p_lt_one).eventually (gt_mem_nhds hε)).exists
    filter_upwards [eventually_ge_atTop (p^k)] with n h
    obtain ⟨m,hm⟩ : p^k ∣ num n := Nat.dvd_factorial (pow_pos hp.out.pos k) (by omega)
    rw [dist_zero_right, hm, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow]
    apply lt_of_le_of_lt _ hk
    apply mul_le_of_le_one_right (by positivity)
    simpa using Padic.norm_int_le_one (p := p) m
  have hd : Tendsto (fun n => (den n : ℚ_[p])⁻¹) U (𝓝 1) := by
    simpa [den] using ((hn.mono_left hyper_atTop).add_const 1).inv₀ (by simp)
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_sample]
  filter_upwards [Metric.tendsto_nhds.mp hn ε hε] with j hj
  have ht : Tendsto (fun n => (test (num j) n : ℚ_[p])) U (𝓝 (num j : ℚ_[p])) := by
    simpa [test] using hd.mul_const (num j : ℚ_[p])
  exact (ht.dist tendsto_const_nhds).eventually (gt_mem_nhds hj)

namespace Ultra

abbrev K := Germ U ℚ

abbrev π : (ℕ → ℚ) →+* K := Germ.coeRingHom _
def c : ℚ →+* K := π.comp (Pi.constRingHom ℕ ℚ)
def ints : (ℕ → ℤ) →+* K :=
  π.comp (RingHom.pi (fun i => (Int.castRingHom ℚ).comp (Pi.evalRingHom _ i)))

def Z : Subring K := ints.range

/-- Limited denominators. -/
def S : Subring K where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ n*x ∈ Z}
  zero_mem' := ⟨1, by simp⟩
  one_mem' := ⟨1, by simp⟩
  neg_mem' := by
    rintro x ⟨n,hn,hx⟩
    exact ⟨n,hn, by rw [mul_neg]; exact Z.neg_mem hx⟩
  add_mem' := by
    rintro x y ⟨n,hn,hx⟩ ⟨m,hm,hy⟩
    refine ⟨n*m, by positivity, ?_⟩
    rw [Nat.cast_mul, show (n:K)*m*(x+y) = n*x*m+m*y*n by ring]
    exact Z.add_mem (Z.mul_mem hx (natCast_mem Z _)) (Z.mul_mem hy (natCast_mem Z _))
  mul_mem' := by
    rintro x y ⟨n,hn,hx⟩ ⟨m,hm,hy⟩
    refine ⟨n*m, by positivity, ?_⟩
    rw [Nat.cast_mul, mul_mul_mul_comm]
    exact Z.mul_mem hx hy

theorem ints_mem (z : ℕ → ℤ) : ints z ∈ S :=
  ⟨1, one_pos, by simp; exact ⟨_, rfl⟩⟩

theorem cS (q : ℚ) : c q ∈ S := by
  refine ⟨q.den, q.den_pos, ?_⟩
  rw [← map_natCast c, ← map_mul, q.den_mul_eq_num, map_intCast]
  exact intCast_mem Z _

theorem bezS : Bez S := by
  intro y
  induction y using Germ.inductionOn with
  | _ f =>
    let d : ℕ → ℤ := fun i => (f i).den
    let n : ℕ → ℤ := fun i => (f i).num
    choose r s e using (fun i => (f i).isCoprime_num_den)
    have he := congrArg ints (show r*n+s*d=1 from funext e)
    rw [map_add, map_mul, map_mul, map_one] at he
    have hn : ints d * (f : K) = ints n := by
      refine Germ.coe_eq.mpr <| Eventually.of_forall fun i => ?_
      change (((f i).den : ℤ) : ℚ) * f i = _
      rw [Int.cast_natCast, Rat.den_mul_eq_num]
      rfl
    refine ⟨ints r * ints d, S.mul_mem (ints_mem _) (ints_mem _), ?_⟩
    rw [mul_assoc, hn, ← he, add_sub_cancel_left, mul_assoc, hn]
    exact ⟨S.mul_mem (ints_mem _) (ints_mem _), S.mul_mem (ints_mem _) (ints_mem _)⟩

theorem discrete {x : K} (hx : x ∈ Z) (h : |x| < 1) : x = 0 := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  change ((fun _ : ℕ => (-1 : ℚ)) : K) < (fun i => (z i : ℚ)) at hl
  change ((fun i => (z i : ℚ)) : K) < (fun _ : ℕ => (1 : ℚ)) at hr
  refine Germ.coe_eq.mpr ?_
  filter_upwards [Germ.coe_lt.mp hl, Germ.coe_lt.mp hr] with i hil hir
  norm_cast at hil hir
  change (z i : ℚ) = 0
  exact_mod_cast (show z i = 0 by omega)

open ArchimedeanClass

def Tval : ValuationSubring K := (addValuation K).toValuation.valuationSubring
def T : Subring K := Tval.toSubring

instance : IsLocalRing T := inferInstanceAs (IsLocalRing Tval)

theorem bezT : Bez T := by
  intro y
  by_cases h : y ∈ T
  · exact ⟨0, by simpa⟩
  · have hn : y ≠ 0 := by rintro rfl; simp at h
    exact ⟨y⁻¹, (Tval.mem_or_inv_mem y).resolve_left h, by simp [hn]⟩

theorem cT (q : ℚ) : c q ∈ T := by
  rw [show c q = (q : K) by simp]
  exact mk_ratCast_nonneg (R := K) q

theorem memT (x : K) : x ∈ T ↔ ∃ n : ℕ, |x| ≤ n := by
  change ArchimedeanClass.mk (1 : K) ≤ ArchimedeanClass.mk x ↔ _
  rw [mk_le_mk]
  simp

def b : K := π fun i => den i

theorem b_mem : b ∈ S := by
  simpa only [show ints (fun i => den i) = b by
    refine Germ.coe_eq.mpr (Eventually.of_forall fun i => Int.cast_natCast _)] using
    (ints_mem fun i => den i)

theorem b_large (n : ℕ) : (n : K) < b := by
  refine Germ.coe_lt.mpr ?_
  filter_upwards [mono_den.tendsto_atTop.mono_left hyper_atTop (eventually_gt_atTop n)] with i hi
  have : n < den i := hi
  change (n : ℚ) < den i
  exact_mod_cast this

theorem b_pos : 0 < b := by simpa using b_large 0

theorem small {x : K} (hx : x ∈ T) : |b⁻¹ * x| < 1 := by
  rw [abs_mul, abs_inv, abs_of_pos b_pos, inv_mul_lt_iff₀ b_pos, mul_one]
  obtain ⟨n,hn⟩ := (memT _).mp hx
  exact hn.trans_lt (b_large _)

def τ : T := ⟨b⁻¹, (memT _).mpr ⟨1, by simpa using (small T.one_mem).le⟩⟩

theorem separated (x : T) (hx : (τ:K) * x ∈ S) : (τ:K) * x = 0 := by
  obtain ⟨n,hn,h⟩ := hx
  have hl : |(n:K) * ((τ:K) * x)| < 1 := by
    rw [mul_left_comm]
    exact small (T.mul_mem (natCast_mem T n) x.property)
  exact (mul_eq_zero.mp (discrete h hl)).resolve_left (by positivity)

variable {g : ℚ[X][X]} {j : ℚ}

theorem test_eval (y : ℕ → ℚ) :
    (spec g c (τ * c j)).eval (π y) = π (fun i =>
      (spec g (RingHom.id _) (test j i)).eval (y i)) := by
  rw [show (τ:K) * c j = π (test j) by rfl, c, ← apply_eval_spec]
  congr 1
  ext i
  exact apply_eval_spec (Pi.evalRingHom (fun _ => ℚ) i) (Pi.constRingHom ℕ ℚ) (test j) y

theorem desc (h : ∀ y, (spec g c (τ * c j)).eval y ≠ 0) :
    ∀ᶠ i in U, ∀ y, (spec g (RingHom.id _) (test j i)).eval y ≠ 0 := by
  by_contra! hh
  let P (i : ℕ) (y : ℚ) := (spec g (RingHom.id _) (test j i)).eval y = 0
  apply h (π (fun i => Classical.epsilon (P i)))
  rw [test_eval]
  exact Germ.coe_eq.mpr (hh.mono (fun i hi => Classical.epsilon_spec (p := P i) hi))

end Ultra

open Ultra in
/-- Specialize avoiding polynomial roots. -/
theorem clean_avoids {g : ℚ[X][X]} (hg : Clean g)
    (hn : ∀ p, subst g (c.codRestrict T cT) p ≠ 0) :
    ∀ᶠ t in sample, ∀ y, (spec g (RingHom.id _) t).eval y ≠ 0 := by
  have hi : Tendsto (fun j => (num j : ℚ)) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    apply Function.Injective.tendsto_cofinite
    intro x y h
    exact mono_num.injective (by dsimp at h; exact_mod_cast h)
  rw [eventually_sample]
  filter_upwards [hi.eventually (avoids_pair bezS bezT c cS cT b b_mem τ
    (mul_inv_cancel₀ b_pos.ne') separated hg hn)] with j hj
  exact desc hj

theorem Thin.avoids {g : ℚ[X][X]} (hg : Thin g) :
    ∀ᶠ t in sample, ∀ y, (spec g (RingHom.id _) t).eval y ≠ 0 :=
  clean_avoids hg.toClean (subst_ne hg)

end BSD.Modular.Switch.Hit

end OAI.NumberTheory.BirchSwinnertonDyer
