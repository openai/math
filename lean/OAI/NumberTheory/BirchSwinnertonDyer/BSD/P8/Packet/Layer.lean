module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Value
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Dir
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.Independence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Local

/-!
# Cyclic conductor extension: product from leading term
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet

open Common BSDSpec.Conductor BSDSpec.Abelian Polynomial

variable (A : AV ℚ) {q : Nat.Primes} {m n : ℕ} (χ : Character q n)

def wheel (n : ℕ) := nthRootsFinset n (1 : ℂ)

def spiral (z : ℂ) := (A.twistEuler 1 (twistLine (χ.geo z))).L

variable (q) in def padding : ℂ := (Real.sqrt q.val : ℂ)^A.dim

/-- Product leading term at one layer, in period-normalized units. -/
def Layer (rank : ℕ) (reduced : ℂ) : Prop :=
  HasLead (fun s =>
    ∏ z ∈ wheel n, (padding A q / A.period) * spiral A χ z s) rank (padding A q * reduced)

theorem padding_ne : padding A q ≠ 0 :=
  have := q.prop.pos
  pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))

theorem rate_ne : padding A q / A.period ≠ 0 :=
  div_ne_zero (padding_ne A) (Complex.ofReal_ne_zero.mpr A.period_ne_zero)

theorem wheel_mem (hn : 0 < n) {z : ℂ} : z ∈ wheel n ↔ z^n = 1 :=
  mem_nthRootsFinset hn _

theorem wheel_card (hn : 0 < n) : (wheel n).card = n :=
  (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset

section
open NumberField

variable [Places (K q n)]

include χ in
theorem goodRam (hg : A.GoodAt (ratPlace q)) : A.GoodRam (K q n) := by
  intro w
  by_cases h : w.p = q
  · left; rwa [w.below_rat, h]
  exact .inr (χ.unramified w h)

theorem layer_K (hg : A.GoodAt (ratPlace q)) :
    let X := A.bc (algebraMap ℚ (K q n))
    HasLead (fun s => ∏ z ∈ wheel n, spiral A χ z s) X.rank X.B →
      Layer A χ X.rank (reduced X) := by
  intro X h
  have := q.prop.pos
  have hd : Real.sqrt |(discr (K q n) : ℝ)| = (Real.sqrt q.val)^(n-1) := by
    rw [Real.sqrt_eq_iff_eq_sq (abs_nonneg _) (by positivity),
      pow_right_comm, Real.sq_sqrt (by positivity)]
    simpa using congrArg (Nat.cast : ℕ → ℝ) χ.discr_natAbs
  have := χ.totalReal
  have hp := A.period_bc_totallyReal _ (goodRam A χ hg)
  rw [hd, pow_right_comm, χ.K_finrank] at hp
  have hp' : (A.period : ℂ)^n = padding A q^(n-1) * X.period := by
    unfold padding X
    exact_mod_cast hp.symm
  have eq : padding A q * reduced X = (padding A q / A.period)^n * X.B := by
    rw [div_pow, hp', reduced]
    rw [show padding A q ^ n = padding A q ^ (n-1) * padding A q by
      rw [← pow_succ, Nat.sub_add_cancel χ.pos],
      mul_div_mul_left _ _ (pow_ne_zero _ (padding_ne A))]
    ring
  simpa only [Layer, Finset.prod_mul_distrib, Finset.prod_const, wheel_card χ.pos,
    eq, zero_add] using (HasLead.const (pow_ne_zero n (rate_ne (q := q) A))).mul h

end

theorem spiral_one : spiral A χ 1 = A.euler.L := by
  have e : twistLine (K := ℚ) 1 = Representation.trivial ℂ _ ℂ := by
    ext1 g
    exact map_one (algebraMap ℂ (Module.End ℂ ℂ))
  rw [spiral, χ.geo_one, e, A.twistEuler_one_trivial]

theorem layer_one (χ : Character q 1) (h : HasLead A.euler.L A.rank A.B) :
    Layer A χ A.rank (reduced A) := by
  have hw : wheel 1 = {1} := by ext; simp [wheel_mem]
  have eq : padding A q * reduced A = padding A q / A.period * A.B := by
    unfold reduced; ring
  simpa only [Layer, hw, Finset.prod_singleton, spiral_one, eq, zero_add] using
    (HasLead.const (rate_ne (q := q) A)).mul h

structure Adjacent (p : Nat.Primes) (m n : ℕ) : Prop where
  seq : ∃ a : ℕ, m = p.val ^ a ∧ n = p.val ^ (a+1)

theorem adjacent_one (p : Nat.Primes) : Adjacent p 1 p.val := ⟨0,by simp⟩

variable {p : Nat.Primes}

theorem Adjacent.eq (h : Adjacent p m n) : n = m * p.val := by
  obtain ⟨_,rfl,rfl⟩ := h.seq
  rw [pow_succ]

theorem Adjacent.dvd (h : Adjacent p m n) : m ∣ n := h.eq ▸ dvd_mul_right _ _

theorem Adjacent.join (h : Adjacent p m n) :
    wheel n = primitiveRoots n ℂ ∪ wheel m ∧ Disjoint (primitiveRoots n ℂ) (wheel m) := by
  obtain ⟨a,rfl,rfl⟩ := h.seq
  have hm := pow_pos p.prop.pos a
  have lt := pow_lt_pow_right₀ p.prop.one_lt (Nat.lt_succ_self a)
  have hn := hm.trans lt
  constructor
  · ext z
    rw [wheel_mem hn, Finset.mem_union, mem_primitiveRoots hn, wheel_mem hm]
    constructor
    · intro hz
      refine or_iff_not_imp_right.mpr fun h' => ?_
      rw [← orderOf_eq_prime_pow h' hz]
      exact .orderOf z
    · exact fun hz => hz.elim (·.pow_eq_one) (Character.pow_one_of_lower h.dvd)
  · exact Finset.disjoint_left.mpr fun z hz hz' =>
      Nat.not_dvd_of_pos_of_lt hm lt
        (((mem_primitiveRoots hn).mp hz).dvd_of_pow_eq_one _ ((wheel_mem hm).mp hz'))

theorem packet_center (hs : χ.Sound A.spec) :
    HasCenter (fun s => ∏ z ∈ primitiveRoots n ℂ,
      (padding A q / A.period) * spiral A χ z s) (χ.V A.spec) := by
  refine HasCenter.prod _ fun z hz => ?_
  rw [A.spec_dim, A.spec_period, ← padding, mul_div_right_comm]
  refine HasCenter.mul ?_ (AV.center_of_twistOk
    (hs z ((mem_primitiveRoots χ.pos).mp hz).pow_eq_one))
  exact ⟨_, fun _ _ => analyticAt_const, fun _ _ => rfl, rfl⟩

theorem step (h : Adjacent p m n) {rm rn : ℕ} {cm cn : ℂ}
    (hm : Layer A (χ.lower h.dvd) rm cm) (hn : Layer A χ rn cn)
    (hs : χ.Sound A.spec) (hr : rm ≤ rn) :
    (χ.V A.spec ≠ 0 ↔ rn = rm) ∧
      (χ.V A.spec ≠ 0 → χ.V A.spec = cn / cm) := by
  unfold Layer at hm hn
  have lead : HasLead (fun s => ∏ z ∈ primitiveRoots n ℂ,
      (padding A q / A.period) * spiral A χ z s) ((rn-rm : ℕ) : ℤ) (cn / cm) := by
    have tmp := hn.div hm
    rw [mul_div_mul_left _ _ (padding_ne A)] at tmp
    rw [Nat.cast_sub hr]
    refine tmp.congr (fun s hs => ?_)
    rw [div_eq_iff (hm.not_zero hs), h.join.1, Finset.prod_union h.join.2]
    congr 1
    refine Finset.prod_congr rfl (fun z hz => ?_)
    rw [spiral, spiral, χ.geo_lower _ ((wheel_mem (χ.lower h.dvd).pos).mp hz)]
  rw [(packet_center A χ hs).unique (HasCenter.of_lead lead)]
  have := lead.ne_zero
  split_ifs <;> simp [this] <;> omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet
