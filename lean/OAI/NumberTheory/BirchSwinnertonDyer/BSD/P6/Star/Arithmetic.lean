module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Peer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.StarTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Descent.Valuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primary

/-!
# Arithmetic calibration lemmas

This file needs no global Sha finiteness. For `d=1, 7` the
`B` theorems just take an odd-primary vanishing as input.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

open Common Common.Cubic

namespace Descent

open Two

/-!
## Two-isogeny descent tests

For the calibrating curves d=1, 5, 7. We use the usual x-tests
directly (no need to construct the isogenies as scheme morphisms):
exactness with respect to the Kummer-pair formalism via the
two-isogeny formula.

The test `fore` takes the first component of each Kummer pair. The test
`back` takes the second component of pairs whose first component is trivial.
By `mem_back`, these are precisely the x-classes on `v² = u³ + 4d²u`.
-/

variable (d : ℕ) [NeZero d]

section

variable (K : Type) [Field K] [Algebra ℚ K] [CharZero K]

/-- x classes on E. -/
def fore : AddSubgroup (Sq K) := (im d K).map (AddMonoidHom.fst _ _)

/-- x classes on Y (see `mem_back`). -/
def back : AddSubgroup (Sq K) := (im d K).comap (AddMonoidHom.inr _ _)

lemma fore_of_mem {z} (h : z ∈ im d K) : z.1 ∈ fore d K := ⟨z, h, rfl⟩

lemma back_iff (z) : z ∈ back d K ↔ (0, z) ∈ im d K := Iff.rfl

lemma fst_of_x (P : (E d).pts K) (h0 : P ≠ 0) (hx : x P ≠ 0) :
    (pair d K P).1 = sc (x P) := by
  change ((r d).map (algebraMap ℚ K)).eval P = _
  simpa using ((r d).map (algebraMap ℚ K)).eval_of_x_ne h0 (by simpa using hx)

lemma snd_of_x (P : (E d).pts K) (h0 : P ≠ 0) (hx : x P ≠ d) :
    (pair d K P).2 = sc (x P - d) := by
  change ((s d).map (algebraMap ℚ K)).eval P = _
  simpa using ((s d).map (algebraMap ℚ K)).eval_of_x_ne h0 (by simpa using hx)

lemma fst_zero (P : (E d).pts K) (h0 : P ≠ 0) :
    (pair d K P).1 = 0 ↔ ∃ t m : K, x P = t ^ 2 ∧ m ^ 2 = (x P) ^ 2 - d ^ 2 := by
  rcases eq_or_ne (x P) 0 with h | h
  · obtain rfl := ((x_eq_zero _).mp h).resolve_left h0
    rw [pair_D, x_D, Prod.fst, sc_eq_zero]
    have := dne d K
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨0, i * d, by simp, by linear_combination - (d : K) ^ 2 * hi⟩
    · rintro ⟨_, m, _, hm⟩
      exact ⟨m / d, by field_simp; linear_combination -hm⟩
  · rw [fst_of_x d K _ h0 h, sc_eq_zero, isSquare_iff_exists_sq]
    constructor
    · rintro ⟨t, e⟩
      have ht : t ≠ 0 := by rintro rfl; simp [h] at e
      refine ⟨t, y P / t, e, ?_⟩
      field_simp
      rw [← e, eqnE]
      ring
    · rintro ⟨t, _, e, -⟩; exact ⟨t, e⟩

lemma snd_fiber (P : (E d).pts K) (h0 : P ≠ 0)
    (t m : K) (ht : x P = t ^ 2) (hm : m ^ 2 = (x P) ^ 2 - d ^ 2) :
    (pair d K P).2 = sc (2 * (x P + m)) := by
  have hd := dne d K
  rcases eq_or_ne (x P) (d : K) with h | h
  · have e := eqnE_fact P
    rw [h, sub_self, mul_zero, zero_mul, sq_eq_zero_iff] at e
    rw [h, sub_self, sq_eq_zero_iff] at hm
    have : P = Dplus d K := xy_ext h0 (Dplus_ne d K) (by simpa) (by simpa)
    rw [h, hm, add_zero, this, pair_Dplus, sc_mul_of_isSquare _ hd]
    rw [h] at ht
    exact ht.symm ▸ IsSquare.sq _
  rw [snd_of_x d K P h0 h]
  have nz : 2 * (x P + m) ≠ 0 := by
    intro he
    apply pow_ne_zero 2 hd
    linear_combination hm + (x P - m) / 2 * he
  rw [← Sq.add_eq_zero, ← sc_mul (sub_ne_zero.mpr h) nz, sc_eq_zero]
  exact ⟨x P + m - d, by linear_combination -hm⟩

/-- The Vélu formula identifies the second classes in pairs (0, z):
they're exactly the x classes on Y. At the origin and at (0, 0)
the x class is trivial (at (0, 0), the class of 4d²). -/
lemma mem_back (z) :
    z ∈ back d K ↔ ∃ u v : K, v ^ 2 = u ^ 3 + 4 * d ^ 2 * u ∧ z = sc u := by
  rw [back_iff, mem_im]
  constructor
  · rintro ⟨P, hP⟩
    rcases eq_or_ne P 0 with rfl | h
    · rw [map_zero] at hP
      exact ⟨0, 0, by ring, (congrArg Prod.snd hP).symm.trans sc_zero.symm⟩
    obtain ⟨t, m, ht, hm⟩ := (fst_zero d K P h).mp (congrArg Prod.fst hP)
    refine ⟨2 * (x P + m), 2 * t * (2 * (x P + m)), ?_,
      (congrArg Prod.snd hP).symm.trans (snd_fiber d K P h t m ht hm)⟩
    linear_combination -16 * (x P + m) ^ 2 * ht - 8 * (x P + m) * hm
  rintro ⟨u, v, e, rfl⟩
  rcases eq_or_ne u 0 with rfl | h
  · rw [sc_zero]
    exact ⟨0, map_zero _⟩
  let t := v / (2 * u)
  let m := u / 2 - t ^ 2
  have ht : 4 * t ^ 2 * u = u ^ 2 + 4 * d ^ 2 := by
    unfold t; field_simp; linear_combination 4 * e
  have hm : m ^ 2 = (t ^ 2) ^ 2 - d ^ 2 := by
    unfold m; linear_combination -ht / 4
  let P := pt d (t ^ 2) (t * m) (by linear_combination t ^ 2 * hm)
  have hP : P ≠ 0 := pt_ne _ _ _ _
  have hx : x P = t ^ 2 := x_pt ..
  rw [← hx] at hm
  refine ⟨P, Prod.ext ((fst_zero d K _ hP).mpr ⟨t, m, hx, hm⟩) ?_⟩
  rw [snd_fiber d K P hP t m hx hm, hx, show 2 * (t ^ 2 + m) = u by unfold m; ring]

end

lemma product : Nat.card (fore d ℚ) * Nat.card (back d ℚ) = 2 ^ (E d).rank * 4 := by
  have : ∀ z ∈ fore d ℚ, ∃ w, (z, w) ∈ im d ℚ := by
    rintro _ ⟨⟨z, w⟩, h, rfl⟩; exact ⟨w, h⟩
  choose σ hσ using this
  let f : fore d ℚ × back d ℚ → im d ℚ := fun (z, w) =>
    ⟨(z, σ z z.2 + w), by
      simpa using (im d ℚ).add_mem (hσ z z.2) ((back_iff d ℚ _).mp w.2)⟩
  rw [← card_im, ← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · rintro ⟨z, w⟩ ⟨z', w'⟩ h
    simp [f] at h
    obtain rfl : z = z' := h.1
    obtain rfl : w = w' := Subtype.ext (add_left_cancel h.2)
    rfl
  · rintro ⟨⟨z, w⟩, h⟩
    have hz := fore_of_mem d ℚ h
    have hb : w - σ z hz ∈ back d ℚ := (back_iff d ℚ _).mpr (by
      simpa using (im d ℚ).sub_mem h (hσ z hz))
    exact ⟨(⟨z, hz⟩, ⟨_, hb⟩), Subtype.ext (Prod.ext rfl (add_sub_cancel _ _))⟩

def All (T : (K : Type) → [Field K] → [Algebra ℚ K] → [CharZero K] → AddSubgroup (Sq K))
    (z : Sq ℚ) : Prop :=
  (∀ p : Nat.Primes, Sq.map (algebraMap ℚ ℚ_[p]) z ∈ T _) ∧
    Sq.map (algebraMap ℚ ℝ) z ∈ T _

def Done (T : (K : Type) → [Field K] → [Algebra ℚ K] → [CharZero K] → AddSubgroup (Sq K))
    (n : ℕ) : Prop :=
  (∀ z, All T z → z ∈ T ℚ) ∧ Nat.card (T ℚ) = n

lemma all_fore {ξ} (h : ξ ∈ sel d) : All (fore d) ξ.1 :=
  ⟨fun p => fore_of_mem d _ (((mem_sel d _).mp h).1 p),
    fore_of_mem d _ ((mem_sel d _).mp h).2⟩

lemma fore_all {z} (h : z ∈ fore d ℚ) : All (fore d) z := by
  obtain ⟨_, h, rfl⟩ := h
  exact all_fore d (im_le_sel d h)

lemma all_back (z) : All (back d) z ↔ (0, z) ∈ sel d := by
  simp [All, mem_sel, Sq.pairMap_apply, back_iff]

lemma back_all {z} (h : z ∈ back d ℚ) : All (back d) z :=
  (all_back d z).mpr (im_le_sel d h)

lemma finish (n : ℕ) (hf : Done (fore d) (2 ^ n * 2)) (hb : Done (back d) 2) :
    (E d).rank = n ∧ ∀ c : (E d).Sha, 2 • c = 0 → c = 0 := by
  have h := product d
  rw [hf.2, hb.2, mul_assoc, show 2 * 2 = 4 by rfl] at h
  refine ⟨(pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective (by omega),
    (im_eq_sel_iff d).mp (le_antisymm (im_le_sel d) ?_)⟩
  rintro ⟨z, w⟩ hs
  have hf' : z ∈ fore d ℚ := hf.1 _ (all_fore d hs)
  obtain ⟨⟨z', v⟩, hp, e⟩ := hf'
  obtain rfl : z' = z := e
  have : (0, w - v) ∈ sel d := by simpa using (sel d).sub_mem hs (im_le_sel d hp)
  have hb' := (back_iff d _ _).mp (hb.1 _ ((all_back d _).mpr this))
  simpa using (im d ℚ).add_mem hb' hp

lemma done_via {T} {n}
    (h : ∀ {z}, z ∈ T ℚ → All T z)
    (s : Set (Sq ℚ))
    (hs : ∀ z ∈ s, z ∈ T ℚ)
    (hc : s.ncard = n)
    (he : ∀ z, All T z → z ∈ s) :
    Done T n := by
  have e : s = T ℚ := Set.Subset.antisymm (fun z => hs z) (fun z hz => he z (h hz))
  exact ⟨fun z hz => hs z (he z hz),
    (Nat.card_coe_set_eq (T ℚ : Set (Sq ℚ))).trans (by rwa [← e])⟩

lemma neg_one : sc (-1 : ℚ) ≠ 0 := by
  rw [Ne, sc_eq_zero]
  rintro ⟨x, h⟩; nlinarith

omit [NeZero d] in
lemma neg_prime (hd : d.Prime) : sc (-(d : ℚ)) ≠ 0 := by
  have : 0 < (d : ℚ) := by exact_mod_cast hd.pos
  rw [Ne, sc_eq_zero]
  rintro ⟨x, h⟩; nlinarith

omit [NeZero d] in
lemma prime_ns (hd : d.Prime) : sc (d : ℚ) ≠ 0 := by
  intro e
  let p : Nat.Primes := ⟨d, hd⟩
  have : Fact d.Prime := ⟨hd⟩
  apply_fun Sq.map (algebraMap ℚ ℚ_[p]) at e
  rw [map_zero, Sq.map_sc, map_natCast] at e
  apply_fun parity p at e
  change parity p (sc (p.val : ℚ_[p])) = _ at e
  rw [parity_sc, map_zero, Padic.valuation_p, Int.cast_one] at e
  exact one_ne_zero e

lemma fore_D : sc (-1 : ℚ) ∈ fore d ℚ := by
  have := fore_of_mem d ℚ (pair_mem_im d _ (D d _))
  rw [pair_D] at this
  exact this

lemma fore_div {z} (h : All (fore d) z) :
    ∃ a : ℤ, z = sc (a : ℚ) ∧ a.natAbs ∣ d := by
  obtain ⟨a, e, _, ha⟩ := supported z d (fun p hp => by
    obtain ⟨_, hm, he⟩ := h.1 p
    rw [← he]
    exact im_parity1 d p hp hm)
  exact ⟨a, e, by simpa using Int.natAbs_dvd_natAbs.mpr ha⟩

lemma one_fore : Done (fore 1) 2 := by
  refine done_via (fun h => fore_all 1 h) {sc (-1 : ℚ), 0} ?_ (Set.ncard_pair neg_one) ?_
  · simp [fore_D]
  intro z hz
  obtain ⟨a, rfl, ha⟩ := fore_div 1 hz
  have := Nat.dvd_one.mp ha
  rcases (by omega : a = 1 ∨ a = -1) with rfl | rfl <;> simp

lemma prime_fore (hd : d.Prime) : Done (fore d) 4 := by
  have hn : sc (-(d : ℚ)) = sc (-1 : ℚ) + sc (d : ℚ) := by
    rw [← neg_one_mul (d : ℚ), sc_mul (neg_ne_zero.mpr one_ne_zero) (dne d ℚ)]
  refine done_via (fun h => fore_all d h) {sc (-(d : ℚ)), sc (d : ℚ), sc (-1 : ℚ), 0} ?_ ?_ ?_
  · have hp := fore_of_mem d ℚ (pair_mem_im d _ (Dplus d _))
    rw [pair_Dplus] at hp
    simp [fore_D]
    exact ⟨hn ▸ (fore d ℚ).add_mem (fore_D d) hp, hp⟩
  · rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair neg_one]
    · simp [prime_ns d hd]
      rw [eq_comm, ← Sq.add_eq_zero, ← hn]; exact neg_prime d hd
    · simp [neg_prime d hd]
      simp [hn, neg_one, prime_ns d hd]
  intro z hz
  obtain ⟨a, rfl, ha⟩ := fore_div d hz
  have := hd.eq_one_or_self_of_dvd _ ha
  rcases (by omega : a = 1 ∨ a = -1 ∨ a = d ∨ a = -d) with rfl | rfl | rfl | rfl <;> simp

lemma back_div {z} (h : All (back d) z) :
    ∃ m : ℕ, z = sc (m : ℚ) ∧ m ∣ 2 * d := by
  obtain ⟨a, e, _, ha⟩ := support2 d ((all_back d z).mp h)
  obtain ⟨u, v, hv, hu⟩ := (mem_back d ℝ _).mp h.2
  change z = _ at e
  rw [e, Sq.map_sc, map_intCast] at hu
  have : 0 ≤ u := by
    by_contra! h
    nlinarith [show (4 * (d : ℝ) ^ 2) * u ≤ 0 from
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le, pow_pos (neg_pos.mpr h) 3]
  rw [(sc_eq_zero u).mpr (Real.isSquare_iff.mpr this), sc_eq_zero, Real.isSquare_iff] at hu
  lift a to ℕ using (by exact_mod_cast hu)
  exact ⟨a, by simpa using e, by exact_mod_cast ha⟩

lemma back_two (q : ℕ) (hq : q.Prime) (v : ℚ) (hv : v ^ 2 = q ^ 3 + 4 * d ^ 2 * q)
    (h : ∀ m, m ∣ 2 * d → All (back d) (sc (m : ℚ)) → m = 1 ∨ m = q) :
    Done (back d) 2 := by
  refine done_via (fun h => back_all d h) {sc (q : ℚ), 0} ?_
    (Set.ncard_pair (prime_ns q hq)) ?_
  · simp
    exact (mem_back d ℚ _).mpr ⟨_, v, hv, rfl⟩
  intro z hz
  obtain ⟨m, rfl, hm⟩ := back_div d hz
  rcases h m hm hz with he | he <;> simp [he]

section

variable (p : ℕ) [Fact p.Prime]

lemma local_quartic (m n : ℕ) (hm : m * n = 4 * d ^ 2)
    (h : All (back d) (sc (m : ℚ))) :
    ∃ a b w : ℤ_[p], w ^ 2 = m * a ^ 4 + n * b ^ 4 ∧ (a = 1 ∨ b = 1) := by
  suffices ∃ (a b : ℤ_[p]), IsSquare ((m * a ^ 4 + n * b ^ 4 : ℤ_[p]) : ℚ_[p]) ∧
      (a = 1 ∨ b = 1) by
    obtain ⟨a, b, ⟨w, e⟩, hab⟩ := this
    have he := (m * a ^ 4 + n * b ^ 4 : ℤ_[p]).2
    rw [e, norm_mul] at he
    exact ⟨a, b, ⟨w, by nlinarith⟩, Subtype.ext (by simpa [sq] using e.symm), hab⟩
  obtain ⟨x, y, e, s⟩ := (mem_back d ℚ_[p] _).mp (h.1 ⟨p, Fact.out⟩)
  rw [Sq.map_sc, map_natCast] at s
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, 0, by rw [sc_zero, sc_eq_zero] at s; simpa, .inl rfl⟩
  have hn : (m : ℚ_[p]) ≠ 0 := by
    have : m * n ≠ 0 := by rw [hm]; have := NeZero.ne d; positivity
    exact_mod_cast left_ne_zero_of_mul this
  obtain ⟨a, rfl⟩ := (sc_eq_iff hx hn).mp s.symm
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  rw [← show (m : ℚ_[p]) * n = 4 * d ^ 2 by exact_mod_cast hm] at e
  rcases le_total ‖a‖ 1 with h | h
  · refine ⟨⟨a, h⟩, 1, ⟨y / (m * a), ?_⟩, .inr rfl⟩
    push_cast
    field_simp
    rw [e]
    ring
  refine ⟨1, ⟨a⁻¹, by rwa [norm_inv, inv_le_one₀ (norm_pos_iff.mpr ha)]⟩,
    ⟨y / (m * a ^ 3), ?_⟩, .inl rfl⟩
  push_cast
  field_simp
  rw [e]
  ring

lemma divp (w : ℤ_[p]) (he : PadicInt.toZMod w = 0) : (p : ℤ_[p]) ∣ w := by
  have : w ∈ RingHom.ker PadicInt.toZMod := he
  rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this

lemma odd_exclusion (m n : ℕ) (h : (p * m) * (p * n) = 4 * d ^ 2)
    (hq : ∀ a b : ZMod p, (a = 1 ∨ b = 1) → 0 ≠ m * a ^ 4 + n * b ^ 4) :
    ¬ All (back d) (sc ((p * m : ℕ) : ℚ)) := by
  intro h'
  obtain ⟨a, b, w, e, hab⟩ := local_quartic d p _ _ h h'
  push_cast at e
  have he := congrArg PadicInt.toZMod e
  simp at he
  obtain ⟨u, rfl⟩ := divp p w he
  have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : p * u ^ 2 = m * a ^ 4 + n * b ^ 4 := by
    apply mul_left_cancel₀ hp
    linear_combination e
  apply_fun PadicInt.toZMod at this
  exact hq (PadicInt.toZMod a) (PadicInt.toZMod b)
    (hab.imp (by rintro rfl; simp) (by rintro rfl; simp)) (by simpa)

end

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

lemma no_two_five : ¬ All (back 5) (sc ((2 : ℕ) : ℚ)) := by
  intro h
  obtain ⟨a, b, w, e, hab⟩ := local_quartic 5 5 2 50 rfl h
  push_cast at e
  have h0 : ∀ u v : ZMod 5, u ^ 2 = 2 * v ^ 4 → u = 0 ∧ v = 0 := by decide
  have he := congrArg PadicInt.toZMod e
  rw [map_pow, map_add, map_mul, map_mul, map_ofNat, map_ofNat, map_pow,
    show (50 : ZMod 5) = 0 by decide] at he
  rw [zero_mul, add_zero] at he
  obtain ⟨hw, ha⟩ := h0 _ _ he
  rcases hab with rfl | rfl
  · simp at ha
  obtain ⟨u, rfl⟩ := divp 5 w hw
  obtain ⟨t, rfl⟩ := divp 5 a ha
  push_cast at e
  have : u ^ 2 = 2 + 50 * t ^ 4 := by
    apply mul_left_cancel₀ (by norm_num : (25 : ℤ_[5]) ≠ 0)
    linear_combination e
  apply_fun PadicInt.toZMod at this
  refine one_ne_zero (h0 (PadicInt.toZMod u) 1 ?_).2
  simpa [map_ofNat, show (50 : ZMod 5) = 0 by decide] using this

theorem small (hd : d = 1 ∨ d = 5 ∨ d = 7) :
    (E d).rank = (if d = 1 then 0 else 1) ∧ (∀ c : (E d).Sha, 2 • c = 0 → c = 0) := by
  rcases hd with rfl | rfl | rfl
  · exact finish 1 0 one_fore (back_two 1 2 (by decide) 4 (by norm_num)
      (fun m hm _ => Nat.prime_two.eq_one_or_self_of_dvd m hm))
  · refine finish 5 1 (prime_fore 5 (by decide)) (back_two 5 5 (by decide) 25 (by norm_num) ?_)
    intro m hm h
    have hm' : m ∈ ({1, 2, 5, 10} : Finset ℕ) := by
      rw [show ({1, 2, 5, 10} : Finset ℕ) = (2 * 5 : ℕ).divisors by decide]
      exact Nat.mem_divisors.mpr ⟨hm, by decide⟩
    simp at hm'
    rcases hm' with rfl | rfl | rfl | rfl
    · simp
    · exact (no_two_five h).elim
    · simp
    · exact (odd_exclusion 5 5 2 2 rfl (by decide) h).elim
  · refine finish 7 1 (prime_fore 7 (by decide)) (back_two 7 2 (by decide) 20 (by norm_num) ?_)
    intro m hm h
    have hm' : m ∈ ({1, 2, 7, 14} : Finset ℕ) := by
      rw [show ({1, 2, 7, 14} : Finset ℕ) = (2 * 7 : ℕ).divisors by decide]
      exact Nat.mem_divisors.mpr ⟨hm, by decide⟩
    simp at hm'
    rcases hm' with rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact (odd_exclusion 7 7 1 4 rfl (by decide) h).elim
    · exact (odd_exclusion 7 7 2 2 rfl (by decide) h).elim

end Descent

@[expose] public section

theorem rank_one : (E 1).rank = 0 :=
  (Descent.small 1 (by simp)).1

theorem sha_one_two : ∀ c : (E 1).Sha, 2 • c = 0 → c = 0 :=
  (Descent.small 1 (by simp)).2

theorem rank_five : (E 5).rank = 1 :=
  (Descent.small 5 (by simp)).1

theorem sha_five_two : ∀ c : (E 5).Sha, 2 • c = 0 → c = 0 :=
  (Descent.small 5 (by simp)).2

theorem rank_seven : (E 7).rank = 1 :=
  (Descent.small 7 (by simp)).1

theorem sha_seven_two : ∀ c : (E 7).Sha, 2 • c = 0 → c = 0 :=
  (Descent.small 7 (by simp)).2

theorem mw_G : IsMWBasis (fun _ : Fin 1 => G) := mw_G_of_rank rank_seven

theorem regulator_one : (E 1).regulator = 1 := by
  obtain ⟨_, h⟩ := (E 1).exists_isMWBasis_of_rank rank_one
  rw [(E 1).regulator_eq_det h, Matrix.det_isEmpty]

theorem regulator_seven : (E 7).regulator = H G := by
  rw [(E 7).regulator_eq_det mw_G, Matrix.det_fin_one]
  rfl

variable (d : ℕ) [NeZero d]

/-- Residual odd-primary input for B computed in calibration. -/
def OddClear : Prop :=
  ∀ p : Nat.Primes, 2 < p.val → ∀ c : (E d).Sha, p.val • c = 0 → c = 0

theorem oddClear_subsingleton
    (htwo : ∀ c : (E d).Sha, 2 • c = 0 → c = 0) (h : OddClear d) :
    Subsingleton (E d).Sha := by
  suffices hh : ∀ n : ℕ, n ≠ 0 → ∀ c : (E d).Sha, n • c = 0 → c = 0 by
    constructor
    intro a b
    obtain ⟨n, hn, he⟩ := (E d).sha_torsion (a - b)
    exact sub_eq_zero.mp (hh n hn _ he)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn c hc
    by_cases e : n = 1
    · simpa [e] using hc
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd e
    have hm : m ≠ 0 := right_ne_zero_of_mul hn
    apply ih m (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm) hp.one_lt) hm
    rw [mul_smul] at hc
    rcases hp.two_le.eq_or_lt with rfl | hgt
    · exact htwo _ hc
    · exact h ⟨p, hp⟩ hgt _ hc

theorem sha_one (h : OddClear 1) : Subsingleton (E 1).Sha :=
  oddClear_subsingleton 1 sha_one_two h

theorem sha_seven (h : OddClear 7) : Subsingleton (E 7).Sha :=
  oddClear_subsingleton 7 sha_seven_two h

/-- Total Tamagawa number in terms of a finite list. -/
theorem total_tamagawa (hd : Squarefree d) (s : Finset Nat.Primes)
    (hs : ∀ p : Nat.Primes, p.val ∣ 2 * d → p ∈ s) :
    ∏ᶠ v, (E d).tamagawa v =
      ∏ p ∈ s, if p.val ∣ d then 4 else if p.val = 2 then 2 else 1 := by
  change ∏ᶠ p, (E d).tamagawa (ratPlace p) = _
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := s)]
  · exact Finset.prod_congr rfl fun p _ => tamagawa hd p
  intro p hp
  change (E d).tamagawa (ratPlace p) ≠ 1 at hp
  rw [tamagawa hd] at hp
  apply hs
  split_ifs at hp with h e
  · exact dvd_mul_of_dvd_right h _
  · rw [e]; simp
  · contradiction

theorem total_one : ∏ᶠ v, (E 1).tamagawa v = 2 := by
  rw [total_tamagawa _ squarefree_one {⟨2, Nat.prime_two⟩}]
  · decide
  intro p hp
  rw [mul_one, Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two] at hp
  exact Finset.mem_singleton.mpr (Subtype.ext hp)

theorem total_seven : ∏ᶠ v, (E 7).tamagawa v = 8 := by
  have h7 : Nat.Prime 7 := by decide
  rw [total_tamagawa _ sf7 {⟨2, Nat.prime_two⟩, ⟨7, by decide⟩}]
  · decide
  intro p hp
  rw [p.property.dvd_mul,
    Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq p.property h7] at hp
  rw [Finset.mem_insert, Finset.mem_singleton]
  exact hp.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)

theorem B_one (h : OddClear 1) : (E 1).B = (E 1).period / 8 := by
  have := sha_one h
  rw [AV.B, regulator_one, Nat.card_unique, (E 1).dual_torsCount,
    tors_count squarefree_one, total_one]
  push_cast
  ring

theorem B_seven (h : OddClear 7) : (E 7).B = (E 7).period * H G / 2 := by
  have := sha_seven h
  rw [AV.B, regulator_seven, Nat.card_unique, (E 7).dual_torsCount, tors_count sf7, total_seven]
  push_cast
  ring

theorem twin : (E 1).Twin (E d) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (d : AlgebraicClosure ℚ) (by decide : 0 < 2)
  exact ⟨twistIso 1 d u (by rw [show 4 = 2 * 2 by rfl, pow_mul, hu]; simp)⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
