module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Column.Artin

/-!
# Principal-part normal form modulo Artin–Schreier
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
open Filter Topology

open Cyc Common.Hodge
variable {p : Nat.Primes}

namespace Column
open IsUltrametricDist
variable {H K : Level p} {C : Column p} {σ : J p} {b : ℕ} {t x : C.F}
variable {ψ : J p → ZMod p} {y : C.F}

open Polynomial (coeff_zero coeff_add coeff_sub leadingCoeff_ne_zero monomial
  coeff_monomial eval₂RingHom)

abbrev Packet (p : Nat.Primes) := Polynomial (k0 p)

variable {f g : Packet p}

/-- Supported on positive exponents prime to p. -/
def Clean (f : Packet p) : Prop := ∀ i, (p : ℕ) ∣ i → f.coeff i = 0

lemma clean_zero : Clean (0 : Packet p) := fun i _ => coeff_zero i

lemma Clean.add (hf : Clean f) (hg : Clean g) : Clean (f + g) := by
  intro i hi
  rw [coeff_add, hf i hi, hg i hi, add_zero]

lemma Clean.sub (hf : Clean f) (hg : Clean g) : Clean (f - g) := by
  intro i hi
  rw [coeff_sub, hf i hi, hg i hi, sub_self]

lemma Clean.degree (hf : Clean f) (h : f ≠ 0) : ¬ (p : ℕ) ∣ f.natDegree :=
  fun hd => leadingCoeff_ne_zero.mpr h (hf _ hd)

lemma clean_monomial {i : ℕ} (hi : ¬ (p : ℕ) ∣ i) (a : k0 p) :
    Clean (monomial i a) := by
  intro j hj
  rw [coeff_monomial, _root_.ite_eq_right]
  rintro rfl; exact hi hj

def evalAt (C : Column p) (t : C.F) : Packet p →+* C.F :=
  eval₂RingHom C.κ t⁻¹

lemma evalAt_eq (t : C.F) (f : Packet p) :
    C.evalAt t f =
      ∑ i ∈ Finset.range (f.natDegree + 1), C.κ (f.coeff i) * t⁻¹ ^ i :=
  Polynomial.eval₂_eq_sum_range _ _

lemma evalAt_monomial (t : C.F) (b : ℕ) (a : k0 p) :
    C.evalAt t (monomial b a) = C.κ a * t⁻¹ ^ b :=
  Polynomial.eval₂_monomial _ _

lemma evalAt_layer (ht : t ∈ C.layer H) (f : Packet p) :
    C.evalAt t f ∈ C.layer H := by
  rw [evalAt_eq]
  exact sum_mem (fun i _ => (C.layer H).mul_mem (C.κ_mem_layer _ _)
    ((C.layer H).pow_mem ((C.layer H).inv_mem ht) i))

lemma norm_evalAt (ht : ‖t‖ = ρ H) (hf : f ≠ 0) :
    ‖C.evalAt t f‖ = (ρ H)⁻¹ ^ f.natDegree := by
  have hp : 1 < (ρ H)⁻¹ := (one_lt_inv₀ (ρ_pos H)).mpr (ρ_lt_one H)
  have h0 := zero_lt_one.trans hp
  let w i := C.κ (f.coeff i) * t⁻¹ ^ i
  have small (n : ℕ) (hle : n ≤ f.natDegree) :
      ‖∑ i ∈ Finset.range n, w i‖ < (ρ H)⁻¹ ^ f.natDegree := by
    induction n with
    | zero => simpa using pow_pos h0 f.natDegree
    | succ n ih =>
      rw [Finset.sum_range_succ]
      refine (norm_add_le_max ..).trans_lt (max_lt (ih (by omega)) ?_)
      unfold w
      rw [norm_mul, norm_pow, norm_inv, ht]
      exact (mul_le_of_le_one_left (pow_pos h0 n).le (C.norm_κ_le _)).trans_lt
        (pow_lt_pow_right₀ hp hle)
  have he : ‖w f.natDegree‖ = (ρ H)⁻¹ ^ f.natDegree := by
    unfold w
    have h : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hf
    rw [norm_mul, C.norm_κ h, one_mul, norm_pow, norm_inv, ht]
  rw [evalAt_eq, Finset.sum_range_succ]
  have hlt := (small _ le_rfl).trans_eq he.symm
  exact (norm_add_eq_max_of_norm_ne_norm hlt.ne).trans ((max_eq_right hlt.le).trans he)

lemma packet_singular (hf : Clean f) (ht : ‖t‖ = ρ H)
    (hx : x ∈ C.layer H) (h : C.wp x = C.evalAt t f) : f = 0 := by
  by_contra hn
  exact notMem_wp_pole (hf.degree hn) (by rw [h, norm_evalAt ht hn]) hx

/-- Cancelling one leading term. -/
private lemma cancel (ht : t ∈ C.layer H) (hnt : ‖t‖ = ρ H) {b : ℕ} (hb : 0 < b)
    (a : k0 p) :
    ∃ (f : Packet p), Clean f ∧ ∃ y ∈ C.layer H,
      ‖C.κ a * t⁻¹ ^ b - C.wp y - C.evalAt t f‖ < (ρ H)⁻¹ ^ b := by
  have hp : 1 < (ρ H)⁻¹ := (one_lt_inv₀ (ρ_pos H)).mpr (ρ_lt_one H)
  by_cases hd : (p : ℕ) ∣ b
  · obtain ⟨d, rfl⟩ := hd
    obtain ⟨c, hc⟩ := (frobeniusEquiv (k0 p) p).surjective a
    change c ^ (p : ℕ) = a at hc
    let y := C.κ c * t⁻¹ ^ d
    refine ⟨0, clean_zero, y, (C.layer H).mul_mem (C.κ_mem_layer _ _)
      ((C.layer H).pow_mem ((C.layer H).inv_mem ht) d), ?_⟩
    have he : y ^ (p : ℕ) = C.κ a * t⁻¹ ^ ((p : ℕ) * d) := by
      unfold y
      rw [mul_pow, ← map_pow, hc, ← pow_mul, mul_comm d]
    rw [map_zero, sub_zero, wp_eq, he, sub_sub_cancel]
    have hlt : d < (p : ℕ) * d := by
      simpa using mul_lt_mul_of_pos_right p.2.one_lt
        (Nat.pos_of_ne_zero (right_ne_zero_of_mul hb.ne'))
    unfold y
    rw [norm_mul, norm_pow, norm_inv, hnt]
    exact (mul_le_of_le_one_left (pow_pos (zero_lt_one.trans hp) d).le
      (C.norm_κ_le _)).trans_lt (pow_lt_pow_right₀ hp hlt)
  · refine ⟨_, clean_monomial hd a, 0, zero_mem _, ?_⟩
    rw [map_zero, sub_zero, evalAt_monomial, sub_self, norm_zero]
    exact pow_pos (zero_lt_one.trans hp) _

/-- Principal-part decomposition modulo Artin–Schreier. -/
theorem decompose (ht : t ∈ C.layer H) (hnt : ‖t‖ = ρ H) (hx : x ∈ C.layer H) :
    ∃ f, Clean f ∧ ∃ y ∈ C.layer H, C.wp y + C.evalAt t f = x := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ‖x‖ ≤ (ρ H)⁻¹ ^ b :=
    (pow_unbounded_of_one_lt ‖x‖ ((one_lt_inv₀ (ρ_pos H)).mpr (ρ_lt_one H))).imp
      fun _ h => h.le
  induction b generalizing x with
  | zero =>
    rw [pow_zero] at hb
    obtain ⟨y, hy, he⟩ := wp_integral hx hb
    exact ⟨0, clean_zero, y, hy, by rw [map_zero, add_zero, he]⟩
  | succ b ih =>
    have he : ‖t⁻¹ ^ (b+1)‖ = (ρ H)⁻¹ ^ (b+1) := by rw [norm_pow, norm_inv, hnt]
    have hp : 0 < ‖t⁻¹ ^ (b+1)‖ := he.symm ▸ pow_pos (inv_pos.mpr (ρ_pos H)) _
    obtain ⟨a, ha⟩ := C.residue (x := x / t⁻¹ ^ (b+1))
      (by rwa [norm_div, div_le_one hp, he])
    let w := C.κ a * t⁻¹ ^ (b+1)
    have hxw : ‖x - w‖ < (ρ H)⁻¹ ^ (b+1) := by
      unfold w
      rwa [← he, ← div_lt_one hp, ← norm_div, sub_div,
        mul_div_cancel_right₀ _ (norm_pos_iff.mp hp)]
    obtain ⟨g, hg, z, hz, h⟩ := cancel ht hnt (Nat.succ_pos b) a
    let r := x - C.wp z - C.evalAt t g
    have hr : r ∈ C.layer H :=
      sub_mem (sub_mem hx (wp_mem _ hz)) (evalAt_layer ht g)
    have hr' : ‖r‖ ≤ (ρ H)⁻¹ ^ b := by
      have hlt : ‖r‖ < ρ H ^ (-((b+1 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow,
          show r = (x - w) + (w - C.wp z - C.evalAt t g) by unfold r; abel]
        exact (norm_add_le_max ..).trans_lt (max_lt hxw h)
      simpa using C.le_next hr hlt
    obtain ⟨f, hf, y, hy, h'⟩ := ih hr hr'
    refine ⟨f + g, hf.add hg, y + z, add_mem hy hz, ?_⟩
    rw [map_add, map_add, add_add_add_comm, h']
    unfold r
    abel

variable {m : ℕ}

/-- Invariance of coefficients under q-Frobenius. -/
def Rational (m : ℕ) (f : Packet p) : Prop := ∀ i, f.coeff i ∈ Fq p m

lemma Rational.fixed (hf : Rational m f) (ht : (C.S ^ m) t = t) :
    (C.S ^ m) (C.evalAt t f) = C.evalAt t f := by
  rw [evalAt_eq, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_mul, map_pow, map_inv₀, ht, C.S_pow_κ_eq.mpr (hf i)]

private def frobInv (p : Nat.Primes) (m : ℕ) : k0 p →+* k0 p :=
  (iterateFrobeniusEquiv (k0 p) p m).symm.toRingHom

private lemma frobInv_pow (a : k0 p) :
    (frobInv p m a) ^ (p : ℕ) ^ m = a :=
  (iterateFrobeniusEquiv (k0 p) p m).apply_symm_apply a

private lemma S_pow_κ' (C : Column p) (a : k0 p) :
    (C.S ^ m) (C.κ a) = C.κ (frobInv p m a) := by
  apply (iterateFrobenius C.F p m).injective
  rw [iterateFrobenius_def, S_pow_κ, iterateFrobenius_def, ← map_pow, frobInv_pow]

lemma rational_of_congr (hf : Clean f) (ht : (C.S ^ m) t = t)
    (hnt : ‖t‖ = ρ H) (hx : x ∈ C.layer H)
    (he : C.wp x = (C.S ^ m) (C.evalAt t f) - C.evalAt t f) : Rational m f := by
  let g : Packet p := f.map (frobInv p m)
  have hg : Clean g := by
    intro i hi
    rw [show g = f.map _ from rfl, Polynomial.coeff_map, hf i hi, map_zero]
  have eq : (C.S ^ m) (C.evalAt t f) = C.evalAt t g := by
    unfold g
    rw [evalAt_eq, map_sum, evalAt_eq, Polynomial.natDegree_map]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, map_pow, map_inv₀, ht, S_pow_κ', Polynomial.coeff_map]
  rw [eq, ← map_sub] at he
  have e := sub_eq_zero.mp (packet_singular (hg.sub hf) hnt hx he)
  intro i
  have ei : g.coeff i = f.coeff i := by rw [e]
  unfold g at ei
  rw [Polynomial.coeff_map] at ei
  exact mem_Fq.mpr ((congrArg (· ^ (p : ℕ) ^ m) ei.symm).trans (frobInv_pow _))

/-- The bounded packets at fixed positive period are finite. -/
lemma finite_ball (p : Nat.Primes) (hm : 0 < m) (b : ℕ) :
    {f : Packet p | Clean f ∧ f.natDegree ≤ b ∧ Rational m f}.Finite := by
  let V := {f : Packet p | Clean f ∧ f.natDegree ≤ b ∧ Rational m f}
  let j (f : V) (i : Fin (b+1)) : Fq p m := ⟨f.val.coeff i, f.2.2.2 i⟩
  have := finite_Fq p hm
  refine Finite.of_injective j fun f g he => Subtype.ext (Polynomial.ext fun i => ?_)
  by_cases hi : i < b+1
  · exact congrArg Subtype.val (congrFun he ⟨i, hi⟩)
  have hbi : b < i := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (f.2.2.1.trans_lt hbi),
    Polynomial.coeff_eq_zero_of_natDegree_lt (g.2.2.1.trans_lt hbi)]

end Column

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
