module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cassette
public import Mathlib.GroupTheory.Sylow

/-!
# Encoding arithmetic terms

Our ordinary terms must have coefficients per marker in the range
`[0,r)` (and their number must be modest). They encode address
coordinates, one combo for the edge, and the pad, so that the exact
sum `(address + b•edge, pad)` is produced. We can afford unary
coordinates; the pad is done binary via any index-two flag in
the dyadic torsion group.

Also: reading signed edges as integer multiples.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.FullSha

namespace Script

abbrev Row {k : Knob} (s : Stage k) := Fin s.m → ℤ

variable {k : Knob} {s : Stage k} {Γ : Type} [AddCommGroup Γ]

open Obs

lemma binary {n : ℕ} (hn : Nat.card Γ = 2 ^ n) {r : ℕ} (hr : 1 < r) :
    ∃ z : Fin n → Γ, ∀ a : Γ, ∃ b : Fin n → Fin r, ∑ i, (b i).val • z i = a := by
  induction n generalizing Γ with
  | zero =>
    have := (Nat.card_eq_one_iff_unique.mp (hn.trans (pow_zero _))).1
    exact ⟨0, fun _ => ⟨Fin.elim0, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    have : Finite Γ := Nat.finite_of_card_ne_zero (by rw [hn]; positivity)
    obtain ⟨H', hd⟩ := Sylow.exists_subgroup_card_pow_prime (G := Multiplicative Γ) 2
      (n := n) (by change _ ∣ Nat.card Γ; rw [hn, pow_succ]; exact dvd_mul_right ..)
    let H : AddSubgroup Γ := AddSubgroup.toSubgroup.symm H'
    change Nat.card H = 2 ^ n at hd
    have hidx := H.card_mul_index
    rw [hn, hd, pow_succ] at hidx
    obtain ⟨c, hc⟩ := AddSubgroup.index_eq_two_iff'.mp
      (Nat.eq_of_mul_eq_mul_left (by positivity) hidx)
    obtain ⟨z, hz⟩ := ih hd
    refine ⟨Fin.cons (-c) (fun i => (z i).val), fun a => ?_⟩
    have : ∃ k : Fin r, k.val • c + a ∈ H := by
      rcases (hc a).or with h|h
      · exact ⟨⟨1, hr⟩, by simpa⟩
      · exact ⟨⟨0, by omega⟩, by simpa⟩
    obtain ⟨k, hk⟩ := this
    obtain ⟨b, hb⟩ := hz ⟨_, hk⟩
    have hb' : ∑ i, (b i).val • (z i).val = k.val • c + a := by
      simpa using congrArg H.subtype hb
    exact ⟨Fin.cons k b, by simp [Fin.sum_univ_succ, hb']⟩

lemma unary (x : Fin s.m → ZMod s.W) :
    ∃ a : Fin s.W × Fin s.m → Fin s.r,
      ∑ j, (a j).val • (Pi.single j.2 (1:ℤ) : Row s) = Cassette.address x := by
  let f (i) : Fin s.W := ⟨(x i).val, ZMod.val_lt _⟩
  let a (j : Fin s.W × Fin s.m) : Fin s.r :=
    ⟨if j.1 < f j.2 then 1 else 0, by split; exact s.one_lt_r; exact s.r_pos⟩
  refine ⟨a, funext fun i => ?_⟩
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  simp_rw [Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq,
    _root_.ite_eq_left (Finset.mem_univ _)]
  simp only [a, ite_smul, one_smul, zero_smul, Finset.sum_boole]
  rw [show Finset.univ.filter (· < f i) = Finset.Iio (f i) from by ext; simp, Fin.card_Iio]
  rfl

def code (d : Row s) (a : Cassette s Γ) : Row s × Γ :=
  (Cassette.address a.1.1 + a.2.val • d, a.1.2)

def Small (d : Row s) := ∀ i, |(d i : ℝ)| ≤ s.P

structure Encoder (Γ : Type) [AddCommGroup Γ] (d : Row s) where
  J : Type
  [finiteJ : Fintype J]
  count : (Fintype.card J : ℝ) ≤ s.P ^ (k.u : ℝ)
  atom : J → Row s × Γ
  small (j) : Small (atom j).1
  β : J → Cassette s Γ → Fin s.r
  total (a) : ∑ j, (β j a).val • atom j = code d a

attribute [instance] Encoder.finiteJ

lemma encoder {d : Row s} (hd : Small d) {n : ℕ}
    (hn : Nat.card Γ = 2 ^ n)
    (hc : (s.W : ℝ) * s.m + 1 + n ≤ s.P ^ (k.u : ℝ)) :
    Nonempty (Encoder Γ d) := by
  obtain ⟨z, hz⟩ := binary hn s.one_lt_r
  choose b hb using hz
  choose addr ha using unary (s := s)
  let J := ((Fin s.W × Fin s.m) ⊕ Unit) ⊕ Fin n
  let atom : J → Row s × Γ :=
    Sum.elim (Sum.elim (fun j => (Pi.single j.2 1, 0)) (fun _ => (d, 0))) (fun i => (0, z i))
  let β (j : J) (a : Cassette s Γ) : Fin s.r :=
    Sum.elim (Sum.elim (addr a.1.1) (fun _ => ⟨a.2.val, ZMod.val_lt _⟩)) (b a.1.2) j
  refine ⟨⟨J, ?_, atom, ?_, β, ?_⟩⟩
  · simpa [J] using hc
  · rintro ((j|_)|_)
    · intro i
      change |((Pi.single j.2 (1 : ℤ) : Row s) i : ℝ)| ≤ _
      rw [Pi.single_apply]
      split
      · simpa using s.one_lt_P.le
      · simpa using s.P_pos.le
    · exact hd
    · intro i
      change |((0:ℤ) : ℝ)| ≤ _
      simpa using s.P_pos.le
  · intro a
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    exact Prod.ext (by simp [atom, β, code, Prod.fst_sum, -nsmul_eq_mul, ha])
      (by simp [atom, β, code, Prod.snd_sum, hb])

/-! ## Weighted combinations -/

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

def dot {m : ℕ} (x : Fin m → A) : (Fin m → ℤ) →+ A where
  toFun d := ∑ i, d i • x i
  map_zero' := by simp
  map_add' := by intros; simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma dot_apply {m : ℕ} (x : Fin m → A) (d) : dot x d = ∑ i, d i • x i := rfl

lemma map_dot {m : ℕ} (x : Fin m → A) (f : A →+ B) (d) :
    f (dot x d) = dot (fun i => f (x i)) d := by
  simp [dot_apply]

/-- Index of the multiple of the Sha class (binary). -/
def multiple {m : ℕ} : (Fin m → ℤ) →+ ℤ :=
  dot (fun i => 2 ^ i.val)

lemma multiple_spec {m : ℕ} {e : Fin m → ℤ} (he : ∀ i, |e i| ≤ 1) :
    (multiple e = 0 → e = 0) ∧ (multiple e).natAbs < 2 ^ m := by
  induction m with
  | zero => rw [Subsingleton.elim e 0, map_zero]; simp
  | succ m ih =>
    obtain ⟨h0, hlt⟩ := ih (e := fun i => e i.succ) (fun _ => he _)
    have eqn : multiple e = e 0 + multiple (fun i => e i.succ) * 2 := by
      rw [multiple, dot_apply, Fin.sum_univ_succ, multiple, dot_apply]
      simp [pow_succ, Finset.sum_mul, mul_assoc]
    have := abs_le.mp (he 0)
    rw [eqn, pow_succ]
    refine ⟨fun h => ?_, by omega⟩
    have h1 : e 0 = 0 := by omega
    funext j
    refine Fin.cases h1 (fun i => ?_) j
    exact congrFun (h0 (by omega)) i

lemma small_smul {e : Row s} (he : ∀ i, |e i| ≤ 1) {c : ℕ} (hc : c ≤ s.base) :
    Small (c • e) := by
  intro i
  rw [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ (s.base : ℝ) * 1 :=
      mul_le_mul (by exact_mod_cast hc) (by exact_mod_cast he i) (by positivity) (by positivity)
    _ = s.P := by rw [mul_one, s.cast_base]

lemma multiple_smul {m : ℕ} (x : A) (e : Fin m → ℤ) :
    multiple e • x = dot (fun i => (2 ^ i.val : ℕ) • x) e := by
  simp [multiple, dot_apply, Finset.sum_smul, mul_smul]
  simp_rw [← show ∀ n : ℕ, ((2 ^ n : ℕ) : ℤ) = 2 ^ n by simp, natCast_zsmul]

/-! ## Matching shift calculation

At horizontal u, on branch σ going to vertical v. -/

def endpoint (qU qV : Row s →+ Γ) (σ : Γ →+ Γ) : Row s × Γ →+ Γ where
  toFun h := σ (qV h.1 + h.2) - qU h.1
  map_zero' := by simp
  map_add' := by
    intros; simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel

lemma endpoint_apply (qU qV : Row s →+ Γ) (σ : Γ →+ Γ) (h) :
    endpoint qU qV σ h = σ (qV h.1 + h.2) - qU h.1 := rfl

/-- Target at u on side t. -/
def aim (qU : Row s →+ Γ) (trans : Γ →+ A) (tick : ZMod s.r →+ A) (t : Bool)
    (a : Cassette s Γ) : A :=
  trans (qU (Cassette.address a.1.1)) + if t then tick a.2 else 0

lemma aim_add (qU : Row s →+ Γ) (trans : Γ →+ A) (tick : ZMod s.r →+ A) (t : Bool)
    (x b c) :
    aim qU trans tick t (x, b+c) =
    aim qU trans tick t (x, b) + if t then tick c else 0 := by
  cases t <;> simp [aim, add_assoc]

/-- Negative of the coefficient-weighted endpoint sum is
the target plus a function of the tag. -/
lemma match_aim (qU qV : Row s →+ Γ) (σ : Γ →+ Γ)
    {d : Row s} (enc : Encoder Γ d)
    (τ : Γ) (t : Bool) (a : Cassette s Γ)
    (trans : Γ →+ A) (tick : ZMod s.r →+ A) (ht : trans τ = tick 1) :
    aim qU trans tick t a + -trans (σ (Cassette.tag qV d a)) =
      - (a.2.val • trans (qU d - if t then τ else 0) +
        ∑ j, (enc.β j a).val • trans (endpoint qU qV σ (enc.atom j))) := by
  simp_rw [← map_nsmul, ← map_sum]

  have hτ : trans (a.2.val • (if t then τ else 0)) = if t then tick a.2 else 0 := by
    split
    · rw [map_nsmul, ht, ← map_nsmul]
      simp
    · simp
  rw [enc.total, endpoint_apply, aim, smul_sub, map_sub, hτ]
  simp only [code, Cassette.tag_expand, map_add, map_nsmul, map_sub]
  abel

end Script
end BSD.FullSha

/-!
# Numerical estimates for the script

Bundle a few elementary scale inequalities on the knobs and
stages. In particular we have slack both in the switch height
(relative to budget scale θ) and the total toll.
-/


namespace BSD.FullSha

namespace Script

open Filter

variable {k : Knob}

def padLength (s : Stage k) (g : ℕ) :=
  (k.u ^ 4 * k.u ^ 3 * s.n) * (2 * g)

lemma pow_padLength (s : Stage k) (g : ℕ) :
    2 ^ padLength s g = s.D ^ (2 * g) := by
  rw [padLength, pow_mul, Stage.D, s.pow_two_eq]

/-- Height allowance per ordinary point of the seed. -/
def tiny (s : Stage k) (E : ℕ) : ℝ := s.P ^ E / (s.D : ℝ)^2

lemma tiny_nonneg (s : Stage k) (E : ℕ) : 0 ≤ tiny s E := by unfold tiny; positivity

/-- Probability allowance for ordinary failures, after union bound. -/
def loss (s : Stage k) : ℝ := s.m * s.P ^ (-1000 : ℝ)

lemma loss_nonneg (s : Stage k) : 0 ≤ loss s := by unfold loss; positivity

lemma loss_eq (s : Stage k) : loss s = s.P ^ (-900 : ℝ) := by
  rw [loss, s.cast_m, ← Real.rpow_add s.P_pos]
  congr 1
  norm_num

structure Margins (s : Stage k) (g deg nBad C E : ℕ) : Prop where
  switch : C ≤ s.base
  log_card : Real.log (↑(s.D ^ (2 * g)) : ℝ) ≤ (k.u : ℝ)^8 * Real.log s.P
  encoder : (s.W : ℝ) * s.m + 1 + padLength s g ≤ s.P ^ (k.u : ℝ)
  fine : (s.m : ℝ)^2 * (s.P^2 * (12 * tiny s E)) ≤ (s.D : ℝ)⁻¹
  coarse : 2 * ((s.D : ℝ)⁻¹ + s.P ^ (0.6 - 0.1 / (g : ℝ))) ≤
    s.P ^ (0.6 - 100 * k.a)
  events : s.θ / s.P ≤ 2 * s.P ^ (-0.4 : ℝ) - loss s
  branch : deg * loss s ≤ s.P ^ (-400 : ℝ)
  toll :
    (1 + nBad * s.P) +
      s.P ^ (120 : ℝ) * (s.P ^ (-200 : ℝ) + loss s) +
      s.P ^ (-4 * (k.u : ℝ)) * (s.m * s.P ^ E)
    ≤ s.P ^ (1.05 : ℝ)

variable (s : Stage k)

lemma events :
    s.θ / s.P ≤ 2 * s.P ^ (-0.4 : ℝ) - loss s := by
  rw [Stage.θ, ← Real.rpow_sub_one s.P_pos.ne', loss_eq,
    two_mul, add_sub_assoc]
  refine le_add_of_le_of_nonneg
    (Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le (by linarith [k.a_pos]))
    (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le (by norm_num)))

lemma branch {deg : ℕ} (hd : (deg : ℝ) ≤ s.P) :
    deg * loss s ≤ s.P ^ (-400 : ℝ) := by
  refine (mul_le_mul_of_nonneg_right hd (loss_nonneg s)).trans ?_
  rw [loss_eq, mul_comm, ← Real.rpow_add_one s.P_pos.ne']
  exact Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le (by norm_num)

lemma log_card {g : ℕ} (h : 2 * g ≤ k.u) :
    Real.log (↑(s.D ^ (2 * g)) : ℝ) ≤ (k.u : ℝ)^8 * Real.log s.P := by
  rw [Nat.cast_pow, s.cast_D, Real.log_pow, Real.log_rpow s.P_pos, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ s.log_P_pos.le
  rw [show 8 = 4 + 4 from rfl, pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (h.trans (Nat.le_self_pow (by decide : 4 ≠ 0) k.u))

lemma encoder_bound {g : ℕ} (h : 2 * g ≤ k.u)
    (hu : (k.u : ℝ) ≤ s.P) (hp : 3 ≤ s.P) :
    (s.W : ℝ) * s.m + 1 + padLength s g ≤ s.P ^ (k.u : ℝ) := by
  have hn : (s.n : ℝ) ≤ s.P := by
    rw [← s.cast_base, Nat.cast_le]
    exact le_trans (by rw [s.r_eq]; exact Nat.lt_two_pow_self.le) s.r_le_base
  have hg : (2:ℝ) * g ≤ s.P := le_trans (by exact_mod_cast h) hu
  let t := s.P ^ (30100 : ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow s.one_lt_P.le (by norm_num)
  have hprod : (s.W : ℝ) * s.m = t := by
    rw [s.cast_W, s.cast_m, ← Real.rpow_add s.P_pos,
      show (30000 : ℝ) + 100 = 30100 by norm_num]
  have hpad : (padLength s g : ℝ) ≤ t := by
    unfold padLength
    push_cast
    calc
      _ ≤ s.P ^ 4 * s.P ^ 3 * s.P * s.P := by gcongr
      _ = s.P ^ (9 : ℝ) := by norm_num; ring
      _ ≤ t := Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le (by norm_num)
  calc
    _ ≤ t + t + t := add_le_add (add_le_add hprod.le ht) hpad
    _ = t * 3 := by ring
    _ ≤ t * s.P := mul_le_mul_of_nonneg_left hp (zero_le_one.trans ht)
    _ ≤ _ := by
      rw [show t = _ from rfl, ← Real.rpow_add_one s.P_pos.ne']
      exact Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le
        (by exact_mod_cast le_trans (by decide) k.umin)

lemma fine_bound {E : ℕ} (h : E + 203 ≤ k.u) (hp : 12 ≤ s.P) :
    (s.m : ℝ)^2 * (s.P^2 * (12 * tiny s E)) ≤ (s.D : ℝ)⁻¹ := by
  unfold tiny
  simp only [← mul_div_assoc]
  rw [div_le_iff₀ (by positivity), pow_two (s.D : ℝ), inv_mul_cancel_left₀ (by positivity)]
  calc
    _ ≤ (s.m : ℝ)^2 * (s.P^2 * (s.P ^ (1:ℝ) * s.P^E)) := by rw [Real.rpow_one]; gcongr
    _ ≤ _ := by
      rw [s.cast_m, s.cast_D, ← Real.rpow_mul_natCast s.P_pos.le,
        ← Real.rpow_natCast s.P 2, ← Real.rpow_natCast s.P E,
        ← Real.rpow_add s.P_pos, ← Real.rpow_add s.P_pos, ← Real.rpow_add s.P_pos]
      apply Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le
      have h' : (E : ℝ) + 203 ≤ (k.u : ℝ)^4 :=
        by exact_mod_cast h.trans (Nat.le_self_pow (by decide : 4 ≠ 0) k.u)
      push_cast
      linarith

lemma coarse_bound {g : ℕ} (hg : 0 < g) (h : 2000 * g ≤ k.u)
    (hp : 4 ≤ s.P ^ k.a) :
    2 * ((s.D : ℝ)⁻¹ + s.P ^ (0.6 - 0.1 / (g : ℝ))) ≤
      s.P ^ (0.6 - 100 * k.a) := by
  have h1 : 101 * k.a ≤ 0.1 / (g : ℝ) := by
    unfold Knob.a
    field_simp
    have : (2000 : ℝ) * g ≤ k.u := by exact_mod_cast h
    linarith
  have h2 : 0.1 / (g : ℝ) ≤ 0.1 :=
    div_le_self (by norm_num) (by exact_mod_cast hg)
  calc
    _ ≤ 2 * (s.P ^ (0.6 - 0.1 / (g : ℝ)) + s.P ^ (0.6 - 0.1 / (g : ℝ))) := by
      rw [s.cast_D, ← Real.rpow_neg s.P_pos.le]
      gcongr
      · exact s.one_lt_P.le
      · linarith [show 0 ≤ (k.u : ℝ)^4 by positivity]
    _ = 4 * s.P ^ (0.6 - 0.1 / (g : ℝ)) := by ring
    _ ≤ s.P ^ k.a * s.P ^ (0.6 - 0.1 / (g : ℝ)) := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_add s.P_pos]
      exact Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le (by linarith)

lemma toll_bound {nBad E : ℕ} (h : E + 203 ≤ k.u)
    (hp : (nBad : ℝ) + 4 ≤ s.P ^ (0.05 : ℝ)) :
    (1 + nBad * s.P) +
      s.P ^ (120 : ℝ) * (s.P ^ (-200 : ℝ) + loss s) +
      s.P ^ (-4 * (k.u : ℝ)) * (s.m * s.P ^ E)
    ≤ s.P ^ (1.05 : ℝ) := by
  rw [loss_eq, mul_add, s.cast_m, ← Real.rpow_natCast s.P E]
  simp only [← Real.rpow_add s.P_pos]
  have slight (x : ℝ) (hx : x ≤ 1) : s.P ^ x ≤ s.P :=
    (Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le hx).trans_eq (Real.rpow_one _)
  calc
    _ ≤ (s.P + nBad * s.P) + (s.P + s.P) + s.P :=
      add_le_add (add_le_add (add_le_add_left s.one_lt_P.le _)
        (add_le_add (slight _ (by norm_num)) (slight _ (by norm_num))))
        (slight _ (by
          have : (E : ℝ) + 203 ≤ k.u := by exact_mod_cast h
          linarith))
    _ = (nBad + 4) * s.P := by ring
    _ ≤ s.P ^ (0.05 : ℝ) * s.P := by gcongr
    _ = _ := by rw [← Real.rpow_add_one s.P_pos.ne']; congr 1; norm_num

lemma eventually_margins {g : ℕ} (hg : 0 < g) (deg nBad C E : ℕ) :
    ∀ᶠ k in huge, ∀ᶠ s in k.life, Margins s g deg nBad C E := by
  filter_upwards [Knob.tendsto_u.eventually_ge_atTop (2000 * g),
    Knob.tendsto_u.eventually_ge_atTop (E + 203)] with k hk he
  have grow (r c : ℝ) (hr : 0 < r) : ∀ᶠ s in k.life, c ≤ s.P ^ r :=
    ((tendsto_rpow_atTop hr).comp k.tendsto_P).eventually_ge_atTop c
  filter_upwards [k.tendsto_base.eventually_ge_atTop C,
    k.tendsto_P.eventually_ge_atTop k.u, k.tendsto_P.eventually_ge_atTop 12,
    grow k.a 4 k.a_pos, k.tendsto_P.eventually_ge_atTop deg,
    grow 0.05 (nBad + 4) (by norm_num)] with s hc hu h12 ha hd hb
  have h2 : 2 * g ≤ k.u := by omega
  exact ⟨hc, log_card s h2, encoder_bound s h2 hu (by linarith),
    fine_bound s he h12, coarse_bound s hg hk ha, events s, branch s hd, toll_bound s he hb⟩

end Script
end BSD.FullSha

end OAI.NumberTheory.BirchSwinnertonDyer
