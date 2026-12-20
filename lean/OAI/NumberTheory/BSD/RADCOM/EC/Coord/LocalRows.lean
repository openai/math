module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Round
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Transport
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Height

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.RowAux

open Real AG
open OAI.NumberTheory.RankCircuits.EC (Pt)
set_option autoImplicit false

variable {E : Curve} {n : ℕ}

local notation "θ" => E.theta KB

public theorem sqrt_lower (hn : 0 < n) : 1 ≤ √n :=
  one_le_sqrt.mpr (by exact_mod_cast hn)

/-- The scalar multiplying all leading jet coefficients. -/
public structure Scale (F : NF) (S : Finset Nat.Primes) (P : E.Point KB)
    (n : ℕ) (τ : KB) : Prop where
  field : τ ∈ F
  ne : τ ≠ 0
  good {p} (hp : E.Good p) (hS : p ∈ S) (v : Abs (some p)) :
    v.abs τ = E.greenV v P ^ n

private def factor (P : E.Point KB) (n : ℕ) (τ : KB) (K : ℝ)
    {r : RP} (v : Abs r) : ℝ :=
  v.abs τ * (E.clip r (exp K) / E.greenV v P ^ n)

private structure Pay (P : E.Point KB) (n : ℕ) (τ : KB) (K B D : ℝ) : Prop where
  fin {p} (v : Abs (some p)) :
    factor P n τ K v * E.clip (some p) (exp (B * √n)) ≤ v.abs 2
  arch (v : Abs none) : factor P n τ K v ≤ exp (n * E.height P + D * √n)

-- T is the set of bad finite primes. At good primes no
-- downward rounding is needed thanks to value_greenV. Multiply
-- the adelically produced scalar by 2 for the denominator in
-- the sharp monomial coefficient bound.
private lemma scale (E : Curve) (F : NF) (S : Finset Nat.Primes)
    {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ P ∈ E.rational F, ∀ {n : ℕ}, 0 < n →
      ∃ τ, Scale F S P n τ ∧ Pay P n τ K B D := by
  let T := (Filter.eventually_cofinite.mp E.eventually_good).toFinset
  have hT (p) : p ∈ T ↔ ¬ E.Good p := by simp [T]
  let c := fee F (S ∪ T)
  have hc : 0 ≤ c := fee_nonneg ..
  let D := log 2 + K + (K+B)*T.card + c
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine ⟨D, by unfold D; positivity, ?_⟩
  intro P hp n hn
  let a := -((n : ℝ) • E.lheight P) - (K + B * √n) • penalty T
  have ha : a.Over F :=
    ((E.lheight_over hp).smul _).neg.sub ((penalty_over ..).smul _)
  have hd : a.deg = -(n * E.height P) - (K + B * √n) * T.card := by
    simp [a, penalty_deg]
  have ea {r} (v : Abs r) :
      exp (a v) = E.greenV v P ^ n / exp ((K+B * √n) * penalty T v) := by
    rw [show a v = _ from Bill.sub_apply .., exp_sub, Bill.neg_apply, Bill.smul_apply,
      smul_eq_mul, lheight_apply, mul_neg, neg_neg, exp_nat_mul, exp_log (E.greenV_pos ..)]
    rfl
  have eg {p} (hg : E.Good p) (v : Abs (some p)) :
      exp (a v) = E.greenV v P ^ n := by
    rw [ea, penalty_some, ite_eq_right ((hT p).not.mpr (not_not.mpr hg)),
      mul_zero, exp_zero, div_one]
  have hr {p} (hg : E.Good p) : Realizable F a p := by
    intro v
    obtain ⟨x,hx,e⟩ := value_greenV hp hg v
    exact ⟨x^n, pow_mem hx _, by rw [map_pow, e, eg hg]⟩
  obtain ⟨y,hy,ne,hf,hs,hi⟩ := realize (S := S ∪ T) ha (fun p h => hr (by
    by_contra h'
    exact h (Finset.mem_union_right _ ((hT p).mpr h'))))
  refine ⟨2*y, ⟨mul_mem (ofNat_mem ..) hy, mul_ne_zero two_ne_zero ne, ?_⟩, ?_, ?_⟩
  · intro p hg hS v
    have h2 : v.abs 2 = 1 := by
      simpa using (v.nat_unit 2).mpr (Nat.not_dvd_of_pos_of_lt (by decide)
        ((by decide : 2 < 5).trans_le hg.1))
    rw [map_mul, h2, one_mul, hs _ (Finset.mem_union_left _ hS) (hr hg), eg hg]
  · intro p v
    have hclip : E.clip (some p) (exp (K + B * √n)) =
        exp ((K + B * √n) * penalty T v) := by
      rw [penalty_some]
      split
      · next h => rw [E.clip_bad ((hT p).mp h), mul_one]
      · next h => rw [E.clip_good (not_not.mp ((hT p).not.mp h)), mul_zero, exp_zero]
    rw [factor, map_mul, mul_assoc, div_mul_eq_mul_div, ← E.clip_mul, ← exp_add, hclip,
      mul_assoc]
    refine mul_le_of_le_one_right (v.abs.nonneg _) ?_
    rw [← mul_div_assoc, div_le_one (pow_pos (E.greenV_pos ..) _),
      ← le_div_iff₀ (exp_pos _), ← ea]
    exact hf p v
  · intro v
    have h2 : v.abs 2 = exp (log 2) := by rw [exp_log (by norm_num)]; simpa using v.nat_none 2
    rw [factor, map_mul, h2, clip_none, ← mul_div_assoc, div_le_iff₀ (pow_pos (E.greenV_pos ..) _)]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hi v)
      (exp_nonneg _)) (exp_nonneg _)) ?_
    have e : E.greenV v P ^ n = exp (a v) := by
      rw [ea, penalty_none, mul_zero, exp_zero, div_one]
    rw [e, ← exp_add, ← exp_add, ← exp_add, exp_le_exp, hd]
    change log 2 + (_ + c) + K ≤ _
    have h : 0 ≤ log 2 + K + K * T.card + c := by positivity
    unfold D
    linarith only [mul_nonneg h (sub_nonneg.mpr (sqrt_lower hn))]

public section

/-- Tests for archimedean estimates. -/
structure Trial (E : Curve) (n : ℕ) where
  σ : Emb KB none
  x : Fin n → KB
  a : Pt
  B : ℝ
  c : ℝ
  lo : 0 ≤ c
  hi : c ≤ 1
  est (Q : E.Point KB) :
    (n • E.theta KB).size σ.av (E.bandSec KB n x) Q.toProj ≤
      B * exp (-c * n * dist (E.arch σ Q) a ^ 2)

lemma Trial.nonneg (t : Trial E n) : 0 ≤ t.B :=
  nonneg_of_mul_nonneg_left ((Line.size_nonneg ..).trans (t.est 0)) (exp_pos _)

@[expose] def Trial.allow (t : Trial E n) (P : E.Point KB) (C D : ℝ) (i : ℕ) : ℝ :=
  t.B * exp (-t.c * n * dist (E.arch t.σ P) t.a ^ 2 +
    n * E.height P + C * jetErr n i + D * √n)

lemma Trial.allow_nonneg (t : Trial E n) (P) (C D) (i) :
    0 ≤ t.allow P C D i := mul_nonneg t.nonneg (exp_nonneg _)

variable {P : E.Point KB} {C D : ℝ}

lemma Trial.allow_mono (t : Trial E n) {i j : ℕ} (hC : 0 ≤ C)
    (hij : i ≤ j) (hj : j ≤ n) :
    t.allow P C D i ≤ t.allow P C D j := by
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) t.nonneg
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (jetErr_mono (Nat.cast_nonneg _) (by exact_mod_cast hij) (by exact_mod_cast hj)) hC)) le_rfl

lemma Trial.allow_le (t : Trial E n) {i : ℕ} (hi : i ≤ n)
    {C' D' : ℝ} (hc : C ≤ C') (hd : D ≤ D') :
    t.allow P C D i ≤ t.allow P C' D' i := by
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) t.nonneg
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc
    (jetErr_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hi))))
    (mul_le_mul_of_nonneg_right hd (sqrt_nonneg _))

lemma Trial.allow_add (t : Trial E n) (d : ℝ) (i : ℕ) :
    t.allow P C (D+d) i = exp (d * √n) * t.allow P C D i := by
  rw [Trial.allow, Trial.allow, add_mul, ← add_assoc, exp_add, ← mul_assoc, mul_comm]

@[expose] def Leading (P : E.Point KB) (τ : KB) (i : ℕ) (u : Fin n → KB) : Prop :=
  ∀ x, E.Van P.toProj i (E.bandSec KB n x) →
    u ⬝ᵥ x = τ * E.jet P.toProj i (E.bandSec KB n x)

/-- A row family over F, varying with seat. -/
structure Family (F : NF) (P : E.Point KB) (τ : KB) (i : ℕ) (C D m : ℝ)
    (u : Seat F → Fin n → KB) : Prop where
  field (s j) : u s j ∈ F
  lead (s) : Leading P τ i (u s)
  fin {p} (v : Abs (some p)) (j) : v.abs (u (seat F v) j) ≤ 1
  arch (t : Trial E n) :
    t.σ.av.abs (u (seat F t.σ.av) ⬝ᵥ t.x) ≤ m * t.allow P C D i

end

variable {P : E.Point KB} {K B D : ℝ} {τ : KB} {F : NF}

private lemma paid_transport {r : RP} {v : Abs r} {L}
    (h : Transport n P F v K L) (τ : KB)
    {w : Abs r} (hw : w.restr F = v.restr F) (s) (Q : E.Point KB) :
    ((n+5) • θ).size w (τ • L s) Q.toProj ≤
      factor P n τ K w * (n • θ).size w s (Q + P).toProj := by
  rw [Line.size_smul, factor, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.bound hw s Q) (w.abs.nonneg _)

private lemma factor_nonneg {r : RP} (w : Abs r) : 0 ≤ factor P n τ K w :=
  mul_nonneg (w.abs.nonneg _) (div_nonneg (E.clip_pos _ (exp_pos _)).le
    (pow_nonneg (E.greenV_pos ..).le _))

private lemma paid_fin {p} {v : Abs (some p)} {L}
    (h : Transport n P F v K L) (pay : Pay P n τ K B D)
    {w : Abs (some p)} (hw : w.restr F = v.restr F)
    (band : E.BandBound n w (E.clip (some p) (exp (B * √n)))) (j)
    (Q) : ((n+5) • θ).size w (τ • L (E.band KB n j)) Q ≤ w.abs 2 := by
  obtain ⟨Q,rfl⟩ := (E.project KB).surjective Q
  exact (paid_transport h τ hw _ Q).trans
    ((mul_le_mul_of_nonneg_left (band.single j _) (factor_nonneg _)).trans (pay.fin w))

private lemma mono_plus_five (E : Curve) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n} (t : Trial E n) (P : E.Point KB) {s D},
      s ∈ ((n+5) • E.theta KB).sects →
      (∀ Q : E.Point KB,
        ((n+5) • E.theta KB).size t.σ.av s Q.toProj ≤
          exp (n * E.height P + D * √n) *
            (t.B * exp (-t.c * n * dist (E.arch t.σ (Q + P)) t.a ^ 2))) →
      ∀ (k : Pole (n+5)), (n+5) - k.val < n →
        t.σ.av.abs ((E.monoFrame (n+5)).coord s k) ≤
          t.allow P C (D + C*5) ((n+5) - k.val) := by
  obtain ⟨C,hC,h⟩ := E.monoFrame_arch
  refine ⟨C,hC,?_⟩
  intro n t P s D hs hb k hk
  let c := t.c * n / ((n+5 : ℕ) : ℝ)
  have pos : 0 < ((n+5 : ℕ) : ℝ) := by positivity
  have clo : 0 ≤ c := div_nonneg (mul_nonneg t.lo (by positivity)) pos.le
  have chi : c ≤ 1 := (div_le_one pos).mpr ((mul_le_of_le_one_left
    (Nat.cast_nonneg _) t.hi).trans (by exact_mod_cast Nat.le_add_right n 5))
  have e : -c * ((n+5 : ℕ) : ℝ) = -t.c * n := by
    rw [neg_mul, neg_mul]; exact congrArg Neg.neg (div_mul_cancel₀ _ pos.ne')
  refine (h (a := t.a - E.arch t.σ P) clo chi (by omega) hs
    (B := t.B * exp (n * E.height P + D * √n)) ?_ k).trans ?_
  · intro Q
    rw [e, ← dist_add_right _ _ (E.arch t.σ P), sub_add_cancel, ← map_add,
      mul_comm t.B, mul_assoc]
    exact hb Q
  · rw [e, ← dist_add_right _ _ (E.arch t.σ P), zero_add, sub_add_cancel,
      mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) t.nonneg
    have he := jetErr_add_left_le (Nat.cast_nonneg _) (Nat.cast_le.mpr hk.le)
      (by norm_num : (0 : ℝ) ≤ 5)
    push_cast
    linarith only [mul_le_mul_of_nonneg_left he hC,
      mul_le_mul_of_nonneg_left (sqrt_lower (n := n) (by omega)) hC]

private lemma band_dot (k : Pole (n+5))
    (L : (E.X KB).Fn →ₗ[KB] (E.X KB).Fn) (x : Fin n → KB) :
    (fun j => (E.monoFrame (n+5)).coord (L (E.band KB n j)) k) ⬝ᵥ x =
      (E.monoFrame (n+5)).coord (L (E.bandSec KB n x)) k := by
  rw [bandSec_eq_sum, map_sum, map_sum, Finset.sum_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- One scale, and seat-wise rows. The scalar is selected from
the gauge; the operators over F are chosen per seat; monomial
coordinates give actual row entries via the bands. -/
public theorem families [CubeLaw] [BandAPI] (E : Curve) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : NF) (S : Finset Nat.Primes), ∃ D : ℝ, 0 ≤ D ∧
      ∀ P ∈ E.rational F, ∀ {n : ℕ}, 0 < n →
      ∃ τ, Scale F S P n τ ∧ ∀ i < n,
        ∃ u : Seat F → Fin n → KB, Family F P τ i C D 1 u := by
  obtain ⟨C,hC,mono⟩ := mono_plus_five E
  obtain ⟨B,hB,band⟩ := BandAPI.bound E
  obtain ⟨K,hK,tr⟩ := transport E
  refine ⟨C,hC,fun F S => ?_⟩
  obtain ⟨D,hD,sc⟩ := scale E F S hK hB.le
  refine ⟨D + C*5, by positivity, ?_⟩
  intro P hp n hn
  obtain ⟨τ,hτ,pay⟩ := sc P hp hn
  choose L hL using fun s : Seat F => tr hp n s.2.lift
  refine ⟨τ,hτ, fun i hi => ?_⟩
  obtain ⟨k,hk⟩ : ∃ k : Pole (n+5), (n+5) - k.val = i :=
    ⟨⟨n+5-i, by omega⟩, Nat.sub_sub_self (by omega)⟩
  subst i
  let W s := τ • L s
  have hW (s) {f} (hf : f ∈ (n • E.theta KB).sects) :
      W s f ∈ ((n+5) • E.theta KB).sects :=
    Submodule.smul_of_tower_mem _ τ ((hL s).mem hf)
  refine ⟨fun s j => (E.monoFrame (n+5)).coord (W s (E.band KB n j)) k,
    ?_, ?_, ?_, ?_⟩
  · intro s j
    have ho : (E.band KB n j).Over F :=
      fun σ _ => E.extend_band KB n σ.toRingHom j
    exact E.monoFrame_coord_mem (hW s (E.band_mem ..))
      (((hL s).field ho).smul hτ.field) k
  · intro s x hx
    rw [band_dot, E.monoFrame_coord_jet (hW s (E.bandSec_mem ..)) k
      (((hL s).van hx).smul τ)]
    dsimp only [W]
    rw [LinearMap.smul_apply, map_smul, (hL s).jet hx, smul_eq_mul]
  · intro p v j
    let s := seat F v
    refine (E.monoFrame_fin v (hW s (E.band_mem ..))
      (paid_fin (hL s) pay (v.restr F).restr_lift.symm (band n _ v) j) k).trans ?_
    rw [div_self (v.abs.pos two_ne_zero).ne']
  · intro t
    let s := seat F t.σ.av
    rw [band_dot, one_mul]
    refine mono t P (hW s (E.bandSec_mem ..)) ?_ k hi
    intro Q
    exact (paid_transport (hL s) τ (t.σ.av.restr F).restr_lift.symm _ Q).trans
      (mul_le_mul (pay.arch _) (t.est _) (Line.size_nonneg ..) (exp_nonneg _))

end OAI.NumberTheory.BSD.RADCOM.Curve.RowAux
