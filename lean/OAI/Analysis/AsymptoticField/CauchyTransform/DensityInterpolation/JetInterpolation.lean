module

public import OAI.Analysis.AsymptoticField.CauchyTransform.DensityInterpolation.CentralDensity

/-!
# Central corrections and jet fitting

Proof of surjectivity in the analogue of Lemma (A9:flat). Rather than
off-center kernel tests and moment independence, use one-sided
Fourier spectra: the response to the real part of such a packet
is *local* (a multiple of its derivative), so we can prescribe
complex jets directly.

We then localize the changes to a central interval by scaling,
in particular to preserve positivity as in (A9:flat).
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace CauchyTransform.DensityInterpolation

open Set Filter Topology
open scoped FastCol

variable [Scale]
variable {q : 𝓡 → 𝓒}

open GaussianCFT

local notation "L" => clogN
local notation "tau" => (2 * cpi : 𝓡)

section

def Xmul (q : 𝓡 → 𝓒) (x : 𝓡) : 𝓒 := x • q x

theorem regular_D (hq : Regular q) : Regular (D q) := hq.cd uniqueDiffOn_univ _

theorem regular_Xmul (hq : Regular q) : Regular (Xmul q) := RegularOn.id.smul hq

theorem dn_succ (q : 𝓡 → 𝓒) (n : ℕ) : dn (n + 1) q = dn n (D q) := by
  rw [dn, List.replicate_add, cds_append]
  rfl

theorem dn_Xmul (hq : Regular q) (n : ℕ) :
    dn (n + 1) (Xmul q) 0 = ((n + 1 : ℕ) : 𝓒) * dn n q 0 := by
  have h {q} (hq : Regular q) : D (Xmul q) = Xmul (D q) + q := by
    funext x
    apply (derivD (regular_Xmul hq) x).unique
    simpa only [one_smul] using! (hasDerivAt_id' x).smul (derivD hq x)
  induction n generalizing q with
  | zero =>
    rw [dn_succ, h hq]
    simp [Xmul, dn, cds_nil]
  | succ n ih =>
    have he : dn (n + 1) (Xmul (D q) + q) 0 = dn (n + 1) (Xmul (D q)) 0 + dn (n + 1) q 0 :=
      ((regular_Xmul (regular_D hq)).regAt univ_mem).cdr.cds_add (hq.regAt univ_mem).cdr _
    rw [dn_succ, h hq, he, ih (regular_D hq), dn_succ]
    push_cast; ring

theorem D_outside (hq : Regular q) {x : 𝓡} (h : q =ᶠ[𝓝 x] 0) : D q x = 0 := by
  apply (derivD hq x).unique
  exact (hasDerivAt_const _ _).congr_of_eventuallyEq h

/-- A bounded-support unit-scale packet on the negative frequency side. -/
structure Negative (q : 𝓡 → 𝓒) : Prop where
  reg : Regular q
  outside {x} (h : L < |x|) : q x = 0
  jetOn {x} (h : |x| ≤ L) : JetBound (cap 1) q x 1
  neg (s : 𝓡) (h : 0 < s) : cft q s = 0

namespace Negative

theorem ev (hq : Negative q) {x} (h : L < |x|) : q =ᶠ[𝓝 x] 0 := by
  filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact hq.outside hy

theorem jetNorm (hq : Negative q) (x) : JetBound (cap 1) q x 1 := by
  rcases le_or_gt |x| L with h | h
  · exact hq.jetOn h
  exact ((JetBound.const 0).congr (hq.ev h)).mono (by simp)

theorem short (hq : Negative q) : Short q 1 :=
  fun _ hx => hq.outside (abs_large (L_unit.norm.trans_lt hx))

theorem test (hq : Negative q) : Test q :=
  ⟨hq.reg, ⟨_, hq.short⟩, 1, band_one hq.jetNorm⟩

theorem Xmul_neg (hq : Negative q) : Negative (Xmul q) := by
  refine ⟨regular_Xmul hq.reg, ?_, ?_, fun s hs => ?_⟩
  · intro x hx
    rw [Xmul, hq.outside hx, smul_zero]
  · intro x hx
    exact ((JetBound.id (L_unit.norm_le hx) (fun _ h => h)).smul (hq.jetNorm x)).mono (one_mul _).le
  · have he : Xmul q = cI • Ix q := by
      funext x
      rw [Xmul, Algebra.smul_def, Pi.smul_apply, smul_eq_mul, Ix]
      linear_combination (x : 𝓒) * q x * cI_sq
    rw [he, cft_smul (whole_Ix hq.test.whole), ← D_cft hq.test.whole, Pi.smul_apply,
      D_outside hq.test.cft.reg, smul_zero]
    filter_upwards [lt_mem_nhds hs] with x hx
    exact hq.neg x hx

theorem seed : ∃ q, Negative q ∧ q 0 = 1 := by
  let a := tau * L
  have ha := tau_unit.mul L_unit
  let p x := wave (-a * x) * (G x : 𝓒)
  refine ⟨p, ⟨((RegularOn.const _).mul .id).wave.mul regular_G.ofReal, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    have h : G x = 0 := not_ne_iff.mp (fun h => hx.not_ge (support_G h))
    simp [p, h]
  · intro x hx
    have hi : JetBound (cap 1) (fun x => x) x 1 := JetBound.id (L_unit.norm_le hx) (fun _ h => h)
    refine ((((JetBound.const _).mul hi).wave ?_).mul (small_G.jetNorm x).ofReal).mono (one_mul _).le
    rw [norm_neg, ha.norm, one_mul]
  · intro s hs
    have hb : L < (s - -a) / tau := by
      rw [lt_div_iff₀ tau_unit.pos, sub_neg_eq_add, mul_comm L]
      exact lt_add_of_pos_left _ hs
    have hg : G ((s - -a) / tau) = 0 :=
      not_ne_iff.mp (fun h => hb.not_ge ((le_abs_self _).trans (support_G h)))
    rw [cft_modulate (cx G), cft_G, hg, map_zero]
  · simp [p, G_zero]

theorem of_order (n : ℕ) :
    ∃ q, Negative q ∧ ‖dn n q 0‖ = 1 ∧ ∀ k < n, dn k q 0 = 0 := by
  induction n with
  | zero =>
    obtain ⟨q, hq, h⟩ := seed
    exact ⟨q, hq, show ‖q 0‖ = 1 by rw [h, norm_one], by simp⟩
  | succ n ih =>
    obtain ⟨q, hq, hn, h⟩ := ih
    refine ⟨_, hq.Xmul_neg, ?_, ?_⟩
    · rw [dn_Xmul hq.reg, norm_mul, norm_natCast_col (by omega), hn, one_mul]
    · rintro (_ | k) hk
      · exact zero_smul _ _
      rw [dn_Xmul hq.reg, h _ (Nat.lt_of_succ_lt_succ hk), mul_zero]

end Negative

def coeffFn (q : 𝓡 → 𝓒) (c : 𝓒) (x : 𝓡) : 𝓡 := cre (c * q x)

theorem Negative.small (hq : Negative q) (c : 𝓒) : Small (coeffFn q c) ‖c‖ :=
  ⟨((RegularOn.const _).mul hq.reg).cre, (hq.short.smul c).map _ (map_zero _),
    fun x => ((JetBound.const _).mul (hq.jetNorm x)).cre.mono (mul_one _).le⟩

theorem Negative.tx (hq : Negative q) (c : 𝓒) (x : 𝓡) :
    densityResponse (coeffFn q c) x = c * ((jump / 2) * D q x) := by
  have he (s) (hs : 0 < s) : cft (c • q) s = 0 := by
    rw [cft_smul hq.test.whole, Pi.smul_apply, hq.neg s hs, smul_zero]
  have h : D (c • q) x = c * D q x :=
    (hq.reg.regAt univ_mem).cdr.cds_const_mul c [1]
  exact (densityResponse_pure (hq.test.smul c) he x).trans (by rw [h, mul_left_comm])

theorem Negative.jetNorm_tx (hq : Negative q) (c : 𝓒) (k : ℕ) :
    J k (coeffFn q c) = c * (jump / 2 * dn (k + 1) q 0) := by
  have he : densityResponse (coeffFn q c) = fun x => (c * (jump / 2)) * D q x :=
    funext fun x => by rw [hq.tx, mul_assoc]
  rw [J, he, dn_succ, ← mul_assoc]
  exact ((regular_D hq.reg).regAt univ_mem).cdr.cds_const_mul _ _

end

private theorem normalized (n : ℕ) :
    ∃ q, Negative q ∧ jump / 2 * dn n q 0 = 1 ∧ ∀ k < n, dn k q 0 = 0 := by
  obtain ⟨q, hq, hn, h⟩ := Negative.of_order n
  let a := jump / 2 * dn n q 0
  have ha : ‖a‖ = 1 := by simp [a, norm_jump, hn]
  have he (k) : dn k (a⁻¹ • q) 0 = a⁻¹ * dn k q 0 :=
    (hq.reg.regAt univ_mem).cdr.cds_const_mul _ _
  refine ⟨a⁻¹ • q, ⟨(RegularOn.const _).mul hq.reg, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [Pi.smul_apply, hq.outside hx, smul_zero]
  · intro x _
    exact ((JetBound.const _).mul (hq.jetNorm x)).mono (by simp [ha])
  · intro s hs
    rw [cft_smul hq.test.whole, Pi.smul_apply, hq.neg s hs, smul_zero]
  · rw [he, mul_left_comm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero))
  · intro k hk
    rw [he, h k hk, mul_zero]

/-! Scale the probe. -/

structure Adjust (n : ℕ) (ε : 𝓡) (c : 𝓒) (f : 𝓡 → 𝓡) : Prop where
  change_ : Change f ε
  quiet (hn : n ≠ 0) : Quiet f ε
  at_probe : J n f = c
  below {k} (hk : k < n) : J k f = 0

/-- A one-complex-parameter adjustment to target the `n`th response jet
at zero while preserving all lower jets. -/
structure Probe (n : ℕ) (ε B : 𝓡) (p : 𝓒 → 𝓡 → 𝓡) : Prop where
  adjust {c} (h : cabs c ≤ B) : Adjust n ε c (p c)
  zero : p 0 = 0
  sub (c d) : Small (p c - p d) ‖c - d‖
  linear (c x) : densityResponse (p c) x = c * densityResponse (p 1) x

def atom (q : 𝓡 → 𝓒) (n : ℕ) (a : 𝓡) (c : 𝓒) : 𝓡 → 𝓡 :=
  shrink a (coeffFn q ((a : 𝓒) ^ n * c))

section
variable {n : ℕ} {a : 𝓡}

private theorem atom_small (hq : Negative q) (ha : PosU a) (c : 𝓒) :
    Small (atom q n a c) ‖c‖ :=
  ((hq.small _).shrink ha).mono (by simp [ha.norm])

private theorem atom_sub (c d : 𝓒) :
    atom q n a c - atom q n a d = atom q n a (c - d) := by
  funext x
  simp only [atom, shrink, coeffFn, Pi.sub_apply, Pi.smul_apply, mul_sub, sub_mul, map_sub, smul_sub]

private theorem tx_atom (hq : Negative q) (ha : PosU a) (c : 𝓒) (x : 𝓡) :
    densityResponse (atom q n a c) x = ((a : 𝓒) ^ n * c) *
      densityResponse (coeffFn q 1) (a⁻¹ * x) := by
  rw [atom, (hq.small _).densityResponse_shrink ha, hq.tx, hq.tx, one_mul]

private theorem small_width (hq : Negative q) (n : ℕ) {ε B : 𝓡} (he : PosU ε) (hB : PosU B) :
    ∃ a, PosU a ∧ ∀ c : 𝓒, cabs c ≤ B →
      Change (atom q n a c) ε ∧ (n ≠ 0 → Quiet (atom q n a c) ε) := by
  obtain ⟨C, hC, hq'⟩ := exists_bound hq.reg.ni L (fun x => (hq.jetNorm x).norm)
  obtain ⟨K, hK, hr⟩ := exists_bound (regular_densityResponse (hq.small 1).rtest).ni L
    (fun x => ((hq.small 1).jetNorm_densityResponse x).norm.trans norm_one.le)
  let a := min 1 (ε / max L (max (B * C) (B * K)))
  have ha : PosU a := PosU.one.min (he.div (L_unit.max ((hB.mul hC).max (hB.mul hK))))
  have h1 : a ≤ 1 := min_le_left _ _
  have h' : a * max L (max (B * C) (B * K)) ≤ ε :=
    (le_div_iff₀ (L_unit.pos.trans_le (le_max_left _ _))).mp (min_le_right _ _)
  rw [mul_max_of_nonneg _ _ ha.pos.le, mul_max_of_nonneg _ _ ha.pos.le, max_le_iff, max_le_iff] at h'
  have ho {x} (hx : ε < |x|) : L < |a⁻¹ * x| := by
    rw [abs_mul, abs_inv, abs_of_pos ha.pos, lt_inv_mul_iff₀ ha.pos]
    exact h'.1.trans_lt hx
  refine ⟨a, ha, fun c hc => ?_⟩
  have ch : Change (atom q n a c) ε := by
    have hc' := hB.norm_le (show |cabs c| ≤ B by rwa [abs_of_nonneg (cabs_nonneg _)])
    rw [norm_cabs] at hc'
    refine ⟨(atom_small hq ha _).mono hc', ?_, ?_, ?_⟩
    · intro x hx
      rw [atom, shrink, Pi.smul_apply, coeffFn, hq.outside (ho hx), mul_zero, map_zero, smul_zero]
    · intro x hx
      rw [tx_atom hq ha, hq.tx, D_outside hq.reg (hq.ev (ho hx)), mul_zero, mul_zero, mul_zero]
    intro x
    have hb : cabs (q (a⁻¹ * x)) ≤ C := by
      rcases le_or_gt |a⁻¹ * x| L with h | h
      · exact hq' _ h
      rw [hq.outside h, cabs_zero]
      exact hC.pos.le
    rw [atom, shrink, Pi.smul_apply, coeffFn, smul_eq_mul, abs_mul, abs_of_pos ha.pos]
    apply le_trans _ h'.2.1
    apply mul_le_mul_of_nonneg_left _ ha.pos.le
    apply le_trans (abs_cre_le_cabs _)
    rw [cabs_mul, cabs_mul, cabs_pow, cabs_ofReal, abs_of_pos ha.pos]
    exact mul_le_mul (le_trans
      (mul_le_of_le_one_left (cabs_nonneg _) (pow_le_one₀ ha.pos.le h1))
      hc) hb (cabs_nonneg _) hB.pos.le
  refine ⟨ch, fun hn => ⟨ch, fun x => ?_⟩⟩
  have hb : cabs (densityResponse (coeffFn q 1) (a⁻¹ * x)) ≤ K := by
    rcases le_or_gt |a⁻¹ * x| L with h | h
    · exact hr _ h
    rw [hq.tx, D_outside hq.reg (hq.ev h), mul_zero, mul_zero, cabs_zero]
    exact hK.pos.le
  rw [tx_atom hq ha, cabs_mul, cabs_mul, cabs_pow, cabs_ofReal, abs_of_pos ha.pos, mul_assoc]
  exact (mul_le_mul (pow_le_of_le_one ha.pos.le h1 hn)
    (mul_le_mul hc hb (cabs_nonneg _) hB.pos.le)
    (mul_nonneg (cabs_nonneg _) (cabs_nonneg _)) ha.pos.le).trans h'.2.2

end

theorem probe (n : ℕ) {ε B : 𝓡}
    (he : PosU ε) (hB : PosU B) : ∃ p, Probe n ε B p := by
  obtain ⟨q, hq, hn, h⟩ := normalized (n + 1)
  obtain ⟨a, ha, hc⟩ := small_width hq n he hB
  refine ⟨atom q n a, ?_⟩
  constructor
  · intro c hc'
    refine ⟨(hc _ hc').1, (hc _ hc').2, ?_, ?_⟩
    · rw [atom, (hq.small _).J_shrink ha, hq.jetNorm_tx, hn, mul_one,
        Algebra.smul_def, map_pow, ← mul_assoc, ← mul_pow, ← map_mul,
        inv_mul_cancel₀ ha.pos.ne', map_one, one_pow, one_mul]
    · intro k hk
      rw [atom, (hq.small _).J_shrink ha, hq.jetNorm_tx, h _ (Nat.succ_lt_succ hk)]
      simp
  · funext; simp [atom, shrink, coeffFn]
  · intro c d
    rw [atom_sub]
    exact atom_small hq ha _
  · intro c x
    rw [tx_atom hq ha, tx_atom hq ha, mul_one, mul_comm _ c, mul_assoc]

/-! The scale can depend on the residue class of the coefficient;
this maintains Lipschitz dependence while allowing the order of
the coefficient to be arbitrary within the valuation ring. -/

private theorem majorant :
    ∃ B : 𝓒 → 𝓡, (∀ c, PosU (B c)) ∧ (∀ c, ‖c‖ ≤ 1 → cabs c ≤ B c) ∧
      (∀ c d, ‖c - d‖ < 1 → B c = B d) := by
  classical
  -- a representative in each open unit ball
  let repr (s : Set 𝓒) := if h : s.Nonempty then h.choose else 0
  let K z := if ‖z‖ ≤ 1 then 1 + cabs z else 1
  refine ⟨fun c => K (repr (Metric.ball c 1)), fun c => ?_, fun c hc => ?_, fun c d h => ?_⟩
  · dsimp [K]
    split
    · exact PosU.one.add_nonneg (cabs_nonneg _) (by simpa)
    · exact .one
  · let r := repr (Metric.ball c 1)
    have hn : (Metric.ball c 1).Nonempty := ⟨_, Metric.mem_ball_self one_pos⟩
    have hr : r ∈ Metric.ball c 1 := by simpa [r, repr, hn] using hn.choose_spec
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hr
    have hr' : ‖r‖ ≤ 1 := by rw [← sub_sub_self c r]; trop [hc, hr]
    have he : cabs (c - r) < 1 := PosU.one.lt (by simpa)
    change cabs c ≤ K r
    unfold K
    rw [ite_eq_left hr']
    calc cabs c = cabs ((c - r) + r) := by simp
         _ ≤ _ := (cabs_add_le _ _).trans (add_le_add_left he.le _)
  · dsimp only
    rw [IsUltrametricDist.ball_eq_of_mem (show c ∈ Metric.ball d 1 from
      (by rwa [Metric.mem_ball, dist_eq_norm]))]

private theorem adaptive (n : ℕ) {ε : 𝓡} (he : PosU ε) :
    ∃ p : 𝓒 → 𝓡 → 𝓡,
      (∀ c, ‖c‖ ≤ 1 → Adjust n ε c (p c)) ∧ p 0 = 0 ∧
      (∀ c d, ‖c‖ ≤ 1 → ‖d‖ ≤ 1 → Small (p c - p d) ‖c - d‖) := by
  obtain ⟨B, hB, hf, h⟩ := majorant
  choose p hp using fun b : {x // PosU x} => probe n he b.property
  let b c : {x // PosU x} := ⟨B c, hB c⟩
  have ha (c) (hc : ‖c‖ ≤ 1) := (hp (b c)).adjust (hf c hc)
  refine ⟨fun c => p (b c) c, ha, (hp _).zero, ?_⟩
  intro c d hc hd
  dsimp only
  rcases lt_or_ge ‖c - d‖ 1 with h' | h'
  · rw [show b c = b d from Subtype.ext (h c d h')]
    exact (hp _).sub ..
  exact ((ha c hc).change_.toSmall.sub (ha d hd).change_.toSmall).mono h'

/-- A Lipschitz change depending on jet data. When fixing the zeroth
response coefficient at zero the change can be made quiet as well. -/
structure Fit {n : ℕ} (ε : 𝓡) (F : (Fin (n + 1) → 𝓒) → 𝓡 → 𝓡) : Prop where
  change_ {P} (h : ‖P‖ ≤ 1) : Change (F P) ε
  quiet {P} (h : ‖P‖ ≤ 1) (hv : P 0 = 0) : Quiet (F P) ε
  zero : F 0 = 0
  sub {P Q} (h : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 1) : Small (F P - F Q) ‖P - Q‖

private theorem fit_prefix (n k : ℕ)
    (hk : k ≤ n) {ε : 𝓡} (he : PosU ε) :
    ∃ F, Fit ε F ∧ ∀ P : Fin (n + 1) → 𝓒, ‖P‖ ≤ 1 → ∀ i : Fin (n + 1),
      i.val ≤ k → J i (F P) = P i := by
  induction k generalizing ε with
  | zero =>
    obtain ⟨p, hp, h0, hsub⟩ := adaptive 0 he
    have h (P : Fin (n + 1) → 𝓒) (hl : ‖P‖ ≤ 1) := (norm_le_pi_norm P 0).trans hl
    refine ⟨fun P => p (P 0), ⟨fun hl => (hp _ (h _ hl)).change_, ?_, h0, ?_⟩, ?_⟩
    · intro P _ hv
      simpa only [hv, h0] using Quiet.zero he.pos.le
    · intro P Q hl hq
      exact (hsub _ _ (h _ hl) (h _ hq)).mono (norm_le_pi_norm (P - Q) 0)
    · intro P hl i hi
      rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero hi)]
      exact (hp _ (h _ hl)).at_probe
  | succ k ih =>
    obtain ⟨F, hF, lo⟩ := ih (by omega) he.half
    obtain ⟨p, hp, h0, hsub⟩ := adaptive (k + 1) he.half
    let i : Fin (n + 1) := ⟨k + 1, by omega⟩
    let c (P : Fin (n + 1) → 𝓒) := P i - J i (F P)
    have hc (P) (hl : ‖P‖ ≤ 1) : ‖c P‖ ≤ 1 := by
      unfold c
      trop [hl, norm_le_pi_norm P i, (hF.change_ hl).toSmall.norm_J i]
    have adj P hl := hp _ (hc P hl)
    refine ⟨fun P => F P + p (c P),
      ⟨fun hl => (hF.change_ hl).add (adj _ hl).change_,
       fun hl hv => (hF.quiet hl hv).add ((adj _ hl).quiet (by omega)), ?_, ?_⟩, ?_⟩
    · simp [c, hF.zero, J_zero, h0]
    · intro P Q hl hq
      have hd : ‖c P - c Q‖ ≤ ‖P - Q‖ := by
        have h1 : ‖P i - Q i‖ ≤ ‖P - Q‖ := norm_le_pi_norm (P - Q) i
        unfold c
        rw [sub_sub_sub_comm, ← (hF.change_ hl).toSmall.J_sub (hF.change_ hq).toSmall]
        trop [h1, (hF.sub hl hq).norm_J i]
      rw [add_sub_add_comm]
      exact (hF.sub hl hq).add ((hsub _ _ (hc _ hl) (hc _ hq)).mono hd)
    · intro P hl j hj
      rw [(hF.change_ hl).toSmall.J_add (adj _ hl).change_.toSmall]
      rcases hj.eq_or_lt with he | he
      · rw [he, (adj _ hl).at_probe, show j = i from Fin.ext he]
        exact add_sub_cancel _ _
      rw [(adj _ hl).below he, add_zero]
      exact lo _ hl _ (Nat.le_of_lt_succ he)

theorem fit (n : ℕ) {ε : 𝓡} (he : PosU ε) :
    ∃ F, Fit ε F ∧ ∀ P : Fin (n + 1) → 𝓒, ‖P‖ ≤ 1 →
      ∀ i : Fin (n + 1), J i (F P) = P i := by
  obtain ⟨_, h, h'⟩ := fit_prefix n n le_rfl he
  exact ⟨_, h, fun P hl i => h' P hl i (Nat.le_of_lt_succ i.isLt)⟩

/-- Bind the family to any one valid profile; in particular we can
impose the stronger nonresonance conditions just at that profile. -/
theorem pin {n : ℕ} {d : 𝓒}
    {f : 𝓡 → 𝓡} (hf : Valid f) (hb : ResponseBounds f)
    (hj : ∀ i : Fin (n + 1), J i f = TargetResponse n d i) :
    ∃ F : (Fin (n + 1) → 𝓒) → _, PrescribedResponse F d := by
  let R := TargetResponse n d
  have hr : ‖R‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
    unfold R
    rw [← hj]
    exact hf.toSmall.norm_J _
  have hm {P} (hl : ‖P‖ ≤ 1) : ‖P - R‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
    rw [Pi.sub_apply]
    trop [hl, hr, norm_le_pi_norm P i, norm_le_pi_norm R i]
  obtain ⟨ε, he, _, hv⟩ := hf.stable
  obtain ⟨p, hp, h⟩ := fit n he
  let F P := f + p (P - R)
  have hF {P} (hl : ‖P‖ ≤ 1) : Valid (F P) :=
    hv _ (hp.change_ (hm hl))
  refine ⟨F, {
    reg := fun hl => (hF hl).reg
    nonneg := fun hl => (hF hl).nonneg
    short := fun hl => (hF hl).short
    cjet := fun hl => (hF hl).jetNorm
    relative := fun hl => (hF hl).relative
    norm_zero := fun hl => (hF hl).center
    cjet_sub := ?_
    response := ?_
    support := fun hl => (hF hl).support
    bounds := ?_
  }⟩
  · intro P Q hl hq x
    rw [show F P - F Q = p (P - R) - p (Q - R) by exact add_sub_add_left_eq_sub ..]
    have s := hp.sub (hm hl) (hm hq)
    rw [sub_sub_sub_cancel_right] at s
    exact s.jetNorm x
  · intro P hl i
    change J i (f + p (P - R)) = P i
    rw [hf.toSmall.J_add (hp.change_ (hm hl)).toSmall, h _ (hm hl), Pi.sub_apply, hj]
    exact add_sub_cancel _ _
  · change ResponseBounds (f + p (R - R))
    rw [sub_self, hp.zero, add_zero]
    exact hb

end CauchyTransform.DensityInterpolation

end

end OAI.Analysis.AsymptoticField
