module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Bandpass.Transmit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Broadcast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Dial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Path
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.ToScoreMetric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DeckDistance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral

/-!
# Numerical calibration for archimedean signals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.FullSha.Bandpass
open P2 Geo Filter Topology

def capacity (k : Knob) : ℝ := (k.u : ℝ) ^ 11 + 1

variable {k : Knob}

def fuzz (s : Stage k) (η : ℝ) : ℝ :=
  Score.clipC 40 * (1/(s.L/2)) ^ 40 + η

def slipRate (s : Stage k) (η : ℝ) : ℝ :=
  s.vol * (2 * √(Real.log 2)) + 2 * (s.P ^ (-2900 : ℝ) + fuzz s η)

structure Cal (s : Stage k) (η : ℝ) : Prop where
  meshpos : 0 < η
  fee : 4 * strength s * s.L ^ 2 ≤ s.P ^ (10 * k.a)
  tint : s.TintGood (capacity k)
  fuzz_le : fuzz s η * √(capacity k) ≤ 1/2
  spin : s.L * (s.L ^ (-2 : ℝ) + 2 * η) * capacity k < 1/4
  slip : slipRate s η + 2 * η ≤ s.L ^ (-30 : ℝ)
  edge : ∀ d : Grain,
    √(128 * √(s.P ^ (-100 * d.x k))) + 2 * η ≤ s.P ^ (-10 * d.x k)

theorem wpos (s : Stage k) : 0 < strength s := by unfold strength; positivity

theorem capacity_pos (k : Knob) : 0 < capacity k := by unfold capacity; positivity


private theorem logWins (k : Knob) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun s : Stage k => s.L ^ m / s.P ^ r) k.life (𝓝 0) := by
  apply Tendsto.congr' _ ((isLittleO_log_rpow_rpow_atTop (0.01 * (m:ℝ)) hr).tendsto_div_nhds_zero.comp k.tendsto_P)
  filter_upwards with s
  dsimp [Stage.L]
  rw [Real.rpow_mul_natCast s.log_P_pos.le]

private theorem fee (k : Knob) :
    ∀ᶠ s in k.life, 4 * strength s * s.L ^ 2 ≤ s.P ^ (10 * k.a) := by
  filter_upwards [(logWins k 2 (by positivity : 0 < 5 * k.a)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))] with s h
  rw [show 10 * k.a = 5 * k.a + 5 * k.a by ring, Real.rpow_add s.P_pos]
  change 4 * strength s * _ ≤ strength s * strength s
  rw [mul_comm 4, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (wpos s).le
  linarith [((div_lt_iff₀ (wpos s)).mp h)]

private theorem fuzz_tendsto (k : Knob) (m : ℕ) (hm : m < 40) :
    Tendsto (fun s => fuzz s 0 * s.L ^ m) k.life (𝓝 0) := by
  apply Tendsto.congr' _ (((tendsto_pow_atTop (by omega : 40 - m ≠ 0)).comp
    k.tendsto_L).const_div_atTop (Score.clipC 40 * 2 ^ 40))
  filter_upwards with s
  dsimp [fuzz]
  rw [pow_sub₀ s.L (by positivity) hm.le]
  field_simp
  simp

private theorem slip_tendsto (k : Knob) :
    Tendsto (fun s => slipRate s 0 * s.L ^ 30) k.life (𝓝 0) := by
  have v : Tendsto (fun s : Stage k => s.vol * s.L ^ 30) k.life (𝓝 0) := by
    apply Tendsto.congr' _ (((tendsto_pow_atTop (by decide : 20 ≠ 0)).comp
      k.tendsto_L).const_div_atTop (√((k.u : ℝ)^3)))
    filter_upwards with s
    dsimp [Stage.vol]
    have e : √(Real.log s.P) = s.L ^ 50 := by
      rw [Real.sqrt_eq_rpow, Stage.L, ← Real.rpow_mul_natCast s.log_P_pos.le]
      norm_num
    rw [s.log_r, Real.sqrt_div s.log_P_pos.le, e]
    field_simp
  have h := (v.mul_const (2 * √(Real.log 2))).add (Tendsto.const_mul 2
    ((logWins k 30 (by norm_num : (0:ℝ)<2900)).add (fuzz_tendsto k 30 (by decide))))
  norm_num only [zero_mul,mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards with s
  dsimp [slipRate]
  rw [Real.rpow_neg s.P_pos.le]
  ring

private theorem widen {f : ℝ → ℝ} (hf : ContinuousAt f 0) {c : ℝ} (h : f 0 < c) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), f η < c :=
  (hf.eventually_lt continuousAt_const h).filter_mono nhdsWithin_le_nhds

private theorem fuzz_err (k : Knob) :
    ∀ᶠ s in k.life, ∀ᶠ η in 𝓝[>] (0:ℝ), fuzz s η * √(capacity k) < 1/2 := by
  have h := (fuzz_tendsto k 0 (by decide)).mul_const (√(capacity k))
  simp only [pow_zero, mul_one, zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with s hs
  exact widen (by unfold fuzz; fun_prop) hs

private theorem slip_err (k : Knob) :
    ∀ᶠ s in k.life, ∀ᶠ η in 𝓝[>] (0:ℝ), slipRate s η + 2 * η < s.L ^ (-30 : ℝ) := by
  filter_upwards [(slip_tendsto k).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with s hs
  apply widen (by unfold slipRate fuzz; fun_prop)
  rw [mul_zero, add_zero, Real.rpow_neg s.L_pos.le, Real.rpow_ofNat, ← one_div,
    lt_div_iff₀ (by positivity)]
  exact hs

private theorem spin_err (k : Knob) :
    ∀ᶠ s in k.life, ∀ᶠ η in 𝓝[>] (0:ℝ),
      s.L * (s.L ^ (-2 : ℝ) + 2 * η) * capacity k < 1/4 := by
  filter_upwards [(k.tendsto_L.const_div_atTop (capacity k)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with s hs
  apply widen (by fun_prop)
  rw [mul_zero, add_zero, Real.rpow_neg s.L_pos.le, Real.rpow_ofNat]
  change capacity k / s.L < 1/4 at hs
  convert hs using 1
  field_simp

private theorem edge_err (k : Knob) (d : Grain) :
    ∀ᶠ s in k.life, ∀ᶠ η in 𝓝[>] (0:ℝ),
      √(128 * √(s.P ^ (-100 * d.x k))) + 2 * η < s.P ^ (-10 * d.x k) := by
  have hd : 0 < d.x k := by cases d <;> unfold Grain.x <;> dsimp <;> positivity
  filter_upwards [((tendsto_rpow_atTop (by positivity : 0 < 15 * d.x k)).comp
    k.tendsto_P).eventually (eventually_gt_atTop (√128))] with s hs
  apply widen (by fun_prop)
  rw [mul_zero, add_zero, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (√_),
      Real.sqrt_eq_rpow (_ ^ _), ← Real.rpow_mul s.P_pos.le,
      ← Real.rpow_mul s.P_pos.le]
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right hs (by positivity))
  dsimp
  rw [← Real.rpow_add s.P_pos]
  congr 1; ring

theorem calibration (k : Knob) : ∀ᶠ s in k.life, ∀ᶠ η in 𝓝[>] (0:ℝ), Cal s η := by
  filter_upwards [fee k, Stage.eventually_tintGood k (capacity k),
    fuzz_err k, spin_err k, slip_err k, edge_err k .fine, edge_err k .coarse]
      with s h1 h2 h3 h4 h5 h6 h7
  filter_upwards [self_mem_nhdsWithin, h3, h4, h5, h6, h7] with η pos a b c d e
  exact ⟨pos,h1,h2,a.le,b,c.le,fun | .fine => d.le | .coarse => e.le⟩

variable {s : Stage k} {η : ℝ}

theorem vol_mul_le {x : ℝ} (h : x ≤ (k.u : ℝ)^8 * Real.log s.P) :
    s.vol ^ 2 * x ≤ (k.u : ℝ)^11 := by
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg s.vol)).trans
  rw [mul_left_comm, s.vol_sq_mul_log_P, ← pow_add]

theorem vol_capacity {x : ℝ} (h : x ≤ (k.u : ℝ)^8 * Real.log s.P) :
    s.vol ^ 2 * x ≤ capacity k := (vol_mul_le h).trans (le_add_of_nonneg_right zero_le_one)

/-- A numerical criterion using a test correlation and an antipode estimate. -/
theorem Cal.detect (c : Cal s η) {normSq testSq err δ : ℝ}
    (hn : 0 ≤ normSq) (ht : testSq ≤ capacity k)
    (corr : 1/2 ≤ √normSq * √testSq)
    (db : err ≤ s.L * (δ + 2 * η)) (anti : normSq ≤ err) :
    s.L ^ (-2 : ℝ) ≤ δ := by
  by_contra! h
  have corr' := corr.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht)
    (Real.sqrt_nonneg normSq))
  have cor2 : 1/4 ≤ normSq * capacity k := by
    have := pow_le_pow_left₀ (by norm_num) corr' 2
    rwa [mul_pow, Real.sq_sqrt hn, Real.sq_sqrt (capacity_pos k).le,
      show ((1:ℝ)/2)^2 = 1/4 by norm_num] at this
  apply c.spin.not_ge
  exact cor2.trans (mul_le_mul_of_nonneg_right
    (anti.trans (db.trans (by gcongr))) (capacity_pos k).le)

end BSD.FullSha.Bandpass

/-!
# The archimedean bin signal
-/

namespace BSD.FullSha.Bandpass

open Obs SharedCat P2 P2.H _root_.CategoryTheory CategoryTheory MonoidalCategory
open scoped Score SimpleScore

/-! ### Negative-polarity rounding -/

variable {A : Arith} {X : A.C}

private def upper (f : Score (Cut X)) (K η : ℝ) : SimpleScore (Cut X) :=
  (f.op.round (-K) K η).op

private def upperInk (f : Score (Cut X)) (K η : ℝ) : SimpleScore (Cut X) :=
  (upper f K η).shift (-(upper f K η).trace)

section
variable (f : Score (Cut X)) {K η : ℝ}

private theorem strict_upper (hη : 0 < η) (t : ℝ) :
    (upper f K η).strict t =
      if -t ≤ -K then ⊥ else if -t ≤ K then f.strict (-Score.Round.least K η (-t)) else ⊤ := by
  apply ((f.op.round (-K) K η).strict_op t).trans
  rw [Score.level_round_eq _ hη]
  split_ifs <;> rfl

private theorem upperInk_bounds (hm : size (⊤ : Cut X) = 1) (hK : 0 ≤ K) (hη : 0 < η) :
    SimpleScore.const (-2*K) ≤ upperInk f K η ∧
    upperInk f K η ≤ SimpleScore.const (2*K) := by
  have lo : SimpleScore.const (-K) ≤ upper f K η := by
    rw [SimpleScore.le_iff_strict]
    intro t
    rw [SimpleScore.strict_const]
    split
    · rw [strict_upper f hη, _root_.ite_eq_right (by linarith), _root_.ite_eq_right (by linarith)]
    · exact bot_le
  have hi : upper f K η ≤ SimpleScore.const K := by
    rw [SimpleScore.le_const_iff, strict_upper f hη, _root_.ite_eq_left le_rfl]
  have l := SimpleScore.trace_mono lo
  have u := SimpleScore.trace_mono hi
  rw [SimpleScore.trace_const, hm, mul_one] at l u
  constructor
  · simpa [upperInk, two_mul] using SimpleScore.shift_mono lo (neg_le_neg u)
  · simpa [upperInk, two_mul] using SimpleScore.shift_mono hi (neg_le_neg l)

private theorem upperInk_clear [Neutral X] (hf : f.Hyaline) (K η : ℝ) :
    (upperInk f K η).Clear := by
  apply SimpleScore.Clear.shift
  have h : (f.op.round (-K) K η).All (fun x => Clear (X := X) x) := by
    refine Score.round_all _ (clear_top _) (clear_bot _) ?_ _ _ _
    exact fun t => hf.strict (-t)
  exact fun t => h.strict (-t)

private theorem upper_anti {g : Score (Cut X)} (h : f + g = 0) (hη : 0 < η) :
    upper f K η + g.round (-K) K η = 0 := by
  rw [← SimpleScore.toScore_inj, SimpleScore.toScore_add, SimpleScore.toScore_zero,
      Score.add_eq_zero_iff]
  intro t
  rw [SimpleScore.strict_toScore, SimpleScore.level_toScore,
      strict_upper f hη, Score.level_round_eq g hη]
  split_ifs
  · exact isCompl_bot_top
  · simpa using (Score.add_eq_zero_iff ..).mp h (-Score.Round.least K η (-t))
  · exact isCompl_top_bot

private theorem upperInk_anti {g : Score (Cut X)} (h : g + f = 0) (hη : 0 < η) :
    g.centerRound K η + upperInk f K η = 0 := by
  rw [add_comm] at h ⊢
  have ha := upper_anti f (K := K) h hη
  have ht := congrArg SimpleScore.trace ha
  rw [SimpleScore.trace_add, SimpleScore.trace_zero] at ht
  rw [upperInk, SimpleScore.shift_add, Score.centerRound, SimpleScore.add_shift, ha,
    SimpleScore.zero_shift, SimpleScore.shift_const, add_comm, ← neg_add, ht, neg_zero]
  rfl

end

private theorem upperInk_fixed {Y : A.C} (e : Y ⊗ X ≅ Y ⊗ X)
    (f : Score (Cut X)) {K η : ℝ} (hη : 0 < η)
    (hf : e ▶ₛ f.rightCy Y = f.rightCy Y) :
    e ▶ₐ (upperInk f K η).cylR Y = (upperInk f K η).cylR Y := by
  have h (t : ℝ) :
      (e ▶ₐ (upper f K η).cylR Y).strict t = ((upper f K η).cylR Y).strict t := by
    rw [SimpleScore.strict_slideIso, SimpleScore.strict_cylR, strict_upper f hη]
    split_ifs
    · simp
    · rw [← Score.strict_rightCy, ← Score.strict_slideIso, hf]
    · simp [pushCut_top_of_epi]
  have eq : e ▶ₐ (upper f K η).cylR Y = (upper f K η).cylR Y :=
    le_antisymm ((SimpleScore.le_iff_strict ..).mpr fun t => (h t).le)
      ((SimpleScore.le_iff_strict ..).mpr fun t => (h t).ge)
  rw [upperInk, SimpleScore.cylR_shift, SimpleScore.slideIso_shift, eq]

variable (D : BitDeck A)

section
variable {α β : Type} [BitSpace α] [BitSpace β]
    {K η : ℝ}

private theorem fixes_dummy {e : Equiv.Perm (α × β)} (h : ∀ x, (e x).1 = x.1)
    (v : ℝ) (hη : 0 < η) :
    let g := D.pair α β ▶ₐ (upperInk ((D.minus β).scale v) K η).cylR (D.obj α)
    D.move e ▶ₐ g = g := by
  have raw : D.pair α β ▶ₛ (D.minus β).rightCy (D.obj α) =
      D.read full.fst + D.minus (α × β) := by
    rw [D.read_fst, ← D.pair_minus, ← Score.slideIso_add, ← Score.boxtimes_zero,
        ← Score.boxtimes_add_add, D.full_add_minus, zero_add, Score.zero_boxtimes]
  have hf : (full.fst.comap e.symm) = full.fst := by
    have h' (x) : (e.symm x).1 = x.1 := by rw [← h (e.symm x), e.apply_symm_apply]
    ext x y
    simp [h']
  dsimp only
  rw [← SimpleScore.slideIso_inj (D.pair α β).symm, SimpleScore.slideIso_symm_slideIso,
    ← SimpleScore.slideIso_trans, ← SimpleScore.slideIso_trans]
  apply upperInk_fixed _ _ hη
  rw [Score.rightCy_scale, Score.slideIso_scale, Score.slideIso_trans,
      Score.slideIso_trans, raw, Score.slideIso_add, D.move_read, hf,
      D.move_minus, ← raw, Score.slideIso_symm_slideIso]

private theorem dummy_anti (e : Equiv.Perm (α × β)) (h : ∀ x, (e x).1 = x.1)
    (v : ℝ) (hη : 0 < η) :
    D.ink v K η (fun x => (e x).2) +
      (D.pair α β ▶ₐ (upperInk ((D.minus β).scale v) K η).cylR (D.obj α)) = 0 := by
  have he : D.ink v K η (fun x => (e x).2) =
      D.move e.symm ▶ₐ D.pair α β ▶ₐ (D.ink v K η id).cylR (D.obj α) := by
    rw [D.ink_equiv _ _ _ e Prod.snd]
    rw [SimpleScore.slideIso_inj]
    exact D.ink_snd v K η α (f := id) (Slice.equiv (Equiv.refl β))
  have hw (x) : (e.symm x).1 = x.1 := by rw [← h (e.symm x), e.apply_symm_apply]
  have ha : D.ink v K η (id : β → β) + upperInk ((D.minus β).scale v) K η = 0 := by
    unfold BitDeck.ink
    rw [D.peek_of_injective _ Function.injective_id]
    exact upperInk_anti _ (by rw [← Score.scale_add, D.full_add_minus, Score.zero_scale]) hη
  rw [he, ← fixes_dummy D hw v hη, ← SimpleScore.slideIso_add, ← SimpleScore.slideIso_add,
      ← SimpleScore.cylR_add, ha]
  simp

private theorem full_inner (o : Obs α) {v : ℝ} (hv : 0 ≤ v) :
    ((D.read o).scale v).inner ((D.read full).scale v) =
      ((D.read o).scale v).inner ((D.read o).scale v) := by
  simp only [Score.scale_inner _ _ hv, Score.inner_scale _ _ hv]
  obtain ⟨U,V,_,_,e,rfl⟩ := o.exists_split
  rw [D.read_comap, ← D.move_full e.symm, Score.inner_slideIso, Score.inner_slideIso,
      D.read_fst, D.read_full_prod, Score.inner_slideIso, Score.inner_slideIso, Score.boxtimes,
      Score.inner_add_cancel ((D.read_l2 _).leftCy _) ((D.read_l2 _).rightCy _),
      Score.inner_leftCy_rightCy, D.trace_read, zero_mul, add_zero]

end

/-! ### Dial beam -/

variable {k : Knob} {s : Stage k}

abbrev rotor (d : Dial s) := d.Y × ZMod s.r
variable {d : Dial s}

def pointer (b : d.Bin) (x : rotor d) := b.read x.1

theorem slice_read (b : d.Bin) : Slice b.read := by
  let β i := {x // b.read x = i}
  let h (i) : β i ≃ β 0 := (Finite.card_eq.mp (b.card_eq i 0)).some
  refine ⟨β 0, ?_, (Equiv.sigmaFiberEquiv b.read).symm.trans
    ((Equiv.sigmaCongrRight h).trans (Equiv.sigmaEquivProd _ _)), fun _ => rfl⟩
  apply FinAlphabet.of_dvd (α := d.Y)
  rw [← b.balanced 0]; exact dvd_mul_left _ _

theorem slice_pointer (b : d.Bin) : Slice (pointer b) := (slice_read b).comp (Slice.fst ..)

def beam (b : d.Bin) (η : ℝ) : SimpleScore (Cut (D.obj (rotor d))) :=
  D.ink s.vol (s.L/2) η (pointer b)

theorem beam_bounds (b : d.Bin) (η : ℝ) :
    SimpleScore.const (-s.L) ≤ beam D b η ∧ beam D b η ≤ SimpleScore.const s.L := by
  simpa [beam, show 2*(s.L/2) = s.L by ring] using D.ink_bounds s.vol (s.L/2) η (by positivity) (pointer b)

theorem d₂_beam (b : d.Bin) {η : ℝ} (hη : 0 < η) :
    ((D.peek (pointer b)).scale s.vol).d₂ (beam D b η).toScore ≤ fuzz s η := by
  have h := D.gauss_digit s (slice_pointer b)
  simpa [beam, BitDeck.ink, fuzz] using h.d₂_centerRound (by positivity : 0 < s.L/2) hη 40

private theorem anti_beam (d : Dial s) {η : ℝ} (hη : 0 < η) :
    ∃ g : SimpleScore (Cut (D.obj (rotor d))),
      g.Clear ∧ SimpleScore.const (-s.L) ≤ g ∧ g ≤ SimpleScore.const s.L ∧
      (∀ b : d.Bin, (beam D b η).toScore.inner g.toScore = 0) ∧
      (∀ b : d.Bin, beam D b η + (D.spin s d.tick ▶ₐ g) = 0) := by
  let f := (D.minus (ZMod s.r)).scale s.vol
  let w := upperInk f (s.L/2) η
  let g := D.pair d.Y (ZMod s.r) ▶ₐ w.cylR (D.obj d.Y)
  have hf : f.Hyaline := (D.minus_hyaline _).scale _
  have hw : SimpleScore.const (-s.L) ≤ w ∧ w ≤ SimpleScore.const s.L := by
    simpa [w, show 2*(s.L/2) = s.L by ring] using upperInk_bounds f (by simp)
      (by positivity : 0 ≤ s.L/2) hη
  refine ⟨g, ((upperInk_clear f hf _ _).cylR _).slideIso _, ?_, ?_, ?_, ?_⟩
  · simpa [g] using SimpleScore.slideIso_mono (D.pair d.Y _) (SimpleScore.cylR_mono hw.1)
  · simpa [g] using SimpleScore.slideIso_mono (D.pair d.Y _) (SimpleScore.cylR_mono hw.2)
  · intro b
    have hl : beam D b η = D.pair d.Y _ ▶ₐ
        (D.ink s.vol (s.L/2) η b.read).cylL (D.obj (ZMod s.r)) :=
      D.ink_fst _ _ _ _ (slice_read b)
    rw [hl]
    dsimp only [g]
    rw [SimpleScore.toScore_slideIso, SimpleScore.toScore_slideIso,
        Score.inner_slideIso, SimpleScore.toScore_cylL, SimpleScore.toScore_cylR,
        Score.inner_leftCy_rightCy, SimpleScore.trace_toScore, D.trace_ink, zero_mul]
  · intro b
    rw [← SimpleScore.slideIso_inj (D.spin s d.tick).symm,
      SimpleScore.slideIso_add, SimpleScore.slideIso_zero,
      SimpleScore.slideIso_symm_slideIso, BitDeck.spin, beam, ← D.move_symm, D.move_ink]
    let e : Equiv.Perm (rotor d) :=
      Equiv.prodShear (Equiv.refl _) (fun y => Equiv.ofBijective _ (b.jump y))
    exact dummy_anti D (K := s.L/2) e (fun _ => rfl) s.vol hη

private theorem test_beam (d : Dial s) {η : ℝ} (c : Cal s η) :
    ∃ p : Score (Cut (D.obj (rotor d))), p.Hyaline ∧ p.L2 ∧ p.d₂ 0 ^ 2 ≤ capacity k ∧
      ∀ b : d.Bin, 1/2 ≤ (beam D b η).toScore.inner p := by
  let p := (D.read (full (α := rotor d))).scale s.vol
  have hp : p.L2 := (D.read_l2 _).scale _
  have hvar : p.d₂ 0 ^ 2 ≤ capacity k := by
    rw [Score.d₂_zero_sq]
    dsimp only [p]
    rw [Score.inner_scale_sq _ s.vol_pos.le, D.inner_read_self, entropy_full, Nat.card_prod,
      show Nat.card (ZMod s.r) = s.r by rw [Nat.card_eq_fintype_card, ZMod.card],
      Nat.cast_mul, Real.log_mul (by exact_mod_cast (BitSpace.card_pos d.Y).ne')
        (by positivity), mul_add, s.vol_sq_mul_log_r]
    exact add_le_add_left (vol_mul_le d.log_card_le) _
  refine ⟨p, (D.read_hyaline _).scale _, hp, hvar, fun b => ?_⟩
  let f := (D.peek (pointer b)).scale s.vol
  have hf : f.Gauss 1 := D.gauss_digit _ (slice_pointer b)
  have he : f.inner p = 1 := (full_inner D _ s.vol_pos.le).trans hf.inner
  have h := (le_abs_self _).trans
    (Score.abs_inner_sub hf.l2 (beam D b η).bounded_toScore.l2 hp)
  have hnorm : p.d₂ 0 ≤ √(capacity k) := Real.le_sqrt_of_sq_le hvar
  have h2 := h.trans ((mul_le_mul (d₂_beam D b c.meshpos) hnorm (Score.d₂_nonneg ..)
    ((Score.d₂_nonneg ..).trans (d₂_beam D b c.meshpos))).trans c.fuzz_le)
  linarith

variable {ι : Type*} [Fintype ι] (R : Region A ι) (bins : ι → d.Bin)
  (hR : ∑ i, R.weight i = 1) {η : ℝ} (c : Cal s η)

def channel (D : BitDeck A) (R : Region A ι) (bins : ι → d.Bin)
    (hR : ∑ i, R.weight i = 1) {η : ℝ} (c : Cal s η) :
    Source (D.obj (rotor d)) ι where
  unitMass := D.mass_obj _
  R := R
  unitSum := hR
  w := Geo.strength s
  wpos := wpos s
  L := s.L
  Lpos := s.L_pos
  mesh := η
  meshpos := c.meshpos
  ink i := beam D (bins i) η
  clear _ := D.clear_ink _ _ _ _
  lo i := (beam_bounds D (bins i) _).1
  hi i := (beam_bounds D (bins i) _).2

theorem detect :
    let W := (channel D R bins hR c).send
    s.L ^ (-2 : ℝ) ≤ W.d₁ (D.spin s d.tick ▶ₐ W) := by
  let T := channel D R bins hR c
  obtain ⟨p,ph,p2,pvar,ptest⟩ := test_beam D d c
  obtain ⟨g,gc,glo,ghi,gtest,ganti⟩ := anti_beam D d c.meshpos
  have hc := (T.apply_test ph p2 (fun i => ptest (bins i))).trans
    ((le_abs_self _).trans (Score.abs_inner T.raw_l2 p2))
  have hs := T.spin_bound (D.spin s d.tick) gc glo ghi
    (fun i => gtest (bins i)) (fun i => ganti (bins i))
  apply c.detect (sq_nonneg _) pvar _ hs (Score.d₂_zero_sq T.raw).le
  simpa [Real.sqrt_sq (Score.d₂_nonneg ..)] using hc

end BSD.FullSha.Bandpass

/-!
# Signal response under gates
-/

namespace BSD.FullSha.Bandpass

open SharedCat P2 P2.H Obs _root_.CategoryTheory CategoryTheory MonoidalCategory
open scoped Score SimpleScore

variable {A : Arith} (D : BitDeck A)
    {k : Knob} {s : Stage k} {d : Dial s}
    {η : ℝ} {α Γ : Type}

/-! ### Absorption -/

private def oPair (b : d.Bin) (q : α → Γ) : Obs (α × rotor d) :=
  (watch q).prod (watch (pointer b))

private theorem listA (b : d.Bin) {q : α → Γ} (hq : Slice q) (f : Γ → d.Y) :
    ((oPair b q).comap (shiftPerm _ (f ∘ q))).ListBound (oPair b q) 2 := by
  classical
  apply listBound_of_cover _ _ _ (fun x => (q x.1, b.read (x.2.1 + f (q x.1))))
  · simp [oPair, hq.watch_rel, (slice_pointer b).watch_rel, pointer]
  · intro x
    obtain ⟨i,j,h⟩ := b.list x.2.1 (f (q x.1))
    refine ⟨{(q x.1,i),(q x.1,j)}, (Finset.card_insert_le ..).trans (by simp), ?_⟩
    intro y hy
    rw [oPair, prod_rel, hq.watch_rel, (slice_pointer b).watch_rel] at hy
    simpa [← hy.1] using h y.2.1 hy.2.symm

variable [BitSpace α]

private def pairGate (f : α → d.Y) : D.obj (α × rotor d) ≅ D.obj (α × rotor d) :=
  D.move (shiftPerm _ f)

private theorem raw_slip (b : d.Bin) {q : α → Γ} (hq : Slice q) (f : Γ → d.Y) :
    let x := (D.read (oPair b q)).scale s.vol
    x.d₁ (pairGate D (f ∘ q) ▶ₛ x) ≤ s.vol * (2 * √(Real.log 2)) := by
  dsimp only
  rw [Score.slideIso_scale, Score.d₁_scale (D.read_l2 _).l1
      ((D.read_l2 _).l1.slideIso _) s.vol_pos.le]
  apply mul_le_mul_of_nonneg_left _ s.vol_pos.le
  rw [← Score.d₁_slideIso _ _ (pairGate D (f ∘ q)).symm, Score.slideIso_symm_slideIso,
    pairGate, ← D.move_symm, ← D.read_comap]
  apply (D.d₁_le ..).trans
  simpa [two_mul] using D.list_distance _ _ _ (listA b hq f)

private theorem joint [BitSpace Γ] (c : Cal s η)
    (b : d.Bin) {q : α → Γ} (hq : Slice q) (f : Γ → d.Y)
    (h : Real.log (Nat.card Γ) ≤ (k.u : ℝ)^8 * Real.log s.P) :
    let x := D.pair _ _ ▶ₐ (D.dye s q ⊠ₐ beam D b η)
    x.d₁ (pairGate D (f ∘ q) ▶ₐ x) ≤ slipRate s η := by
  intro x
  rw [← SimpleScore.d₁_toScore, SimpleScore.toScore_slideIso]
  apply (Source.detour _ x.bounded_toScore.l1
    ((D.read_l2 (oPair b q)).l1.scale s.vol)).trans
  unfold slipRate
  refine add_le_add (raw_slip D b hq f) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have he :
      (D.read (oPair b q)).scale s.vol =
      D.pair _ _ ▶ₛ ((D.peek q).scale s.vol ⊠ₛ (D.peek (pointer b)).scale s.vol) := by
    simp [oPair, D.read_prod, BitDeck.peek, Score.boxtimes]
  dsimp only [x]
  rw [he, SimpleScore.toScore_slideIso, SimpleScore.toScore_tensor,
      Score.d₁_slideIso, Score.d₁_comm]
  have l := (D.peek_l2 q).l1.scale s.vol
  have r := (D.peek_l2 (pointer b)).scale s.vol
  have l' := (D.dye s q).bounded_toScore.l1
  have r' := (beam D b η).bounded_toScore.l2
  apply (Score.d₁_boxtimes_le l r.l1 l' r'.l1).trans
  simp only [BitRack.mass_obj, one_mul]
  exact add_le_add (D.d₁_dye c.tint hq (vol_capacity h))
    ((Score.unit_d₁_le_d₂ (by simp) r r').trans (d₂_beam D b c.meshpos))

variable (Z : A.C)

private theorem beam_slip [BitSpace Γ] (hm : mass Z = 1) (c : Cal s η)
    (b : d.Bin) {q : α → Γ} (hq : Slice q) (f : Γ → d.Y)
    (h : Real.log (Nat.card Γ) ≤ (k.u : ℝ)^8 * Real.log s.P) :
    let x := D.dab Z s q ⊠ₐ beam D b η
    x.d₁ (D.shift Z (ZMod s.r) (f ∘ q) ▶ₐ x) ≤ slipRate s η := by
  dsimp only
  rw [BitDeck.dab, BitDeck.shift, SimpleScore.cylR_shift, SimpleScore.shift_tensor,
    SimpleScore.slideIso_shift, SimpleScore.d₁_shift, ← D.attachSimple_pair,
    D.op_attachSimple, D.d₁_attachSimple, hm, one_mul]
  exact joint D c b hq f h

private theorem bump_fixed (b : d.Bin) (η : ℝ) (Γ : Type) [BitSpace Γ] :
    D.bump Z s Γ d.Y ▶ₐ (beam D b η).cylR (D.mark Z (Cassette s Γ)) =
      (beam D b η).cylR _ := by
  rw [beam, BitDeck.bump, D.op_ink_right _ _ _ _ _ (slice_pointer b)]
  exact D.attach_ink_snd _ _ _ _ _ (slice_pointer b)

theorem broadcast {ι : Type*} [Fintype ι] [TensorSlope A] [Neutral Z] (hm : mass Z = 1)
    (R : Region A ι) (bins : ι → d.Bin) (hR : ∑ i, R.weight i = 1) (c : Cal s η) :
    Broadcast D Z d.tick (channel D R bins hR c).send := by
  let T := channel D R bins hR c
  refine ⟨T.rational, T.send_nonneg, T.send_le.trans ?_, T.cost.trans c.fee,
    detect D R bins hR c, ?_, ?_⟩
  · change SimpleScore.const (2 * s.L) ≤ _
    exact SimpleScore.const_mono (by linarith [s.L_pos])
  · intro Γ _
    exact T.fixed _ (fun i => bump_fixed D Z (bins i) η Γ)
  · intro α Γ _ _ hl q hq f
    rw [SimpleScore.d₁_comm]
    exact (T.slip _ (by simp [hm]) (D.clear_dab Z s q)
      (fun i => beam_slip D Z hm c (bins i) hq f hl)).trans c.slip

/-! ### Quiet displacement -/

private theorem rare_ink {p : ℝ} (hη : 0 < η) {f g : α → ZMod s.r}
    (hf : Slice f) (hg : Slice g)
    (h : (Nat.card {x // f x ≠ g x} : ℝ) ≤ p * Nat.card α) :
    (D.ink s.vol (s.L/2) η f).d₁ (D.ink s.vol (s.L/2) η g) ≤
      √(128 * √p) + 2 * η := by
  rw [← SimpleScore.d₁_toScore]
  apply (Score.unit_d₁_le_d₂ (by simp) (D.ink ..).bounded_toScore.l2
    (D.ink ..).bounded_toScore.l2).trans
  apply (D.ink_d₂ s.vol_pos.le _ hη f g).trans
  apply add_le_add_left
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (D.disagreement hf hg p h) (sq_nonneg s.vol)).trans
  rw [show Nat.card (ZMod s.r) = s.r by rw [Nat.card_eq_fintype_card, ZMod.card],
    mul_left_comm, s.vol_sq_mul_log_r, mul_one]

private theorem rare_cyl {p : ℝ} (P : α → d.Y → Prop)
    (h : ∀ x, (Nat.card {y // P x y} : ℝ) ≤ p * Nat.card d.Y) :
    (Nat.card {z : α × rotor d // P z.1 z.2.1} : ℝ) ≤ p * Nat.card (α × rotor d) := by
  let : Finite α := BitSpace.finite
  let := Fintype.ofFinite α
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun x (y : rotor d) => P x y.1)), Nat.card_sigma, Nat.cast_sum, Nat.card_prod, Nat.cast_mul]
  rw [mul_left_comm p, Nat.card_eq_fintype_card (α := α), ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Nat.card_congr Equiv.prodSubtypeFstEquivSubtypeProd, Nat.card_prod, Nat.card_prod,
      Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (by positivity)

theorem quiet (hm : mass Z = 1)
    (b : d.Bin) (c : Cal s η) (f : α → d.Y) (j : Geo.Grain)
    (h : ∀ x, (Nat.card {y // b.read y ≠ b.read (y + f x)} : ℝ) ≤
      s.P ^ (-100 * j.x k) * Nat.card d.Y) :
    let z := (beam D b η).cylR (D.mark Z α)
    z.d₁ (D.shift Z (ZMod s.r) f ▶ₐ z) ≤ s.P ^ (-10 * j.x k) := by
  let u := fun x : α × rotor d => pointer b x.2
  have hu : Slice u := (slice_pointer b).comp (Slice.snd ..)
  let e := shiftPerm (ZMod s.r) f
  dsimp only
  rw [BitDeck.shift, beam, ← D.attach_ink_snd Z _ _ _ α (slice_pointer b),
    D.op_attachSimple, D.d₁_attachSimple, hm, one_mul, SimpleScore.d₁_comm,
    ← SimpleScore.d₁_slideIso (D.move e).symm, SimpleScore.slideIso_symm_slideIso,
    ← D.move_symm, ← D.ink_equiv]
  exact (rare_ink D c.meshpos hu (hu.comp (Slice.equiv e))
    (rare_cyl (fun x y => b.read y ≠ b.read (y + f x)) h)).trans (c.edge j)

end BSD.FullSha.Bandpass

end OAI.NumberTheory.BirchSwinnertonDyer
