module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Key
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Fabric

/-!
# Pinning displacements: triangular system on the circuit

ADS junction mechanism, local model and reduced traces.

This file prepares circuit operators used to solve exactly for the
displacement at the plane. We need not just width preservation at a
critical width, but that high frequencies stay high: this is needed
to transpose the solution.

* Primitive with possible key-zero exception. We work in the real
  basis for the Fourier synthesis, changing basis by pairs to prove
  the multiplier assertions.
* Nonresonance checks on station beats.
* Forced oscillator by two primitive steps (`Opens`).
* Angular and toric components, including the DC mean exception
  (`Gap.angular`, `Gap.toric`).
* In particular we need a sine coefficient as pivot to detect a
  dc angular drift (`ear_rise`).
* The triangular assembly (`FitsWidth.dispatch`, `FitsWidth.solve`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped XPay

section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom]

open Key

variable {f g : K → KC} {w p r : ℝ} {m n : K}

/-! ## Width and twist -/

structure Vocal (m : K) (w : ℝ) (f : K → KC) : Prop where
  round : Round m f
  uniform : UniformZ w f

def du (f : K → KC) (u : K) := difZ f u 1

namespace Vocal

theorem lifts (hf : Vocal m w f) : Lifts f := hf.round.reg.lifts

theorem mono (hf : Vocal m w f) (e : w ≤ r) : Vocal m r f := ⟨hf.round, hf.uniform.mono' e⟩

theorem has [ArcTheory] (hf : Vocal m w f) (u) : HasDifZ f u 1 (du f u) :=
  (hf.uniform.holAt u).hasDifZ 1

theorem zero : Vocal m w 0 := ⟨.zero, .const _⟩

theorem add (hf : Vocal m w f) (hg : Vocal m w g) : Vocal m w (f+g) :=
  ⟨hf.round.add hg.round, hf.uniform.add' hg.uniform⟩

theorem sub (hf : Vocal m w f) (hg : Vocal m w g) : Vocal m w (f-g) :=
  ⟨hf.round.sub hg.round, hf.uniform.sub' hg.uniform⟩

theorem smul (hf : Vocal m w f) (c : KC) : Vocal m w (c • f) :=
  ⟨hf.round.smul c, (UniformZ.const _).mul' hf.uniform⟩

theorem mul (hf : Vocal m w f) (hg : Vocal n w g) : Vocal (m+n) w (f*g) :=
  ⟨⟨hf.round.reg.mul hg.round.reg, fun u i hi => by
    rw [Pi.mul_apply, hf.round.twist _ _ hi, hg.round.twist _ _ hi,
        add_mul, KC.wave_add, Pi.mul_apply, mul_mul_mul_comm]⟩,
   hf.uniform.mul' hg.uniform⟩

theorem left (hf : Vocal m w f) (hg : Vocal 0 w g) : Vocal m w (g*f) := by
  simpa only [zero_add] using hg.mul hf

theorem zero_iff : Vocal 0 w f ↔ UniformZ w f ∧ Periodic f := by
  constructor
  · intro h
    exact ⟨h.uniform, fun u i hi => by simpa using h.round.twist u i hi⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨.of_uniform h, fun u i hi => by simp [hp _ _ hi]⟩, h⟩

theorem play [RoundKit] {v : Zed → KC} (hv : Bars w v) (hw : 0 ≤ w)
    (hm : Price (-w) m) : Vocal m w (play m v) :=
  ⟨(RoundKit.play m hv).round, (RoundKit.play m hv).uniform hw hm⟩

end Vocal

theorem tall_mul (hf : Tall m r f) (hg : Vocal n r g) : Tall (n+m) r (g*f) := by
  intro h hh hr
  have : Vocal (-m) r (h*g) := by
    rw [show -m = -(n+m) + n by ring]
    exact Vocal.mul ⟨hh, hr⟩ hg
  convert hf _ this.round this.uniform using 1
  exact mean_congr fun _ => (mul_assoc ..).symm

theorem Vocal.du [ArcTheory] [TransferTheory] [FilterTheory] (hf : Vocal m w f) :
    Vocal m w (du f) := by
  have hu := hf.uniform.difZ_dir 1
  refine ⟨⟨.of_uniform hu, fun u i hi => ?_⟩, hu⟩
  have h := ((HasDifZ.const (KC.wave (m*i))).mul (hf.has u)).difZ
  rw [zero_mul, zero_add] at h
  refine Eq.trans ?_ h
  exact difZ_congr_line (.of_forall fun t => by rw [add_right_comm, hf.round.twist _ _ hi])

theorem mean_du [IntegrationTheory] (hf : Reg f) (hp : Periodic f) : mean (du f) = 0 := by
  obtain ⟨b,h⟩ := hf
  have h' := (hasDifZ_mean (v := fun t u => f (u+t)) (x := 0) (s := disc b 0)
    (fun u => by simp only [add_comm u]; exact (h.translate u).hol _)
    (fun t _ => (h.translate t).lifts) (.disc ..) 1).difZ
  simp only [mean_translate hp h.lifts, difZ_const] at h'
  refine Eq.trans ?_ h'.symm
  exact mean_congr fun _ => difZ_congr_line (.of_forall fun _ => by rw [zero_add])

/-! ## Scan coefficients -/

/-- Fourier multiplier for the derivative. -/
def sym (m : K) (k : Zed) := KC.I * KC.ofK (m + k.val)

theorem round_tone [ElemTheory] (m) (k : Zed) : Round m (tone m k) :=
  let ⟨_,h,g⟩ := ((eventual_price m).and (eventual_price k.val)).exists
  ⟨.of_uniform (uniform_tone h g), tone_shift _ _⟩

theorem scan_du [ArcTheory] [ElemTheory] [IntegrationTheory] (hf : Round m f) (k : Zed) :
    scan m (du f) k = sym m k * scan m f k := by
  rw [scan_eq, scan_eq, ← mean_cmul, ← sub_eq_zero, ← mean_sub]
  have ht := round_tone (-m) (-k)
  refine Eq.trans ?_ (mean_du (ht.reg.mul hf.reg) (hf.periodic_mul ht))
  refine mean_congr fun u => ?_
  let a := -m + (-k).val
  have hs : HasDifZ (tone (-m) (-k)) u 1 (-sym m k * tone (-m) (-k) u) := by
    convert! ((HasDifZ.const a).mul (.id (x := u) (v := 1))).phase using 1
    simp only [tone, a, sym, Zed.val_neg, zero_mul, mul_one, zero_add, KC.ofK_add, KC.ofK_neg]
    ring
  unfold du
  refine Eq.trans ?_ (hs.mul ((hf.reg.holAt u).hasDifZ 1)).difZ.symm
  ring

theorem coeff_dc (m) (f) : coeff m f 0 = scan m f 0 := by
  simp only [coeff_eq, neg_zero, mix_zero]

/-- Change of basis injectivity at a pair. -/
theorem scan_at {c : Zed → KC} {k : Zed}
    (h : coeff m f k = mix k (c (-k)) (c k))
    (h' : coeff m f (-k) = mix (-k) (c (- -k)) (c (-k))) :
    scan m f k = c k := by
  rw [coeff_eq] at h h'
  rw [neg_neg] at h'
  by_cases hk : k = 0
  · simpa only [hk, neg_zero, mix_zero] using h
  exact inject hk h h'

theorem scan_zero {k : Zed} (h : coeff m f k = 0) (h' : coeff m f (-k) = 0) :
    scan m f k = 0 :=
  scan_at (c := fun _ => 0) (by simp [mix, h]) (by simp [mix, h'])

theorem exact_two : ExactPrice 0 (2 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (c := 2) (by norm_num)

theorem exact_two_c : ExactPrice 0 (2 : KC) := by
  simpa only [KC.ofK_ofNat] using exact_two.ofK

theorem left_small {a b : KC} (ha : Price 0 a) (hb : Price p b) : Price p (a*b) :=
  (ha.mul hb).mono (by rw [zero_add])

theorem price_mix (k : Zed) {x y : KC} (hx : Price p x) (hy : Price p y) :
    Price p (mix k x y) := by
  have he : Price 0 (eps k) := by unfold eps; split; exact Price.one.neg; exact Price.one
  refine left_small ?_ (hx.add (left_small he hy))
  have hh : Price 0 half := (price_root_two.ofK.div exact_two_c.low).mono (by norm_num)
  unfold part
  split
  · exact (Price.one.div exact_two_c.low).mono (by norm_num)
  split
  · exact left_small Price.I hh
  · exact hh

theorem vocal_of_scan [RoundKit] (hw : 0 ≤ w) (hm : Price (-w) m)
    {c : Zed → KC} (hc : Bars w c) :
    ∃ f, Vocal m w f ∧ scan m f = c := by
  let v : Zed → KC := fun k => mix k (c (-k)) (c k)
  have hv : Bars w v := by
    constructor
    · have hl : Lifts (fun k : Zed => k < 0) := Zed.lifts_lt .id (.const 0)
      have he : Lifts eps := hl.if_then_else (.const _) (.const _)
      have hp : Lifts part := (LiftsOn.id.eq (.const 0)).if_then_else (.const _)
        (hl.if_then_else (.const _) (.const _))
      exact hp.mul ((LiftsOn.id.neg.post hc.lifts).add (he.mul hc.lifts))
    · intro k h
      by_contra hh
      have b : c k = 0 := of_not_not (mt (hc.freq k) hh)
      have b' : c (-k) = 0 := of_not_not (mt (hc.freq (-k)) (by simpa using hh))
      exact h (by simp [v, b, b', mix])
  refine ⟨_, Vocal.play hv hw hm, funext fun k => ?_⟩
  have h := congrFun (RoundKit.play m hv).coeff
  exact scan_at (h k) (h (-k))

/-! ## Primitives -/

/-- Angular derivative symbol gap, allowing the exception at zero
key (DC means a beat without fast component). -/
structure Gap (dc : Prop) (m : K) (d : ℝ) : Prop where
  bound (k : Zed) : ¬ (dc ∧ k = 0) → Low d (sym m k)

theorem lifts_scan [GenericTheory] [IntegrationTheory] (hf : Lifts f) (m) :
    Lifts (scan m f) := by
  simp only [show scan m f = _ from funext (scan_eq m f)]
  apply Rows.mean
  exact ((((LiftsOn.const _).add (Zed.lifts_val_iff.mpr LiftsOn.id.fst.neg)).mul
    LiftsOn.id.snd).phase.mul (LiftsOn.id.snd.post hf))

theorem price_scan [GenericTheory] [IntegrationTheory] (hf : Lifts f) (m) (hp : Price p f)
    (k : Zed) : Price p (scan m f k) := by
  rw [scan_eq]
  exact price_mean (((LiftsOn.const _).mul .id).phase.mul hf) (fun u => left_small (.phase _) (hp u))

section

variable [ArcTheory] [ElemTheory] [IntegrationTheory]
variable {dc : Prop} {d : ℝ}

theorem coeff_du_dc (hf : Round m f) :
    coeff m (du f) 0 = sym m 0 * coeff m f 0 := by
  rw [coeff_dc, scan_du hf, coeff_dc]

theorem Gap.tall [RoundKit] (H : Gap dc m d) (hf : Round m f)
    (hr : 0 ≤ r) (hm : Price (-r) m)
    (hg : Tall m r (du f)) (hz : dc → coeff m f 0 = 0) :
    Tall m r f := by
  have aux (k : Zed) (hp : Price (-r) k.val) : scan m f k = 0 := by
    by_cases hk : dc ∧ k = 0
    · rw [hk.2, ← coeff_dc, hz hk.1]
    apply (mul_eq_zero.mp _).resolve_left (H.bound k hk).ne_zero
    rw [← scan_du hf]
    exact scan_zero (hg.coeff_zero hm hp) (hg.coeff_zero hm hp.neg)
  apply ((RoundKit.coeff hf).tall_iff hr hm).mpr
  intro k hp
  rw [coeff_eq, aux k hp, aux (-k) hp.neg]
  simp [mix]

variable [GenericTheory] [RoundKit]

theorem Gap.price (H : Gap dc m d) (hw : 0 ≤ w) (hm : Price (-w) m)
    (hf : Vocal m w f) (hl : Lifts (du f)) (hd : Price p (du f))
    (hz : dc → Price (p-d) (coeff m f 0)) :
    Price (p-d-w) f := by
  have aux (k) : Price (p-d) (scan m f k) := by
    by_cases hk : dc ∧ k = 0
    · rw [hk.2, ← coeff_dc]
      exact hz hk.1
    have h := price_scan hl m hd k
    rw [scan_du hf.round] at h
    simpa only [mul_div_cancel_left₀ _ (H.bound k hk).ne_zero] using h.div (H.bound k hk)
  have hc := RoundKit.coeff hf.round
  rw [← hc.play]
  apply (RoundKit.play m (hc.bars hw hm hf.uniform)).price hw
  intro k
  rw [coeff_eq]
  exact price_mix _ (aux _) (aux _)

variable [TransferTheory] [FilterTheory]

/-- Primitive with constraint at the exceptional key if any. -/
theorem Gap.primitive (H : Gap dc m d) (hw : 0 ≤ w) (hm : Price (-w) m)
    (hf : Vocal m w f) (z : KC) (hz : dc → coeff m f 0 = sym m 0 * z) :
    ∃ g, Vocal m w g ∧ du g = f ∧ (dc → coeff m g 0 = z) := by
  classical
  let c : Zed → KC := fun k => if dc ∧ k = 0 then z else scan m f k / sym m k
  have hc : Bars w c := by
    constructor
    · apply ((LiftsOn.const dc).and (LiftsOn.id.eq (.const 0))).split
      · exact (LiftsOn.const z).congr fun _ hk => (ite_eq_left hk.2).symm
      · have hs : Lifts (sym m) :=
          (LiftsOn.const _).mul ((LiftsOn.const _).add (Zed.lifts_val_iff.mpr .id)).ofK
        refine ((lifts_scan hf.lifts m).mono (Set.subset_univ _) |>.div
          (hs.mono (Set.subset_univ _)) ?_).congr (fun _ hk => (ite_eq_right hk.2).symm)
        exact fun _ hk => (H.bound _ hk.2).ne_zero
    · intro k hk
      contrapose! hk
      have ne : k ≠ 0 := by rintro rfl; exact hk .zero
      have h := (RoundKit.coeff hf.round).bars hw hm hf.uniform
      have h0 := scan_zero (of_not_not (mt (h.freq k) hk))
        (of_not_not (mt (h.freq (-k)) (by simpa using hk)))
      simp [c, ne, h0]
  obtain ⟨g,hg,he⟩ := vocal_of_scan hw hm hc
  have hs (k) : scan m (du g) k = scan m f k := by
    rw [scan_du hg.round, he]
    dsimp only [c]
    split
    · next hk => rw [hk.2, ← coeff_dc, hz hk.1]
    · next hk => rw [mul_div_cancel₀ _ (H.bound k hk).ne_zero]
  refine ⟨g, hg, ?_, fun hd => by rw [coeff_dc, he]; simp [c, hd]⟩
  have e : coeff m (du g) = coeff m f :=
    funext fun k => by rw [coeff_eq, coeff_eq, hs, hs]
  exact (RoundKit.coeff hg.du.round).play.symm.trans (by rw [e, (RoundKit.coeff hf.round).play])

end

/-! ## Station arithmetic -/

theorem low_int (k : Zed) (hk : k ≠ 0) : Low 0 k.val := by
  apply ExactPrice.one.low.of_abs_le
  rw [abs_one]
  have ne : k.val ≠ 0 := fun e => hk (Zed.ext e)
  rcases ne.lt_or_gt with h|h
  · exact le_trans (by linarith only [k.int.add_one_le .zero h]) (neg_le_abs k.val)
  · exact le_trans (by simpa using IntK.zero.add_one_le k.int h) (le_abs_self k.val)

theorem low_shift {φ k : K} (hl : 1.40 < φ) (hu : φ < 1.45) (hk : IntK k) :
    Low 0 (φ + k) := by
  have h : Low 0 ((1:K) / 4) := by
    simpa only [sub_zero] using (ExactPrice.one (A := K)).low.div (Price.ofNat 4) (by norm_num)
  apply h.of_abs_le
  rw [abs_of_pos (by norm_num : 0 < (1:K)/4)]
  rcases lt_or_ge k (-1) with a|a
  · exact le_trans (by linarith only [hk.add_one_le IntK.one.neg a, hu]) (neg_le_abs (φ+k))
  · exact le_trans (by linarith only [hl,a]) (le_abs_self (φ+k))

theorem low_from_inverse {x : K} (h : Price p x⁻¹) (hn : x ≠ 0) : Low (-p) x :=
  inv_inv x ▸ h.inv (inv_ne_zero hn)

section

variable [Request] [Design] [Forecast] {s : Stage} {i : Beat}

abbrev twist (s : Stage) (i : Beat) := (lab s i).ell

theorem slow_tail (hs : s.Valid) (hi : Tick s i) :
    Price (s.fy 1) (s.τ * (i.2.val * s.slow)) :=
  (hs.frame.drift.τ_price.mul (hi.2.snd.mul hs.clk.slow_price)).mono (by xpay s.weight_pos [])

theorem twist_eq (s : Stage) (i : Beat) :
    twist s i = s.τ * (i.1.val * s.fast) + s.τ * (i.2.val * s.slow) :=
  (lab_ell ..).trans (mul_add ..)

theorem dc_twist (hd : i.1 = 0) :
    twist s i = s.τ * (i.2.val * s.slow) := by
  rw [twist_eq, hd, Zed.val_zero, zero_mul, mul_zero, zero_add]

private theorem fast_low (hs : s.Valid) (hi : Tick s i) (h : i.1 ≠ 0)
    {c : K} (hc : IntK c) (hp : Price 0 c) (k : Zed) :
    Low (freqLow s) (twist s i + c*s.Φ + k.val) := by
  let a := -(2 * (c*s.P + s.Q*k.val))
  have h2 : IntK 2 := by simpa using IntK.natCast 2
  have ha : IntK a := (h2.mul ((hc.mul hs.int_P).add (hs.int_Q.mul k.int))).neg
  obtain ⟨hne, hin⟩ := hs.gap _ _ _ i.1.int .zero ha (.inl (fun e => h (Zed.ext e)))
    (hi.2.fst.mono (by xpay s.weight_pos [])) .zero
  have hq := hs.Q_pos.ne'
  have he : twist s i + c*s.Φ + k.val =
      s.test i.1.val 0 a / (2*s.Q) + c*s.detune + s.τ * (i.2.val*s.slow) := by
    rw [twist_eq, Stage.test, Stage.detune]
    dsimp only [a]
    field_simp
    ring
  rw [he]
  have hl := (low_from_inverse hin hne).div (exact_two.price.mul hs.Q_price)
    (mul_ne_zero exact_two.low.ne_zero hq)
  exact ((hl.mono (show _ ≤ freqLow s by xpay s.weight_pos [])).add
    ((hp.mul hs.detune_price).high (by xpay s.weight_pos []))).add
    ((slow_tail hs hi).high (by xpay s.weight_pos []))

theorem beat_gap (hs : s.Valid) (hi : Tick s i) :
    Gap (i.1 = 0) (twist s i) (freqLow s) := by
  constructor
  intro k hk
  suffices hl : Low (freqLow s) (twist s i + k.val) from
    (ExactPrice.I.low.mul hl.ofK).mono (by rw [zero_add])
  by_cases hd : i.1 = 0
  · rw [dc_twist hd, add_comm]
    exact ((low_int _ (fun h => hk ⟨hd,h⟩)).add
      ((slow_tail hs hi).high (by xpay s.weight_pos []))).mono (freqLow_pos s).le
  · simpa only [zero_mul, add_zero] using fast_low hs hi hd .zero .zero k

theorem shifted_low [PlaneTheory] (hs : s.Valid) (hi : Tick s i) (k : Zed) :
    Low (freqLow s) (twist s i + s.Φ + k.val) := by
  by_cases hd : i.1 = 0
  · have hb := PlaneTheory.bounds hs.frame.plane
    rw [dc_twist hd, add_assoc, add_comm]
    exact ((low_shift hb.Φ_gt hb.Φ_lt k.int).add
      ((slow_tail hs hi).high (by xpay s.weight_pos []))).mono (freqLow_pos s).le
  · simpa only [one_mul] using fast_low hs hi hd .one .one k

theorem gap_plus [PlaneTheory] (hs : s.Valid) (hi : Tick s i) :
    Gap False (twist s i + s.Φ) (freqLow s) :=
  ⟨fun k _ => (ExactPrice.I.low.mul (shifted_low hs hi k).ofK).mono (by rw [zero_add])⟩

theorem gap_minus [PlaneTheory] (hs : s.Valid) (hi : Tick s i) :
    Gap False (twist s i - s.Φ) (freqLow s) := by
  constructor
  intro k _
  have h := (shifted_low hs (tick_neg.mpr hi) (-k)).neg
  have e : twist s (-i) = -twist s i := congrArg Label.ell (lab_neg ..)
  rw [e, Zed.val_neg, neg_add, neg_neg, neg_add, neg_neg] at h
  rw [sub_eq_add_neg]
  exact (ExactPrice.I.low.mul h.ofK).mono (by rw [zero_add])

abbrev huge (s : Stage) := s.fy (s.v 235.6)

theorem low_slow (hs : s.Valid) (hi : Tick s i) (hd : i.1 = 0) (hn : i ≠ 0) :
    Low (huge s) (twist s i) := by
  rw [dc_twist hd]
  have hk : i.2 ≠ 0 := fun e => hn (Prod.ext hd e)
  exact ((low_from_inverse hs.frame.drift.τ_inv_price hs.frame.drift.τ_pos.ne').mul
    ((low_int _ hk).mul
      (low_from_inverse hs.clk.slow_inv_price (fun h => hk (hi.1 h))))).mono
        (by xpay s.weight_pos [])

end

/-! ## Unit coefficients -/

structure Steady (m : K) (w : ℝ) (f : K → KC) : Prop extends Vocal m w f where
  exactPrice (u : K) : ExactPrice 0 (f u)

namespace Steady

theorem price (hf : Steady m w f) : Price 0 f := fun u => (hf.exactPrice u).price
theorem ne (hf : Steady m w f) (u) : f u ≠ 0 := (hf.exactPrice u).ne_zero

theorem mul (hf : Steady m w f) (hg : Steady n w g) : Steady (m+n) w (f*g) :=
  ⟨hf.toVocal.mul hg.toVocal, fun u => by
    rw [← zero_add (0:ℝ)]
    exact (hf.exactPrice u).mul (hg.exactPrice u)⟩

theorem inv [ArcTheory] (hf : Steady m w f) : Steady (-m) w f⁻¹ := by
  have hu := hf.uniform.inv hf.exactPrice
  refine ⟨⟨⟨.of_uniform hu, fun u k hk => ?_⟩, hu⟩, fun u => ?_⟩
  · rw [Pi.inv_apply, Pi.inv_apply, hf.round.twist _ _ hk, neg_mul, KC.wave_neg, mul_inv]
  · simpa only [Pi.inv_apply, neg_zero] using (hf.exactPrice u).inv

theorem cancel (hf : Steady m w f) (g : K → KC) : f * (f⁻¹ * g) = g :=
  funext fun u => mul_inv_cancel_left₀ (hf.ne u) _

theorem cancel' (hf : Steady m w f) (g : K → KC) : f⁻¹ * (f * g) = g :=
  funext fun u => inv_mul_cancel_left₀ (hf.ne u) _

theorem cost (hf : Steady m w f) (hg : Price p g) : Price p (f*g) :=
  fun u => left_small (hf.price u) (hg u)

end Steady

def castC (f : K → K) (u : K) := KC.ofK (f u)

theorem vocal_cast {f : K → K} (hf : Plane.Reg f w) : Vocal 0 w (castC f) :=
  Vocal.zero_iff.mpr ⟨hf.uniform.ofK, fun u i hi => by
    rw [castC, castC, mul_comm _ i, hf.periodic _ _ hi]⟩

theorem cast_has [ArcTheory] {f : K → K} (hf : UniformZ w f) (u) :
    HasDifZ (castC f) u 1 (KC.ofK (difZ f u 1)) :=
  ((hf.holAt u).hasDifZ 1).linear (Algebra.linearMap K KC)

/-! ## Oscillator factorization -/

section

variable {a : Plane}

/-- Transverse restoring operator in the pin equation. -/
def osc (a : Plane) (f : K → KC) := du (du f) + castC a.k * f

def seed (a : Plane) : K → KC :=
  castC a.ρ * fun u => KC.phase (a.ψ u)

variable [PlaneTheory]

theorem steady_A (ha : a.Valid w) : Steady 0 w (castC a.A) :=
  ⟨vocal_cast ha.A_reg, fun u => ((PlaneTheory.bounds ha).A_unit u).exactPrice.ofK⟩

theorem steady_ρ (ha : a.Valid w) : Steady 0 w (castC a.ρ) :=
  ⟨vocal_cast ha.ρ_reg, fun u => ((PlaneTheory.bounds ha).ρ_unit u).exactPrice.ofK⟩

theorem phi_price (ha : a.Valid w) : Price (-w) a.Φ :=
  (PlaneTheory.bounds ha).Φ.price.mono (neg_nonpos.mpr ha.nonneg)

variable [ElemTheory]

theorem steady_seed (ha : a.Valid w) : Steady a.Φ w (seed a) := by
  have C := PlaneTheory.calculus ha
  have B := PlaneTheory.bounds ha
  have hp : UniformZ w (fun u => KC.phase (a.ψ u)) := by
    refine ⟨C.ψ_uniform.lifts.phase, ?_⟩
    intro x g h e
    refine (C.ψ_uniform.hol x h e).phase ?_
    intro t ht
    have e1 := e ht
    have e0 := e zero_mem_delta
    have hd : Price 0 (g t - g 0) := by
      rw [mem_disc] at e1 e0
      simpa using ((e1.sub e0).price.mono ha.nonneg)
    rw [show a.ψ (g t) - a.ψ (g 0) =
      (a.ψ (g t) - a.Φ * g t) - (a.ψ (g 0) - a.Φ * g 0) + a.Φ * (g t - g 0) by ring]
    exact ((B.ψ _).price.sub (B.ψ _).price).add ((B.Φ.price.mul hd).mono (by rw [zero_add]))
  have hu : Steady a.Φ w (fun u => KC.phase (a.ψ u)) := by
    refine ⟨⟨⟨.of_uniform hp, fun u i hi => ?_⟩, hp⟩, fun _ => .phase _⟩
    rw [mul_comm _ i, C.ψ_quasi _ _ hi, KC.wave, ← KC.phase_add]
    congr 1
    ring
  simpa only [seed, zero_add] using (steady_ρ ha).mul hu

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem seed_homogeneous (ha : a.Valid w) : osc a (seed a) = 0 := by
  let r := castC a.ρ
  let v := fun u => difZ a.ρ u 1
  let e := fun u => KC.phase (a.ψ u)
  have nr : ∀ u, r u ≠ 0 := (steady_ρ ha).ne
  have C := PlaneTheory.calculus ha
  have hr (u) : HasDifZ r u 1 (castC v u) := cast_has ha.ρ_reg.uniform u
  have he (u) : HasDifZ e u 1 (e u * KC.I * (1 / (r u)^2)) := by
    have h := ((C.ψ_uniform.holAt u).hasDifZ 1).phase
    rw [C.ψ_dif, KC.ofK_div, KC.ofK_one, KC.ofK_pow] at h
    exact h
  have h1 : du (seed a) = fun u => e u * (castC v u + KC.I * (r u)⁻¹) := by
    funext u
    refine ((hr u).mul (he u)).difZ.trans ?_
    field_simp
  funext u
  have h2 := ((he u).mul ((cast_has (ha.ρ_reg.uniform.difZ_dir 1) u).add
    ((HasDifZ.const KC.I).mul ((hr u).inv (nr u))))).difZ
  have h3 : KC.ofK (difZ v u 1) = 1 / r u ^ 3 - castC a.k u * r u := by
    rw [show difZ v u 1 = _ from eq_sub_of_add_eq (ha.width u)]
    rw [KC.ofK_sub, KC.ofK_div, KC.ofK_one, KC.ofK_pow, KC.ofK_mul]; rfl
  change difZ (du (seed a)) u 1 + castC a.k u * (r u * e u) = 0
  rw [h1,h2,h3]
  linear_combination e u / r u ^ 3 * KC.I_sq

/-- Factorization of the oscillator by the nowhere-zero homogeneous mode. -/
theorem factor (ha : a.Valid w) (hf : Vocal m w f) (g : K → KC) :
    osc a (seed a * f) = g ↔
      du (seed a * (seed a * du f)) = seed a * g := by
  let e := seed a
  have he := steady_seed ha
  have mul₁ {b c : K} {h k : K → KC} (hh : Vocal b w h) (hk : Vocal c w k) :
      du (h*k) = du h * k + h * du k := funext fun u => ((hh.has u).mul (hk.has u)).difZ
  have h := he.toVocal
  have h1 : e * osc a (e * f) = du (e * (e * du f)) := by
    rw [osc, mul₁ h hf, show du (du e * f + e * du f) = du (du e * f) + du (e * du f) from
      funext fun u => (((h.du.mul hf).has u).add ((h.mul hf.du).has u)).difZ,
      mul₁ h.du hf, mul₁ h (h.mul hf.du), mul₁ h hf.du]
    have hz : du (du e) + castC a.k * e = 0 := seed_homogeneous ha
    linear_combination e * f * hz
  rw [← h1]
  exact ⟨congrArg _, fun h' => (he.cancel' _).symm.trans
    ((congrArg _ h').trans (he.cancel' _))⟩

/-- Nonresonance at both Floquet shifts. -/
structure Opens (a : Plane) (m : K) (d : ℝ) : Prop where
  plus : Gap False (a.Φ + m) d
  minus : Gap False (-a.Φ + m) d

variable {d : ℝ}

theorem as_pair (ha : a.Valid w) (hf : Vocal m w f) :
    ∃ n l : K → KC,
      Vocal (-a.Φ + m) w n ∧ Vocal (a.Φ + m) w l ∧
      du l = seed a * osc a f ∧
      du n = (seed a)⁻¹ * ((seed a)⁻¹ * l) ∧
      seed a * n = f := by
  have hs := steady_seed ha
  have hn := hs.inv.toVocal.mul hf
  refine ⟨_, _, hn, ?_, (factor ha hn _).mp (by rw [hs.cancel]), ?_, hs.cancel _⟩
  · apply hs.toVocal.mul
    simpa only [add_neg_cancel_left] using hs.toVocal.mul hn.du
  · rw [hs.cancel', hs.cancel']

variable [IntegrationTheory] [RoundKit]

theorem Opens.tall (H : Opens a m d) (ha : a.Valid w) (hf : Vocal m w f)
    (hb : a.Valid r) (hm : Price (-r) m)
    (ht : Tall m r (osc a f)) :
    Tall m r f := by
  obtain ⟨_,_,hn,hl,e,e',e''⟩ := as_pair ha hf
  have s := steady_seed hb
  have ht1 := H.plus.tall hl.round hb.nonneg ((phi_price hb).add hm)
    (e.symm ▸ tall_mul ht s.toVocal) False.elim
  have ht2 := tall_mul ht1 s.inv.toVocal
  rw [neg_add_cancel_left] at ht2
  have ht3 := H.minus.tall hn.round hb.nonneg ((phi_price hb).neg.add hm)
    (e'.symm ▸ tall_mul ht2 s.inv.toVocal) False.elim
  simpa only [add_neg_cancel_left, e''] using tall_mul ht3 s.toVocal

variable [GenericTheory]

theorem Opens.price (H : Opens a m d) (ha : a.Valid w) (hf : Vocal m w f)
    (hm : Price (-w) m) (ht : Price p (osc a f)) :
    Price (p-2*(d+w)) f := by
  obtain ⟨_,_,hn,hl,e,e',e''⟩ := as_pair ha hf
  have s := steady_seed ha
  have ht1 := H.plus.price ha.nonneg ((phi_price ha).add hm) hl hl.du.lifts
    (e.symm ▸ s.cost ht) False.elim
  have ht3 := H.minus.price ha.nonneg ((phi_price ha).neg.add hm) hn hn.du.lifts
    (e'.symm ▸ s.inv.cost (s.inv.cost ht1)) False.elim
  rw [← e'']
  exact (s.cost ht3).mono (by linarith)

theorem Opens.solve (H : Opens a m d) (ha : a.Valid w) (hf : Vocal m w f)
    (hm : Price (-w) m) :
    ∃ g, Vocal m w g ∧ osc a g = f := by
  have s := steady_seed ha
  obtain ⟨l,hl,el,_⟩ := H.plus.primitive ha.nonneg ((phi_price ha).add hm)
    (s.toVocal.mul hf) 0 False.elim
  have ht := s.inv.toVocal.mul hl
  rw [neg_add_cancel_left] at ht
  obtain ⟨n,hn,en,_⟩ := H.minus.primitive ha.nonneg ((phi_price ha).neg.add hm)
    (s.inv.toVocal.mul ht) 0 False.elim
  refine ⟨seed a * n, ?_, (factor ha hn f).mpr ?_⟩
  · simpa only [add_neg_cancel_left] using s.toVocal.mul hn
  · rw [en, s.cancel, s.cancel, el]

end

/-! ## Filling a hole

An exceptional zero key is replaced using a constraint on one
coefficient after multiplication by a weight. This is used twice:

* to match `sY`: weight is the inverse of `A²`, constraint is on
  key zero of a derivative;
* to match the pivot: weight is the derivative of `A²`, constraint
  is directly on the pivot.
-/

/-- Shift an exceptional constant coefficient. -/
def hum (m : K) (c : KC) := c • solo m 0

theorem hum_apply (m : K) (c : KC) (u : K) :
    hum m c u = c * KC.phase (m*u) := by
  simp [hum, solo, harmonic]

theorem hum_zero (m : K) : hum m 0 = 0 := zero_smul ..

theorem hum_vocal [ElemTheory] (hm : Price (-w) m) (c : KC) : Vocal m w (hum m c) :=
  Vocal.smul ⟨round_solo .., uniform_solo hm (by rw [Zed.val_zero]; exact .zero)⟩ c

theorem price_hum (m : K) {c : KC} (h : Price p c) : Price p (hum m c) :=
  fun u => (h.mul (price_solo m 0 u)).mono (by rw [add_zero])

theorem du_hum [ElemTheory] (m : K) (c : KC) :
    du (hum m c) = hum m (sym m 0 * c) := by
  funext u
  rw [hum_apply, du, show hum m c = _ from funext (hum_apply m c),
      ((HasDifZ.const _).mul ((HasDifZ.const _).mul HasDifZ.id).phase).difZ]
  simp only [zero_mul, zero_add, mul_one, sym, Zed.val_zero, add_zero]
  ring

theorem coeff_mul_hum (m) (k) (b : K → KC) (c) :
    coeff m (b * hum m c) k = c * coeff 0 b k := by
  rw [coeff, coeff, ← mean_cmul]
  refine mean_congr fun u => ?_
  rw [KC.smul_def, KC.smul_def, Pi.mul_apply, hum_apply, neg_mul, KC.phase_neg,
      neg_zero, zero_mul, KC.phase_zero]
  have := KC.phase_ne_zero (m*u)
  field_simp

def Except (dc : Prop) (m : K) (f g : K → KC) :=
  ∀ k : Zed, ¬ (dc ∧ k = 0) → coeff m f k = coeff m g k

section
variable [RoundKit]
variable {dc : Prop} {k : Zed}

theorem coeff_hum (m : K) (c : KC) (k) :
    coeff m (hum m c) k = if k = 0 then c else 0 := by
  rw [hum, coeff_smul, Pi.smul_apply, (RoundKit.solo m 0).coeff]
  by_cases h : k = 0 <;> simp [h, Ne.symm]

theorem except_shift (dc : Prop) (m : K) (g) (c) (h : ¬ dc → c = 0) :
    Except dc m (g + hum m c) g := by
  intro k hk
  rw [coeff_add, Pi.add_apply, coeff_hum]
  split
  · next he => rw [h (fun hd => hk ⟨hd, he⟩), add_zero]
  · rw [add_zero]

theorem Except.unwrap (h : Except dc m f g)
    (hf : Round m f) (hg : Round m g) :
    ∃ c, (¬ dc → c = 0) ∧ f = g + hum m c := by
  let c := coeff m f 0 - coeff m g 0
  refine ⟨c, fun hn => sub_eq_zero.mpr (h 0 (fun a => hn a.1)), ?_⟩
  apply (RoundKit.coeff hf).play.symm.trans
  refine Eq.trans ?_ (RoundKit.coeff (hg.add ((RoundKit.solo m 0).round.smul c))).play
  apply congrArg
  funext k
  change _ = coeff m (g + hum m c) k
  rw [coeff_add, Pi.add_apply, coeff_hum]
  split
  · next he => rw [he, add_comm, sub_add_cancel]
  · next he => exact (h k (fun a => he a.2)).trans (add_zero _).symm

/-- A test functional detects the missing coefficient with no price loss. -/
structure Ear (k : Zed) (w : ℝ) (b : K → KC) : Prop where
  low : Low 0 (coeff 0 b k)
  key : Price (-w) k.val
  vocal : Vocal 0 w b
  price : Price 0 b

theorem fill [ElemTheory] (dc : Prop) (hg : Vocal m w g) (hm : Price (-w) m)
    {b : K → KC} (hb : Ear k w b) (z : KC) :
    ∃ f, Vocal m w f ∧ Except dc m f g ∧ (dc → coeff m (b*f) k = z) := by
  classical
  let c := if dc then (z - coeff m (b*g) k) / coeff 0 b k else 0
  refine ⟨_, hg.add (hum_vocal hm c), except_shift _ _ _ _ (fun h => ite_eq_right h), fun hd => ?_⟩
  rw [mul_add, coeff_add, Pi.add_apply, coeff_mul_hum]
  simp only [c, ite_eq_left hd, div_mul_cancel₀ _ hb.low.ne_zero]
  rw [add_comm, sub_add_cancel]

theorem Except.price [GenericTheory] [IntegrationTheory]
    (h : Except dc m f g) (hf : Round m f) (hg : Round m g)
    {b : K → KC} (hb : Ear k w b)
    (hz : dc → Price p (coeff m (b*f) k)) (hp : Price p g) :
    Price p f := by
  obtain ⟨c,hc,rfl⟩ := h.unwrap hf hg
  apply hp.add
  apply price_hum
  by_cases hd : dc
  swap
  · rw [hc hd]; exact .zero
  have p1 := hz hd
  rw [mul_add, coeff_add, Pi.add_apply, coeff_mul_hum] at p1
  have p2 : Price p (coeff m (b*g) k) :=
    price_coeff _ (hb.vocal.lifts.mul hg.reg.lifts)
      (fun u => left_small (hb.price u) (hp u)) k
  simpa only [add_sub_cancel_left, mul_div_cancel_right₀ _ hb.low.ne_zero, sub_zero] using
    (p1.sub p2).div hb.low

theorem Except.tall [ElemTheory] (h : Except dc m f g) (hf : Round m f) (hg : Round m g)
    (hm : Price (-r) m) {b : K → KC} (hb : Ear k r b)
    (hz : dc → coeff m (b*f) k = 0) (ht : Tall m r g) :
    Tall m r f := by
  obtain ⟨c,hc,rfl⟩ := h.unwrap hf hg
  suffices c = 0 by rwa [this, hum_zero, add_zero]
  by_cases hd : dc
  swap
  · exact hc hd
  have ht' : Tall m r (b*g) := by simpa only [zero_add] using tall_mul ht hb.vocal
  have h' := hz hd
  rw [mul_add, coeff_add, Pi.add_apply, coeff_mul_hum, ht'.coeff_zero hm hb.key, zero_add] at h'
  exact (mul_eq_zero.mp h').resolve_right hb.low.ne_zero

end

theorem except_iff_scan {dc : Prop} :
    Except dc m f g ↔
      ∀ k : Zed, ¬ (dc ∧ k = 0) → scan m f k = scan m g k := by
  constructor
  · intro e k h
    apply scan_at
    · rw [e k h, coeff_eq]
    · rw [e _ (by simpa using h), coeff_eq]
  · intro e k h
    rw [coeff_eq, coeff_eq, e k h, e (-k) (by simpa using h)]

/-! ### Angular component -/

section
variable [ArcTheory] [ElemTheory] [IntegrationTheory] {d : ℝ} {dc : Prop} {k : Zed}

theorem Gap.except_du (H : Gap dc m d) (hf : Round m f) (hg : Round m g) :
    Except dc m (du f) (du g) ↔ Except dc m f g := by
  rw [except_iff_scan, except_iff_scan]
  apply forall₂_congr
  intro k hk
  rw [scan_du hf, scan_du hg, mul_right_inj' (H.bound k hk).ne_zero]

variable [RoundKit] [TransferTheory] [FilterTheory] [GenericTheory]
variable {b : K → KC}

/-- Solve for the angular component with the circuit mean replaced
by a pivot. When a key is replaced, `g` has zero coefficient at
the discarded key. -/
theorem Gap.angular (H : Gap dc m d) (hw : 0 ≤ w) (hm : Price (-w) m)
    (hg : Vocal m w g) (hz : dc → coeff m g 0 = 0) (hb : Ear k w b) (z) :
    ∃ f, Vocal m w f ∧ Except dc m (du f) g ∧ (dc → coeff m (b*f) k = z) := by
  obtain ⟨p,hp,rfl,_⟩ := H.primitive hw hm hg 0 (fun hd => by rw [hz hd, mul_zero])
  obtain ⟨f,hf,e,e'⟩ := fill dc hp hm hb z
  exact ⟨_, hf, (H.except_du hf.round hp.round).mpr e, e'⟩

theorem Gap.angular_price (H : Gap dc m d) (hw : 0 ≤ w) (hm : Price (-w) m)
    (hg : Vocal m w g) (hz : dc → coeff m g 0 = 0) (hf : Round m f)
    (h : Except dc m (du f) g)
    (hb : Ear k w b)
    (he : dc → Price (p-d-w) (coeff m (b*f) k)) (hp : Price p g) :
    Price (p-d-w) f := by
  obtain ⟨q,hq,rfl,hz'⟩ := H.primitive hw hm hg 0 (fun hd => by rw [hz hd, mul_zero])
  rw [H.except_du hf hq.round] at h
  refine h.price hf hq.round hb he (H.price hw hm hq hg.lifts hp fun hd => ?_)
  rw [hz' hd]
  exact .zero

theorem Gap.angular_tall (H : Gap dc m d) (hw : 0 ≤ w) (hm : Price (-w) m)
    (hg : Vocal m w g) (hz : dc → coeff m g 0 = 0) (hf : Round m f)
    (h : Except dc m (du f) g) (hr : 0 ≤ r) (hm' : Price (-r) m)
    (hb : Ear k r b)
    (he : dc → coeff m (b*f) k = 0) (ht : Tall m r g) :
    Tall m r f := by
  obtain ⟨q,hq,rfl,hz'⟩ := H.primitive hw hm hg 0 (fun hd => by rw [hz hd, mul_zero])
  rw [H.except_du hf hq.round] at h
  exact h.tall hf hq.round hm' hb he (H.tall hq.round hr hm' ht hz')

end

/-! ### Toric components -/

/-- Toric displacement price. In the purely slow case we allow a
huge toric coefficient at key zero when solving for *all* the toric
rows. This coefficient is affordable when differentiated. -/
def Loaded (allowance : Prop) (m : K) (p : ℝ) (f : K → KC) :=
  ∃ c : KC, (¬ allowance → c = 0) ∧
    Price p (f - hum m c) ∧ Price p (KC.ofK m * c)

theorem Loaded.mono {a} (h : Loaded a m p f) (e : r ≤ p) : Loaded a m r f :=
  let ⟨_,hz,hp,hc⟩ := h
  ⟨_,hz,hp.mono e,hc.mono e⟩

theorem loaded (a : Prop) (m : K) (hf : Price p f) : Loaded a m p f :=
  ⟨0,fun _ => rfl, by rwa [hum_zero, sub_zero], by rw [mul_zero]; exact .zero⟩

theorem Loaded.plain {a} (h : Loaded a m p f) (hn : ¬ a) : Price p f := by
  obtain ⟨c,hz,hp,_⟩ := h
  rwa [hz hn, hum_zero, sub_zero] at hp

theorem Loaded.weaken {a} (h : Loaded a m p f) (hr : 0 ≤ r) (hl : a → Low r m) :
    Price (p-r) f := by
  obtain ⟨c,hz,hp,hc⟩ := h
  rw [← sub_add_cancel f (hum m c)]
  refine (hp.mono (sub_le_self _ hr)).add (price_hum _ ?_)
  by_cases ha : a
  · simpa only [mul_div_cancel_left₀ _ (hl ha).ofK.ne_zero] using hc.div (hl ha).ofK
  · rw [hz ha]; exact .zero

section

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [RoundKit]

variable {d : ℝ} {dc drop : Prop} {b : K → KC}

omit [ArcTheory] [ElemTheory] [IntegrationTheory] [RoundKit] in
theorem sym_dc_ne (h : m ≠ 0) : sym m 0 ≠ 0 := by
  rw [sym, Zed.val_zero, add_zero]
  exact mul_ne_zero KC.I_ne_zero (by simpa using h)

theorem Gap.toric_tall (H : Gap dc m d) (hs : dc → ¬ drop → m ≠ 0)
    (hr : 0 ≤ r) (hm : Price (-r) m)
    (hb : Ear 0 r b) (htb : Steady 0 r b)
    (hf : Round m f) (hz : drop → coeff m f 0 = 0)
    (hl : Round m (b⁻¹ * du f)) (hg : Round m g)
    (he : Except drop m (b⁻¹ * du f) g)
    (ht : Tall m r g) :
    Tall m r f := by
  have h := he.tall hl hg hm hb (fun hd => by
    rw [htb.cancel, coeff_du_dc hf, hz hd, mul_zero]) ht
  have h' := tall_mul h hb.vocal
  rw [zero_add, htb.cancel] at h'
  refine H.tall hf hr hm h' fun hd => ?_
  by_cases ha : drop
  · exact hz ha
  · have hh := h'.coeff_zero hm (k := 0) (by rw [Zed.val_zero]; exact .zero)
    rw [coeff_du_dc hf] at hh
    exact (mul_eq_zero.mp hh).resolve_left (sym_dc_ne (hs hd ha))

variable [TransferTheory] [FilterTheory] [GenericTheory]

/-- Prescribe the weighted derivative of a toric displacement,
except for the key-zero coefficient if dropped. With drop, normalize
the solution at key zero as well. Here `b` is the reciprocal
of the weight. -/
theorem Gap.toric (H : Gap dc m d) (hd : drop → dc) (hs : dc → ¬ drop → m ≠ 0)
    (hw : 0 ≤ w) (hm : Price (-w) m)
    (hb : Ear 0 w b) (htb : Steady 0 w b)
    (hg : Vocal m w g) :
    ∃ f, Vocal m w f ∧ (drop → coeff m f 0 = 0) ∧ Except drop m (b⁻¹ * du f) g := by
  obtain ⟨k,hk,e,ez⟩ := fill drop hg hm hb 0
  let c := coeff m (b*k) 0 / sym m 0
  have hc (hl : drop) : c = 0 := by simp only [c, ez hl, zero_div]
  have hz (hl : dc) : coeff m (b*k) 0 = sym m 0 * c := by
    by_cases ha : drop
    · rw [hc ha, mul_zero, ez ha]
    · exact (mul_div_cancel₀ _ (sym_dc_ne (hs hl ha))).symm
  obtain ⟨f,hf,hg,hc'⟩ := H.primitive hw hm (hk.left hb.vocal) c hz
  exact ⟨_, hf, fun hl => (hc' (hd hl)).trans (hc hl), by rwa [hg, htb.cancel']⟩

theorem Gap.toric_price (H : Gap dc m d) (hd : 0 ≤ d)
    (hw : 0 ≤ w) (hm : Price (-w) m)
    (hb : Ear 0 w b) (htb : Steady 0 w b)
    (hf : Vocal m w f) (hz : drop → coeff m f 0 = 0) (hg : Round m g)
    (he : Except drop m (b⁻¹ * du f) g) (hp : Price p g) :
    Loaded (dc ∧ ¬ drop) m (p-d-w) f := by
  have hl := htb.inv.toVocal
  rw [neg_zero] at hl
  have hpd : Price p (du f) := by
    rw [← htb.cancel (du f)]
    exact htb.cost (he.price (hf.du.left hl).round hg hb (fun hd => by
      rw [htb.cancel, coeff_du_dc hf.round, hz hd, mul_zero]; exact .zero) hp)
  by_cases ha : dc
  swap
  · exact loaded _ _ (H.price hw hm hf hf.du.lifts hpd fun h => (ha h).elim)
  let c := coeff m f 0
  have hpc : Price p (sym m 0 * c) := by
    unfold c
    rw [← coeff_du_dc hf.round]
    exact price_coeff _ hf.du.lifts hpd 0
  have hu := hum_vocal hm c
  have ht := hf.sub hu
  refine ⟨c, fun h => hz (of_not_not fun hn => h ⟨ha,hn⟩), H.price hw hm ht ht.du.lifts ?_ ?_, ?_⟩
  · have ed : du (f - hum m c) = du f - du (hum m c) :=
      funext fun u => ((hf.has u).sub (hu.has u)).difZ
    rw [ed, du_hum]
    exact hpd.sub (price_hum _ hpc)
  · intro _
    rw [coeff_sub, Pi.sub_apply, coeff_hum, ite_eq_left rfl, show coeff m f 0 = c from rfl, sub_self]
    exact .zero
  · rw [sym, Zed.val_zero, add_zero, mul_assoc] at hpc
    have h := hpc.div ExactPrice.I.low
    rw [mul_div_cancel_left₀ _ KC.I_ne_zero] at h
    exact h.mono (by linarith)

end

/-! ## Station weights -/

theorem coeff_cast (b : K → K) (k : Zed) :
    coeff 0 (castC b) k = KC.ofK (mean fun u => b u * harmonic k u) := by
  simp only [coeff, castC, neg_zero, zero_mul, KC.phase_zero, one_mul, KC.smul_def,
    mean, coe_integralZ, KC.ofK_mul]
  exact integralZ_congr (fun _ _ => mul_comm ..)

theorem low_mean [IntegrationTheory] {b : K → K} (hb : Lifts b)
    (hl : ∀ u, Low 0 (b u)) (hp : ∀ u, 0 ≤ b u) :
    Low 0 (mean b) := by
  intro h
  have ht (u) : 0 < b u - mean b := by
    apply sub_pos.mpr
    exact lt_of_le_of_lt (le_abs_self _) (by simpa only [abs_of_nonneg (hp u)] using h.abs_lt (hl u))
  have hpos : 0 < mean (fun u => b u - mean b) := by
    have hz : (0 : K) ∈ unitZ.set := by rw [unitZ_set_k]; exact ⟨le_rfl,zero_le_one⟩
    exact unitZ_pos ((((LiftsOn.const _).mul .id).post hb).sub (.const _))
      (fun _ _ => (ht _).le) hz (ht _)
  rw [mean_sub, mean_const, sub_self] at hpos
  exact (lt_irrefl _ hpos)

def sqA (a : Plane) := fun u => a.A u ^ 2

def rise (a : Plane) := du (castC (sqA a))

theorem steady_two (w : ℝ) : Steady 0 w (fun _ => 2) :=
  ⟨Vocal.zero_iff.mpr ⟨.const _, fun _ _ _ => rfl⟩, fun _ => exact_two_c⟩

theorem Steady.inv_zero [ArcTheory] (hf : Steady 0 w f) : Steady 0 w f⁻¹ := neg_zero (G := K) ▸ hf.inv

theorem ear_half [ArcTheory] (w : ℝ) : Ear 0 w ((fun _ => 2) : K → KC)⁻¹ :=
  let h := (steady_two w).inv_zero
  ⟨by
    simp only [coeff, harmonic, Zed.val_zero, ↓reduceIte, neg_zero, zero_mul, KC.phase_zero,
      one_mul, one_smul, Pi.inv_apply, mean_const]
    exact (h.exactPrice 0).low,
    by rw [Zed.val_zero]; exact .zero, h.toVocal, h.price⟩

section

variable {a : Plane}

theorem cast_sqA : castC (sqA a) = castC a.A * castC a.A :=
  funext fun _ => by rw [Pi.mul_apply, castC, sqA, sq, KC.ofK_mul, castC]

theorem uniform_sqA (ha : a.Valid w) : UniformZ w (sqA a) := by
  unfold sqA
  simp only [sq]
  exact ha.A_reg.uniform.mul' ha.A_reg.uniform

variable [PlaneTheory]

theorem steady_sqA (ha : a.Valid w) : Steady 0 w (castC (sqA a)) := by
  simpa only [cast_sqA, add_zero] using (steady_A ha).mul (steady_A ha)

variable [ArcTheory] [IntegrationTheory]

theorem ear_sqA (ha : a.Valid w) : Ear 0 w (castC (sqA a))⁻¹ := by
  have h := (steady_sqA ha).inv_zero
  refine ⟨?_, by rw [Zed.val_zero]; exact .zero, h.toVocal, h.price⟩
  have he (u) : ExactPrice 0 (sqA a u) := by
    simpa only [mul_zero, sqA] using ((PlaneTheory.bounds ha).A_unit u).exactPrice.pow 2
  rw [show (castC (sqA a))⁻¹ = castC ((sqA a)⁻¹) from funext fun _ => (KC.ofK_inv _).symm]
  simp only [coeff_cast, harmonic, Zed.val_zero, ↓reduceIte, mul_one, Pi.inv_apply]
  exact (low_mean ((uniform_sqA ha).inv he).lifts
    (fun u => by simpa only [neg_zero] using (he u).inv.low)
    (fun _ => inv_nonneg.mpr (sq_nonneg _))).ofK

end

section
variable [IntegrationTheory]

theorem mean_unit_of_integral {f : K → K} (hf : Lifts f)
    (h : ExactPrice 0 (integralZ (boxZ 0 (2*K.pi)) f)) :
    ExactPrice 0 (mean f) := by
  let t := 2 * K.pi
  have ht : ExactPrice 0 t := by
    simpa only [t, zero_add] using exact_two.mul ExactPrice.pi_const
  have he (x : K) : Cart.boxMap 0 t x = t*x := by
    have he : Cart.boxMap 0 t x = 0 + (t-0)*x := Cart.coord_boxMap 0 t x ()
    simpa using he
  have h' : integralZ (boxZ 0 t) f = mean f * t := by
    rw [boxZ_eq_unitZ (hf.mono (Set.subset_univ _)), Cart.content_k, sub_zero,
        smul_eq_mul, mul_comm]
    simp only [he]; rfl
  have d := h.div ht
  rw [h', mul_div_cancel_right₀ _ ht.ne_zero, sub_zero] at d
  exact d

variable [Request] [Design] [Forecast] {s : Stage}
variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem ear_rise (ha : s.toPlane.Valid w) : Ear (pivot s) w (rise s.toPlane) := by
  let a := s.toPlane
  let q := sqA a
  let f := fun u => difZ q u 1
  have hf := uniform_sqA ha
  have B := PlaneTheory.bounds ha
  have piv : (pivot s).val < 0 ∧ Price 0 (pivot s).val ∧
      ExactPrice 0 (mean fun u => f u * harmonic (pivot s) u) := by
    refine Classical.epsilon_spec (p := fun k : Zed =>
      k.val < 0 ∧ Price 0 k.val ∧ ExactPrice 0 (mean fun u => f u * harmonic k u)) ?_
    obtain ⟨n,hn,hh⟩ := B.pivot
    let k : Zed := ⟨-(n:K), (IntK.natCast _).neg⟩
    have hk : k.val < 0 := neg_lt_zero.mpr (by exact_mod_cast hn)
    refine ⟨k, hk, (Price.natCast n).neg, ?_⟩
    have he : mean (fun u => f u * harmonic k u) =
        K.sqrt 2 * mean (fun u => f u * K.sin (n*u)) := by
      rw [← smul_eq_mul, ← mean_smul]
      refine mean_congr fun u => ?_
      rw [harmonic, ite_eq_right hk.ne, ite_eq_left hk, smul_eq_mul, mul_left_comm,
          show -k.val = n from neg_neg _]
    have hs := exact_two.sqrt (by norm_num)
    rw [zero_div] at hs
    rw [he, ← zero_add (0:ℝ)]
    exact hs.mul (mean_unit_of_integral
      ((hf.difZ_dir 1).lifts.mul ((LiftsOn.const _).mul .id).sin) hh.exactPrice)
  have e : rise a = castC f := funext fun u => (cast_has hf u).difZ
  refine ⟨?_, piv.2.1.mono (neg_nonpos.mpr ha.nonneg), (steady_sqA ha).toVocal.du, fun u => ?_⟩
  · rw [e, coeff_cast]
    exact piv.2.2.low.ofK
  · rw [e, castC]
    apply Price.ofK
    unfold f q sqA
    rw [(((ha.A_reg.holAt u).hasDifZ 1).pow _).difZ, show 2-1 = 1 from rfl, pow_one]
    simpa only [add_zero] using ((Price.natCast 2).mul (B.A.value u).price).mul (B.A.dif u).price

end

end

/-!
# Pinning at the plane: operator on the circuit

The triangular system.

* Displacements are encoded here by `Song` (a four-component function
  on the circuit).
* Constraints on their canonical data are the pins. Here we put
  forward slightly generalized pins (`Seat`).
* `Dispatch`: formulas for the relevant measured slots, before
  masking by the pins. These slots in the *actual* canonical data
  at the plane are identified with these formulas in another file.
* `Traffic`: circuit equations for matching the masked ribbon.
  With normalization against toric means when indicated, there is
  existence, a price estimate (giving uniqueness) and high frequency
  preservation.
-/

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom]

variable {Z Z' : Song} {v : Ribbon} {m : K} {w r p : ℝ}

/-! ## Song book -/

def part (Z : Song) (j : Fin 4) (u : K) := Z u j

theorem part_add (Z Z' : Song) (j) : part (Z+Z') j = part Z j + part Z' j := rfl

theorem part_sub (Z Z' : Song) (j) : part (Z-Z') j = part Z j - part Z' j := rfl

theorem part_smul (c : KC) (Z : Song) (j) : part (c • Z) j = c • part Z j := rfl

/-- Vocal in each component. -/
def Voiced (m : K) (w : ℝ) (Z : Song) :=
  ∀ j, Vocal m w (part Z j)

namespace Voiced

theorem mono (h : Voiced m w Z) (e : w ≤ r) : Voiced m r Z :=
  fun j => (h j).mono e

theorem zero : Voiced m w 0 := fun _ => .zero

theorem add (h : Voiced m w Z) (h' : Voiced m w Z') : Voiced m w (Z+Z') :=
  fun j => (h j).add (h' j)

theorem sub (h : Voiced m w Z) (h' : Voiced m w Z') : Voiced m w (Z-Z') :=
  fun j => (h j).sub (h' j)

theorem smul (h : Voiced m w Z) (c : KC) : Voiced m w (c • Z) :=
  fun j => (h j).smul c

theorem uniform (h : Voiced m w Z) : UniformZ w Z :=
  .pi fun j => (h j).uniform

theorem head (h : Voiced m w Z) (u k : K) (hk : IntK k) :
    Z (u + 2 * K.pi * k) = KC.wave (m*k) • Z u :=
  funext fun j => (h j).round.twist _ _ hk

theorem make (hu : UniformZ w Z)
    (ht : ∀ u k, IntK k → Z (u+2*K.pi*k) = KC.wave (m*k) • Z u) :
    Voiced m w Z :=
  fun j => ⟨⟨.of_uniform (hu.apply j), fun u k hk => congrFun (ht u k hk) _⟩, hu.apply j⟩

end Voiced

def HighVoice (m : K) (w : ℝ) (Z : Song) :=
  ∀ j, Tall m w (part Z j)

theorem HighVoice.zero : HighVoice m w 0 := fun _ => .zero

theorem HighVoice.sub (h : HighVoice m w Z) (h' : HighVoice m w Z') :
    HighVoice m w (Z-Z') :=
  fun j => (h j).sub (h' j)

abbrev toric (j : Fin 4) := j = 0 ∨ j = 1

theorem price_part (hp : Price p Z) (j : Fin 4) : Price p (part Z j) :=
  fun u => hp u j

/-! ## Opening ribbon rows -/

def chant (m : K) (v : Ribbon) (a : Pair) (b : Bool) :=
  play m (fun k => v (k,a,b))

section

variable [RoundKit]

theorem coeff_chant (hv : Pad w v) (m : K) (a : Pair) (b : Bool) (k : Zed) :
    coeff m (chant m v a b) k = v (k,a,b) :=
  congrFun (RoundKit.play m (hv.bars a b)).coeff k

theorem round_chant (hv : Pad w v) (m : K) (a : Pair) (b : Bool) :
    Round m (chant m v a b) :=
  (RoundKit.play m (hv.bars a b)).round

theorem vocal_chant (hw : 0 ≤ w) (hv : Pad w v) (hm : Price (-w) m) (a : Pair) (b : Bool) :
    Vocal m w (chant m v a b) :=
  Vocal.play (hv.bars a b) hw hm

theorem tall_chant (hr : 0 ≤ r) (hv : Pad w v) (hm : Price (-r) m)
    (ht : Above r v) (a : Pair) (b : Bool) :
    Tall m r (chant m v a b) := by
  apply ((RoundKit.coeff (round_chant hv _ _ _)).tall_iff hr hm).mpr
  intro k hk
  rw [coeff_chant hv]
  exact ht _ hk

theorem price_chant (hw : 0 ≤ w) (hv : Pad w v) (m : K)
    (hp : Price p v) (a : Pair) (b : Bool) :
    Price (p-w) (chant m v a b) :=
  (RoundKit.play m (hv.bars a b)).price hw (fun _ => hp _)

theorem eq_chant_iff {f : K → KC} (hv : Pad w v) (hf : Round m f) (a : Pair) (b : Bool) :
    f = chant m v a b ↔ ∀ k, coeff m f k = v (k,a,b) := by
  constructor
  · rintro rfl
    exact coeff_chant hv _ _ _
  · intro e
    exact (RoundKit.coeff hf).play.symm.trans (congrArg _ (funext e))

end

/-! ## Enlarging pins -/

abbrev dc (i : Beat) := i.1 = 0

/-- We drop the toric means when DC; except, for `allMeans` (this
is a flag), when the second beat component says to restore them. -/
def dropMean (i : Beat) (allMeans : Prop) := dc i ∧ (allMeans → i.2 = 0)

theorem dropMean_neg (i : Beat) (M) : dropMean (-i) M = dropMean i M := by
  simp [dropMean, dc]

variable [Request] [Design] [Forecast] {s : Stage} {i : Beat} {M : Prop}

def Seat (s : Stage) (i : Beat) (allMeans : Prop) (a : Mark) :=
  if a.pol then a.pair = 2
  else
    (a.pair = 3 ∧ ¬ (dc i ∧ a.key = 0)) ∨
    ((a.pair = 4 ∨ a.pair = 5) ∧ ¬ (dropMean i allMeans ∧ a.key = 0)) ∨
    (a.pair = 0 ∧ dc i ∧ a.key = pivot s)

theorem seat_neg (s : Stage) (i : Beat) (M) : Seat s (-i) M = Seat s i M := by
  funext a
  simp [Seat, dropMean_neg, dc]

theorem seat_base (s : Stage) (h : M → i.2 = 0) :
    Seat s i M = Pin s i := by
  have e : dropMean i M ↔ dc i := ⟨And.left, fun hd => ⟨hd,h⟩⟩
  funext a
  rw [Seat, Pin, e]
  unfold dc
  split
  · rfl
  · exact propext (by simp only [not_and_or]; tauto)

section
variable {D R : Type} [Reps D R] {U : Set D} {j : D → Beat} {a : D → Mark}

omit [Request] [Design] [Forecast] in
theorem liftsOn_dropMean (M) (hj : LiftsOn j U) : LiftsOn (fun d => dropMean (j d) M) U :=
  (hj.fst.eq (.const _)).and ((LiftsOn.const M).imp (hj.snd.eq (.const _)))

theorem liftsOn_seat (s : Stage) (M) (hj : LiftsOn j U) (ha : LiftsOn a U) :
    LiftsOn (fun d => Seat s (j d) M (a d)) U := by
  have hp (k : Pair) := ha.snd.fst.eq (.const k)
  have hz := ha.fst.eq (.const 0)
  have hd := hj.fst.eq (.const 0)
  have ht := (liftsOn_dropMean M hj).and hz
  exact (ha.snd.snd.eq (.const _)).if_then_else (hp _) (((hp _).and (hd.and hz).not).or
    ((((hp _).or (hp _)).and ht.not).or ((hp _).and (hd.and (ha.fst.eq (.const _))))))

end

theorem lifts_seat (s : Stage) (i : Beat) (M) : Lifts (Seat s i M) :=
  liftsOn_seat _ _ (.const _) .id

def trim (s : Stage) (i : Beat) (M : Prop) := mask (Seat s i M)

structure Sheet (s : Stage) (i : Beat) (M : Prop) (w : ℝ) (v : Ribbon) : Prop where
  pad : Pad w v
  fixed : trim s i M v = v

theorem trim_eq_iff (hv : Sheet s i M w v) (d : Ribbon) :
    trim s i M d = v ↔
      (∀ k, d (k,2,true) = v (k,2,true)) ∧
      (∀ k, ¬ (dc i ∧ k = 0) → d (k,3,false) = v (k,3,false)) ∧
      (∀ k, ¬ (dropMean i M ∧ k = 0) → d (k,4,false) = v (k,4,false)) ∧
      (∀ k, ¬ (dropMean i M ∧ k = 0) → d (k,5,false) = v (k,5,false)) ∧
      (dc i → d (pivot s,0,false) = v (pivot s,0,false)) := by
  constructor
  · rintro rfl
    refine ⟨fun _ => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun hd => ?_⟩
    all_goals symm; apply mask_pos
    · rfl
    · exact .inl ⟨rfl,hk⟩
    · exact .inr (.inl ⟨.inl rfl,hk⟩)
    · exact .inr (.inl ⟨.inr rfl,hk⟩)
    · exact .inr (.inr ⟨rfl,hd,rfl⟩)
  · rintro ⟨a,b,c,e,f⟩
    funext m
    by_cases hm : Seat s i M m
    swap
    · rw [trim, mask_neg_hit hm, mask_eq_iff.mp hv.fixed m hm]
    rw [trim, mask_pos hm]
    rcases m with ⟨k,j,_|_⟩
    · simp only [Seat, Mark.key, Mark.pair, Mark.pol, Bool.false_eq_true, ↓reduceIte] at hm
      rcases hm with ⟨rfl,h⟩|(⟨rfl|rfl,h⟩|⟨rfl,h,rfl⟩)
      · exact b _ h
      · exact c _ h
      · exact e _ h
      · exact f h
    · change j = 2 at hm
      subst j
      exact a k

namespace Sheet

theorem trim (s : Stage) (i : Beat) (M : Prop) (h : Pad w v) :
    Sheet s i M w (trim s i M v) :=
  ⟨h.mask (lifts_seat ..), mask_eq_iff.mpr (fun _ => mask_neg_hit)⟩

theorem mono (hv : Sheet s i M w v) (e : w ≤ r) : Sheet s i M r v :=
  ⟨hv.pad.mono e,hv.fixed⟩

theorem zero : Sheet s i M w 0 :=
  ⟨.zero,mask_zero _⟩

theorem sub {v'} (hv : Sheet s i M w v) (hv' : Sheet s i M w v') :
    Sheet s i M w (v-v') :=
  ⟨hv.pad.sub hv'.pad,(mask_sub ..).trans (congrArg₂ _ hv.fixed hv'.fixed)⟩

theorem dc_zero (hv : Sheet s i M w v) (h : dc i) : v (0,3,false) = 0 :=
  mask_eq_iff.mp hv.fixed _ (by simp [Seat, Mark.key, Mark.pol, Mark.pair, h])

end Sheet

/-! ## Displacements -/

/-- Normalized displacement songs. -/
structure Score (s : Stage) (i : Beat) (M : Prop) (w : ℝ) (Z : Song) : Prop where
  voice : Voiced (twist s i) w Z
  normalized : dropMean i M → ∀ j, toric j → coeff (twist s i) (part Z j) 0 = 0

theorem Score.zero : Score s i M w 0 :=
  ⟨.zero, fun _ _ _ => congrFun (coeff_zero _) 0⟩

theorem Score.mono (h : Score s i M w Z) (e : w ≤ r) : Score s i M r Z :=
  ⟨h.voice.mono e, h.normalized⟩

theorem Score.sub (h : Score s i M w Z) (h' : Score s i M w Z') :
    Score s i M w (Z-Z') :=
  ⟨h.voice.sub h'.voice, fun hd j hj => by
    rw [part_sub, coeff_sub, Pi.sub_apply, h.normalized hd j hj, h'.normalized hd j hj, sub_self]⟩

theorem Score.add (h : Score s i M w Z) (h' : Score s i M w Z') :
    Score s i M w (Z+Z') :=
  ⟨h.voice.add h'.voice, fun hd j hj => by
    rw [part_add, coeff_add, Pi.add_apply, h.normalized hd j hj, h'.normalized hd j hj, add_zero]⟩

theorem Score.smul (h : Score s i M w Z) (c : KC) : Score s i M w (c • Z) :=
  ⟨h.voice.smul c, fun hd j hj => by
    rw [part_smul, coeff_smul, Pi.smul_apply, h.normalized hd j hj, smul_zero]⟩

/-- Price including huge allowance on toric displacements. -/
def Volume (s : Stage) (i : Beat) (M : Prop) (p : ℝ) (Z : Song) :=
  ∀ j, Loaded ((dc i ∧ ¬ dropMean i M) ∧ toric j) (twist s i) p (part Z j)

omit [Request] [Design] [Forecast] in
theorem restored (hd : dc i) (h : ¬ dropMean i M) : i ≠ 0 :=
  fun e => h ⟨hd,fun _ => congrArg Prod.snd e⟩

theorem Volume.price (hs : s.Valid) (hi : Tick s i) (h : Volume s i M p Z) :
    Price (p-huge s) Z :=
  fun u j => (h j).weaken (by xpay s.weight_pos [])
    (fun a => low_slow hs hi a.1.1 (restored a.1.1 a.1.2)) u

theorem Volume.plain (h : Volume s i False p Z) : Price p Z :=
  fun u j => (h j).plain (fun a => a.1.2 ⟨a.1.1,False.elim⟩) u

theorem Volume.mono (h : Volume s i M p Z) (e : r ≤ p) : Volume s i M r Z :=
  fun j => (h j).mono e

/-! ## Circuit equations -/

def two : K → KC := fun _ => 2
def headWeight (s : Stage) := -two * castC s.A

section
variable (s : Stage) (i : Beat)

local notation "m" => twist s i
local notation "a₀" => s.toPlane

/-- Dispatch formulas from the canonical calculation. No equation
or pin normalization assumed on the displacement. -/
structure Dispatch (Z : Song) (d : Ribbon) : Prop where
  momentum (k) : d (k,2,true) =
    coeff m (headWeight s * osc a₀ (part Z 2)) k
  velocity (k) : d (k,3,false) = coeff m (du (part Z 3)) k
  angle (k) : d (k,0,false) = coeff m (rise a₀ * part Z 3) k
  ss (k) : d (k,4,false) = coeff m (two * du (part Z 1)) k
  sY (k) : d (k,5,false) = coeff m (castC (sqA a₀) * du (part Z 0) + castC s.B * part Z 2) k

/-- Triangular equations. -/
structure Traffic (M : Prop) (Z : Song) (v : Ribbon) : Prop where
  momentum :
    headWeight s * osc a₀ (part Z 2) = chant m v 2 true
  velocity :
    Except (dc i) m (du (part Z 3)) (chant m v 3 false)
  angle : dc i →
    coeff m (rise a₀ * part Z 3) (pivot s) = v (pivot s,0,false)
  ss :
    Except (dropMean i M) m (two * du (part Z 1)) (chant m v 4 false)
  sY :
    Except (dropMean i M) m (castC (sqA a₀) * du (part Z 0))
      (chant m v 5 false - castC s.B * part Z 2)

/-- Working width ample for the circuit. -/
structure FitsWidth (w : ℝ) : Prop where
  stage : s.Valid
  tick : Tick s i
  plane : s.toPlane.Valid w
  tone : Price (-w) m

def cost (w : ℝ) := 4*(w + freqLow s)

variable {s i}

namespace FitsWidth

theorem nonneg (H : FitsWidth s i w) : 0 ≤ w := H.plane.nonneg

theorem mono (H : FitsWidth s i w) (e : w ≤ r) : FitsWidth s i r :=
  ⟨H.stage, H.tick, plane_valid_mono H.plane e, H.tone.mono (neg_le_neg e)⟩

theorem ne (H : FitsWidth s i w) (hd : dc i) (hn : ¬dropMean i M) : m ≠ 0 :=
  (low_slow H.stage H.tick hd (restored hd hn)).ne_zero

theorem gap (H : FitsWidth s i w) : Gap (dc i) m (freqLow s) :=
  beat_gap H.stage H.tick

theorem B_voice (H : FitsWidth s i w) : Vocal 0 w (castC s.B) :=
  vocal_cast H.plane.B_reg

theorem dc_zero [RoundKit] (hv : Sheet s i M w v) (hd : dc i) :
    coeff m (chant m v 3 false) 0 = 0 := by
  rw [coeff_chant hv.pad]
  exact hv.dc_zero hd

variable [PlaneTheory]

theorem head (H : FitsWidth s i w) : Steady 0 w (headWeight s) := by
  have ht : Steady 0 w (-two) :=
    ⟨Vocal.zero_iff.mpr ⟨.const (-2), fun _ _ _ => rfl⟩, fun _ => exact_two_c.neg⟩
  simpa only [headWeight, add_zero] using ht.mul (steady_A H.plane)

theorem opens (H : FitsWidth s i w) : Opens a₀ m (freqLow s) := by
  constructor
  · rw [add_comm]; exact gap_plus H.stage H.tick
  · rw [add_comm, ← sub_eq_add_neg]; exact gap_minus H.stage H.tick

theorem B_price (H : FitsWidth s i w) {f : K → KC} (hp : Price p f) :
    Price p (castC s.B * f) := fun u =>
  left_small (((PlaneTheory.bounds H.plane).B.value u).price.ofK) (hp u)

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem osc_voice (H : FitsWidth s i w) {f : K → KC} (hf : Vocal m w f) :
    Vocal m w (osc a₀ f) :=
  hf.du.du.add (hf.left (vocal_cast (PlaneTheory.calculus H.plane).k))

variable [RoundKit]

theorem dispatch (H : FitsWidth s i w) (hz : Voiced m w Z)
    {d} (D : Dispatch s i Z d) (hv : Sheet s i M w v) :
    trim s i M d = v ↔ Traffic s i M Z v := by
  have e := eq_chant_iff hv.pad ((H.osc_voice (hz 2)).left H.head.toVocal).round 2 true
  rw [trim_eq_iff hv]
  simp only [D.momentum, D.velocity, D.ss, D.sY, D.angle, ← e]
  constructor
  · rintro ⟨a,b,c,d',p⟩
    refine ⟨a, fun k hk => ?_, p, fun k hk => ?_, fun k hk => ?_⟩
    · rw [coeff_chant hv.pad]; exact b k hk
    · rw [coeff_chant hv.pad]; exact c k hk
    · rw [coeff_sub, Pi.sub_apply, coeff_chant hv.pad, ← d' k hk, coeff_add, Pi.add_apply,
        add_sub_cancel_right]
  · intro t
    refine ⟨t.momentum, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, t.angle⟩
    · rw [t.velocity k hk, coeff_chant hv.pad]
    · rw [t.ss k hk, coeff_chant hv.pad]
    · rw [coeff_add, Pi.add_apply, t.sY k hk, coeff_sub, Pi.sub_apply, coeff_chant hv.pad,
        sub_add_cancel]

variable [ElemTheory] [GenericTheory] [IntegrationTheory]

/-- Solvability of the circuit equations. -/
theorem solve (H : FitsWidth s i w) (hv : Sheet s i M w v) :
    ∃ Z, Score s i M w Z ∧ Traffic s i M Z v := by
  have vrow := vocal_chant H.nonneg hv.pad H.tone
  obtain ⟨f,hf,ef⟩ := H.opens.solve H.plane ((vrow 2 true).left H.head.inv_zero.toVocal) H.tone
  obtain ⟨t,ht,et,ep⟩ := H.gap.angular H.nonneg H.tone (vrow 3 false) (dc_zero hv)
    (ear_rise H.plane) (v (pivot s,0,false))
  have hd : dropMean i M → dc i := And.left
  obtain ⟨u,hu,zu,eu⟩ := H.gap.toric hd H.ne H.nonneg H.tone
    (ear_half w) (steady_two w).inv_zero (vrow 4 false)
  obtain ⟨y,hy,zy,ey⟩ := H.gap.toric hd H.ne H.nonneg H.tone
    (ear_sqA H.plane) (steady_sqA H.plane).inv_zero
    ((vrow 5 false).sub (hf.left H.B_voice))
  rw [inv_inv] at eu ey
  refine ⟨fun x => ![y x,u x,f x,t x], ⟨?_, ?_⟩, ?_, et, ep, eu, ey⟩
  · intro j
    fin_cases j
    · exact hy
    · exact hu
    · exact hf
    · exact ht
  · rintro h j (rfl|rfl)
    · exact zy h
    · exact zu h
  · change headWeight s * osc a₀ f = _
    rw [ef,H.head.cancel]

theorem price (H : FitsWidth s i w) (hz : Score s i M w Z) (hv : Sheet s i M w v)
    (ht : Traffic s i M Z v) (hp : Price p v) :
    Volume s i M (p-cost s w) Z := by
  unfold cost
  have hd := (freqLow_pos s).le
  have hw := H.nonneg
  have row := price_chant hw hv.pad m hp
  have vrow := vocal_chant hw hv.pad H.tone
  have pf := H.opens.price H.plane (hz.voice 2) H.tone (p := p-w) (by
    rw [← H.head.cancel' (osc _ _), ht.momentum]
    exact H.head.inv.cost (row _ _))
  have pt := H.gap.angular_price (p := p-w) hw H.tone (vrow 3 false) (dc_zero hv)
    (hz.voice 3).round ht.velocity (ear_rise H.plane)
    (fun h => by rw [ht.angle h]; exact (hp _).mono (by linarith)) (row _ _)
  have pu := H.gap.toric_price hd hw H.tone (ear_half w) (steady_two w).inv_zero
    (hz.voice 1) (fun h => hz.normalized h _ (.inr rfl)) (vrow 4 false).round
    (by rw [inv_inv]; exact ht.ss) (row _ _)
  have py := H.gap.toric_price hd hw H.tone (ear_sqA H.plane) (steady_sqA H.plane).inv_zero
    (hz.voice 0) (fun h => hz.normalized h _ (.inl rfl))
    ((vrow 5 false).sub ((hz.voice 2).left H.B_voice)).round
    (by rw [inv_inv]; exact ht.sY)
    (((row 5 false).mono (by linarith)).sub (H.B_price pf))
  intro j
  rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> decide with rfl|rfl|rfl|rfl
  · rw [and_iff_left (show toric 0 from .inl rfl)]
    exact py.mono (by linarith)
  · rw [and_iff_left (show toric 1 from .inr rfl)]
    exact pu.mono (by linarith)
  · exact loaded _ _ (pf.mono (by linarith))
  · exact loaded _ _ (pt.mono (by linarith))

theorem tall (H : FitsWidth s i w) (hz : Score s i M w Z) (hv : Sheet s i M w v)
    (ht : Traffic s i M Z v) (H' : FitsWidth s i r) (hh : Above r v) :
    HighVoice m r Z := by
  have hr := H'.nonneg
  have row := tall_chant hr hv.pad H'.tone hh
  have vrow := vocal_chant H.nonneg hv.pad H.tone
  have shift {f g : K → KC} (hf : Tall m r f) (hg : Vocal 0 r g) : Tall m r (g*f) := by
    simpa only [zero_add] using tall_mul hf hg
  have pf := H.opens.tall H.plane (hz.voice 2) H'.plane H'.tone (by
    rw [← H'.head.cancel' (osc _ _), ht.momentum]
    exact shift (row _ _) H'.head.inv_zero.toVocal)
  have e := ear_rise H'.plane
  intro j
  fin_cases j
  · refine H.gap.toric_tall H'.ne hr H'.tone (ear_sqA H'.plane)
      (steady_sqA H'.plane).inv_zero (hz.voice 0).round (fun h => hz.normalized h _ (.inl rfl))
      ?_ ((vrow 5 false).sub ((hz.voice 2).left H.B_voice)).round ?_ ?_
    · rw [inv_inv]
      exact ((hz.voice 0).du.left (steady_sqA H.plane).toVocal).round
    · rw [inv_inv]; exact ht.sY
    · exact (row _ _).sub (shift pf H'.B_voice)
  · refine H.gap.toric_tall H'.ne hr H'.tone (ear_half r) (steady_two r).inv_zero
      (hz.voice 1).round (fun h => hz.normalized h _ (.inr rfl)) ?_ (vrow 4 false).round ?_ (row _ _)
    · rw [inv_inv]
      exact ((hz.voice 1).du.left (steady_two w).toVocal).round
    · rw [inv_inv]; exact ht.ss
  · exact pf
  · exact H.gap.angular_tall H.nonneg H.tone (vrow 3 false) (dc_zero hv) (hz.voice 3).round
      ht.velocity hr H'.tone e (fun h => (ht.angle h).trans (hh _ e.key)) (row _ _)

end FitsWidth

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof
