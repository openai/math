module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook.Wallet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor
import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook.Window
import OAI.NumberTheory.Langlands.BlochKato.TP.EdgePulse
import OAI.NumberTheory.Langlands.BlochKato.TP.Shutter
import OAI.NumberTheory.Langlands.MotionPeriod
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.GlyphProof

/-!
# Seam wallet exists

Use pail sealing on pieces with movement gap. Assemble
with the near-sharp cover at sufficiently large fixed lag offset.
Part of TP AV.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook

open Real TimeGroup Studio Light Filter
open scoped NNReal

/-! ## Positioning rectangles at prescribed lag and depth
-/

namespace Rect

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {m B : ℝ} (Q : Rect m B)

/-- Start of support interval on dual side. -/
private def lag (h c : ℝ) := log h + c

private lemma exp_lag {h : ℝ} (hh : 0 < h) (c) : exp (lag h c) = h * exp c := by
  rw [lag, exp_add, exp_log hh]

/-- Primal pressure per unit depth. -/
private def pressure (c : ℝ) : ℝ := exp c * exp Q.d * Q.H

private lemma pressure_pos (c : ℝ) : 0 < Q.pressure c :=
  mul_pos (mul_pos (exp_pos _) (exp_pos _)) Q.pos

private structure Fits (c h : ℝ) (P : Profile K) : Prop where
  depth : 0 < h
  moment : P.moment ∈ Set.Ioo m B
  span (x) : 0 < P x → x.1.toAdd ∈ Set.Icc (-(lag h c + Q.d)) (-lag h c)
  high (x) : P x ≤ Q.pressure c * h
  span_dual (a) : 0 < P.dual a → a.1.toAdd ∈ Set.Icc (lag h c) (lag h c + Q.d)
  high_dual (a) : P.dual a ≤ Q.H

variable (K) in
private lemma place (short : Q.d < 0.06) (c) {h : ℝ} (hh : 0 < h) :
    ∃ e : Seam K,
      (∃ u t, e.Sash (u-0.06) (u+0.06) t) ∧
      ∀ {P : Profile K}, (∀ z, P z = e z) → Q.Fits c h P := by
  obtain ⟨f, hf, mass⟩ := Q.window K (lag h c)
  refine ⟨f.flip, ⟨-lag h c, _, hf.flip.nonneg, by linarith, hf.flip.thick, ?_, hf.flip.le, ?_⟩, ?_⟩
  · linarith [one_sub_inv_le_log_of_pos (show 0 < (2:ℝ) by norm_num)]
  · intro z hz
    obtain ⟨l,r⟩ := hf.flip.span z hz
    constructor <;> linarith
  intro P hp
  have dual (a) : P.dual a = f a := by
    conv_rhs => rw [← f.flip_flip]
    rw [Profile.dual_apply, hp, Seam.flip_apply f.flip, exp_neg, div_eq_inv_mul]
    rfl
  refine ⟨hh, ?_, fun x hx => hf.flip.span x ((hp x).symm.trans_ne hx.ne'), ?_,
    fun a ha => hf.span a ((dual a).symm.trans_ne ha.ne'),
    fun a => (dual a).le.trans (hf.le a)⟩
  · have : P.moment = f.flip.flip.mass := by
      rw [Seam.flip_mass, Profile.moment, funext hp]
    rw [this, Seam.flip_flip]
    exact mass
  · intro x
    refine ((hp x).le.trans (hf.flip.le x)).trans_eq ?_
    rw [exp_add, exp_lag hh, pressure]
    ring

end Rect

/-! ## Cover with cutoff ratio near the area

Use a short input flash; absorb one charge by taking lag large.
-/

namespace Rect

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (K) in
private def full : ClosedSubgroup (TimeGroup K) := ⟨⊤, isClosed_univ⟩

open _root_.MeasureTheory in
omit [HasContact K] in
private lemma flash {x : PlacePt K} (hx : x.rational = sky) {l : ℝ} (hl : 0 < l) :
    Shutter.Flash x (full K) l l where
  pos := hl
  window b := by
    have per := x.hasPeriod
    rw [hx] at per
    have e : {z : x.D | (z : TimeGroup K) ∈ full K ∧ tau x.D z ∈ Set.Ico b (b+l)}
        = tau x.D ⁻¹' Set.Ico b (b+l) := by
      ext
      exact and_iff_right trivial
    rw [e, measureReal_def, ← Measure.map_apply (continuous_tau _).measurable measurableSet_Ico,
      per.beta_time_zero, volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal hl.le]

private lemma pass {α β : ℝ≥0} (hsum : α + β = 1)
    {F P : Profile K} (hf : Gentle F) (hp : α • F = P.dual)
    {w d t k : ℝ} (hw : 0 < w) (hd : 0 < d) (ht : 0 ≤ t) (hk : 0 ≤ k)
    (span : Lasts F d)
    (pay : ∀ z, 0 < F z →
      max ((d+w) * F z) ((d+w)/w * t / scale z) ≤ k) :
    Covered P (ink K (β*t)) (ink K k) := by
  have hx := smul_nonneg hk (Pin.base_nonneg sky)
  have hy := smul_nonneg ht (Pin.base_nonneg sky)
  have spray : ConeSpray F (t • Pin.base sky) (k • Pin.base sky) := by
    refine ConeSpray.of_pos hx (fun x hit => ?_)
    have up : x.rational = sky := by
      by_contra h
      simp [h] at hit
    refine Shutter.spray hf.continuous hit.le hx ?_ (flash up hw) (flash up (add_pos hd hw))
      (show d + w ≤ d + w by exact le_rfl) ?_
    · obtain ⟨b,hb⟩ := span
      exact ⟨fun _ _ _ _ _ => trivial, fun _ _ => ⟨b, fun z hz _ => hb z hz⟩⟩
    · intro z hz
      simpa [up] using pay z hz
  intro R
  obtain ⟨r,hr⟩ := hf.exists_rated R
  have pulse := Rates.pulse_pin hsum hy hx spray hr le_rfl
  have eq : β • (t • Pin.base sky) = ((β:ℝ) * t) • Pin.base sky := by
    rw [← smul_smul]; rfl
  rw [hp, eq] at pulse
  have p := Rates.pulse_flip pulse
  simp only [flipFee_seam, flipFee_single, Profile.dual_dual, Profile.dual_zero] at p
  exact ⟨_,p⟩

variable {m B : ℝ} (Q : Rect m B)

private lemma room : ∃ (w : ℝ) (α β : ℝ≥0), 0 < w ∧ 0 < (α:ℝ) ∧ 0 < (β:ℝ) ∧
    α + β = 1 ∧ (Q.d+w) * Q.H ≤ α * B := by
  obtain ⟨v,hv,hm⟩ := exists_between ((lt_div_iff₀ Q.pos).mpr Q.area)
  let a := v * Q.H / B
  have ha : 0 < a := div_pos (mul_pos (Q.thick.trans hv) Q.pos) Q.Bpos
  have hb : 0 < 1 - a :=
    sub_pos.mpr ((div_lt_one Q.Bpos).mpr ((lt_div_iff₀ Q.pos).mp hm))
  refine ⟨v - Q.d, ⟨a, ha.le⟩, ⟨1 - a, hb.le⟩, sub_pos.mpr hv, ha, hb,
    NNReal.eq (show a + (1 - a) = 1 by ring), ?_⟩
  rw [add_sub_cancel]
  exact (div_le_iff₀ Q.Bpos).mp le_rfl

variable (K) in
private lemma covers : ∀ᶠ c in atTop, ∀ {h} {P : Profile K}, Q.Fits c h P →
    Gentle P → ∀ {s k : ℝ}, 1 ≤ s → B * s ≤ k → Covered P (ink K (h * s)) (ink K k) := by
  obtain ⟨w,α,β,hw,ha,hb,hsum,area⟩ := Q.room
  have hB := Q.Bpos
  have hw' := add_pos Q.thick hw
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop
    ((Q.d+w) / w / β / B))] with c hc
  rw [div_le_iff₀ hB] at hc
  intro h P fit gp s k hs hk
  have hh := fit.depth
  have hbk := (le_mul_of_one_le_right hB.le hs).trans hk
  let F := α⁻¹ • P.dual
  have paid : α • F = P.dual := smul_inv_smul₀ (by exact_mod_cast ha.ne') _
  have bill (z) : α * F z = P.dual z := congrArg (fun E : Profile K => E z) paid
  have pos (z) (hz : 0 < F z) : 0 < P.dual z := bill z ▸ mul_pos ha hz
  rw [← mul_div_cancel₀ (h * s) hb.ne']
  refine pass hsum (gp.dual.smul _) paid hw Q.thick (by positivity) (hB.le.trans hbk)
    ⟨_,fun z hz => fit.span_dual z (pos z hz)⟩ fun z hz => max_le ?_ ?_
  · apply le_trans _ hbk
    rw [← mul_le_mul_iff_right₀ ha, mul_left_comm, bill]
    exact (mul_le_mul_of_nonneg_left (fit.high_dual z) hw'.le).trans area
  · apply le_trans _ hk
    rw [div_le_iff₀ (scale_pos z)]
    calc
      _ = (Q.d+w) / w / β * (h*s) := by ring
      _ ≤ exp c * B * (h*s) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = B * s * exp (lag h c) := by rw [exp_lag hh]; ring
      _ ≤ B * s * scale z :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (fit.span_dual z (pos z hz)).1) (by positivity)

end Rect

/-! ## Movement: small Lipschitz bound after normalizing by √h
-/

namespace Rect

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

private structure Damped (ℓ : LieQuotient K) (h : ℝ) (P : Profile K)
    (f : TimeGroup K → ℝ) : Prop where
  small (x) : 0 < P x → √h * |f x| ≤ 1/16
  lip (x y) : 0 < P x → 0 < P y →
    ∀ X : LieAlg ℓ.G, ℓ.proj (x.2 * y.2⁻¹) = LieAlg.exp X →
    √h * |f x - f y| ≤ |x.1.toAdd - y.1.toAdd| + ‖X‖

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
  {rot : Rotor K p J} {ℓ : LieQuotient K} {m B : ℝ}

private lemma damp (Q : Rect m B) (so : rot.Sound) (le : rot.Lesser ℓ)
    (rate : rot.rate = 1/2) : ∀ᶠ c in atTop, ∀ i j, ∀ {h P}, Q.Fits c h P →
    Damped ℓ h P (fun x => rot.X x i j) := by
  refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
  obtain ⟨C,g⟩ := Pixel.glyphAPI.letter so le i j
  have C0 : 0 ≤ C := zero_le_one.trans g.one_le
  have t : Tendsto (fun c : ℝ => exp (c/2)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  filter_upwards [t.eventually (eventually_ge_atTop (16 * (C * exp (C * Q.d))))]
    with c hc
  change 16 * (C * exp (C * Q.d)) ≤ exp (c/2) at hc
  intro h P fit
  -- Translate back to bounded times.
  let T (x : TimeGroup K) : TimeGroup K :=
    (Multiplicative.ofAdd (lag h c + x.1.toAdd), x.2)
  have bnd (x) (hx : 0 < P x) : |(T x).1.toAdd| ≤ Q.d := by
    obtain ⟨l,r⟩ := fit.span x hx
    change |lag h c + x.1.toAdd| ≤ Q.d
    rw [abs_le]
    constructor <;> linarith only [l,r,Q.thick]
  have shift (x) : rot.X (T x) i j = exp (c/2) * √h * rot.X x i j := by
    have sq : √h = exp (log h / 2) := by
      rw [← log_sqrt fit.depth.le, exp_log (sqrt_pos_of_pos fit.depth)]
    rw [so.X_time, so.X_time x, rate, sq, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← exp_add, ← exp_add]
    change exp (1/2 * (lag h c + x.1.toAdd)) * rot.U x.2 i j = _
    rw [show 1/2 * (lag h c + x.1.toAdd) =
      c/2 + log h / 2 + 1/2 * x.1.toAdd by rw [lag]; ring]
  have nz : 0 ≤ exp (c/2) * √h := by positivity
  have cost {d} (hd : d ≤ Q.d) : C * exp (C*d) ≤ C * exp (C*Q.d) := by gcongr
  constructor
  · intro x hx
    have h1 := (g.bound (T x)).trans (cost (bnd x hx))
    rw [shift, abs_mul, abs_of_nonneg nz, mul_assoc] at h1
    rw [← mul_le_mul_iff_right₀ (exp_pos (c/2))]
    exact h1.trans (by linarith only [hc])
  · intro x y hx hy X hX
    have h1 := g.lip (T y) (T x) X (Or.inr hX)
    have time : |(T y).1.toAdd - (T x).1.toAdd| = |x.1.toAdd - y.1.toAdd| :=
      (congrArg abs (add_sub_add_left_eq_sub _ _ _)).trans (abs_sub_comm _ _)
    rw [abs_sub_comm, time, shift, shift, ← mul_sub, abs_mul, abs_of_nonneg nz, mul_assoc] at h1
    rw [← mul_le_mul_iff_right₀ (exp_pos (c/2))]
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((cost (max_le (bnd y hy) (bnd x hx))).trans (by linarith only [hc,exp_pos (c/2)]))
      (by positivity))

end Rect

/-! ## Seal via separation of dual pieces
-/

namespace Rect

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {m B c h : ℝ} {Q : Rect m B} {P F G : Profile K} {ℓ : LieQuotient K}

omit [CompactSpace K] in
private lemma inverse {a} (ha : 0 < F.dual a) : 0 < F a⁻¹ := by
  rw [Profile.dual_apply, div_pos_iff_of_pos_right (scale_pos _)] at ha
  exact ha

-- The movement gap implies affordable separation of dual pieces.
private lemma paired (fit : Q.Fits c h P) {f} (d : Damped ℓ h P f)
    {D L : ℝ} (hle : D ≤ L) (hf : F ≤ P) (hg : G ≤ P)
    (gap : ∀ x y, 0 < F x → 0 < G y → 1 ≤ exp D * √h * |f x - f y|) :
    F ⊓ G = 0 ∧ Separated ℓ 2 (Q.pressure c * h) L F.dual G.dual := by
  constructor
  · refine le_antisymm (fun x => ?_) bot_le
    by_contra! hx
    obtain ⟨hx, hy⟩ := lt_min_iff.mp hx
    have := gap x x hx hy
    norm_num at this
  refine Separated.of_gap (by norm_num) (mul_nonneg (Q.pressure_pos c).le fit.depth.le)
    ?_ ?_ ?_ ?_
  · rw [Profile.dual_dual]
    exact fun x => (hf x).trans (fit.high x)
  · rw [Profile.dual_dual]
    exact fun x => (hg x).trans (fit.high x)
  · intro a z ha hb
    obtain ⟨l,r⟩ := fit.span_dual a (ha.trans_le ((Profile.dual_le_dual_iff ..).mpr hf a))
    obtain ⟨l',r'⟩ := fit.span_dual (a*z)
      (hb.trans_le ((Profile.dual_le_dual_iff ..).mpr hg _))
    change _ ≤ a.1.toAdd + z.1.toAdd at l'
    change a.1.toAdd + z.1.toAdd ≤ _ at r'
    rw [← le_log_iff_exp_le (by norm_num)]
    apply le_trans _ Q.short.le
    rw [abs_le]
    constructor <;> linarith only [l,r,l',r']
  · intro a z ha hb X hX
    apply le_trans (exp_le_exp.mpr (neg_le_neg hle))
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), mul_comm]
    apply le_trans (gap _ _ (inverse ha) (inverse hb))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have lip := d.lip _ _ ((inverse ha).trans_le (hf _)) ((inverse hb).trans_le (hg _))
      X (by simpa using hX)
    exact lip.trans_eq (by simp)

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  (R : Rates K) [R.Valid] {ℓ : LieQuotient K}

private lemma sky_pail (A H L : ℝ) (x : PinPoint) (hx : x.rational = sky) :
    R.pail ℓ A H L x = H * L * R.potsArch ℓ A := by
  have hx1 : Pin.H x = 1 := by
    change Pin.base sky x = 1
    simp [hx]
  have off : min (R.pots ℓ A x) (Pin.H x) = 0 :=
    congrArg (fun p : Pin => p x) (Rates.Valid.pots_off ℓ A)
  rw [hx1] at off
  have e : R.pots ℓ A x = 0 := by
    rcases le_total (R.pots ℓ A x) 1 with h|h
    · exact (min_eq_left h).symm.trans off
    · exact (one_ne_zero ((min_eq_right h).symm.trans off)).elim
  simp [Rates.pail,e,hx1]

private lemma coupon_pail {A H L : ℝ} {F G : Profile K}
    (ha : 1 ≤ A) (hh : 0 ≤ H) (hl : 1 ≤ L)
    (hf : Gentle F) (hg : Gentle G)
    (h : F ⊓ G = 0 ∧ Separated ℓ A H L F.dual G.dual) :
    Coupon F G (16 * (H * L * R.potsArch ℓ A)) := by
  have : 0 ≤ R.potsArch ℓ A := Rates.Valid.potsArch_nonneg ..
  have s := R.pail_seal ha hh hl h.2
  refine ⟨hf, hg, h.1, by positivity, _, ?_, ?_, (s.smul 16).shield⟩
  · intro x
    exact mul_nonneg (NNReal.coe_nonneg _) (R.pail_nonneg _ _ hh (by positivity) x)
  · intro x hx
    change ((16 : ℝ≥0):ℝ) * R.pail ℓ A H L x ≤ _
    rw [sky_pail R _ _ _ x hx, NNReal.coe_ofNat]

end Rect

/-! ## Wallet construction -/

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]

public theorem geometry (R : Rates K) [R.Valid] {rot : Rotor K p J} {ℓ : LieQuotient K}
    (so : rot.Sound) (le : rot.Lesser ℓ) (rate : rot.rate = 1/2) : Supply rot.X := by
  intro m B C hB hm hC
  obtain ⟨Q,short⟩ := rectangle (by norm_num : (0:ℝ) < 0.06) hB hm
  obtain ⟨c,cover,damp⟩ := ((Q.covers K).and (Q.damp so le rate)).exists
  have press := Q.pressure_pos c
  have : 0 ≤ R.potsArch ℓ 2 := Rates.Valid.potsArch_nonneg ..
  refine ⟨16 * Q.pressure c * (C+1) * R.potsArch ℓ 2, by positivity, fun h hh => ?_⟩
  obtain ⟨e,card,place⟩ := Q.place K short c (zero_lt_one.trans_le hh)
  refine ⟨e,card,?_⟩
  intro P hp eq
  have fit := place eq
  refine ⟨fit.moment, fun i j => (damp i j fit).small, ?_, cover fit hp⟩
  intro i j u hu F G hf hg lf lg gap
  have hi : C*u ≤ (C+1)*u := by gcongr; simp
  have lo : 1 ≤ (C+1)*u := one_le_mul_of_one_le_of_one_le (by linarith only [hC]) hu
  rw [show 16 * Q.pressure c * (C+1) * R.potsArch ℓ 2 * h * u =
    16 * (Q.pressure c * h * ((C+1)*u) * R.potsArch ℓ 2) by ring]
  exact Rect.coupon_pail R (by norm_num) (by positivity) lo hf hg
    (Rect.paired fit (damp i j fit) hi lf lg gap)

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook
