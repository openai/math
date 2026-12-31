module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone.Signal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.ConeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteBasicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Weak echo and wall clipping

In the echo cone lemma (ADS qecho), and for
sine across a rephasing (ADS qpackwall), we need
to allow piecewise input on the doubled cylinder.

* Clip to zero close to the wall. Echoes then converge
  uniformly on slabs here; a thin support gains via
  the area integral after paying for a factor 1/sin.
  This lets us recognize solutions of the weak identity.
* Saturate the full wavefront rule. Clip preserves
  it: the cut is sufficiently deep that it only
  affects the rim, and there only varies between
  different tangential slices.
* Assemble ConeTheory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone

set_option autoImplicit false

noncomputable section

section

open ZoomCalc Box

open Wave Rays

/-! ## Thin-slab estimates -/

namespace Clip
open scoped ZoomCalc.ZRead KArith

section
variable [Zoom] {p h : ℝ}

theorem twice {n} (q : KSph n) : - -q = q := Subtype.ext (neg_neg q.1)

theorem rangePrice : Price 0 (boxZ 0 K.pi).mass := by
  rw [boxZ_mass_k, sub_zero]; exact .real _

theorem cyclePrice : Price 0 (boxZ 0 (2*K.pi)).mass := by
  rw [boxZ_mass_k, sub_zero]; zprice [Price.real Real.pi]

theorem coeffPrice : Price 0 (2*K.pi)⁻¹ := by zprice [ExactPrice.real Real.pi_ne_zero]

theorem phasePrice (s) : Price 0 (echoPhase s) := .phase _

def Span (t u : K) := u ∈ Set.Icc (t - 2*K.pi) t

theorem span (t : K) {s} (hs : s ∈ (boxZ 0 (2*K.pi)).set) : Span t (t-s) := by
  rw [interval (by karith [K.pi_pos])] at hs
  exact ⟨sub_le_sub_left hs.2 t, sub_le_self _ hs.1⟩

variable [GenericTheory]

theorem keep {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Finite] {f : A → KC}
    (pμ : Price 0 μ.mass) (l : LiftsOn f μ.set) (b : ∀ a ∈ μ.set, Price p (f a)) :
    Price p (integralZ μ f) := (price_integralZ_finite pμ l b).mono (by karith)

end
section

variable [Zoom] {p h : ℝ}

theorem pc_mul {a b : KC} (ha : Price 0 a) (hb : Price p b) :
    Price p (a * b) := (ha.mul hb).mono (by karith)

theorem pc_smul {a : K} {b : KC} (ha : Price 0 a) (hb : Price p b) :
    Price p (a • b) := (ha.smul hb).mono (by karith)

theorem thin_lt {u : K} (hu : High h u) : |u| < mon h := by
  simpa only [abs_of_pos (mon_pos _)] using hu.abs_lt (ExactPrice.mon h).low

theorem polar_half {r} (hr : r ∈ Set.Icc 0 (K.pi/2)) (n) : KS3.polar r n ∈ KS3.half := by
  change 0 ≤ KS3.z _
  rw [KS3.z_polar, ← K.sin_pi_div_two_sub]
  exact K.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hr.2) (by karith [K.pi_pos,hr.1])

theorem lifts_opposite : Lifts (fun q : KS3 => -q) := by zread [@Reads.ksph_neg]

variable [KAreaRender]

theorem probPrice : Price 0 kProb2.mass := by rw [kProb_mass]; exact .one

variable [GenericTheory] [IntegrationTheory] [KAreaPolar]

theorem thin_half {f : KS3 → KC} (hh : 0 < h) (l : LiftsOn f KS3.half)
    (b : ∀ q ∈ KS3.half, Price p (f q)) (sp : ∀ q ∈ KS3.half, f q ≠ 0 → High h (KS3.z q)) :
    Price (h+p) (integralZ kHalf3 f) := by
  let c := K.pi/2 - mon h
  have pos : 0 ≤ c := by
    have m := thin_lt ((ExactPrice.mon h).price.high hh)
    rw [mon_zero] at m
    unfold c
    karith [kpi_large, lt_of_abs_lt m]
  have le : c ≤ K.pi/2 := sub_le_self _ (mon_pos _).le
  let F r := K.sin r ^ 2 • ∫ᶻ n, f (KS3.polar r n) ∂kArea2
  have L : LiftsOn F (Set.Icc 0 (K.pi/2)) :=
    (LiftsOn.id.sin.pow _).smul (LiftsOn.integralZ_finite
      (l.comp (by zread [@Reads.polar]) fun _ h => polar_half h.1 _))
  have first : integralZ (boxZ 0 c) F = 0 := by
    refine (integralZ_congr' ?_).trans (integralZ_zero _)
    rw [interval pos]
    intro r hr
    by_contra ne
    obtain ⟨n,-,hn⟩ := some_ne (right_ne_zero_of_smul ne)
    have zg := sp _ (polar_half ⟨hr.1, hr.2.trans le⟩ n) hn
    rw [KS3.z_polar, ← K.sin_pi_div_two_sub] at zg
    have hg : High h (K.pi/2-r) := by
      have hg : High h (2 * |K.sin (K.pi/2-r)|) := by zprice [zg.abs]
      refine hg.of_abs_le ((K.abs_le_two_abs_sin (abs_le.mpr ?_)).trans (le_abs_self _))
      exact ⟨by karith [hr.2.trans le,hr.1], by karith [hr.1]⟩
    exact not_lt_of_ge (le_sub_comm.mp hr.2) (lt_of_abs_lt (thin_lt hg))
  rw [kHalf3_polar l]
  change Price _ (integralZ _ F)
  rw [← boxZ_add_k (b := c) (L.mono (by
    rw [Set.uIcc_of_le pos, Set.uIcc_of_le le]
    exact Set.union_subset (Set.Icc_subset_Icc_right le) (Set.Icc_subset_Icc_left pos))),
    first, zero_add]
  have sub : (boxZ c (K.pi/2)).set ⊆ Set.Icc 0 (K.pi/2) := by
    rw [interval le]; exact Set.Icc_subset_Icc_left pos
  refine price_integralZ_finite ?_ (L.mono sub) fun r hr => pc_smul (by zprice [Price.sin r])
    (keep ?_ (l.comp (by zread [@Reads.polar]) fun _ _ => polar_half (sub hr) _)
      fun _ _ => b _ (polar_half (sub hr) _))
  · rw [boxZ_mass_k, sub_sub_cancel]
    exact (ExactPrice.mon _).price
  · rw [kArea_mass]; exact .real _

theorem thin_area [KAreaSym] {f : KS3 → KC} (hh : 0 < h) (l : Lifts f)
    (b : ∀ q, Price p (f q)) (sp : ∀ q, f q ≠ 0 → High h (KS3.z q)) :
    Price (h+p) (integralZ kArea3 f) := by
  rw [kArea3_split_neg l]
  refine (thin_half hh (l.restrict _) (fun q _ => b q) (fun q _ => sp q)).add
    (thin_half hh ((lifts_opposite.post l).restrict _) (fun q _ => b (-q)) ?_)
  intro q _ hq
  simpa only [KS3.z_neg, high_neg_iff] using sp (-q) hq

end

section
open scoped KArith.Vector

variable [Zoom] {b : KESU → KC} {p h : ℝ}

def discount (h : ℝ) (s : K) := (max (mon h) s.sin)⁻¹

theorem lifts_discount : Lifts (discount h) :=
  ((LiftsOn.const _).max LiftsOn.id.sin).inv fun _ _ =>
    ((mon_pos _).trans_le (le_max_left ..)).ne'

theorem price_discount (s) : Price (-h) (discount h s) :=
  ((ExactPrice.mon h).inv.price).of_le
    (inv_nonneg_of_nonneg ((mon_pos _).le.trans (le_max_left ..)))
    (inv_anti₀ (mon_pos _) (le_max_left ..))

theorem price_residue {s} (hs : s ∈ Set.Icc 0 K.pi) :
    Price h (s.sin - discount h s * s.sin * s.sin) := by
  rcases le_total s.sin (mon h) with e|e
  · have z := (ExactPrice.mon h).price.of_le
      (K.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2) e
    zprice [z, price_discount (h := h) s]
  · rw [discount, max_eq_right e, inv_mul_cancel₀ ((mon_pos _).trans_le e).ne',
      one_mul, sub_self]
    exact .zero

theorem lifts_sample (l : Lifts b) (x s) : Lifts (fun n => b (ray x s n)) :=
  (((LiftsOn.const x).pair ((LiftsOn.const s).pair .id)).post lifts_ray).post l

variable [GenericTheory] [KAreaRender]

theorem price_beat (l : Lifts b) (x s)
    (bd : ∀ q, Price p (b (x.1-s,q))) : Price p (beat b x s) :=
  pc_mul (phasePrice _) (pc_smul (.sin _)
    (keep probPrice (lifts_sample l x s) fun _ _ => bd _))

variable [IntegrationTheory]

theorem price_siren (l : Lifts b) (x : KESU)
    (bd : ∀ t, Span x.1 t → ∀ q, Price p (b (t,q))) : Price p (siren b x) :=
  pc_smul coeffPrice (keep cyclePrice (((LiftsOn.const x).pair .id).post (lifts_beat l))
    fun s hs => price_beat l x s (bd _ (span _ hs)))

theorem lifts_siren (l : Lifts b) : Lifts (siren b) :=
  (LiftsOn.const _).smul (LiftsOn.integralZ_finite ((lifts_beat l).restrict _))

variable [KAreaPolar] [KAreaSym]

theorem thin_pulse (hh : 0 < h) (l : Lifts b) (x : KESU)
    (bd : ∀ s ∈ Set.Icc 0 K.pi, ∀ q, Price p (b (x.1-s,q)))
    (sp : ∀ s ∈ Set.Icc 0 K.pi, ∀ q, b (x.1-s,q) ≠ 0 → High (2*h) (KS3.z q)) :
    Price (h+p) (pulse b x) := by
  let d q := KS3.chi (q * x.2⁻¹)
  have rd q : d q ∈ Set.Icc 0 K.pi := ⟨KS3.chi_nonneg _, KS3.chi_le_pi _⟩
  have ld : Lifts d := by unfold d; zread [@Reads.chi,lifts_qmul]
  let g q := discount h (d q) • (echoPhase (d q) * b (x.1-d q,q))
  have lg : Lifts g := (ld.post lifts_discount).smul ((ld.post lifts_echoPhase).mul
    ((((LiftsOn.const _).sub ld).pair .id).post l))
  have low : Price (h+p) (kArea2.mass⁻¹ • integralZ kArea3 g) :=
    pc_smul (by rw [kArea2_mass]; zprice [ExactPrice.real Real.pi_ne_zero])
      ((thin_area (by karith [hh]) lg
        (fun q => (price_discount _).smul (pc_mul (phasePrice _) (bd _ (rd q) q)))
        (fun q hq => sp _ (rd q) q (right_ne_zero_of_mul (right_ne_zero_of_smul hq)))).mono
          (by karith))
  rw [← kArea3_mul_right x.2 lg, kArea3_polar
    (((LiftsOn.id.pair (LiftsOn.const x.2)).post lifts_qmul).post lg),
    ← integralZ_smul] at low
  let F s := (discount h s * s.sin) • beat b x s
  have cheap : Price (h+p) (integralZ (boxZ 0 K.pi) F) := by
    refine Eq.mp (congrArg (Price _) (integralZ_congr ?_).symm) low
    intro s hs
    rw [interval K.pi_pos.le] at hs
    dsimp only [F, beat]
    simp only [g, d, mul_inv_cancel_right, KS3.chi_polar _ hs.1 hs.2,
      integralZ_smul, integralZ_const_mul_c]
    rw [kProb_integral (lifts_sample l x s), ← kArea_neg (lifts_sample l x s)]
    simp only [ray, KS3.polar_neg, twice, mul_smul_comm]
    kmodule K []
  change Price _ (integralZ _ (beat b x))
  rw [← sub_add_cancel (integralZ _ _) (integralZ (boxZ 0 K.pi) F), ← integralZ_sub]
  have lb : Lifts (beat b x) := ((LiftsOn.const x).pair .id).post (lifts_beat l)
  refine Price.add (keep rangePrice ((lb.sub
    ((lifts_discount.mul LiftsOn.id.sin).smul lb)).restrict _) ?_) cheap
  rw [interval K.pi_pos.le]
  intro s hs
  dsimp only [F, beat]
  rw [← mul_smul_comm, ← mul_sub, smul_smul, ← sub_smul]
  exact pc_mul (phasePrice _) ((price_residue hs).smul
    (keep probPrice (lifts_sample l x s) fun _ _ => bd _ hs _))

theorem thin_siren (hh : 0 < h) (l : Lifts b) (x : KESU)
    (bd : ∀ t, Span x.1 t → ∀ q, Price p (b (t,q)))
    (sp : ∀ y, b y ≠ 0 → High (2*h) (KESU.z y)) :
    Price (h+p) (siren b x) := by
  rw [siren_pulse l]
  refine pc_smul coeffPrice ((thin_pulse hh l x
    (fun s hs => bd _ ⟨by karith [hs.2,K.pi_pos], sub_le_self _ hs.1⟩) (fun _ _ q => sp _)).sub
    (thin_pulse hh (lifts_fold.post l) x (fun s hs q => bd (x.1-s-K.pi)
      ⟨by karith [hs.2], by karith [hs.1,K.pi_pos]⟩ (-q)) ?_))
  intro s _ q n
  rw [← high_neg_iff, ← KS3.z_neg]
  exact sp (fold _) n

end

/-! ## Clip and limit -/

section

variable [Zoom] {a p : ℝ} {x : KESU} {b c : KESU → KC}

def gate (a : ℝ) (z : K) := K.smoothTransition (z / mon a - 1)

def trim (a : ℝ) (b : KESU → KC) (x : KESU) := gate a (KESU.z x) • b x

def clip (a : ℝ) (b c : KESU → KC) (x : KESU) := trim a b x + trim a c (anti x)

def reply (a : ℝ) (b c : KESU → KC) := siren (clip a b c)

theorem zanti (x) : KESU.z (anti x) = -KESU.z x := KS3.z_neg _

theorem twiceanti (x) : anti (anti x) = x := Prod.ext rfl (twice _)

theorem price_trim (h : Price p (b x)) : Price p (trim a b x) :=
  pc_smul (.smoothTransition _) h

theorem trim_zero (h : KESU.z x ≤ mon a) : trim a b x = 0 := by
  rw [trim, gate, K.smoothTransition.zero_of_nonpos, zero_smul]
  exact sub_nonpos.mpr ((div_le_one (mon_pos _)).mpr h)

theorem gate_one (hx : x ∈ KESU.half) (hz : ¬ Price a (KESU.z x)) : gate a (KESU.z x) = 1 := by
  apply K.smoothTransition.one_of_one_le
  refine le_sub_iff_add_le.mpr ((le_div_iff₀ (mon_pos _)).mpr ?_)
  by_contra! hh
  exact hz ((show Price a ((1+1) * mon a) by zprice [(ExactPrice.mon a).price]).of_le hx hh.le)

theorem trimmed (hx : x ∈ KESU.half) (hz : ¬ Price a (KESU.z x)) : trim a b x = b x := by
  rw [trim, gate_one hx hz, one_smul]

theorem front (hx : x ∈ KESU.half) : clip a b c x = trim a b x := by
  rw [clip, trim_zero (x := anti x), add_zero]
  rw [zanti]; exact (neg_nonpos.mpr hx).trans (mon_pos _).le

theorem back (hx : x ∈ KESU.half) : clip a b c (anti x) = trim a c x := by
  rw [clip, trim_zero (x := anti x), twiceanti, zero_add]
  rw [zanti]; exact (neg_nonpos.mpr hx).trans (mon_pos _).le

theorem split {P : KESU → Prop} (h : ∀ x ∈ KESU.half, P x ∧ P (anti x)) (x) : P x := by
  rcases le_total 0 (KESU.z x) with e|e
  · exact (h x e).1
  · rw [← twiceanti x]
    exact (h _ (show 0 ≤ KESU.z (anti x) by rw [zanti]; exact neg_nonneg.mpr e)).2

theorem lifts_trim (l : LiftsOn b KESU.half) : Lifts (trim a b) := by
  have z : Lifts KESU.z := by zread [@Reads.kesu_z]
  have g : Lifts (gate a) := by
    unfold gate; simp only [div_eq_mul_inv]; zread
  refine LiftsOn.glue₂ (.lt (.const 0) z) (.lt z (.const (mon a)))
    (fun x _ => (lt_or_ge 0 _).imp_right fun e => e.trans_lt (mon_pos _))
    (((z.post g).restrict _).smul (l.mono fun _ h => h.2.le))
    ((LiftsOn.const 0).congr fun _ h => (trim_zero h.2.le).symm)

theorem lifts_clip (lb : LiftsOn b KESU.half) (lc : LiftsOn c KESU.half) :
    Lifts (clip a b c) := (lifts_trim lb).add (lifts_anti.post (lifts_trim lc))

theorem siren_sub : siren b x - siren c x = siren (fun y => b y - c y) x := by
  simp only [siren, beat, integralZ_sub, smul_sub, mul_sub]

/-- Input slab budget. -/
structure Level (b c : KESU → KC) (t : K) (p : ℝ) : Prop where
  lb : LiftsOn b KESU.half
  lc : LiftsOn c KESU.half
  bd : ∀ x ∈ KESU.half, Span t x.1 → Price p (b x) ∧ Price p (c x)

namespace Level

variable {t : K} (d : Level b c t p)
include d

theorem lifts : Lifts (clip a b c) := lifts_clip d.lb d.lc

theorem price : ∀ x, Span t x.1 → Price p (clip a b c x) := by
  refine split fun x hx => ?_
  rw [front hx, back hx]
  exact ⟨fun h => price_trim (d.bd x hx h).1, fun h => price_trim (d.bd x hx h).2⟩

variable [GenericTheory] [KAreaRender] [IntegrationTheory] {h : ℝ}

theorem responds : Lifts (reply a b c) := lifts_siren d.lifts

theorem budget (q) : Price p (reply a b c (t,q)) :=
  price_siren d.lifts _ fun _ hs _ => d.price _ hs

variable [KAreaSym] [KAreaPolar]

theorem gap {a'} (h₀ : 0 < h) (ha : 2*h < a) (ha' : 2*h < a') (q) :
    Price (h+p) (reply a b c (t,q) - reply a' b c (t,q)) := by
  rw [reply, reply, siren_sub]
  refine thin_siren h₀ (d.lifts.sub d.lifts) _
    (fun _ hs _ => (d.price _ hs).sub (d.price _ hs)) ?_
  refine split fun y hy => ?_
  rw [front hy, front hy, back hy, back hy, zanti, high_neg_iff]
  have aux (b) (k : trim a b y - trim a' b y ≠ 0) : High (2*h) (KESU.z y) := by
    by_contra e
    exact k (by rw [trimmed hy (fun j => e (j.high ha)),
      trimmed hy (fun j => e (j.high ha')), sub_self])
  exact ⟨aux _, aux _⟩

/-- Uniform limit on the spatial sphere. -/
theorem limit : ∃ f : KS3 → KC, Lifts f ∧ ∀ {a h}, 0 < h → 2*h < a →
    ∀ q, Price (h+p) (reply a b c (t,q) - f q) := by
  have cau q : PriceCauchy (fun n => reply n b c (t,q)) := by
    intro r
    obtain ⟨h,rh⟩ := exists_gt (max 0 (r-p))
    obtain ⟨n,hn⟩ := exists_nat_gt (2*h)
    refine ⟨n, fun i hi j hj => (d.gap (max_lt_iff.mp rh).1 (hn.trans_le (by exact_mod_cast hi))
      (hn.trans_le (by exact_mod_cast hj)) q).mono (by karith [(max_lt_iff.mp rh).2])⟩
  choose f hf using fun q => (cau q).complete
  have cl {a h} (h₀ : 0 < h) (ha : 2*h < a) (q) : Price (h+p) (reply a b c (t,q) - f q) :=
    ((hf q).sub_price ((tendsto_natCast_atTop_atTop.eventually (Filter.eventually_gt_atTop (2*h))).mono
      fun _ hn => d.gap h₀ hn ha q)).sub_symm
  refine ⟨f, LiftsOn.limit fun r => ?_, cl⟩
  obtain ⟨h,rh⟩ := exists_gt (max 0 (r-p))
  obtain ⟨a,ha⟩ := exists_gt (2*h)
  exact ⟨_, ((LiftsOn.const t).pair .id).post d.responds, fun q _ =>
    (cl (max_lt_iff.mp rh).1 ha q).mono (by karith [(max_lt_iff.mp rh).2])⟩

end Level
end

section

variable [Zoom] {b c v w : KESU → KC} {φ f : KS3 → KC} {t : K} {a h p r : ℝ}

/-- Input side of weak identity. -/
def call (b c : KESU → KC) (t : K) (φ : KS3 → KC) :=
  (2*K.pi)⁻¹ • ∫ᶻ s in 0..2*K.pi, echoPhase s * probe b c (t-s) (KS3.sine s φ)

theorem call_sub : call b c t φ - call v w t φ =
    call (fun x => b x - v x) (fun x => c x - w x) t φ := by
  simp only [call, probe, sub_mul, sub_add_sub_comm, integralZ_sub, smul_sub, mul_sub]

theorem slice (lb : LiftsOn b KESU.half) (t) : LiftsOn (fun q => b (t,q)) KS3.half :=
  lb.comp ((LiftsOn.const t).pair .id) fun _ h => h

theorem price_sine [GenericTheory] [KAreaRender] (l : Lifts φ)
    (bd : ∀ q, Price r (φ q)) (s q) : Price r (KS3.sine s φ q) :=
  pc_smul (.sin _) (keep probPrice ((by zread [@Reads.polar,lifts_qmul] :
    Lifts (fun n => KS3.polar (-s) n * q)).post l) fun _ _ => bd _)

theorem lifts_sine [KS3.SineTheory] (l : Lifts φ) :
    Lifts (fun y : KESU => KS3.sine y.1 φ y.2) :=
  (KS3.SineTheory.forTarget KC).lifts_sine l

theorem sine_slice [KS3.SineTheory] (l : Lifts φ) (s) : Lifts (KS3.sine s φ) :=
  ((LiftsOn.const _).pair .id).post (lifts_sine l)

variable [GenericTheory] [KAreaRender] [KS3.SineTheory]

theorem lifts_probe (lb : LiftsOn b KESU.half) (lc : LiftsOn c KESU.half) (l : Lifts φ) (t) :
    Lifts (fun s => probe b c (t-s) (KS3.sine s φ)) :=
  LiftsOn.integralZ_finite (((lb.comp (((LiftsOn.const t).sub LiftsOn.id.fst).pair
    LiftsOn.id.snd) (fun _ h => h.2)).mul ((lifts_sine l).restrict _)).add
    ((lc.comp (((LiftsOn.const t).sub LiftsOn.id.fst).pair LiftsOn.id.snd)
      (fun _ h => h.2)).mul ((LiftsOn.id.fst.pair (LiftsOn.id.snd.post lifts_opposite)).post
        (lifts_sine l))))

variable [IntegrationTheory]

theorem Level.weak [KAreaSym] (d : Level b c t p) (l : Lifts φ) (a : ℝ) :
    (∫ᶻ q, reply a b c (t,q) * φ q ∂kArea3) = call (trim a b) (trim a c) t φ := by
  simp only [reply, siren, smul_mul_assoc, integralZ_smul, ← integralZ_mul_const_c, call]
  rw [integralZ_swap_finite]
  · congr 1
    refine integralZ_congr fun s _ => ?_
    let f q := clip a b c (t-s,q)
    have lf : Lifts f := ((LiftsOn.const _).pair .id).post d.lifts
    change (∫ᶻ q, echoPhase s * KS3.sine s f q * φ q ∂kArea3) = _
    simp only [mul_assoc, integralZ_const_mul_c]
    rw [KS3.SineTheory.sine_adjoint lf l, kArea3_split_neg (lf.mul (sine_slice l s)),
      ← integralZ_add]
    congr 1
    refine integralZ_congr fun q hq => ?_
    have hx : (t-s,q) ∈ KESU.half := hq
    change clip a b c _ * _ + clip a b c (anti (t-s,q)) * _ = _
    rw [back hx, front hx]
  · exact ((((LiftsOn.const t).pair LiftsOn.id.fst).pair LiftsOn.id.snd).post
      (lifts_beat d.lifts)).mul (LiftsOn.id.fst.post l)

variable [KAreaPolar]

theorem Level.thin (hh : 0 < h) (d : Level b c t p) (l : Lifts φ) (bd : ∀ q, Price r (φ q))
    (sp : ∀ x ∈ KESU.half, ¬ High h (KESU.z x) → b x = 0 ∧ c x = 0) :
    Price (h+(p+r)) (call b c t φ) := by
  refine pc_smul coeffPrice (keep cyclePrice
    ((lifts_echoPhase.mul (lifts_probe d.lb d.lc l t)).restrict _) fun s hs =>
      pc_mul (phasePrice _) (thin_half hh (((slice d.lb _).mul
        ((sine_slice l s).restrict _)).add
          ((slice d.lc _).mul ((lifts_opposite.post (sine_slice l s)).restrict _))) ?_ ?_))
  · intro q hq
    obtain ⟨eb, ec⟩ := d.bd (t-s,q) hq (span _ hs)
    exact (eb.mul (price_sine l bd _ _)).add (ec.mul (price_sine l bd _ _))
  · intro q hq nz
    by_contra e
    obtain ⟨eb, ec⟩ := sp (t-s,q) hq e
    exact nz (by rw [eb, ec, zero_mul, zero_mul, add_zero])

variable [KAreaSym]

theorem Level.match_limit (d : Level b c t p) (l : Lifts φ) (lf : Lifts f)
    (cl : ∀ {a h}, 0 < h → 2*h < a → ∀ q, Price (h+p) (reply a b c (t,q) - f q)) :
    call b c t φ = ∫ᶻ q, f q * φ q ∂kArea3 := by
  obtain ⟨r,hr⟩ := ((compactZ_ksph _).image l).exists_price
  have bd q := hr (φ q) ⟨q, Set.mem_univ _, rfl⟩
  refine eq_of_price fun P => ?_
  obtain ⟨h,hP⟩ := exists_gt (max 0 (P-p-r))
  obtain ⟨hh,hP⟩ := max_lt_iff.mp hP
  obtain ⟨a,ha⟩ := exists_gt (2*h)
  refine Price.sub_trans (b := call (trim a b) (trim a c) t φ) ?_ ?_
  · rw [call_sub]
    refine (Level.thin (p := p) hh ⟨d.lb.sub ((lifts_trim d.lb).restrict _),
      d.lc.sub ((lifts_trim d.lc).restrict _), fun x hx ht => ?_⟩ l bd ?_).mono
        (by karith [hP])
    · obtain ⟨eb, ec⟩ := d.bd x hx ht
      exact ⟨eb.sub (price_trim eb), ec.sub (price_trim ec)⟩
    · intro x hx e
      have z : ¬ Price a (KESU.z x) := fun j => e (j.high (by karith [ha,hh]))
      exact ⟨sub_eq_zero.mpr (trimmed hx z).symm, sub_eq_zero.mpr (trimmed hx z).symm⟩
  · rw [← d.weak l a, ← integralZ_sub]
    simp only [← sub_mul]
    refine (keep ?_ (((((LiftsOn.const t).pair .id).post d.responds).sub lf).mul l)
      (fun q _ => (cl hh ha q).mul (bd q))).mono (by karith [hP])
    rw [kArea_mass]; exact .real _

variable [KAreaDetect]

theorem Level.close (d : Level b c t p) (g : Sound b c v w)
    (hh : 0 < h) (ha : 2*h < a) {q} (hq : q ∈ KS3.half) :
    Price (h+p) (reply a b c (t,q) - v (t,q)) ∧
    Price (h+p) (reply a b c (t,-q) - w (t,q)) := by
  obtain ⟨f,lf,cl⟩ := d.limit
  refine And.elim (fun e e' => ?_) (kHalf3_detect ((slice g.vplus.liftsOn t).sub (lf.restrict _))
    ((slice g.vminus.liftsOn t).sub ((lifts_opposite.post lf).restrict _)) ?_ q hq)
  · rw [sub_eq_zero.mp e, sub_eq_zero.mp e']
    exact ⟨cl hh ha _, cl hh ha _⟩
  intro h lh
  have eq := (g.weak t _ lh.ofK).trans (d.match_limit lh.ofK.liftsOn lf cl)
  rw [kArea3_split_neg (lf.mul lh.ofK.liftsOn), ← integralZ_add] at eq
  simp only [KC.smul_def, mul_comm (KC.ofK _), sub_mul, ← integralZ_add,
    sub_add_sub_comm, integralZ_sub]
  exact sub_eq_zero.mpr eq

theorem Level.price_pair (d : Level b c t p) (g : Sound b c v w) {q} (hq : q ∈ KS3.half) :
    Price p (v (t,q)) ∧ Price p (w (t,q)) := by
  obtain ⟨a,ha⟩ := exists_gt (2*(1 : ℝ))
  obtain ⟨e,e'⟩ := d.close g zero_lt_one ha hq
  constructor
  · rw [← sub_sub_cancel (reply a b c (t,q)) (v (t,q))]
    exact (d.budget _).sub (e.mono (by karith))
  · rw [← sub_sub_cancel (reply a b c (t,-q)) (w (t,q))]
    exact (d.budget _).sub (e'.mono (by karith))

end

/-! ## Saturation -/

section

variable [Request] [Design] [Block] [Loom] {P : Plan} {ν : Phase} {k a : ℝ}
  {x y : KESU} {b c v w : KESU → KC}

local notation "L" => P.s.L
local notation "p" => P.p
variable (g : P.Valid k)
include g

theorem sensed_half (hy : y ∈ sensed L p x) : x ∈ KESU.half ↔ y ∈ KESU.half := by
  by_cases hr : Rim L p x
  · change 0 ≤ KESU.z x ↔ 0 ≤ KESU.z y
    rw [← cos_χ, ← cos_χ, hy.2 hr]
  exact hy.1.z_nonneg_iff g.width g.pos hr

theorem not_trim (hr : ¬ Rim L p x) (ha : p+k ≤ a) : ¬ Price a (KESU.z x) := by
  intro hz
  apply hr
  rw [Rim, div_eq_mul_inv]
  exact ((price_z_iff.mp hz).mul (g.strip.floor _)).mono (by karith [ha])

variable [ChartTheory] [LocalTheory] [Rays.Theory]

/-- Saturation: the full wavefront rule is equivalent to its
sensed version at every point on the doubled cylinder. -/
theorem saturated (lb : Lifts b) :
    Sparse P ν b ↔ ∀ x ξ, Saw L p x b ξ → Cert P ν x ξ := by
  have l x := (chart_lens g.width g.pos x).quiet.1.post lb
  constructor
  · intro h x ξ z
    by_cases r : Rim L p x
    · obtain ⟨a,w⟩ := WF.of_snd (saw_rim r |>.mp z).2 (l x) (mem_tile.mpr Price.zero)
      refine (h x _ w).slide g (.refl x) ?_
      simp only [mute, ite_eq_left r, sub_self]; exact .zero
    · exact h x ξ ((saw_not_rim r).mp z)
  · intro h x ξ w
    by_cases r : Rim L p x
    · obtain ⟨a,ha,w'⟩ := w.snd (l x)
      have adj : Adj L p x (chart L p x (a,0)) := adj_chart g.width g.pos ⟨ha,.zero⟩
      have r' := (adj.rim_iff g.width g.pos).mp r
      refine (h _ (0,ξ.2) ((saw_rim r').mpr ⟨rfl,?_⟩)).slide g (adj.symm g.width g.pos) ?_
      · simp only [rim_edge g.width g.pos r ha]; exact w'
      · simp only [mute, ite_eq_left r, ite_eq_left r', sub_self]; exact .zero
    · exact h x ξ ((saw_not_rim r).mpr w)

variable [BasicPaletteTheory]

theorem sparse_trim [SymmTheory] (lb : LiftsOn b KESU.half) (h : P.Hue ν b) (ha : p+k ≤ a) :
    Sparse P ν (trim a b) := by
  refine (saturated g (lifts_trim lb)).mpr fun x ξ w => ?_
  by_cases hx : x ∈ KESU.half
  · suffices z : Saw L p x b ξ from
      ⟨fun hc => h.core_saw g lb hx hc z, fun hc => h.allow x hx hc ξ z⟩
    by_cases hr : Rim L p x
    · refine Saw.of_const_mul (z := (gate a (KESU.z x) : KC))
        ((saw_congr g.width g.pos ?_ ξ).mp w)
      intro y hy
      rw [trim, KC.smul_def, ← cos_χ, hy.2 hr, cos_χ]
    · refine (saw_congr g.width g.pos ?_ ξ).mp w
      exact fun y hy => trimmed ((sensed_half g hy).mp hx)
        (not_trim g (mt (hy.1.rim_iff g.width g.pos).mpr hr) ha)
  · refine False.elim (not_saw_zero ((saw_congr g.width g.pos ?_ ξ).mp w))
    intro y hy
    have hn : ¬ 0 ≤ KESU.z y := mt (sensed_half g hy).mpr hx
    exact trim_zero ((le_of_not_ge hn).trans (mon_pos _).le)

/-- Passing the rule to a uniform approximation
on the sensed part of a patch. -/
theorem hue_limit (lv : LiftsOn v KESU.half)
    (approx : ∀ t : K, ∀ r : ℝ, ∃ b, Lifts b ∧ Sparse P ν b ∧
      ∀ y ∈ KESU.half, Price 0 (y.1-t) → Price r (b y - v y)) :
    P.Hue ν v := by
  suffices c : ∀ x ∈ KESU.half, ∀ ξ, Saw L p x v ξ → Cert P ν x ξ from
    Plan.Hue.of_core_saw g lv (fun _ h e _ w => (c _ h _ w).core e)
      fun _ h e _ w => (c _ h _ w).polar e
  intro x hx ξ z
  have aux {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
      [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
      {map : A → KESU} {η : A} (l : LiftsOn map (tile A))
      (m : Set.MapsTo map (tile A) (sensed L p x))
      (w : WF (v ∘ map) η) (copy : ∀ b, WF (b ∘ map) η → Saw L p x b ξ) :
      Cert P ν x ξ := by
    have hm : Set.MapsTo map (tile A) KESU.half := fun _ h => (sensed_half g (m h)).mp hx
    let Q f := WF f η → Cert P ν x ξ
    refine Exists.elim (w.of_approx (P := Q) (lv.comp l hm) ?_) (fun _ h => h.1 h.2)
    intro s _ sub r
    obtain ⟨b,lb,sp,cl⟩ := approx x.1 r
    exact ⟨_, fun w => (saturated g lb).mp sp x ξ (copy b w), l.post lb,
      fun _ h => cl _ (hm (sub h)) (((m (sub h)).1.price_time_base g.width).mono g.pos.le)⟩
  have l := (chart_lens g.width g.pos x).quiet.1
  by_cases r : Rim L p x
  · obtain ⟨e,w⟩ := (saw_rim r).mp z
    exact aux (map := edge L p x)
      (l.comp ((LiftsOn.const _).pair .id) (fun _ h => ⟨.zero,h⟩))
      (fun _ h => ⟨adj_edge g.width g.pos h, fun _ => χ_edge g.width g.pos r h⟩)
      w (fun _ w => (saw_rim r).mpr ⟨e,w⟩)
  · exact aux l (fun _ h => ⟨adj_chart g.width g.pos h, fun j => (r j).elim⟩)
      ((saw_not_rim r).mp z) (fun _ => (saw_not_rim r).mpr)

end

section

variable [Zoom] {b c v w : KESU → KC} {t : K} {p : ℝ}

theorem Span.price {s u : K} (h : Span t u) (ht : Price 0 (t-s)) : Price 0 (u-s) := by
  have d : Price 0 (t-u) := (show Price 0 (2*K.pi) by zprice [Price.real Real.pi]).of_le
    (sub_nonneg.mpr h.2) (sub_le_comm.mp h.1)
  exact d.sub_symm.sub_trans ht

theorem level_exists [GenericTheory] [IntegrationTheory] [KAreaRender]
    (g : Sound b c v w) (t : K) :
    ∃ p, ∀ u, Price 0 (u-t) → Level b c u p := by
  let m := mon (-1)
  let μ := boxZ (t-m) (t+m)
  have k := (MeasureZ.Finite.compact_set (μ := μ)).prod compactZ_ks3_half
  obtain ⟨p,d⟩ := (k.image ((g.plus.liftsOn.pair g.minus.liftsOn).mono
    (fun _ h => h.2))).exists_price
  refine ⟨p, fun u hu => ⟨g.plus.liftsOn,g.minus.liftsOn,fun x hx s =>
    d _ ⟨x,⟨?_,hx⟩,rfl⟩⟩⟩
  have e := abs_lt.mp (thin_lt ((s.price hu).high (by norm_num : (-1:ℝ) < 0)))
  change -m < _ ∧ _ < m at e
  rw [show μ.set = Set.Icc (t-m) (t+m) from interval (by karith [e.1,e.2])]
  exact ⟨by karith [e.1], by karith [e.2]⟩

end
section

variable [Request] [Design] [Block] [Loom]
variable [KBridgeTheory] [KS3.SineTheory] [IntegrationTheory] [GenericTheory]
variable [ArcTheory] [ElemTheory] [FourierTheory]
variable [SymmTheory] [LocalTheory] [ChartTheory] [Rays.Theory] [WindowTheory]
variable [BasicPaletteTheory]

theorem hue {b c v w} {P : Plan} {k ν} (s : Sound b c v w) (g : P.Valid k)
    (pb : P.Paint ν b) (pc : P.Paint ν c) : P.Hue ν v ∧ P.Hue ν w := by
  have lb := s.plus.liftsOn
  have lc := s.minus.liftsOn
  have approx (t : K) (r : ℝ) : ∃ b, Lifts b ∧ Sparse P ν b ∧
      ∀ y ∈ KESU.half, Price 0 (y.1-t) → Price r (b y - v y) ∧ Price r (b (anti y) - w y) := by
    obtain ⟨p,d⟩ := level_exists s t
    obtain ⟨h,h₀⟩ := exists_gt (max 0 (r-p))
    obtain ⟨hh,e⟩ := max_lt_iff.mp h₀
    obtain ⟨a,h₁⟩ := exists_gt (max (2*h) (P.p+k))
    obtain ⟨ha,hk⟩ := max_lt_iff.mp h₁
    have sp : Sparse P ν (clip a b c) :=
      (sparse_trim g lb pb.toWash.hue hk.le).add
        ((sparse_trim g lc pc.toWash.hue hk.le).antipodal g (lifts_trim lc))
    refine ⟨_, lifts_siren (lifts_clip lb lc), sp.echo g (lifts_clip lb lc), ?_⟩
    rintro ⟨u,q⟩ hq hu
    obtain ⟨v1,v2⟩ := (d u hu).close s hh ha (q := q) hq
    exact ⟨v1.mono (by karith [e]), v2.mono (by karith [e])⟩
  refine ⟨hue_limit g s.vplus.liftsOn ?_, hue_limit g s.vminus.liftsOn ?_⟩
  · intro t r
    obtain ⟨b,l,p,h⟩ := approx t r
    exact ⟨_,l,p,fun _ hx e => (h _ hx e).1⟩
  · intro t r
    obtain ⟨b,l,p,h⟩ := approx t r
    exact ⟨_,lifts_anti.post l,p.antipodal g l,fun _ hx e => (h _ hx e).2⟩

end

/-! ## Across a rephasing -/

section

variable [Request] [Design] [Block] {g : K → K} {f : K → K → K}
  {b c v w : K → KESU → KC}

theorem band_add (h : Band f b) (j : Band f c) : Band f (fun t x => b t x + c t x) where
  price s := by
    obtain ⟨p,m⟩ := h.price s
    obtain ⟨q,n⟩ := j.price s
    exact ⟨min p q, fun _ ht x hx => ((m _ ht x hx).mono (min_le_left ..)).add
      ((n _ ht x hx).mono (min_le_right ..))⟩
  arc s r hr n hn kn := (h.arc s r hr n hn kn).add (j.arc s r hr n hn kn)

variable [StepTheory]

theorem anti_turn (h : Step g) (x) : anti (turn g x) = turn g (anti x) := by
  have e y : anti y = KESU.mirror (KESU.inversion y) := by
    simp only [anti, KESU.mirror, KESU.inversion, KS3.mirror, inv_inv]
  rw [e, h.inversion_turn, h.mirror_turn, ← e]

theorem band_anti (m : StepArc f) (h : Band f b) : Band f (fun t => b t ∘ anti) where
  price s := (h.price s).imp fun _ d _ ht x hx => d _ ht (anti x) hx
  arc s r hr n hn kn := by
    have r' : K.pi-r ∈ Set.Icc 0 K.pi := ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
    have hn' : Arc (fun t => -n t) := hn.ksph_val.neg
    have kn' t (ht : t ∈ delta) : -n t ∈ kBall 18 (-n 0) := by
      obtain ⟨p,hp,e⟩ := kn t ht
      refine ⟨p,hp, show Price p (-(n t).val - -(n 0).val) from ?_⟩
      rw [neg_sub_neg]; exact Price.sub_symm e
    refine (h.arc s _ r' _ hn' kn').congr fun t ht => ?_
    dsimp only
    rw [Function.comp_apply, anti_turn (m.ok ht), anti,
      show K.pi-r = -(r-K.pi) by karith, KS3.polar_neg, twice, polar_flip]

theorem band_shift (m : StepArc f) (h : Band f b) {d} (hd : K.sin d = 0) :
    Band f (fun t => b t ∘ KESU.shift d) where
  price s := (h.price (s+d)).imp fun _ e _ ht x hx => e _ ht (KESU.shift d x) (by
    simp only [KESU.shift, add_sub_add_right_eq_sub]; exact hx)
  arc s r hr n hn kn :=
    (h.arc (s+d) r hr n hn kn).congr fun t ht => by
      rw [Function.comp_apply, (m.ok ht).shift_turn hd]
      rfl

theorem band_fold (m : StepArc f) (h : Band f b) : Band f (fun t => b t ∘ fold) := by
  have z : K.sin (-K.pi) = 0 := by rw [K.sin_neg, K.sin_pi, neg_zero]
  simpa only [Function.comp_def, fold, anti, KESU.shift, sub_eq_add_neg] using
    band_shift m (band_anti m h) z

theorem price_z (h : Step g) {p x} (e : Price p (KESU.z x)) :
    Price p (KESU.z (turn g x)) := by
  rw [← sub_add_cancel (KESU.z (turn g x)) (KESU.z x)]
  exact ((h.price_z_turn e).mono (by karith)).add e

variable [ElemTheory] {a : ℝ}

theorem arc_gate (m : StepArc f) {x} (hx : x ∈ KESU.half) :
    Arc (fun t => gate a (KESU.z (turn (f t) x))) := by
  by_cases e : Price a (KESU.z x)
  · have z : Arc (fun t => KESU.z (turn (f t) x)) :=
      (m.walk.arc_turn x).snd.ksph_val.apply 3
    simp only [gate, div_eq_mul_inv]
    refine Arc.smoothTransition ((z.mul (.const _)).sub (.const _)) fun t ht => ?_
    zprice [price_z (m.ok ht) e, price_z (m.ok zero_mem_delta) e, ExactPrice.mon a]
  refine (Arc.const 1).congr fun t ht => Eq.symm (gate_one
    (((m.ok ht).z_turn_nonneg x).mpr hx) fun j => e ?_)
  rw [← (m.ok ht).inv_turn x]
  exact price_z (m.ok ht).inv j

theorem band_trim (m : StepArc f) (h : Trail f b) : Band f (fun t => trim a (b t)) where
  price s := by
    obtain ⟨p,d⟩ := h.price s
    refine ⟨p, fun t ht x hx => ?_⟩
    rcases le_total 0 (KESU.z x) with e|e
    · exact price_trim (d _ ht x e hx)
    · rw [trim_zero (e.trans (mon_pos _).le)]; exact .zero
  arc s r hr n hn kn := by
    rcases le_or_gt r (K.pi/2) with e|e
    · have j : r ∈ Set.Icc 0 (K.pi/2) := ⟨hr.1,e⟩
      refine Arc.smul ?_ (h.arc s r j n hn kn)
      refine (arc_gate (a := a) m (x := (s, KS3.polar r (n 0))) (polar_half j _)).congr
        fun t _ => ?_
      simp only [turn, KESU.z, KESU.chi, KS3.z_polar, KS3.chi_polar _ hr.1 hr.2]
    · refine (Arc.const 0).congr fun t ht => (trim_zero
        ((le_of_not_ge ?_).trans (mon_pos _).le)).symm
      rw [(m.ok ht).z_turn_nonneg]
      change ¬ 0 ≤ KS3.z _
      rw [KS3.z_nonneg_iff, KS3.chi_polar _ hr.1 hr.2]
      exact not_le.mpr e

variable [RideTheory] [KBridgeTheory] [GenericTheory] [IntegrationTheory]

theorem arc_reply (s : ∀ t ∈ delta, Sound (b t) (c t) (v t) (w t))
    (m : StepArc f) (h : Trail f b) (j : Trail f c) (x) :
    Arc (fun t => reply a (b t) (c t) (turn (f t) x)) := by
  have u : Band f (fun t => clip a (b t) (c t)) :=
    band_add (band_trim m h) (band_anti m (band_trim m j))
  have l (t) (ht : t ∈ delta) : Lifts (clip a (b t) (c t)) :=
    lifts_clip (s t ht).plus.liftsOn (s t ht).minus.liftsOn
  exact ((Arc.const _).smul ((RideTheory.ride m u l x).sub
    (RideTheory.ride m (band_fold m u) (fun t ht => lifts_fold.post (l t ht)) x))).congr
    fun t ht => (siren_pulse (l t ht) _).symm

theorem arc [KS3.SineTheory] (s : ∀ t ∈ delta, Sound (b t) (c t) (v t) (w t))
    (m : StepArc f) (h : Trail f b) (j : Trail f c) (x) (hx : x ∈ KESU.half) :
    Arc (fun t => v t (turn (f t) x)) ∧ Arc (fun t => w t (turn (f t) x)) := by
  obtain ⟨p,d⟩ := h.price x.1
  obtain ⟨q,e⟩ := j.price x.1
  suffices z : Arc (fun t => (v t (turn (f t) x), w t (turn (f t) x))) from ⟨z.fst, z.snd⟩
  refine arc_of_approx fun _ hr k => ?_
  obtain ⟨u,g⟩ := exists_gt (max 0 (k-min p q))
  obtain ⟨hu,hk⟩ := max_lt_iff.mp g
  obtain ⟨a,ha⟩ := exists_gt (2*u)
  refine ⟨_, (arc_reply (a := a) s m h j x).pair (arc_reply (a := a) s m h j (anti x)),
    fun t ht₀ => ?_⟩
  have ht : t ∈ delta := ht₀.high hr
  have m := m.ok ht
  have dt := ((m.price_time_turn (price_s x)).mono (by karith)).sub_trans (m.loose _)
  have l : Level (b t) (c t) (turn (f t) x).1 (min p q) :=
    ⟨(s t ht).plus.liftsOn,(s t ht).minus.liftsOn, fun y hy r =>
     ⟨(d t ht y hy (r.price dt)).mono (min_le_left ..),
      (e t ht y hy (r.price dt)).mono (min_le_right ..)⟩⟩

  obtain ⟨v1,v2⟩ := l.close (s t ht) hu ha ((m.z_turn_nonneg x).mpr hx)
  rw [← anti_turn m]
  exact ((v1.pair v2).mono (by karith [hk])).sub_symm

end

end Clip

variable [Request] [Design] [Block] [Loom]
variable [KBridgeTheory] [KS3.SineTheory] [IntegrationTheory] [GenericTheory]
variable [ArcTheory] [ElemTheory] [FourierTheory]
variable [SymmTheory] [LocalTheory] [ChartTheory] [Rays.Theory] [WindowTheory]
variable [StepTheory] [RideTheory] [BasicPaletteTheory]

public theorem coneTheory : ConeTheory where
  hue := Clip.hue
  arc := Clip.arc
  price g _ _ d := Clip.Level.price_pair ⟨g.plus.liftsOn,g.minus.liftsOn,d⟩ g

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Cone.coneTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone
