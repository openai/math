module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Shutter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCorePhaseSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.FinitePart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinCalc

/-!
# Probe potential in frequency space

ADS. Pair the Wigner function (with the determinant
weight) against functions of either the determinant or the twistor
pairing. We shall show, using shuttered packets, that we have two
compact frequency distributions, with sharp support information; it
remains then only to evaluate their logs. Here is that reduction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Blind

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Mem Pack
open ZoomCalc.Characteristic
open scoped ComplexConjugate

variable [Zoom]

-- Speed in Cartesian calculations. Cache instances; align module instances with additive groups.

attribute [scoped instance 1100] AddCommGroup.toAddCommMonoid

local macro "cache " A:term:max : command =>
  `(section
      @[reducible] scoped instance : Module K $A := inferInstance
      @[reducible] scoped instance : Cart $A := inferInstance
      @[reducible] scoped instance : RepsCart $A _ := inferInstance
    end)

cache K
cache KC
cache Sp
cache Y
cache Zond
cache Hel
cache PatchDom
cache PatchPos
cache PatchPS
cache (Y × Y)

open Wave.Mem.Edge Pack.Plane KSpin

/-- Vertical twistor corresponding to a spinor, to pair for the determinant. -/
def top (z : Sp) : Zond :=
  (0, antip z)

/-- Two real components. -/
def plane (c : KC) : Y := arr2 c.re c.im

def echo (B W : Zond) : Y := plane (twX B W)

/-- Determinant weight. -/
def heat (z : Sp) (W : Zond) : K := detSq (z,W.1) / 2

def heard (x y : Rad) (z : Sp) (B : Zond) : Y → KC :=
  fun ξ => push (fun W => heat z W • kwig x y W) (echo B) (ph ξ)

structure Audible (x y : Rad) (z : Sp) (B : Zond) : Prop where
  integ : IntegrableZ (kwig x y) volumeZ
  supp : BoundSupportZ (heard x y z B)

theorem orth_antip : KOrth antip :=
  fun z w => by rw [pairZ_spIP, pairZ_comm z w, pairZ_spIP, spIP_antip]

theorem free_top : FreeLin top where
  add _ _ := Prod.ext (add_zero _).symm (orth_antip.free.add ..)
  smul c _ := Prod.ext (smul_zero c).symm (orth_antip.free.smul ..)
  price hx := ⟨.zero, orth_antip.free.price hx⟩

theorem free_plane : FreeLin plane where
  add x y := by ext i; fin_cases i <;> simp [plane, arr2]
  smul c x := by ext i; fin_cases i <;> simp [plane, arr2]
  price hx i := by
    fin_cases i
    · exact hx.re
    · exact hx.im

theorem free_echo : FreeBil echo := free_twX.post free_plane

theorem norm_echo (B W : Zond) : knorm (echo B W) = (twX B W).abs := by
  simp only [knorm, echo, pairZ_y, KC.abs, KC.normSq_apply, sq]
  rfl

theorem sq_top (z : Sp) (W : Zond) :
    knorm (echo (top z) W) ^ 2 = detSq (z, W.1) := by
  rw [norm_echo, twX_eq]
  simp only [top, spIP_zero_left, zero_sub, ← spdet_eq, KC.abs_div,
    div_pow, KC.sq_abs, detSq]
  congr 1
  norm_num [KC.normSq_apply]

theorem heat_eq (z : Sp) (W : Zond) :
    heat z W = pairZ (echo (top z) W) (echo (top z) W) * 2⁻¹ := by
  rw [heat, ← sq_top, knorm_sq, div_eq_mul_inv]

theorem arc_heat {z : K → Sp} {W : K → Zond} (hz : Arc z) (hw : Arc W) :
    Arc (fun t => heat (z t) (W t)) := by
  simp_rw [heat_eq]
  have h := free_echo.arc (free_top.arc hz) hw
  exact (h.bilinear h pairZLinear).mul (.const _)

theorem lifts_heat (z : Sp) : Lifts (heat z) := by
  change Lifts (fun W => heat _ W)
  simp_rw [heat_eq]
  have h : Lifts (echo (top z)) := free_echo.lifts (.const _) .id
  exact (h.pairZ h).mul (.const _)

theorem heat_smul (z : Sp) (W : Zond) (c : K) :
    heat z (c • W) = c^2 * heat z W := by
  rw [heat_eq, heat_eq, free_echo.smul_right, pairZ_smul_left, pairZ_smul_right]
  ring

theorem two : ExactPrice 0 (2 : K) := by
  simpa [show (2:K) = 1+1 by norm_num] using ExactPrice.real (show (1+1 : ℝ) ≠ 0 by norm_num)

theorem price_heat {z : Sp} {W : Zond} {p : ℝ} (hz : Price 0 z) (hw : Price p W) :
    Price (2*p) (heat z W) := by
  rw [heat_eq]
  have h := free_echo.price (free_top.price hz) hw
  have g : Price 0 (2⁻¹ : K) := by simpa using two.low.inv
  exact ((h.pairZ h).mul g).mono (by ring_nf; exact le_rfl)

theorem lifts_echo (B : Zond) : Lifts (echo B) := free_echo.lifts (.const _) .id

theorem heard_zero (x y : Rad) (z : Sp) (B : Zond) :
    heard x y z B 0 = ∫ᶻ W, heat z W • kwig x y W := by simp [heard, push, ph]

section

variable [IntegrationTheory] {x y : Rad} {z : Sp} {B : Zond}

theorem onheat (h : IntegrableZ (kwig x y) volumeZ) (z : Sp) :
    Lifts (fun W => heat z W • kwig x y W) ∧ BoundSupportZ (fun W => heat z W • kwig x y W) := by
  obtain ⟨hl,p,hp⟩ := integrableZ_volumeZ.mp h
  exact ⟨(lifts_heat z).smul hl, p, fun W hn => hp W (right_ne_zero_of_smul hn)⟩

variable [GenericTheory] [ElemTheory]

theorem Audible.soft (h : Audible x y z B) : SoftZ (heard x y z B) := by
  obtain ⟨p,hp⟩ := h.supp
  obtain ⟨hl,hs⟩ := onheat h.integ z
  obtain ⟨q,hq⟩ := hs
  obtain ⟨b,hb⟩ := exists_price B
  apply PhaseBand.softZ (p := -p) (q := -(b+q))
  apply band_cf_push hl ⟨q,hq⟩ (lifts_echo B)
  · rw [neg_neg]; exact hp
  · rw [neg_neg]; exact fun W hn => free_echo.price hb (hq W hn)

variable [FourierTheory]

theorem Audible.test (h : Audible x y z B) {f : Y → K} (hf : Lifts f) :
    (∫ᶻ W, f (echo B W) • heat z W • kwig x y W) =
      ∫ᶻ a, f a • density (heard x y z B) a := by
  obtain ⟨hl,hs⟩ := onheat h.integ z
  have e := push_density hl hs (lifts_echo B) h.soft (fun _ => rfl) hf.ofK
  simp only [KC.smul_def, push] at e ⊢
  convert e using 1
  · exact integralZ_congr (fun _ _ => mul_comm ..)
  · exact integralZ_congr (fun _ _ => mul_comm ..)

variable [PolarTheory]

theorem arc_heard_log {g k : K → Rad} {z : K → Sp} {B : K → Zond}
    (h : ∀ t ∈ delta, Audible (g t) (k t) (z t) (B t))
    (a : Arc (fun t => heard (g t) (k t) (z t) (B t))) :
    Arc (fun t => logCF (heard (g t) (k t) (z t) (B t))) :=
  arc_logPair (arc_density (fun t ht => (h t ht).soft.lifts)
    (fun t ht => (h t ht).supp) a) (fun t ht => density_integrable (h t ht).soft)

open Filter

section

variable [PlaneTheory]

theorem Audible.cut (h : Audible x y z B) {c : K} (hc : 0 < c) :
    ∀ᶠ T in atTop, (∫ᶻ W, logCut T (c⁻¹ * knorm (echo B W)) • heat z W • kwig x y W) =
      logCF (heard x y z B) - K.log c • heard x y z B 0 := by
  obtain ⟨p,hp⟩ := h.supp
  obtain ⟨q,hq⟩ := exists_lt p
  filter_upwards [eventually_ge_atTop (c * mon q)] with T ht
  have t := (mul_pos hc (mon_pos q)).trans_le ht
  simp only [logCut_mul t (inv_pos.mpr hc), K.log_inv, ← sub_eq_add_neg, sub_smul, integralZ_sub]
  have t' := mul_pos (inv_pos.mpr hc) t
  rw [integralZ_smul, heard_zero,
    h.test (LiftsOn.id.knorm.post (Edge.lifts_logCut t')),
    cut_density h.soft t']
  intro ξ hn
  rw [lt_inv_mul_iff₀ hc]
  have d := ((hp ξ hn).knorm.high hq).abs_lt (ExactPrice.mon q).low
  rw [abs_of_pos (mon_pos q), abs_of_nonneg (knorm_nonneg _)] at d
  exact (mul_lt_mul_of_pos_left d hc).trans_le ht

omit [IntegrationTheory] [GenericTheory] [ElemTheory] [PolarTheory] [FourierTheory]
   [PlaneTheory] in
private theorem lim {g : K → KC} {a : KC} (h : ∀ᶠ t in atTop, g t = a) :
    atInfinity g = a := by
  have e : LimZ atTop g (atInfinity g) :=
    Classical.epsilon_spec ⟨a,fun _ => h.mono fun t ht => by rw [ht,sub_self]; exact Price.zero⟩
  symm
  apply eq_of_price
  intro p
  obtain ⟨_,ht,d⟩ := (h.and (e p)).exists
  exact ht ▸ d

theorem optic_formula {Z : Zond} {c : K}
    (hd : Audible x y Z.1 (top Z.1)) (hb : Audible x y Z.1 B)
    (hc : 0 < c) (he : c • Z = B) (L : K) :
    afOpt L x y Z =
      logCF (heard x y Z.1 (top Z.1)) - logCF (heard x y Z.1 B) +
        (L + K.log c - 1) • heard x y Z.1 B 0 := by
  apply lim
  filter_upwards [hd.cut zero_lt_one, hb.cut hc] with T d b
  simp only [inv_one, one_mul, K.log_one, zero_smul, sub_zero] at d
  rw [← d, ← (eq_sub_iff_add_eq.mp b), heard_zero,
    ← integralZ_smul, ← integralZ_smul, ← integralZ_add, ← integralZ_sub, ← integralZ_add]
  unfold afOptCut
  apply integralZ_congr
  intro W _
  dsimp only [afOptWeight, heat]
  rw [← he, free_echo.smul_left, knorm_smulK, abs_of_pos hc, inv_mul_cancel_left₀ hc.ne']
  rw [← norm_echo, ← sq_top, K.sqrt_sq (knorm_nonneg _)]
  module

end

end

variable {ε ℓ α : K} {Z : Zond}

def horn (α : K) (Z : Zond) : Zond := (α • Z.1, Z.2)

theorem probe_smul (ha : α ≠ 0) (Z : Zond) : α • probe α Z = horn α Z :=
  Prod.ext rfl (smul_inv_smul₀ ha _)

theorem weight_eq (ε L α : K) (Z W : Zond) :
    weight ε L α Z W =
      heat Z.1 W * (regLog ε (echo (top Z.1) W) - regLog ε (echo (horn α Z) W)
        + (L + K.log α - 1)) := by
  simp only [weight, regLog, ← knorm_sq, sq_top, heat]
  rw [norm_echo, KC.sq_abs, horn]
  ring

private theorem reg_ne (he : ε ≠ 0) (ξ : Y) : ε^2 + pairZ ξ ξ ≠ 0 := by
  rw [← knorm_sq]
  exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero he) (sq_nonneg _)).ne'

theorem lifts_reg (he : ε ≠ 0) : Lifts (regLog ε) :=
  (((LiftsOn.const _).add (LiftsOn.id.pairZ .id)).log
    (fun ξ _ => reg_ne he ξ)).div (.const _) (fun _ _ => two_ne_zero)

theorem lifts_weight (he : ε ≠ 0) (L α : K) (Z : Zond) :
    Lifts (weight ε L α Z) := by
  change Lifts (fun W => weight _ _ _ _ W)
  simp only [weight_eq]
  exact (lifts_heat _).mul ((((lifts_echo _).post (lifts_reg he)).sub
    ((lifts_echo _).post (lifts_reg he))).add (.const _))

theorem reg_smul (he : ε ≠ 0) (hl : ℓ ≠ 0) (ξ : Y) :
    regLog ε (ℓ • ξ) = regLog (ε/ℓ) ξ + K.log (ℓ^2)/2 := by
  rw [regLog, regLog, pairZ_smul_left, pairZ_smul_right, ← add_div,
    ← K.log_mul (reg_ne (div_ne_zero he hl) ξ) (pow_ne_zero _ hl)]
  congr 2
  rw [add_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hl),
    ← mul_assoc, ← sq, mul_comm (pairZ ξ ξ)]

theorem weight_smul (he : ε ≠ 0) (hl : ℓ ≠ 0) (L α : K) (Z W : Zond) :
    weight ε L α Z (ℓ • W) = ℓ^2 * weight (ε/ℓ) L α Z W := by
  rw [weight_eq, weight_eq, heat_smul, free_echo.smul_right, free_echo.smul_right,
    reg_smul he hl, reg_smul he hl, add_sub_add_right_eq_sub, mul_assoc]

section

variable [IntegrationTheory] [GenericTheory] [ElemTheory] [PolarTheory] [FourierTheory]
variable {x y : Rad} {z : Sp} {B : Zond}

theorem Audible.clip (h : Audible x y z B) (a : ℝ) :
    ∃ b, ∀ ε : K, ε ≠ 0 → Price b ε →
      Price a (logCF (heard x y z B) -
        ∫ᶻ W, regLog ε (echo B W) • heat z W • kwig x y W) := by
  have s := soft_density h.soft
  obtain ⟨p,hp⟩ := s.boundSupportZ
  obtain ⟨q,hq⟩ : ∃ q, Price q (density (heard x y z B)) := by
    obtain ⟨S,hc,_,hs⟩ := s.boundSupportZ.hasCompactSupport
    obtain ⟨q,hq⟩ := hc.exists_price_image (s.lifts.restrict S)
    refine ⟨q, fun ξ => ?_⟩
    by_cases e : density (heard x y z B) ξ = 0
    · rw [e]; exact Price.zero
    · exact hq ξ (hs ξ trivial e)
  refine ⟨a-p-q, fun ε he pe => ?_⟩
  rw [h.test (lifts_reg he)]
  exact ((price_regPair_error s.lifts hp hq he pe).mono
    (show a ≤ a-p-q+p+q by linarith only)).sub_symm

theorem optic_clip [PlaneTheory]
    (hd : Audible x y Z.1 (top Z.1)) (hb : Audible x y Z.1 (horn α Z))
    (ha : 0 < α) (hl : ℓ ≠ 0) (L : K) (a : ℝ) :
    ∃ b, ∀ ε : K, ε ≠ 0 → Price b ε →
      Price a (afOpt L x y (probe α Z) - ∫ᶻ W, weight (ε/ℓ) L α Z W • kwig x y W) := by
  obtain ⟨u,hu⟩ := hd.clip a
  obtain ⟨v,hv⟩ := hb.clip a
  obtain ⟨q,hq⟩ := exists_price (ℓ⁻¹)
  refine ⟨max u v - q, fun ε he pe => ?_⟩
  have p : Price (max u v) (ε/ℓ) := by
    rw [div_eq_mul_inv]
    exact (pe.mul hq).mono (by simp)
  have d := hu _ (div_ne_zero he hl) (p.mono (le_max_left ..))
  have b := hv _ (div_ne_zero he hl) (p.mono (le_max_right ..))
  rw [optic_formula (Z := probe α Z) hd hb ha (probe_smul ha.ne' Z), heard_zero]
  simp only [weight_eq, mul_comm (heat ..), mul_smul, add_smul, sub_smul,
    integralZ_add, integralZ_sub, integralZ_smul, probe]
  convert d.sub b using 1
  abel

end

/-! ## Interference price

An inverse-frequency kernel, with subtraction at zero in the definition.
Use it on a distant annular support; gain a price for the ratio
of the thickness to the radius.
-/

structure Annulus (r : ℝ) (M : Y → KC) : Prop where
  radius (ξ : Y) : M ξ ≠ 0 → ExactPrice (-r) (knorm ξ)
  width (ξ ξ' : Y) : M ξ ≠ 0 → M ξ' ≠ 0 → Price 0 (knorm ξ - knorm ξ')

namespace Annulus

variable {r : ℝ} {M : Y → KC}

theorem zero (h : Annulus r M) : M 0 = 0 := by
  by_contra hn
  exact (h.radius _ hn).low.ne_zero knorm_zero

open Set

theorem bounds (h : Annulus r M) {p : ℝ} (rp : -r < p) (hp : p < 0) :
    ∃ a b : K, 0 ≤ a ∧ 0 < b ∧ Price p (b-a) ∧
      ∀ ξ, M ξ ≠ 0 → knorm ξ ∈ Ioo a b := by
  by_cases e : ∃ ξ, M ξ ≠ 0
  · obtain ⟨η,he⟩ := e
    have w := mon_pos p
    refine ⟨knorm η - mon p, knorm η + mon p, ?_, add_pos_of_nonneg_of_pos (knorm_nonneg _) w,
      ?_, fun ξ hn => ?_⟩
    · have i := ((Price.mon p).high rp).abs_lt (h.radius _ he).low
      rw [abs_of_nonneg (knorm_nonneg _), abs_of_pos w] at i
      exact sub_nonneg.mpr i.le
    · rw [add_sub_sub_cancel]
      exact (Price.mon p).add (Price.mon p)
    · have i := ((h.width _ _ hn he).high hp).abs_lt (ExactPrice.mon p).low
      rw [abs_of_pos w, abs_sub_lt_iff] at i
      exact ⟨sub_lt_comm.mp i.2, sub_lt_iff_lt_add'.mp i.1⟩
  · exact ⟨0,mon p,le_rfl,mon_pos p, by rw [sub_zero]; exact Price.mon p,
      fun ξ hn => (e ⟨ξ,hn⟩).elim⟩

variable [IntegrationTheory] [GenericTheory]

theorem price_rad' (h : Annulus r M) {q : ℝ} (hl : Lifts M) (hm : Price q M) (t : K) :
    Price (r+q) (rad' M t) := by
  rw [rad', h.zero, sub_zero, Edge.rad, ← integralZ_smul, ← zero_add (r+q)]
  apply price_integralZ_finite
  · rw [circleZ_mass]; exact Price.one
  · exact (LiftsOn.const _).smul
      (((LiftsOn.const t).smul (lifts_yDir.restrict _)).post hl)
  · intro θ _
    by_cases he : M (t • yDir θ) = 0
    · rw [he, smul_zero]; exact Price.zero
    · have g := (h.radius _ he).low
      rw [knorm_smulK, knorm_yDir, mul_one] at g
      have lt : Low (-r) t := g.of_abs_le (abs_abs t).le
      simpa only [neg_neg] using lt.inv.smul (hm (t • yDir θ))

variable [PlaneTheory] [PolarTheory] [ElemTheory] [FourierTheory]

theorem price_log (h : Annulus r M) (hr : 0 < r) (hs : SoftZ M) {q : ℝ} (hm : Price q M) :
    Price (r+q) (logCF M) := by
  apply Price.close
  intro s hs'
  obtain ⟨p,hp,hp'⟩ := exists_between
    (max_lt (neg_neg_of_pos hr) (sub_neg.mpr hs'))
  obtain ⟨rp,sp⟩ := max_lt_iff.mp hp
  obtain ⟨a,b,ha,hb,hw,hbds⟩ := h.bounds rp hp'
  have z : ∫ᶻ t in 0..a, rad' M t = 0 := by
    refine (integralZ_congr' ?_).trans (integralZ_zero _)
    intro t ht
    rw [boxZ_set_k,uIcc_of_le ha] at ht
    have e (θ) : M (t • yDir θ) = 0 := by
      by_contra hn
      apply (hbds _ hn).1.not_ge
      rw [knorm_smulK, knorm_yDir, mul_one, abs_of_nonneg ht.1]
      exact ht.2
    simp only [rad', Edge.rad, e, integralZ_zero, h.zero, sub_zero, smul_zero]
  have g := finitePart_log hs hb (fun ξ hn => (hbds ξ hn).2)
  rw [finitePart_rad, ← boxZ_add_k (b := a) ((lifts_rad' hs).restrict _), z, zero_add,
    h.zero, smul_zero, zero_sub] at g
  rw [← neg_neg (logCF _), ← g]
  apply Price.neg
  apply Price.mono _ (sub_lt_iff_lt_add.mp sp).le
  exact price_integralZ_finite (by rw [boxZ_mass_k]; exact hw)
    ((lifts_rad' hs).restrict _) (fun t _ => h.price_rad' hs.lifts hm t)

end Annulus

/-! ## Arc reduction -/

structure Sound (x y : K → Rad) (z : K → Sp) (B : K → Zond) : Prop where
  all (t) : t ∈ delta → Audible (x t) (y t) (z t) (B t)
  arc : Arc (fun t => heard (x t) (y t) (z t) (B t))

section

variable [IntegrationTheory] [GenericTheory] [PlaneTheory] [PolarTheory] [ElemTheory] [FourierTheory]

theorem optic_arc {x y : K → Rad} {Z B : K → Zond} {c : K → K}
    (hd : Sound x y (fun t => (Z t).1) (fun t => top (Z t).1))
    (hb : Sound x y (fun t => (Z t).1) B)
    (hc : Arc (fun t => K.log (c t)))
    (he : ∀ t ∈ delta, 0 < c t ∧ c t • Z t = B t) (L : K) :
    Arc (fun t => afOpt L (x t) (y t) (Z t)) := by
  have h := (arc_heard_log hd.all hd.arc).sub (arc_heard_log hb.all hb.arc)
  refine (h.add ((((Arc.const L).add hc).sub (.const 1)).smul (hb.arc 0))).congr ?_
  intro t ht
  exact (optic_formula (hd.all t ht) (hb.all t ht) (he t ht).1 (he t ht).2 L).symm

end

theorem fixed_sound [IntegrationTheory] [ElemTheory]
    {x y : Rad} {z : K → Sp} {B : K → Zond} {r p : ℝ}
    (hw : IntegrableZ (kwig x y) volumeZ)
    (sw : ∀ W, kwig x y W ≠ 0 → Price (-r) W)
    (az : Arc z) (ab : Arc B)
    (inc : ∀ t ∈ delta, Price (r+p) (B t - B 0))
    (supp : ∀ t ∈ delta, ∀ ξ, heard x y (z t) (B t) ξ ≠ 0 → Price (-p) ξ) :
    Sound (fun _ => x) (fun _ => y) z B where
  all t ht := ⟨hw,_,supp t ht⟩
  arc ξ := by
    by_cases h : Price (-p) ξ
    case neg =>
      refine (Arc.const 0).congr (fun t ht => Eq.symm ?_)
      by_contra hn
      exact h (supp t ht ξ hn)
    unfold heard push
    apply arc_integralZ
    · intro W _
      by_cases he : kwig x y W = 0
      · simp only [he, smul_zero, zero_mul]; exact Arc.const _
      apply ((arc_heat az (.const W)).smul (.const _)).mul
      have a : Arc (fun t => pairZ ξ (echo (B t) W)) :=
        (Arc.const ξ).bilinear (free_echo.arc ab (.const W)) pairZLinear
      apply a.phase
      intro t ht
      rw [← pairZ_sub_right, ← free_echo.sub_left]
      exact (h.pairZ (free_echo.price (inc t ht) (sw W he))).mono (by linarith only)
    · intro t _
      obtain ⟨hl,q,hq⟩ := onheat hw (z t)
      exact integrableZ_volumeZ.mpr
        ⟨hl.mul ((LiftsOn.const ξ).pairZ (lifts_echo _)).phase, q,
          fun W hn => hq W (left_ne_zero_of_mul hn)⟩

/-! ## Phase-space localization

Microscopic wave packet. After Weyl translation back to center it has
small bandwidth; viewed from here every non-stationary pairing of
a pair of packets against a frequency vanishes.
-/

def Flash (p q : ℝ) (C : Zond) (x : Rad) : Prop :=
  ∃ u, Band p u ∧ Price q u ∧ x = weylShift C u

def half (ξ : Y) : KC := KC.mk (ξ 0 / 2) (ξ 1 / 2)

theorem half_abs (ξ : Y) : (half ξ).abs = knorm ξ / 2 := by
  apply (sq_eq_sq₀ (KC.abs_nonneg _) (div_nonneg (knorm_nonneg _) (by norm_num))).mp
  rw [KC.sq_abs, KC.normSq_apply, div_pow, knorm_sq, pairZ_y]
  simp only [half, KC.mk_re, KC.mk_im]
  ring

theorem pair_echo (ξ : Y) (B W : Zond) :
    pairZ ξ (echo B W) = psPair (twC (half ξ) B) W := by
  rw [psPair_twX, twX_twC_left, pairZ_y]
  simp [echo, plane, arr2, half]
  ring

section

variable [PhaseTheory] [ElemTheory] [IntegrationTheory] {u v : Rad}

def middle (C D : Zond) : Zond :=
  (1/2 : K) • C + (1/2 : K) • D

def tint (z : Sp) (E : Zond) (w : Zond → KC) (W : Zond) : KC :=
  heat z (W+E) • w W

theorem heard_shift (hu : SoftZ u) (hv : SoftZ v)
    (C D : Zond) (z : Sp) (B : Zond) (ξ : Y) :
    let k := twC (half ξ) B - C + D
    ∃ t, heard (weylShift C u) (weylShift D v) z B ξ =
      KC.phase t * cf (tint z (middle C D) (kwig u v)) (psJ k) := by
  intro k
  refine ⟨psPair k (middle C D) - psPair D ((1/2 : K) • C), ?_⟩
  unfold heard cf push
  rw [← integral_cmul, ← volumeZ_translate (middle C D)]
  · refine integralZ_congr (fun W _ => ?_)
    have e : pairZ (psJ k) W = psPair k W := by
      simp [psJ_apply, psPair, pairZ_prod]
      ring
    dsimp only [ph, tint, id_eq]
    rw [hu.kwig_weylShift_left (hv.weylShift _), hu.kwig_weylShift_right hv, e, pair_echo,
      sub_sub, ← middle, add_sub_cancel_right]
    let a := -psPair C (W+middle C D)
    let b := psPair D (W+middle C D - (1/2 : K) • C)
    let c := psPair (twC (half ξ) B) (W+middle C D)
    have s : psPair k (middle C D) - psPair D ((1/2 : K) • C) + psPair k W = a+b+c := by
      simp only [a,b,c,k,psPair_add_left,psPair_sub_left,psPair_add_right,psPair_sub_right]
      abel
    conv => rhs; rw [mul_comm (_ • _) _, ← mul_assoc, ← KC.phase_add, s]
    rw [KC.phase_add, KC.phase_add, KC.smul_def, KC.smul_def]
    dsimp only [a,b,c]
    ac_rfl
  · obtain ⟨hl,p,hp⟩ := onheat (((hu.weylShift C).kwig (hv.weylShift D)).integrableZ) z
    exact integrableZ_volumeZ.mpr ⟨hl.mul ((LiftsOn.const ξ).pairZ (lifts_echo B)).phase,
      p, fun W hn => hp W (left_ne_zero_of_mul hn)⟩

end

theorem band_tint {w : Zond → KC} {p : ℝ} (h : Band p w) (z : Sp) (E : Zond) :
    Band p (tint z E w) := by
  refine ⟨((LiftsOn.id.add (.const E)).post (lifts_heat z)).smul h.lifts,
    fun W hn => h.support W (right_ne_zero_of_smul hn), ?_⟩
  intro W g ag hg
  exact (arc_heat (.const z) (ag.add (.const E))).smul (h.hol W ag hg)

theorem cf_supp {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] [FourierTheory]
    {w : A → KC} {p : ℝ} {ξ : A} (h : Band p w) (hn : cf w ξ ≠ 0) :
    Price (-p) ξ := by
  rw [← neg_neg ξ]
  apply Price.neg
  apply h.fourierZ.support
  rw [fourier_eq_cf, neg_neg]
  exact smul_ne_zero (ExactPrice.fourierScale A).low.ne_zero hn

namespace Flash

variable {p q r : ℝ} {C D B : Zond} {x y : Rad} {z : Sp} {ξ : Y}

theorem position {w : Sp} (hx : Flash p q C x) (hn : x w ≠ 0) :
    Price (-p) (w - C.1) := by
  obtain ⟨u,hu,_,rfl⟩ := hx
  exact hu.support _ (right_ne_zero_of_smul hn)

variable [PhaseTheory] [ElemTheory] [IntegrationTheory]

theorem frequency [FourierTheory] (hx : Flash p q C x) (hy : Flash p q D y)
    (hn : heard x y z B ξ ≠ 0) :
    Price (-p) (twC (half ξ) B - C + D) := by
  obtain ⟨u,hu,_,rfl⟩ := hx
  obtain ⟨v,hv,_,rfl⟩ := hy
  obtain ⟨_,e⟩ := heard_shift hu.softZ hv.softZ C D z B ξ
  rw [e] at hn
  have h := cf_supp (band_tint (hu.kwig hv) _ _) (right_ne_zero_of_mul hn)
  rw [psJ_apply] at h
  exact ⟨h.snd, by simpa only [neg_neg] using h.fst.neg⟩

theorem heard_price [KIPTheory]
    (hr : 0 ≤ r) (hx : Flash 0 (2*r) C x) (hy : Flash 0 (2*r) D y)
    (hc : Price (-r) C) (hd : Price (-r) D) (hz : Price 0 z) (B : Zond) (ξ : Y) :
    Price (2*r) (heard x y z B ξ) := by
  obtain ⟨u,hu,pu,rfl⟩ := hx
  obtain ⟨v,hv,pv,rfl⟩ := hy
  obtain ⟨_,e⟩ := heard_shift hu.softZ hv.softZ C D z B ξ
  rw [e, ← zero_add (2*r)]
  apply (Price.phase _).mul
  have hw := hu.kwig hv
  have h := band_tint hw z (middle C D)
  have pw := hu.softZ.price_kwig hv.softZ (hu.price_knorm2 pu) (hv.price_knorm2 pv)
  have m : Price (-r) (middle C D) := by
    have p : Price 0 (1/2 : K) := by simpa using two.low.inv
    exact ((p.smul hc).add (p.smul hd)).mono (by simp)
  unfold cf push
  refine (price_volumeZ (b := 2*r)
    (h.lifts.mul ((LiftsOn.const _).pairZ LiftsOn.id).phase) ?_
    (fun W hn => h.support W (left_ne_zero_of_mul hn))).mono (by simp)
  intro W
  by_cases e : kwig u v W = 0
  · rw [tint, e, smul_zero, zero_mul]; exact Price.zero
  have i := price_heat hz (((hw.support W e).mono (neg_le_neg hr)).add m)
  exact ((i.smul (pw W)).mul (Price.phase _)).mono (by ring_nf; exact le_rfl)

end Flash

/-! ## Testing and packet superposition -/

def scan (P : Zond → KC) (x y : Rad) : KC := ∫ᶻ W, P W * kwig x y W

theorem scan_smul_left (P : Zond → KC) (c : K) (x y : Rad) :
    scan P (c • x) y = c • scan P x y := by
  simp only [scan, kwig_real_left, Pi.smul_apply, mul_smul_comm, integralZ_smul]

theorem scan_smul_right (P : Zond → KC) (c : K) (x y : Rad) :
    scan P x (c • y) = c • scan P x y := by
  simp only [scan, kwig_real_right, Pi.smul_apply, mul_smul_comm, integralZ_smul]

section

open Set

variable {X R : Type} [Reps X R]

structure Spread (p : ℝ) (a : X → Rad) : Prop where
  lift : Lifts (Function.uncurry a)
  band : ∀ t, Band p (a t)

def collect (μ : MeasureZ X) (a : X → Rad) : Rad :=
  fun w => ∫ᶻ t, a t w ∂μ

namespace Spread

variable {p : ℝ} {a b : X → Rad} {x y : Rad}

theorem const (h : Band p x) : Spread p (fun _ : X => x) :=
  ⟨LiftsOn.id.snd.post h.lifts, fun _ => h⟩

theorem comp {X' S : Type} [Reps X' S] {f : X' → X}
    (ha : Spread p a) (hf : Lifts f) :
    Spread p (fun t => a (f t)) :=
  ⟨((LiftsOn.id.fst.post hf).pair LiftsOn.id.snd).post ha.lift, fun t => ha.band (f t)⟩

variable [IntegrationTheory]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Blind.fam
    {A S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    {G B : Type} [Zero B] {f : G → A → B} {p : ℝ} {s : Set G}
    (h : ∀ t, ∀ w, f t w ≠ 0 → Price p w) :
    SupportFamilyZ f s univ := by
  have hh : BoundSupportZ (fun w t => f t w) := by
    refine ⟨p,fun w hw => ?_⟩
    by_contra hn
    exact hw (funext (fun t => not_ne_iff.mp (mt (h t w) hn)))
  obtain ⟨u,hc,hu,hs⟩ := hh.hasCompactSupport
  exact ⟨u,hc,hu,fun t _ w hw hn => hs w hw (fun e => hn (congrFun e t))⟩

variable [GenericTheory]

theorem gather (ha : Spread p a) (μ : MeasureZ X) [μ.Finite] :
    Band p (collect μ a) :=
  phaseBand_integralZ (fun t _ => ha.band t) (ha.lift.restrict _)
    (.of_compact μ.compact_set _ _)

theorem partial_collect {X' S : Type} [Reps X' S] {c : X × X' → Rad}
    (h : Spread p c) (μ : MeasureZ X') [μ.Finite] :
    Spread p (fun t => collect μ (fun u => c (t,u))) where
  lift := LiftsOn.integralZ_finite
    (((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).pair LiftsOn.id.fst.snd).post h.lift)
  band t := (h.comp ((LiftsOn.const t).pair .id)).gather μ

variable [PhaseTheory] {P : Zond → KC}

omit [GenericTheory] in
theorem scan_inputs (ha : Spread p a) (hb : Spread p b) (hl : Lifts P) :
    let f := fun t W => P W * kwig (a t) (b t) W
    Lifts (Function.uncurry f) ∧ ∀ s, SupportFamilyZ f s volumeZ.set := by
  have h := liftsOn_kwig (s := univ) (ha.lift.restrict _) (hb.lift.restrict _)
    (fun t _ => (ha.band t).support) (fun t _ => (hb.band t).support)
  rw [univ_prod_univ] at h
  exact ⟨(LiftsOn.id.snd.post hl).mul h, fun _ =>
    fam (fun t W hn => ((ha.band t).kwig (hb.band t)).support W (right_ne_zero_of_mul hn))⟩

theorem lifts_scan (ha : Spread p a) (hb : Spread p b) (hl : Lifts P) :
    Lifts (fun t => scan P (a t) (b t)) :=
  let h := ha.scan_inputs hb hl
  LiftsOn.integralZ (h.1.restrict _) (h.2 _)

theorem int_scan (ha : Spread p a) (hb : Spread p b) (hl : Lifts P)
    (μ : MeasureZ X) [μ.Finite] :
    (∫ᶻ t, scan P (a t) (b t) ∂μ) =
      ∫ᶻ W, P W * ∫ᶻ t, kwig (a t) (b t) W ∂μ := by
  simp only [scan, ← integral_cmul]
  have h := ha.scan_inputs hb hl
  exact integralZ_swap (h.1.restrict _) ((h.2 _).uncurry_of_compact μ.compact_set)

variable [KIPTheory] [ElemTheory]

-- As in Pack.Optics.

theorem kwig_left (ha : Spread p a) (hy : SoftZ y)
    (μ : MeasureZ X) [μ.Finite] (W : Zond) :
    kwig (collect μ a) y W = ∫ᶻ t, kwig (a t) y W ∂μ := by
  rw [(ha.gather μ).softZ.kwig_eq_kwin hy, kwin]
  unfold collect
  rw [kip2_integralZ (hy.reflect.weylShift _).lifts (ha.lift.restrict _)
      ((fam (fun t => (ha.band t).support)).uncurry_of_compact μ.compact_set),
    ← integralZ_smul]
  exact integralZ_congr (fun t _ => ((ha.band t).softZ.kwig_eq_kwin hy W).symm)

theorem kwig_right (ha : Spread p a) (hx : SoftZ x)
    (μ : MeasureZ X) [μ.Finite] (W : Zond) :
    kwig x (collect μ a) W = ∫ᶻ t, kwig x (a t) W ∂μ := by
  rw [← (ha.gather μ).softZ.conj_kwig hx, ha.kwig_left hx, conj_integralZ]
  exact integralZ_congr (fun t _ => (ha.band t).softZ.conj_kwig hx W)

theorem scan_left (ha : Spread p a) (hy : Band p y) (hl : Lifts P)
    (μ : MeasureZ X) [μ.Finite] :
    scan P (collect μ a) y = ∫ᶻ t, scan P (a t) y ∂μ := by
  rw [ha.int_scan (.const hy) hl μ]
  simp_rw [scan, ha.kwig_left hy.softZ]

theorem scan_right (ha : Spread p a) (hx : Band p x) (hl : Lifts P)
    (μ : MeasureZ X) [μ.Finite] :
    scan P x (collect μ a) = ∫ᶻ t, scan P x (a t) ∂μ := by
  rw [(const hx).int_scan ha hl μ]
  simp_rw [scan, ha.kwig_right hx.softZ]

end Spread

end

def flute (z : Sp) (B : Zond) (ξ : Y) (W : Zond) : KC :=
  heat z W • ph ξ (echo B W)

theorem lifts_flute (z : Sp) (B : Zond) (ξ : Y) : Lifts (flute z B ξ) :=
  (lifts_heat z).smul ((LiftsOn.const ξ).pairZ (lifts_echo B)).phase

theorem heard_eq (x y : Rad) (z : Sp) (B : Zond) (ξ : Y) :
    heard x y z B ξ = scan (flute z B ξ) x y :=
  integralZ_congr (fun W _ => by dsimp only [flute]; rw [smul_mul_assoc, smul_mul_assoc,
    mul_comm (kwig _ _ _) _])

section

variable [IntegrationTheory] {x y : Rad}

theorem mul_integ {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {P w : A → KC} (hl : Lifts P) (hw : IntegrableZ w volumeZ) :
    IntegrableZ (fun a => P a * w a) volumeZ := by
  obtain ⟨l,p,hp⟩ := integrableZ_volumeZ.mp hw
  exact integrableZ_volumeZ.mpr ⟨hl.mul l,p,fun a hn => hp a (right_ne_zero_of_mul hn)⟩

theorem scan_position [PhaseTheory] (hx : SoftZ x) (hy : SoftZ y)
    {P : Sp → KC} (hl : Lifts P) :
    scan (fun W => P W.1) x y = ∫ᶻ w, P w * kip (y w) (x w) := by
  rw [scan, volumeZ_prod (mul_integ (LiftsOn.id.fst.post hl) (hx.kwig hy).integrableZ)]
  simp_rw [integral_cmul, hx.marginal_kwig hy]

theorem scan_silent [FourierTheory] [GenericTheory] [ElemTheory]
    {Z : Zond} {ε α : K} (he : ε ≠ 0) (L : K)
    (i : IntegrableZ (kwig x y) volumeZ)
    (hd : heard x y Z.1 (top Z.1) = 0)
    (hb : heard x y Z.1 (horn α Z) = 0) :
    scan (fun W => weight ε L α Z W) x y = 0 := by
  have h {B} (g : heard x y Z.1 B = 0) :
      (∫ᶻ W, regLog ε (echo B W) • heat Z.1 W • kwig x y W) = 0 := by
    have a : Audible x y Z.1 B :=
      ⟨i,0,fun ξ hn => (hn (congrFun g ξ)).elim⟩
    rw [a.test (lifts_reg he), g]
    simp [density, fourierZ_apply]
  simp only [scan, weight_eq, mul_comm (heat ..), ← KC.smul_def, mul_smul, add_smul, sub_smul,
    integralZ_add, integralZ_sub, integralZ_smul, h hd, h hb]
  rw [← heard_zero _ _ _ (top Z.1), hd]
  simp

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Blind
