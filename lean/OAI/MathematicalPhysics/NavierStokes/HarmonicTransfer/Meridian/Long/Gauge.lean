module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Coast
import OAI.Analysis.AsymptoticField.Derivative

/-!
# Margin of robustness

Calibrate tolerances from the cover and pillow. We give a criterion
involving jets of the model but independent of perturbations, useful
to replay everything at lesser NSA scales.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian.Long

open Analysis.AsymptoticField Disk Set Filter
open scoped FastCol Topology

variable [Scale]

/-- Cost rules for bounding a two-direction second jet of a scalar
pullback. Measure the outer function in error units: its derivatives
of order k=0,1,2 in unit directions in those units cost d^(5−k). -/
def fee (A : Plane → 𝓡) (P : Plane → Plane) (x : Plane) (d : 𝓡) (u v : Plane) :=
  let first (u : Plane) := d ^ 4 * cmag (dirDerivWithin univ u P x)
  let second :=
    d ^ 3 * cmag (dirDerivWithin univ v P x) * cmag (dirDerivWithin univ u P x) +
    d ^ 4 * cmag (dirDerivWithin univ v (dirDerivWithin univ u P) x)
  let F := |dirDerivWithin univ u A x| * d ^ 5 + |A x| * first u
  let S := (|dirDerivWithin univ v (dirDerivWithin univ u A) x| *
    d ^ 5 + |dirDerivWithin univ u A x| * first v) +
           (|dirDerivWithin univ v A x| * first u + |A x| * second)
  max (|dirDerivWithin univ v weight x| * F) (weight x * S)

/-- Distance to the marks (capped). -/
def Pillow.nick (p : Pillow) (y) :=
  let d i := cmag (y - p.mark i)
  min (min 1 (d 0)) (min (d 1) (d 2))

/-- Principal stream multiplier on the cover (cutoff × depth-factor × area correction). -/
def Pillow.tab (p : Pillow) (a : 𝓡) (x) :=
  wick a x * (q (p.proj x)) ^ 3 * p.J⁻¹

def Pillow.price (p : Pillow) (u v : Plane) (a : 𝓡) (x) :=
  fee (p.tab a) p.proj x (p.nick (p.proj x)) u v

def Axis (v : Plane) : Prop := v = (1, 0) ∨ v = (0, 1)

lemma Axis.unit {u} (h : Axis u) : cmag u = 1 := by rcases h with rfl | rfl <;> simp [cmag_plane]

/-- Signal of cone brightness, per basis vector. -/
def light (v : Plane) (x : Plane) :=
  weight x * let y := jacD coast x v; min y.1 y.2

def toll (τ : 𝓡) := 32 * advance rate * τ

/-- Robustness certificate. Choose τ (noise budget) small relative to
the available brightness and expansion slack. Choose ε for the analytic
principal-error tolerance, still positive ordinary; scaled prices
should all fit in the budget. Use the whole cutoff family at this step:
projected analytic data can have to operate on a different fuse scale. -/
structure Gauge (p : Pillow) (τ ε : 𝓡) : Prop where
  fat : Fat τ
  small : τ ≤ 1 / 4
  slack : toll τ ≤ advance 1.000001 - advance rate
  light (x) : Hot x → ∀ v, Axis v → toll τ ≤ light v x
  inner : ε ≤ 1 - p.latitude ^ 2
  charge (u v) : Axis u → Axis v → ∀ a, |a| < 1 →
    ∀ x, cmag x < 1 → Hot x → ε * p.price u v a x ≤ τ / 4

variable {x : Plane} {p : Pillow}

lemma Pillow.nick_cases (p : Pillow) (y) :
    p.nick y = 1 ∨ ∃ i, p.nick y = cmag (y - p.mark i) := by
  let d i := cmag (y - p.mark i)
  rcases min_choice (min 1 (d 0)) (min (d 1) (d 2)) with h | h
  · exact (min_choice _ _).imp (h.trans ·) (fun e => ⟨0, h.trans e⟩)
  · exact .inr ((min_choice _ _).elim (fun e => ⟨1, h.trans e⟩) (fun e => ⟨2, h.trans e⟩))

lemma Pillow.nick_nonneg (p : Pillow) (y) : 0 ≤ p.nick y := by
  rcases p.nick_cases y with h | ⟨_, h⟩ <;> rw [h]
  · exact zero_le_one
  · exact cmag_nonneg _

lemma Readout.nick {i s d g} (h : Readout p x i s d g) :
    p.nick (p.proj x) ≼ₐ d := by
  have h0 := p.nick_nonneg (p.proj x)
  rcases i with _ | i
  · have h1 : p.nick (p.proj x) ≤ 1 := (min_le_left ..).trans (min_le_left ..)
    ptrop [h0, h1, h.brim rfl]
  · have h1 : p.nick (p.proj x) ≤ cmag (p.proj x - p.mark i) := by
      fin_cases i
      · exact (min_le_left ..).trans (min_le_right ..)
      · exact (min_le_right ..).trans (min_le_left ..)
      · exact (min_le_right ..).trans (min_le_right ..)
    ptrop [h0, h1, show cmag (p.proj x - p.mark i) ≼ₐ d from h.touch]

lemma Readout.tab {i s d g} (h : Readout p x i s d g) (hp : p.Good) (a) :
    AJ s (p.tab a) x (g ^ 3) := by
  refine (((wick_jet h.weight_jet a).mul (h.depth.pow 3)).mul
    (.const (A := 1) (by ptrop [hp.J_fat]))).mono (by ptrop)

section

variable {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)] {u v : Plane}

lemma Axis.der {f : Plane → Y} {s A} (hu : Axis u) (hs : 0 < s) (hf : AO s f x A) :
    AJ s (dirDerivWithin univ u f) x (s⁻¹ * A) :=
  hf.diff _ (by rw [hu.unit]; ptrop [hs])

end

lemma Pillow.Good.price_limited (hp : p.Good) {u v} (hu : Axis u) (hv : Axis v) (a)
    (hw : weight x ≤ limitW) :
    Limited (p.price u v a x) := by
  obtain ⟨_, s, d, g, h⟩ := hp.readout hw
  have A := h.tab hp a
  have au := hu.der h.radius A.offset
  have av := hv.der h.radius A.offset
  have auv := hv.der h.radius au.offset
  have pu := hu.der h.radius h.proj_jet
  have pv := hv.der h.radius h.proj_jet
  have puv := hv.der h.radius pu.offset
  have wv := hv.der h.radius h.weight_jet.offset
  unfold price fee
  dsimp only
  ptrop [h.radius, h.rate, h.nick, A.eval, au.eval, av.eval, auv.eval, pu.eval, pv.eval, puv.eval,
    wv.eval, weight_pos x, p.nick_nonneg (p.proj x)]

private abbrev Zone := (univ : Set 𝓡) ×ˢ {x | ¬Center x}

private lemma zone_open : OpenRep Zone := OpenRep.univ.prod noncenter_open

lemma Pillow.nick_ni (p : Pillow) : NearlyInternal p.nick := by
  have h (i) : NearlyInternal (fun y => cmag (y - p.mark i)) := ni_cmag.after (by fun_prop)
  exact ((NearlyInternalOn.const _).min (h _)).min ((h _).min (h _))

lemma Pillow.Good.tab_reg (hp : p.Good) :
    RegularOn (Function.uncurry p.tab) (univ ×ˢ {x | ¬Center x}) := by
  have hq := hp.reg.comp (S := Zone) RegularOn.id.snd (fun _ h => h.2)
  exact ((wick_bundle_regular.mono (subset_univ Zone)).mul
    (((Asymptotic.RegOn.rsq hq).sub (.const _)).pow 3)).mul (.const _)

private lemma zone_diff {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : 𝓡 → Plane → Y} (hf : RegularOn (Function.uncurry f) Zone) (ds) :
    NearlyInternalOn (fun z => cds univ ds (f z.1) z.2) Zone :=
  (hf.sliceCds_right_open zone_open.isOpen ds).ni

private lemma price_ni (hp : p.Good) (u v) :
    NearlyInternalOn (Function.uncurry (p.price u v)) Zone := by
  have hP : RegularOn (Function.uncurry (fun _ => p.proj)) Zone :=
    hp.reg.comp RegularOn.id.snd (fun _ h => h.2)
  have hW : RegularOn (Function.uncurry (fun _ => weight)) Zone :=
    weight_regular.comp RegularOn.id.snd (mapsTo_univ ..)
  have d := p.nick_ni.after hP.ni
  have P ds := ni_cmag.after (zone_diff hP ds)
  have A ds := (zone_diff hp.tab_reg ds).abs
  have f z := (d.pow 4).mul (P [z])
  have g := (((d.pow 3).mul (P [v])).mul (P [u])).add ((d.pow 4).mul (P [v, u]))
  have F := ((A [u]).mul (d.pow 5)).add ((A []).mul (f u))
  have S := (((A [v, u]).mul (d.pow 5)).add ((A [u]).mul (f v))).add
    (((A [v]).mul (f u)).add ((A []).mul g))
  exact (((zone_diff hW [v]).abs).mul F).max (hW.ni.mul S)

private lemma price_bound (hp : p.Good) {u v} (hu : Axis u) (hv : Axis v) :
    ∃ C : 𝓡, Fat C ∧ ∀ a, |a| < 1 →
      ∀ x, cmag x < 1 → Hot x → p.price u v a x ≤ C := by
  have ni : NearlyInternal (fun z : 𝓡 × Plane => -weight z.2) :=
    (weight_regular.ni.after RegularOn.id.snd.ni).neg
  obtain ⟨K, k, i, g⟩ := kSet_cmag_unit.superlevel (ni.mono (subset_univ _)) (-limitW)
  have b z (hz : z∈K) : weight z.2 ≤ limitW := neg_le_neg_iff.mp (g hz).2
  obtain ⟨C, c, h⟩ := KSet.fixed_bound k ((price_ni hp u v).mono
    (fun _ e => ⟨trivial, (below_pclear (b _ e)).not_center⟩))
    (fun _ e => hp.price_limited hu hv _ (b _ e))
  refine ⟨_, fat_fixed c, fun a ha x hx hot => ?_⟩
  apply (le_abs_self _).trans
  rw [← cmag_real]
  refine h (a, x) (i ⟨?_, neg_lt_neg hot.below⟩)
  change cmag _ ≤ 1
  rw [cmag_prod]
  exact max_le ((cmag_real a).trans_le ha.le) hx.le

/-! ## Calibration: take τ small, then ε small -/

private abbrev small : Filter 𝓡 := map fixed (𝓝[>] 0)

private lemma small_fat : ∀ᶠ a in small, Fat a :=
  eventually_map.mpr (eventually_mem_nhdsWithin.mono fun _ => fat_fixed)

private lemma Above.lt_small {b} (h : Above b) : ∀ᶠ a in small, a < b := by
  obtain ⟨r, rp, e⟩ := h.fixed_le
  exact eventually_map.mpr (((eventually_lt_nhds rp).filter_mono nhdsWithin_le_nhds).mono
    fun _ u => (fixed_lt.mpr u).trans_le e)

private lemma axis_quant {P : Plane → 𝓡 → Prop}
    (h : ∀ v, Axis v → ∀ᶠ a in small, P v a) : ∀ᶠ a in small, ∀ v, Axis v → P v a := by
  filter_upwards [h _ (.inl rfl), h _ (.inr rfl)] with a h1 h2 v hv
  rcases hv with rfl | rfl <;> assumption

private lemma tiny {a b} (ha : Fat a) (hb : Above b) :
    ∀ᶠ r in small, r * a ≤ b := by
  have h : Above (b / a) :=
    ⟨div_pos hb.pos ha.pos, by ptrop [ha.pos, ha.2.1, hb.fat]⟩
  exact h.lt_small.mono fun _ hr => (le_div_iff₀ ha.pos).mp hr.le

private lemma tiny_toll {b} (hb : Above b) : ∀ᶠ τ in small, toll τ ≤ b :=
  (tiny ((fat_num 32).mul rate_factor) hb).mono
    fun _ h => (mul_comm ..).trans_le h

lemma decimal_limited : Limited (1.000001 : 𝓡) := by
  rw [show (1.000001 : 𝓡) = 1 + 1 / 10 ^ 6 by norm_num]
  ptrop

private lemma slack_above : Above (advance 1.000001 - advance rate) := by
  have h := cexp_tangent (advance_ok (t := rate) (by unfold rate; ptrop))
    (advance_ok (t := 1.000001) (by ptrop [decimal_limited]))
  have z : advance rate * (duration * (9 / 10 ^ 7)) ≤ advance 1.000001 - advance rate := by
    unfold advance rate duration at *
    linear_combination h
  have hf := rate_factor.mul (duration_unit.mul
    (show Fat (9 / 10 ^ 7) from ⟨by norm_num, by ptrop, by ptrop⟩))
  exact ⟨hf.pos.trans_le z, by ptrop [hf.pos, hf.unit, z]⟩

lemma light_periodic v : LatticePeriodic (light v) := by
  intro d hd x
  unfold light jacD
  rw [weight_periodic d hd, ← fderiv_comp_add_right,
    funext (fun x => coast_return.deck x hd), fderiv_add_const]

private lemma light_small v (hv : Axis v) : ∀ᶠ τ in small, ∀ x, toll τ ≤ light v x := by
  have hj : NearlyInternal (fun x => jacD coast x v) := by
    simp only [jacD_apply, ← dirDerivWithin_univ]
    exact ((coast_return.reg.cd uniqueDiffOn_univ _).clm diag).ni
  have hl : NearlyInternal (light v) := weight_regular.ni.mul (hj.fst.min hj.snd)
  obtain ⟨x, -, hx⟩ := kSet_cmag_unit.exists_isMinOn ⟨(0 : Plane), by simp⟩
    (hl.mono (subset_univ _))
  have hb := (coast_return.sun x).bright _ hv
  have hw := weight_pos x
  have ha : Above (light v x) := by
    unfold light; dsimp only
    refine ⟨mul_pos hw (lt_min hb.x_pos hb.y_pos), ?_⟩
    ptrop [hw, hb.x_lower, hb.y_lower, hb.x_pos, hb.y_pos]
  filter_upwards [tiny_toll ha] with _ ht y
  obtain ⟨k, hk, h⟩ := deck_reduce y
  rw [← sub_add_cancel y k, light_periodic _ _ hk]
  exact ht.trans (hx (h.trans (by norm_num)))

lemma Pillow.Good.gauge (hp : p.Good) : ∃ τ ε, Fat ε ∧ Gauge p τ ε := by
  have hm : Above ((1 : 𝓡) / 4) := ⟨by norm_num, by ptrop⟩
  obtain ⟨τ, hτ, ht, hs, hl⟩ := (small_fat.and (hm.lt_small.and
    ((tiny_toll slack_above).and (axis_quant light_small)))).exists
  have hc : ∀ᶠ ε in small, ∀ u, Axis u → ∀ v, Axis v →
      ∀ a, |a| < 1 → ∀ x, cmag x < 1 → Hot x → ε * p.price u v a x ≤ τ / 4 := by
    apply axis_quant
    intro u hu
    apply axis_quant
    intro v hv
    obtain ⟨C, hC, h⟩ := price_bound hp hu hv
    have haq : Above (τ / 4) := ⟨div_pos hτ.pos (by norm_num), by ptrop [hτ.unit]⟩
    filter_upwards [small_fat, tiny hC haq] with ε he ht a ha x hx hw
    exact (mul_le_mul_of_nonneg_left (h a ha x hx hw) he.pos.le).trans ht
  have hd : Above (1 - p.latitude ^ 2) := by
    have c := equator_clear 0
    rw [Pillow.latitude, sq_rad, Pillow.anchor]
    exact ⟨sub_pos.mpr (hp.inside fun k => c.not_center k.center), hp.depth_clear c⟩
  obtain ⟨ε, hε, hd, hc⟩ := (small_fat.and (hd.lt_small.and hc)).exists
  exact ⟨τ, ε, hε, hτ, ht.le, hs, fun _ _ _ hv => hl _ hv _, hd.le,
    fun _ _ hu hv => hc _ hu _ hv⟩

/-! ## Paying for principal errors -/

section

variable {ε d : 𝓡} {A E : Plane → 𝓡} {P : Plane → Plane}

private lemma dirDerivWithin_congr_nhds (h : A =ᶠ[𝓝 x] E) (u) :
    dirDerivWithin univ u A x = dirDerivWithin univ u E x := cds_congr_nhds h [u]

private lemma comp_second (hP : RegularAt P x) (hE : RegularAt E (P x)) (u v) :
    dirDerivWithin univ v (dirDerivWithin univ u (fun y => E (P y))) x =
      dirDerivWithin univ (dirDerivWithin univ u P x)
        (dirDerivWithin univ (dirDerivWithin univ v P x) E) (P x)
      + dirDerivWithin univ (dirDerivWithin univ v (dirDerivWithin univ u P) x) E (P x) := by
  have eq : dirDerivWithin univ u (fun y => E (P y)) =ᶠ[𝓝 x] fun y =>
      cdir E (P y, dirDerivWithin univ u P y) := by
    filter_upwards [hP.eventually, hP.diff.continuousAt.eventually hE.eventually] with y p e
    exact e.cdr.dirDerivWithin_after p.cdr _
  rw [dirDerivWithin_congr_nhds eq, (hE.cdir _).cdr.dirDerivWithin_after
    (f := fun y => (P y, dirDerivWithin univ u P y)) (hP.prod (hP.cd u)).cdr,
    hP.cdr.dirDerivWithin_prod (hP.cd u).cdr, dirDerivWithin_cdir hE]
  rfl

private lemma prod_second (hA : RegularAt A x) (hE : RegularAt E x) (u v) :
    dirDerivWithin univ v (dirDerivWithin univ u (fun y => A y * E y)) x =
      dirDerivWithin univ v (dirDerivWithin univ u A) x * E x +
        dirDerivWithin univ u A x * dirDerivWithin univ v E x +
      (dirDerivWithin univ v A x * dirDerivWithin univ u E x + A x *
        dirDerivWithin univ v (dirDerivWithin univ u E) x) := by
  have eq : dirDerivWithin univ u (fun y => A y * E y) =ᶠ[𝓝 x] fun y =>
      dirDerivWithin univ u A y * E y + A y * dirDerivWithin univ u E y := by
    filter_upwards [hA.eventually, hE.eventually] with y a e using a.cdr.dirDerivWithin_mul e.cdr _
  rw [dirDerivWithin_congr_nhds eq, ((hA.cd u).mul hE).cdr.dirDerivWithin_add (hA.mul (hE.cd u)).cdr,
    (hA.cd u).cdr.dirDerivWithin_mul hE.cdr, hA.cdr.dirDerivWithin_mul (hE.cd u).cdr]

private def Bias (ε y b : 𝓡) := |y| ≤ ε * b

private lemma Bias.add {y z a b} (h : Bias ε y a) (k : Bias ε z b) :
    Bias ε (y + z) (a + b) :=
  (abs_add_le ..).trans ((add_le_add h k).trans_eq (mul_add ..).symm)

private lemma Bias.mul {y a} (h : Bias ε y a) (z) : Bias ε (z * y) (|z| * a) := by
  unfold Bias; rw [abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

private lemma scale_bias {b} (h : ∀ u, cmag u ≤ 1 → Bias ε (dirDerivWithin univ u E x) b) (u) :
    Bias ε (dirDerivWithin univ u E x) (b * cmag u) := by
  by_cases hu : u = 0
  · subst u; simp [Bias, dirDerivWithin]
  have hp : 0 < cmag u := by ptrop [hu]
  have k := h ((cmag u)⁻¹ • u) (by
    rw [cmag_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])
  unfold Bias at *
  rw [dirDerivWithin_smul_dir, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp)] at k
  rwa [mul_comm b, mul_left_comm, ← inv_mul_le_iff₀ hp]

def Taper (E : Plane → 𝓡) (y : Plane) (ε d : 𝓡) :=
  ∀ ds : List Plane, ds.length ≤ 2 → (∀ v ∈ ds, cmag v ≤ 1) →
    |cds univ ds E y| ≤ ε * d ^ (5 - ds.length)

private lemma Taper.first (h : Taper E x ε d) (u) :
    Bias ε (dirDerivWithin univ u E x) (d ^ 4 * cmag u) :=
  scale_bias (fun v hv => h [v] (by simp) (by simpa)) u

private lemma Taper.second (h : Taper E x ε d) (hr : RegularAt E x) (u v) :
    Bias ε (dirDerivWithin univ u (dirDerivWithin univ v E) x) (d ^ 3 * cmag v * cmag u) := by
  apply scale_bias _ u
  intro a ha
  rw [hr.dirDerivWithin_comm]
  exact scale_bias (fun b hb => h [b, a] (by simp) (by simp [ha, hb])) v

/-- Bill a stream's first and second derivatives to the noise budget. -/
structure Bill (H : Plane → 𝓡) (x u v : Plane) (b : 𝓡) : Prop where
  gradient : |dirDerivWithin univ v weight x * dirDerivWithin univ u H x| ≤ b
  hessian : |weight x * dirDerivWithin univ v (dirDerivWithin univ u H) x| ≤ b

lemma Taper.bill (h : Taper E (P x) ε d) (hP : RegularAt P x) (hE : RegularAt E (P x))
    (hA : RegularAt A x) (hp : 0 ≤ ε) (u v) :
    Bill (fun y => A y * E (P y)) x u v (ε * fee A P x d u v) := by
  have hz : Bias ε (E (P x)) (d ^ 5) := h [] (by simp) (by simp)
  have hr := hE.comp hP
  constructor
  · rw [hA.cdr.dirDerivWithin_mul hr.cdr, hE.cdr.dirDerivWithin_after hP.cdr]
    unfold fee; dsimp only
    exact le_trans (((hz.mul _).add ((h.first _).mul _)).mul _)
      (mul_le_mul_of_nonneg_left (le_max_left ..) hp)
  · rw [prod_second hA hr, hE.cdr.dirDerivWithin_after hP.cdr, hE.cdr.dirDerivWithin_after hP.cdr,
      comp_second hP hE]
    unfold fee; dsimp only
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) hp)
    nth_rw 2 [← abs_of_pos (weight_pos x)]
    exact ((((hz.mul _).add ((h.first _).mul _))).add (((h.first _).mul _).add
      (((h.second hE _ _).add (h.first _)).mul _))).mul _

namespace Bill

variable {u v : Plane} {a b : 𝓡}

lemma mono (h : Bill A x u v a) (k : a ≤ b) : Bill A x u v b :=
  ⟨h.gradient.trans k, h.hessian.trans k⟩

lemma add (h : Bill A x u v a) (k : Bill E x u v b)
    (hA : RegularAt A x) (hE : RegularAt E x) :
    Bill (fun y => A y + E y) x u v (a + b) := by
  constructor
  · rw [hA.cdr.dirDerivWithin_add hE.cdr, mul_add]
    exact (abs_add_le ..).trans (add_le_add h.gradient k.gradient)
  · change |weight x * cds univ [v, u] _ x| ≤ a + b
    rw [hA.cdr.cds_add hE.cdr, mul_add]
    exact (abs_add_le ..).trans (add_le_add h.hessian k.hessian)

lemma congr (h : Bill A x u v a) (he : E =ᶠ[𝓝 x] A) : Bill E x u v a := by
  constructor
  · rw [dirDerivWithin_congr_nhds he]; exact h.gradient
  · change |weight x * cds univ [v, u] _ x| ≤ a
    rw [cds_congr_nhds he]; exact h.hessian

lemma const (c : 𝓡) (ha : 0 ≤ a) : Bill (fun _ => c) x u v a := by
  have e : dirDerivWithin univ u (fun _ => c) = fun _ => 0 := by ext; simp [dirDerivWithin]
  constructor <;> rw [e] <;> simp [dirDerivWithin, ha]

end Bill

def Paid (A : Plane → 𝓡) (x : Plane) (τ : 𝓡) :=
  ∀ ⦃u v⦄, Axis u → Axis v → Bill A x u v (τ / 2)

namespace Paid

variable {τ : 𝓡} (h : Paid A x τ)
include h

lemma weight_rate : |fderiv 𝓡 weight x (ham A x)| ≤ τ := by
  let X : Plane := (1, 0)
  let Y : Plane := (0, 1)
  have hx : Axis X := .inl rfl
  have hy : Axis Y := .inr rfl
  have e : ham A x = -(dirDerivWithin univ Y A x • X) + dirDerivWithin univ X A x • Y := by
    rw [ham_dirDerivWithin]; simp [X, Y]
  rw [e, map_add, map_neg, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, mul_comm (dirDerivWithin univ Y A x),
      mul_comm (dirDerivWithin univ X A x),
    ← dirDerivWithin_univ, ← dirDerivWithin_univ]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg]
  exact (add_le_add (h hy hx).gradient (h hx hy).gradient).trans_eq (by ring)

lemma column (hA : RegularAt A x) {v : Plane} (hv : Axis v) :
    cmag (fderiv 𝓡 (ham A) x v) ≤ (τ / 2) / weight x := by
  have hw := weight_pos x
  rw [ham_dirDerivWithin, ← dirDerivWithin_univ, ((hA.cd _).neg).cdr.dirDerivWithin_prod
    (hA.cd _).cdr, (hA.cd _).cdr.dirDerivWithin_neg,
    cmag_plane]
  dsimp only
  rw [abs_neg, max_le_iff]
  constructor <;> rw [le_div_iff₀ hw, mul_comm, ← abs_of_pos hw, ← abs_mul]
  · exact (h (.inr rfl) hv).hessian
  · exact (h (.inl rfl) hv).hessian

lemma rate (hA : RegularAt A x) (v) : cmag (fderiv 𝓡 (ham A) x v) ≤ τ / weight x * cmag v := by
  rw [plane_apply]
  refine (cmag_add_le ..).trans ?_
  rw [cmag_smul, cmag_smul, cmag_plane v]
  exact (add_le_add
    (mul_le_mul (le_max_left ..) (h.column hA (.inl rfl)) (cmag_nonneg _) (by positivity))
    (mul_le_mul (le_max_right ..) (h.column hA (.inr rfl)) (cmag_nonneg _) (by positivity))
    ).trans_eq (by ring)

end Paid
end

end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes
