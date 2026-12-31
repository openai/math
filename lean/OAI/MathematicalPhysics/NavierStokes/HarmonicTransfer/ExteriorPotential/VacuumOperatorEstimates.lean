module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.FlatWallVacuumConstruction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.MVT

/-!
# Vacuum operator estimates on packet coefficients

Carrier-window arguments. First qualitative invariance, then sharp estimates.
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ExteriorPotential

open Analysis.AsymptoticField Filter Set Topology Packet
open scoped FastPack

variable [Scale]

/-!
## Qualitative invariance

The flat vacuum multipliers preserve qualitative envelope rates
and axial-core support, as do the graph operators by the algebraic
preservation argument. A7.5 (packet remarks after kernel tails).
We split unmodulated labels (use order-zero pseudolocality directly)
and labels for which we can localize in a carrier window.
-/

section Qual

variable {τ : Tile 𝓡}

section
variable [Vacuum]

/-- Invariance of a property on individual sheets. -/
abbrev ClosedOver (Q : Sheet τ → Prop) :=
  Invariant (fun f : Unit → _ => Q (f ())) univ

variable [FrameCap (τ.prod zTile)]

theorem ClosedOver.carries [WallLaws] {Q : Sheet τ → Prop}
    (h : ClosedOver Q) : Carries Q where
  self {y f} v hy hf :=
    h.outputs (y := fun _ => y) (f := fun _ => f) (fun _ _ => v) hy hf
  inc {y f g} v hy hf hg :=
    h.incOutputs (y := fun _ => y) (f := fun _ => f) (g := fun _ => g)
      (fun _ _ => v) hy hf hg

end

open Axial

/-- Conditions on coefficient fields preserved by vacuum operators. -/
structure PerLabel (Q : Label → TrigonometricField (τ.prod zTile) → Prop) : Prop where
  closed (i) : IsClosed {f | Q i f}
  zero (i) : Q i 0
  add {i f g} : Q i f → Q i g → Q i (f + g)
  one : Q 0 1
  mul {i j f g} : Q i f → Q j g → Q (i + j) (f * g)
  smul {i f} : Q i f → ∀ c : 𝓒, Q i (c • f)
  pd {i f} : Q i f → ∀ v, Q i (TrigonometricField.pd v f)
  axial {m C i f} (hm : OrderZero m C) : Q i f → Q i (hm.clm f)

namespace PerLabel

theorem invariant [Vacuum] [ExRad] [MulAPI] {Q}
    (h : PerLabel (τ := τ) Q) : ClosedOver (fun f => ∀ i, Q i (f i)) := by
  have red' (f : Sheet τ) (hf : ∀ i, Q i (f i)) (i) : Q i (red f i) := by
    rw [red_apply]
    split
    · exact h.smul (h.pd (hf i) _) _
    · exact hf i

  exact {
    one := by
      intro i
      rw [← Pack.single_zero_one]
      by_cases hi : i = 0
      · rw [hi, Pack.single_self]
        exact h.one
      · rw [Pack.single_of_ne hi]
        exact h.zero _
    add := fun hf hg i => h.add (hf i) (hg i)
    smul := fun c _ hf i => h.smul (hf i) c
    mul := fun hf hg i => by
      let A : AddSubmonoid (TrigonometricField (τ.prod zTile)) := ⟨⟨{f | Q i f}, h.add⟩, h.zero i⟩
      rw [Pack.mul_apply]
      refine tsum_mem (s := A) (h.closed i) fun j => ?_
      have hh := h.mul (hf j) (hg (i - j))
      rw [add_sub_cancel] at hh
      exact hh
    dt := fun _ hf i => h.pd (hf i) _
    dz := fun hf i => h.pd (hf i) _
    da := fun hf i => h.smul (hf i) _
    lim := fun _ _ hf hg i => (h.closed i).mem_of_tendsto
      (((Pack.proj 𝓒 i).continuous.tendsto _).comp (hg () trivial))
      (.of_forall fun n => hf n i)
    gz := fun hf i => by
      rw [gz_apply]; split
      · exact h.smul (hf i) _
      · exact h.pd (hf i) _
    red := fun hf => red' _ hf
    flatPot := fun s _ hf i => by
      rw [Op.flatPot_eq, Op.phi_eq]
      exact h.smul (h.axial (Op.wall_order s i) (hf i)) _
    flatPotOut := fun hf i => by
      rw [Op.flatPotOut_eq]
      exact h.axial (Op.raw_order i) (red' _ hf i)
  }

theorem labels {L : Label → Prop} (hz : L 0) (ha : ∀ ⦃i j⦄, L i → L j → L (i + j)) :
    PerLabel (τ := τ) (fun i f => ¬L i → f = 0) where
  closed i := by
    by_cases h : L i
    · simp [h]
    · simp [h]
  zero _ _ := rfl
  add hf hg h := by rw [hf h, hg h, zero_add]
  one h := (h hz).elim
  mul {i j} _ _ hf hg h := by
    by_cases hi : L i
    · rw [hg (fun hj => h (ha hi hj)), mul_zero]
    · rw [hf hi, zero_mul]
  smul hf _ h := by rw [hf h, smul_zero]
  pd hf _ h := by rw [hf h, map_zero]
  axial _ hf h := by rw [hf h, map_zero]

theorem rate {v ρ} (ok : (τ.prod zTile).RateOK v ρ)
    (ha : ∀ ⦃m C⦄ (hm : OrderZero m C) ⦃f : TrigonometricField (τ.prod zTile)⦄,
      TrigonometricField.Rate v ρ f → TrigonometricField.Rate v ρ (hm.clm f)) :
    PerLabel (τ := τ) (fun _ => TrigonometricField.Rate v ρ) where
  closed _ := TrigonometricField.isClosed_rate ok
  zero _ := .zero
  add := TrigonometricField.Rate.add
  one := .one (fun _ hx => (ok.pos _ hx).le)
  mul := TrigonometricField.Rate.mul
  smul := TrigonometricField.Rate.smul
  pd hf := hf.pd ok
  axial hm hf := ha hm hf

end PerLabel

section
variable {m : 𝓡 → 𝓒} {C : ℝ} {f : TrigonometricField (τ.prod zTile)}

theorem time_axial {k : 𝓡 → ℝ} (hm : OrderZero m C) {v}
    (hf : TrigonometricField.Rate v (fun x => k x.1) f) :
    TrigonometricField.Rate v (fun x => k x.1) (hm.clm f) := by
  obtain ⟨A, hf⟩ := hf
  refine ⟨C * A, ?_⟩
  rintro ⟨t, z⟩ hx n
  have e : TrigonometricField.pdn v n (hm.clm f) = hm.clm (TrigonometricField.pdn v n f) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [TrigonometricField.pdn_succ',
      TrigonometricField.pdn_succ' v n f, ih, hm.pd_clm]
  rw [e, hm.clm_apply _ hx, mul_assoc]
  exact norm_cmul_le hm.test (regular_line hx.1 _) hm.jet
    (fun u => hf (t, u) ⟨hx.1, trivial⟩ n) z

theorem space_axial {k} (ok : SpaceOK τ k) (hm : OrderZero m C)
    (hf : TrigonometricField.Rate Frame.ez k f) : TrigonometricField.Rate Frame.ez k (hm.clm f) := by
  refine ⟨C * ‖f‖, ?_⟩
  rintro ⟨t, z⟩ hx

  apply (TrigonometricField.rateAt_right_iff_cjet (ok.rate.pos _ hx) hx).mpr
  change JetBound _ (line t _) _ _
  rw [hm.toSafe.line_clm _ hx.1]
  refine cjet_cmul hm.test (regular_line hx.1 _) hm.jet (fun u => f.norm_apply_le (t, u))
    (inv_pos.mpr (ok.rate.pos _ hx)) ?_
  intro u hu
  have hy : (t, u) ∈ (τ.prod zTile).dom := ⟨hx.1, trivial⟩
  exact (TrigonometricField.rateAt_right_iff_cjet (ok.rate.pos _ hx) hy).mp
    ((hf.rateAt ok.rate hy).mono (ok.rate.pos _ hy).le (ok.slow hx.1 hu) le_rfl)

section
variable [Vacuum] [ExRad] [MulAPI]

theorem invariant_labels {L : Label → Prop} (hz : L 0)
    (ha : ∀ ⦃i j⦄, L i → L j → L (i + j)) : ClosedOver (LabelsIn (τ := τ) L) :=
  (PerLabel.labels hz ha).invariant

theorem invariant_time {k} (ok : (τ.prod zTile).RateOK Frame.et (fun x => k x.1)) :
    ClosedOver (TimeSlow (τ := τ) k) :=
  (PerLabel.rate ok (fun _ _ hm _ hf => time_axial hm hf)).invariant

theorem invariant_space {k} (ok : SpaceOK τ k) : ClosedOver (SpaceSlow (τ := τ) k) :=
  (PerLabel.rate ok.rate (fun _ _ hm _ hf => space_axial ok hm hf)).invariant

theorem lowQual [WallLaws] : LowQual where
  labelsIn hz ha := (invariant_labels hz ha).carries
  timeSlow ok := (invariant_time ok).carries
  spaceSlow ok := (invariant_space ok).carries

end

end

/-! ### Macro invariance -/

namespace Carrier

variable {w : Width} {i : Label} {f : TrigonometricField slab} {t : 𝓡}

theorem eOK (w : Width) : SpaceOK timeTile (fun x => eRate w x.1 x.2) where
  rate := Panel.rate_eRate w
  slow {t} _ {z z'} h := by
    unfold eRate at *
    rcases min_choice (zRate w z) (eraRate w t) with h'|h'
    · rw [h'] at h ⊢
      exact le_trans (min_le_left ..) (ZNear.rate h.le).le
    · rw [h']; exact min_le_right ..

theorem zenv_line (w : Width) (i : Label) (f : TrigonometricField slab) (ht : t ∈ timeTile.dom) :
    line t (TrigonometricField.zenv w i f) =
      (fun z => wave (-(w.κ i * z)) * line t f z) := by
  funext z
  rw [← neg_mul]
  exact TrigonometricField.zenv_apply w i f (x := (t, z)) ⟨ht, trivial⟩

theorem jet_env (ht : t ∈ timeTile.dom) (hf : TrigonometricField.ZSlow w i f) (z) :
    JetBound {v | ‖v‖ ≤ (eRate w t z)⁻¹}
      (fun u => wave (-(w.κ i * u)) * line t f u) z ‖f‖ := by
  have hx : (t, z) ∈ slab.dom := ⟨ht, trivial⟩
  rw [← zenv_line w i f ht]
  apply (TrigonometricField.rateAt_right_iff_cjet (eRate_pos ..) hx).mp
  have h := hf.fullRate.rateAt (Panel.rate_eRate w) hx
  rw [TrigonometricField.norm_zenv] at h
  exact h

theorem band (ht : t ∈ timeTile.dom) {d} (d₀ : 0 < d)
    (h : TrigonometricField.Rate Frame.ez (fun _ => d) (TrigonometricField.zenv w i f)) :
    Band (fun u => wave (-(w.κ i * u)) * line t f u) d := by
  rw [← zenv_line _ _ _ ht]
  obtain ⟨A, h⟩ := h
  refine ⟨A, fun u => ?_⟩
  have hu : (t, u) ∈ slab.dom := ⟨ht, trivial⟩
  exact ((TrigonometricField.rateAt_right_iff_cjet d₀ hu).mp (h _ hu)).mono_set fun v hv => by
    rw [mem_ofPred, ← one_div, le_div_iff₀ d₀]
    exact hv

theorem rate_env (hf : TrigonometricField.ZSlow w i f) {d} (hd : w.zMax ≤ d) :
    TrigonometricField.Rate Frame.ez (fun _ => d) (TrigonometricField.zenv w i f) :=
  hf.rate.mono (fun _ _ => (zRate_pos ..).le) (fun _ _ => (zRate_le ..).trans hd)

theorem band_env (ht : t ∈ timeTile.dom) (hf : TrigonometricField.ZSlow w i f) :
    Band (fun u => wave (-(w.κ i * u)) * line t f u) w.zMax :=
  band ht w.zMax_pos (rate_env hf le_rfl)

variable {m : 𝓡 → 𝓒} {C : ℝ}

theorem window (hm : OrderZero m C) (k ξ : 𝓡) (hξ : |ξ - k| ≤ |k|/2) :
    JetBound {v | ‖v‖ ≤ ‖k‖} m ξ C := by
  rw [← Flat.norm_eq_of_close hξ]
  exact hm.jet ξ

theorem zSlow (hm : OrderZero m C) (hf : TrigonometricField.ZSlow w i f) :
    TrigonometricField.ZSlow w i (hm.clm f) := by
  by_cases h : w.κ i = 0
  · rw [TrigonometricField.ZSlow, TrigonometricField.zenv_zero_freq h] at hf ⊢
    exact space_axial (eOK w) hm hf
  have gap := Width.zMax_lt_norm_κ h
  refine ⟨C * ‖f‖, ?_⟩

  rintro ⟨t, z⟩ hx
  apply (TrigonometricField.rateAt_right_iff_cjet (eRate_pos w t z) hx).mpr
  change JetBound _ (line t _) _ _
  rw [zenv_line _ _ _ hx.1, hm.toSafe.line_clm _ hx.1]
  apply cjet_cmul_carrier hm.test (regular_line hx.1 f) (band_env hx.1 hf)
    w.zMax_pos gap (window hm _)
  intro u hu
  have near : ZNear w z u := .of_one (hu.trans (inv_le_one_of_one_le₀ (Width.one_le_norm_κ h)))
  have eq : eRate w t z = eRate w t u := by rw [eRate, eRate, near.rate]
  rw [eq]
  exact jet_env hx.1 hf u

theorem tenv_clm (hm : Axial.Safe m C) (i : Label) (f : TrigonometricField slab) :
    TrigonometricField.tenv i (hm.clm f) = hm.clm (TrigonometricField.tenv i f) := by
  refine TrigonometricField.ext ?_
  rintro ⟨t, z⟩ hx
  have line_eq : line t (TrigonometricField.tenv i f) = wave (Label.ω i * t) • line t f :=
    funext fun _ => TrigonometricField.tenv_apply _ _ ⟨hx.1, trivial⟩
  rw [TrigonometricField.tenv_apply _ _ hx, hm.clm_apply _ hx, hm.clm_apply _ hx]
  change wave (Label.ω i * t) * _ = cmul m (line t (TrigonometricField.tenv i f)) z
  rw [line_eq, cmul_smul hm.test (regular_line hx.1 f)]
  rfl

theorem tSlow (hm : OrderZero m C) (hf : TrigonometricField.TSlow w i f) :
    TrigonometricField.TSlow w i (hm.clm f) := by
  rw [TrigonometricField.TSlow, tenv_clm]
  exact time_axial (k := fun _ => _) hm hf

theorem core (hm : OrderZero m C) (hf : TrigonometricField.ZSlow w i f)
    (hc : ∀ x ∈ slab.dom, f x ≠ 0 → ‖x.2‖ * ‖w.κ i‖ ≤ ‖B‖) :
    ∀ x ∈ slab.dom, hm.clm f x ≠ 0 → ‖x.2‖ * ‖w.κ i‖ ≤ ‖B‖ := by
  rintro ⟨t, z⟩ hx
  by_cases h : w.κ i = 0
  · intro _
    rw [h, norm_zero, mul_zero]; exact norm_nonneg _
  have gap := Width.zMax_lt_norm_κ h
  contrapose!
  intro hfar
  have hz : ∀ u, ‖u - z‖ ≤ ‖w.κ i‖⁻¹ → ‖line t f u‖ ≤ 0 := by
    intro u hu
    apply norm_le_zero_iff.mpr
    by_contra hn
    have hh := hc (t, u) ⟨hx.1, trivial⟩ hn
    have hpos : 0 < ‖w.κ i‖ := norm_pos_iff.mpr h
    have hlt : ‖u - z‖ < ‖z‖ := by
      rw [← one_div] at hu
      exact hu.trans_lt ((div_lt_iff₀ hpos).mpr (Zone.bp.trans hfar))
    have he := um_eq_of_near hlt
    exact hfar.not_ge (he ▸ hh)

  have hb := norm_cmul_carrier hm.test (regular_line hx.1 f) (band_env hx.1 hf)
    w.zMax_pos gap (window hm _) hz
  rw [mul_zero, norm_le_zero_iff] at hb
  rw [hm.clm_apply _ hx]
  exact hb

theorem map {f g : Skt} (hf : Macro w f)
    (op : ∀ i, ∃ (m : 𝓡 → 𝓒) (C : ℝ) (hm : OrderZero m C) (c : 𝓒),
      g i = c • hm.clm (f i)) : Macro w g where
  t i := by
    obtain ⟨_, _, hm, c, e⟩ := op i
    rw [e]
    exact (tSlow hm (hf.t i)).smul _
  z i := by
    obtain ⟨_, _, hm, c, e⟩ := op i
    rw [e]
    exact (zSlow hm (hf.z i)).smul _
  core i x hx hg := by
    obtain ⟨_, _, hm, c, e⟩ := op i
    apply core hm (hf.z i) (hf.core i) x hx
    intro h
    rw [e, TrigonometricField.smul_apply, h, smul_zero] at hg
    exact hg rfl

end Carrier

variable [ExRad] [Vacuum] [MulAPI]

theorem invariant_macro (w : Width) : ClosedOver (τ := timeTile) (Macro w) where
  one := .one
  add hf hg := hf.add hg
  smul r _ hf := hf.csmul r
  mul hf hg := hf.mul hg
  dt _ hf := hf.dt
  dz hf := hf.dz
  da hf := hf.da
  lim _ _ hf hg := isClosed_macro.mem_of_tendsto (hg () trivial) (.of_forall hf)
  gz hf := hf.gz
  red hf := hf.red
  flatPot s _ hf := Carrier.map hf fun i => by
    rw [Op.flatPot_eq, Op.phi_eq]
    exact ⟨_, _, Op.wall_order s i, _, rfl⟩
  flatPotOut hf := Carrier.map hf.red fun i => by
    rw [Op.flatPotOut_eq, Op.psi]
    exact ⟨_, _, Op.raw_order i, 1, (one_smul _ _).symm⟩

theorem api [Global] [SliceAPI] : API where
  all_macro := (invariant_macro _).carries.self
  all_silent_sub {y f y' f'} h h' hy hf := by
    let Y (i : Bool) := if i then y' else y
    let F (i : Bool) := if i then f' else f
    have out := (invariant_sync isOpen_early).outputs (y := Y) (f := F)
      (by rintro (_ | _) _; exact h; exact h')
      (fun i x hx _ he => sub_eq_zero.mp (hy i x hx he))
      (fun i x hx _ he => sub_eq_zero.mp (hf i x hx he))
    exact out.imp fun _ hg i x hx he => sub_eq_zero.mpr (hg i x hx hx he)

end Qual

/-!
## Sharp flat-potential estimates

* Lead-order low frequency approximation on either side, with
  low-mode cancellation estimates (even allowing slow decay of
  exterior kernels) via bounded first moments.
* Unit-local power gain on both fast carrier families on the inside,
  via carrier windows; freezing at the carrier.
* Low-frequency exterior and interior expansions at large distances.
-/

/-! ### Lead-order low frequency wall approximation

The derivative of the multiplier symbol has bounded conormal jets: the
multiplier kernel thus has bounded first moment. If the input grows away from the evaluation
point at rate `E`, we can replace the operator by its value at zero,
up to error bounded by `E`. This works even with a large-distance rate
for nonlocal kernels (cf. A7:tail).
-/

namespace Moment

open Axial Flat

theorem lead_bound (s : Side) (m : ℤ) : ‖lead s m‖ ≤ 1 := by
  by_cases h : m = 0
  · subst m
    cases s
    · rw [lead, ite_eq_left rfl, norm_neg, norm_ofNat_col]
    · rw [lead, ite_eq_left rfl, norm_zero]; exact zero_le_one
  have h' : ‖(m.natAbs : 𝓒)‖ = 1 := norm_natCast_col (by omega)
  cases s
  · rw [lead, ite_eq_right h, norm_inv, h', inv_one]
  · rw [lead, ite_eq_right h, norm_neg, norm_inv, h', inv_one]

variable {f : 𝓡 → 𝓒} {k : 𝓡}

private theorem order_deriv {r : ℝ} (hr : 0 < r) (hk : ‖k‖ ≤ r)
    {c : 𝓒} (hf : JetBound {v | ‖v‖ ≤ r} (fun x => f x + c) k r) :
    JetBound {v | ‖v‖ ≤ ‖k‖} (dirDerivWithin univ 1 f) k 1 := by
  obtain ⟨b, pos, hb⟩ := exists_col_pos hr
  have e : dirDerivWithin univ 1 f = fun x => b⁻¹ • dirDerivWithin univ b (fun y => f y + c) x := by
    funext x
    rw [← dirDerivWithin_smul_dir, smul_eq_mul, inv_mul_cancel₀ pos.ne']
    simp [dirDerivWithin_one]
  rw [e]
  exact (((JetBound.const b⁻¹).smul (hf.cd (v := b) hb.le)).mono
    (by rw [norm_inv, hb, inv_mul_cancel₀ hr.ne'])).mono_set fun _ hv => le_trans hv hk

variable [ExRad]

private theorem deriv (s : Side) (m : ℤ) (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ ‖k‖} (dirDerivWithin univ 1 (wall s ExRad.R Λ m)) k 1 := by
  have hR := ExRad.big

  have hp : 0 < width s ExRad.R k := by cases s <;> unfold width <;> positivity
  have hk := norm_le_width s ExRad.R k
  rcases le_or_gt 1 (width s ExRad.R k) with h | h
  · apply order_deriv hp hk (c := 0)
    simp only [add_zero]
    refine (cjet_wall good s m k).mono ?_
    unfold wallSize
    split
    · exact max_le h hk
    · exact (inv_le_one_of_one_le₀ (le_max_left ..)).trans h

  cases s with
  | inner => exact (h.not_ge (le_max_left ..)).elim
  | outer => ?_
  by_cases hm : m = 0
  · subst m
    let r := width .outer ExRad.R k
    have hj : JetBound {v | ‖v‖ ≤ r} (fun x => x) k r := JetBound.id hk (fun _ hv => hv)
    have ha := Op.outer_amp_jet 0 k

    apply order_deriv hp hk (c := 0)
    simp only [add_zero, wall_outer_mean good, sq]
    refine ((hj.ofReal.mul hj.ofReal).neg.mul ha).mono ?_
    rw [mul_one]; exact mul_le_of_le_one_left hp.le h.le

  apply order_deriv hp hk (c := 1 / m.natAbs)
  refine (cjet_wall_outer_error good hm k).congr ?_
  have hk' := hk.trans_lt (h.trans good.largeΛ)
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hk')] with x hx
  rw [ccut_eq_one_of_lt good.posΛ hx, map_one]

variable {z : 𝓡} {E : ℝ}

private theorem error_aux (s : Side) (m : ℤ) (hf : Regular f) (he : 0 ≤ E)
    (lip : ∀ y, (s = .inner → ‖y - z‖ ≤ 1) → ‖f y - f z‖ ≤ ‖y - z‖ * E) :
    ‖cmul (wall s ExRad.R Λ m) f z - wall s ExRad.R Λ m 0 * f z‖ ≤ E := by
  have hm := test_wall good s m
  rw [← cmul_const hm (f z) z, ← Pi.sub_apply, ← cmul_sub hm hf (RegularOn.const _)]
  apply norm_whole_le (hm.cmul_integrand (hf.sub (RegularOn.const _)) z)
  let K := icft (wall s ExRad.R Λ m)

  intro x
  change ‖x‖ * ‖K x * (f (z - x) - f z)‖ ≤ E
  by_cases hx : K x = 0
  · rw [hx, zero_mul, norm_zero, mul_zero]
    exact he
  have e : ‖z - x - z‖ = ‖x‖ := by rw [norm_sub_rev, sub_sub_cancel]
  have hlip := lip (z - x) fun h => by
    subst s
    rw [e]
    exact le_of_not_gt fun h => hx ((band_wall_inner good m).short_icft hm zero_le_one h)
  rw [e] at hlip

  have hmnt : ‖x‖ * (‖x‖ * ‖K x‖) ≤ 1 := by
    obtain ⟨_, hb⟩ := hm.exists_short
    have h := norm_mul_icft_le (hm.cd 1) (deriv s m) x
    rw [icft_dirDerivWithin hm.reg hb] at h
    simpa using h

  rw [norm_mul]
  calc
    _ ≤ ‖x‖ * (‖K x‖ * (‖x‖ * E)) := by gcongr
    _ = (‖x‖ * (‖x‖ * ‖K x‖)) * E := by ring
    _ ≤ E := mul_le_of_le_one_left he hmnt

theorem inner_zero (m : ℤ) : wall .inner ExRad.R Λ m 0 = lead .inner m := by
  rw [lead]
  split
  · subst m; exact wall_inner_zero good
  · have hl := good.largeΛ
    rw [wall_eq good _ _ (by rw [norm_zero]; positivity)]
    rw [wallSym, ite_eq_right ‹_›, imp, Bessel.P, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div,
      add_zero, map_inv₀, map_natCast]

theorem outer_zero (m : ℤ) :
    ‖wall .outer ExRad.R Λ m 0 - lead .outer m‖ ≤ ‖ExRad.R‖⁻¹ := by
  rw [lead]
  split
  · subst m
    simp [wall_outer_mean good]
  · have h := (cjet_wall_outer_error good ‹m ≠ 0› 0).norm
    have hl := good.largeΛ
    rw [ccut_eq_one_of_lt good.posΛ (by rw [norm_zero]; positivity), map_one, one_div,
      width, norm_zero, max_eq_left (by positivity)] at h
    rwa [sub_neg_eq_add]

omit [ExRad] in
private theorem lip (hf : Regular f) (y)
    (hb : ∀ x, ‖x - z‖ ≤ ‖y - z‖ → ‖dirDerivWithin univ 1 f x‖ ≤ E) :
    ‖f y - f z‖ ≤ ‖y - z‖ * E := by
  simpa [add_sub_cancel] using hf.ni.dc_dirDerivWithin (x := z) (t := y - z) (v := 1)
    hf.diff (fun _ _ => trivial) (fun r hr => hb _ (by simpa using dc_norm_step hr))

variable [Vacuum] [MulAPI] {τ : Tile 𝓡} {g : Sheet τ} {t : 𝓡} {i : Label}

theorem inner (hi : Label.cr i = 1) (ht : t ∈ τ.dom)
    (hd : ∀ x, ‖x - z‖ ≤ 1 → ‖dz g i (t, x)‖ ≤ E) :
    ‖flatPot .inner g i (t, z) - lead .inner (Label.m i) * g i (t, z)‖ ≤ E := by
  rw [flatPot_apply _ _ _ ht, hi, inv_one, one_pow, one_mul, ← inner_zero]
  refine error_aux _ _ (regular_line ht (g i)) ((norm_nonneg _).trans (hd z (by simp)))
    fun y hy => lip (regular_line ht _) y fun x hx => ?_
  rw [dirDerivWithin_line ht]
  exact hd x (hx.trans (hy rfl))

theorem error {A σ : ℝ} (hi : Label.cr i = 1) (ht : t ∈ τ.dom) (hσ : 0 < σ)
    (hb : ∀ x, ‖g i (t, x)‖ ≤ A) (hd : ∀ x, ‖x - z‖ ≤ σ⁻¹ → ‖dz g i (t, x)‖ ≤ σ * A)
    (s : Side) :
    ‖flatPot s g i (t, z) - lead s (Label.m i) * g i (t, z)‖ ≤ leadRate s σ * A := by
  have hA := (norm_nonneg _).trans (hb z)
  have hσ' : σ ≤ leadRate s σ := by unfold leadRate; split; exact le_rfl; exact le_max_left ..
  let W := wall s ExRad.R Λ (Label.m i) 0
  apply um_via (W * g i (t, z))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hσ' hA)
    rw [flatPot_apply _ _ _ ht, hi, inv_one, one_pow, one_mul]
    refine error_aux _ _ (regular_line ht (g i)) (by positivity) fun y _ => ?_
    rcases le_total ‖y - z‖ σ⁻¹ with hy | hy
    · apply lip (regular_line ht _)
      intro x hx
      rw [dirDerivWithin_line ht]
      exact hd x (hx.trans hy)
    · rw [← mul_assoc]
      refine (um_sub (hb y) (hb z)).trans
        (le_mul_of_one_le_left hA ((div_le_iff₀ hσ).mp ?_))
      rwa [one_div]
  · rw [← sub_mul, norm_mul]
    refine mul_le_mul ?_ (hb _) (norm_nonneg _) (hσ.le.trans hσ')
    cases s with
    | inner => unfold W; rw [inner_zero, sub_self, norm_zero]; exact hσ.le.trans hσ'
    | outer => exact (outer_zero _).trans (le_max_right ..)

end Moment

/-! ### Carrier gains inside -/

namespace Carrier
open Label Axial

/-- Natural smoothness scale, for the inner wall symbol. -/
theorem inner_window [ExRad] (ℓ : ℤ) (q : 𝓡) :
    ∃ W : 𝓡, ‖W‖ = max 1 ‖q‖ ∧ ∀ ξ, |ξ - q| ≤ |W|/2 →
      JetBound {v | ‖v‖ ≤ ‖W‖} (Flat.wall .inner ExRad.R Λ ℓ) ξ (Flat.wallSize ℓ q) := by
  rcases le_total 1 ‖q‖ with h | h
  · exact ⟨q, (max_eq_right h).symm, fun _ => Flat.cjet_wall_carrier good .inner ℓ⟩
  · refine ⟨1, by rw [max_eq_left h, norm_one], fun ξ hξ => ?_⟩
    have hu : ‖ξ - q‖ ≤ 1 := by
      simpa [norm_abs_eq_norm] using norm_mono (abs_nonneg _) hξ
    have hξ' := um_pass hu h
    have e : Flat.wallSize ℓ q = 1 := by simp [Flat.wallSize, max_eq_left h]
    rw [e, norm_one]
    exact (Flat.cjet_wall_low good .inner ℓ hξ').mono_set fun v hv =>
      (show ‖v‖ ≤ 1 from hv).trans (le_max_left 1 ‖ξ‖)

theorem wall_gain (w : Width) (i : Label) :
    (‖cr i‖⁻¹) ^ 2 * Flat.wallSize (m i) (w.κ i) = (max 1 ‖w.κ i‖)⁻¹ := by
  unfold Flat.wallSize
  split
  · rw [norm_cr_mean ‹_›, zCost_eval w, sq, mul_assoc, inv_mul_cancel₀
      (zero_lt_one.trans_le (le_max_left _ _)).ne', mul_one]
  · simp [cr, ‹m i ≠ 0›]

section
variable [ExRad]

theorem frozen_eq (i : Label) :
    frozen i = (cr i)⁻¹ ^ 2 * Op.wall .inner i (k i) := by
  have h := (norm_k_le i).trans_lt (by tfast : ‖K‖ < ‖Λ‖)
  rw [Op.wall, Flat.wall, ccut_eq_one_of_lt (cpowN_pos _) h, one_mul]
  rfl

variable [Vacuum] [MulAPI]

theorem frozenAPI : FrozenAPI where
  frozen_zero := by
    rw [frozen_eq, Op.wall, map_zero, map_zero, Flat.wall_inner_zero good,
      cr_zero, inv_one, one_pow, one_mul]
  flatPot_frozen {f i d} d₀ d₁ hf := by
    obtain ⟨W, hW, hw⟩ := inner_window (m i) (k i)
    have hgap : d < ‖W‖ := by rw [hW]; exact d₁.trans_le (le_max_left ..)
    apply TrigonometricField.norm_le
    rintro ⟨t, z⟩ hx
    have ht := hx.1
    have hb := band ht d₀ hf
    have eq := zenv_line .narrow i (f i) ht
    rw [Width.κ_narrow] at hb eq
    have hderiv (u) :
        ‖dirDerivWithin univ 1 (fun z => wave (-(k i * z)) * line t (f i) z) u‖ ≤ d * ‖f i‖ := by
      rw [← eq, dirDerivWithin_line ht, mul_comm]
      simpa only [TrigonometricField.norm_zenv, TrigonometricField.pdn_one, pow_one] using
        hf.rateAt (Panel.rate_z d₀) (x := (t, u)) ⟨ht, trivial⟩ 1
    have h := norm_cmul_freeze (Flat.test_wall good ..) (regular_line ht (f i)) hb d₀ hgap hw
      (x := z) (fun u _ => hderiv u)

    rw [TrigonometricField.sub_apply, TrigonometricField.smul_apply, smul_eq_mul]
    have gain := wall_gain .narrow i
    rw [Width.κ_narrow] at gain
    rw [flatPot_apply _ _ _ ht, frozen_eq, mul_assoc, ← mul_sub, norm_mul, norm_pow, norm_inv]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
    rw [hW, ← mul_assoc, gain, sq, mul_assoc, mul_assoc]

end

variable {w : Width} {i : Label} {t z : 𝓡} {f : Skt} {M : ℝ}

theorem κ_cr (hi : w.κ i = 0) : Label.cr i = 1 :=
  low.cr_eq (Label.ω_eq_zero.mp (norm_le_zero_iff.mp
    ((w.norm_ω_le_κ i).trans (by rw [hi, norm_zero]))))

variable [ExRad] [Vacuum] [MulAPI]

/-- Sharp local smoothing. For the zero-carrier labels, apply the
inner first-moment estimate with a derivative bound recovered
from amplitudes at unit distances. For all other labels we have
a strict carrier gap, so can work in a carrier window directly. -/
theorem phi (ht : t ∈ timeTile.dom) (hf : Macro w f)
    (h : ∀ u, ‖u - z‖ ≤ 1 → ‖f i (t, u)‖ ≤ M) :
    ‖flatPot .inner f i (t, z)‖ ≤ (zCost.eval i)⁻¹ * M := by
  rw [zCost_eval w]
  by_cases hi : w.κ i = 0
  · rw [hi, norm_zero, max_eq_left zero_le_one, inv_one, one_mul]
    refine um_pass (Moment.inner (κ_cr hi) ht ?_)
      (um_mul_left (Moment.lead_bound ..) (h _ (by simp)))
    have hr := rate_env (hf.z i) w.zMax_le
    rw [TrigonometricField.zenv_zero_freq hi] at hr
    intro x hx
    have hd : TrigonometricField.RateAt Frame.ez 1 (f i) (t, x) M := by
      refine hr.promote (Panel.rate_z zero_lt_one) ⟨ht, trivial⟩ fun s hs _ => ?_
      rw [Frame.ez_base, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero]
      exact h _ (um_trans (by simpa using hs.le) hx)
    rw [dz, pd_apply]
    simpa only [TrigonometricField.pdn_one, pow_one, mul_one] using hd 1

  have ge := Width.one_le_norm_κ hi
  have gap := Width.zMax_lt_norm_κ hi
  rw [flatPot_apply _ _ _ ht, norm_mul, norm_pow, norm_inv, ← wall_gain, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (norm_cmul_carrier (Flat.test_wall good ..) (regular_line ht _) (band_env ht (hf.z i))
      w.zMax_pos gap (fun _ => Flat.cjet_wall_carrier good _ _)
      (fun _ hu => h _ (hu.trans (inv_le_one_of_one_le₀ ge))))
    (sq_nonneg _)

theorem map_macro (hf : Macro w f) (s) : Macro w (flatPot s f) :=
  (invariant_macro w).flatPot s (f := fun _ => f) hf

/-! ### Large distance asymptotic -/

theorem far : FarAPI where
  flatPot_zero {w f} hf s i t z ht hz := by
    have hD : 0 < min ‖z‖ ‖P‖ := lt_min ((Real.exp_pos _).trans hz) (by tfast)
    by_cases hi : w.κ i = 0
    case neg =>
      have vanish {g : Skt} (h : Macro w g) : g i (t, z) = 0 := by
        by_contra hn
        have lt : ‖B‖ < ‖z‖ := lt_trans (by tfast) hz
        exact hi (h.core.κ_far (x := (t, z)) ⟨ht, trivial⟩ lt hn)
      rw [vanish hf, vanish (map_macro hf s), mul_zero, sub_zero, norm_zero]
      positivity

    have hb x : ‖f i (t, x)‖ ≤ ‖f‖ := ((f i).norm_apply_le _).trans (f.norm_apply_le _)
    have hd (x) (hx : ‖x - z‖ ≤ (zRate w z)⁻¹) : ‖dz f i (t, x)‖ ≤ zRate w z * ‖f‖ := by
      have h := (hf.z i).dz_sub (x := (t, x)) ⟨ht, trivial⟩ (fun u _ => by
        rw [Frame.setZ_base]; exact hb _)
      rw [hi, map_zero, mul_zero, zero_smul, sub_zero, Frame.z_base, zRate_shift w hx] at h
      exact h

    refine (Moment.error (κ_cr hi) ht (zRate_pos ..) hb hd s).trans ?_
    rw [mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)

    have h₁ : zRate w z ≤ Real.exp 100 / min ‖z‖ ‖P‖ :=
      le_trans (min_le_right ..) (div_le_div₀ (Real.exp_pos _).le
        ((w.zNum_le z).trans (by tfast)) hD
        (le_min ((min_le_right ..).trans w.le_zFar)
          ((min_le_left ..).trans (le_max_right ..))))
    unfold leadRate
    split
    · exact h₁
    · rw [← one_div]
      exact max_le h₁ (div_le_div₀ (Real.exp_pos _).le (by tfast) hD
        ((min_le_right ..).trans (le_trans (by tfast) ExRad.large)))

end Carrier

end HarmonicTransfer.ExteriorPotential

end

end OAI.MathematicalPhysics.NavierStokes
