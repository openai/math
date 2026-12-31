module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Basic
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCauchyField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControlAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.FirstStatAuxBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Sobolev criterion and bounds for packets

The two endpoints of the frequency band are detectable by high
positive and negative Sobolev norms; this transfers directly from the
torus via DSS localization. For an L² budget (or stronger) the
corresponding Sobolev budget follows by interpolation against these
envelope bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open scoped Dominance StableAttractors.Price

attribute [local instance] Run.curr

variable [Run] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {f : ℋ (X 4 → E)} {a b e : ℝ}

-- begin internal

open Torus Filter

/-- Interpolate an L² budget out towards either side of the envelope. -/
private lemma sharpen {g : ℋ (X 4 → ℂ)} (h : N.BandT a b g)
    (h₀ : N.BdH (tor 4) 0 e (fc g)) (s : ℝ) :
    N.BdH (tor 4) s (e + max (s*a) (s*b)) (fc g) := by
  by_cases hs : s = 0
  · simpa [hs] using h₀
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := Unary.envelope h
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hx.and hy)
  let m := max (s*a) (s*b)
  let z := max x y
  refine .close fun c hc => ?_
  have : ∀ᶠ T : ℝ in atTop, t₀ ≤ T*|s| :=
    (tendsto_id.atTop_mul_const (abs_pos.mpr hs)).eventually (eventually_ge_atTop t₀)
  obtain ⟨T, ⟨hs', hT⟩, hT'⟩ := ((this.and (eventually_gt_atTop 1)).and
    (eventually_ge_atTop ((z-e)/(c-e-m)))).exists
  have hp : 0 < T := by price
  have hh : N.BdH (tor 4) (T*s) (z + T*m) (fc g) := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs] at hs'
      obtain ⟨_, hr, h⟩ := (ht₀ _ hs').2
      exact (Scale.BdH.of_bd h hr).mono (by price! only [hp])
    · rw [abs_of_nonpos hs] at hs'
      obtain ⟨_, hr, h⟩ := (ht₀ _ hs').1
      rw [mul_neg, neg_neg] at h
      exact (Scale.BdH.of_bd h hr).mono (by price! only [hp])
  have I := h₀.interp hh (θ := T⁻¹) ⟨by positivity, inv_le_one_of_one_le₀ hT.le⟩
  rw [mul_zero, zero_add, inv_mul_cancel_left₀ hp.ne'] at I
  have hT' := (div_le_iff₀ (show 0 < c-e-m by price!)).mp hT'
  exact I.mono (by field_simp; linarith only [hT'])

private lemma sharpen_local (h : N.BandT a b f) (hf : Ev (Has 0 f))
    (hm : N.Bd e (mass f)) {s c : ℝ} (hc : e + max (s*a) (s*b) < c) :
    Ev (Bd s f (N.val ^ c)) := by
  have p : Ev (∀ L : E →L[ℝ] ℝ, ‖L‖ ≤ 1 →
      (tor 4).Bd s (fcr fun x => L (f x)) (N.val ^ c)) := by
    refine Ev.forall_iff.mpr fun L => Ev.imp_iff.mpr fun hL => ?_
    refine (sharpen ((h.clm_modt (L := L) (by dominance)).clm Complex.ofRealCLM)
      (.of_bd ?_ hm) s).ev hc
    evt [hf, hL]
    exact (CPer.bd_mass ⟨hf.cont, hf.per⟩).proj_unit hL
  evt [hf, p]
  exact bd_of_proj hf.per hf.cont p

-- end internal

public theorem Packet.of_sob
    (hz : Ev (f 0 = 0))
    (hr : ∀ t : ℝ, Ev (DSS.Has per t f))
    (e : ℝ)
    (h : ∀ t : ℝ, N.Bd (e + max (t*a) (t*b)) (DSS.hnorm per t f))
    (hab : a ≤ b) :
    Packet a b f := /-impl-/ by
  refine ⟨fun i => ?_, (hr 0).mono fun h => h.per, hz⟩
  refine .of_scalar fun L => ?_
  let g : ℋ (X 4 → ℂ) := fun x => L (DSS.loc DSS.χ i f x)
  have bound (t : ℝ) : Unary.Bound N t (e + max (t*a) (t*b)) (fc g) :=
    ⟨2 * (‖L‖ * DSS.hnorm per t f), by dominance only [h t],
      (hr t).mono fun h => ((h.bd.ub per_pos i).clm L).fc⟩
  refine (Unary.band (v := fc g) ⟨e, ?_⟩ ⟨e, ?_⟩).congr ?_
  · refine (eventually_ge_atTop 0).mono fun t ht => ?_
    rw [show e - a*t = e + max (-t*a) (-t*b) by price]
    exact bound _
  · refine (eventually_ge_atTop 0).mono fun t ht => ?_
    rw [show e + b*t = e + max (t*a) (t*b) by price]
    exact bound _
  · obtain ⟨_, _, hb⟩ := bound 3
    evt [hr 3, hb] with hr hb
    have hg := (hr.has i).clm L
    exact syn_fc hg.per hg.cont (hb.has.tor_summable (by norm_num))

/-- If the lower endpoint is zero, nonnegative Sobolev orders suffice in
`Packet.of_sob` (negative orders dominated by L²). -/
public theorem Packet.of_sob_upper (hb : 0 ≤ b)
    (hz : Ev (f 0 = 0)) (e : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t →
      Ev (DSS.Has per t f) ∧ N.Bd (e + t*b) (DSS.hnorm per t f)) :
    Packet 0 b f := /-impl-/ by
  refine .of_sob hz (fun t => (h (max t 0) (by price)).1.mono fun h =>
    h.lower (by price)) e (fun t => ?_) hb
  obtain ⟨hr, hm⟩ := h (max t 0) (by price)
  rw [show max (t*0) (t*b) = max t 0*b by price]
  refine hm.mono_left (hr.mono fun h => ?_)
  rw [Real.norm_of_nonneg (DSS.hnorm_nonneg ..)]
  exact (h.bd.lower (by price)).le.trans (le_abs_self _)

public theorem Cost.sob (hf : Cost a b .slab e f) (t : ℝ) :
    N.Bd (e + max (t*a) (t*b)) (DSS.hnorm per t f) := /-impl-/ by
  obtain ⟨hp, hs⟩ := Cost.slab_iff.mp hf
  refine .close fun c hc => ?_
  have hub : Ev (DSS.Ub t f (N.val ^ c)) :=
    Ev.forall_iff.mpr fun i =>
      sharpen_local (hp.band i) ((hp.has 0).mono fun h => h.has i) (hs i) hc
  have : Ev (‖DSS.hnorm per t f‖ ≤ √(per : ℝ) * N.val ^ c) := by
    evt [hub, hp.echo] with hub he
    rw [Real.norm_of_nonneg (DSS.hnorm_nonneg ..)]
    exact (hub.bd he).le
  have bnd : N.Bd c (√(per : ℝ) * N.val ^ c) := by
    dominance! only [N_per, Ev.all (Nat.cast_nonneg (α := ℝ) per)]
  exact bnd.mono_left (this.mono fun h => h.trans (le_abs_self _))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
