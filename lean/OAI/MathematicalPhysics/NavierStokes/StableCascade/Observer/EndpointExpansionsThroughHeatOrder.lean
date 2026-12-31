module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Observer.OperatorSymbols
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Observer.Geometry
import OAI.Analysis.AsymptoticField.Param
import Mathlib.Analysis.Calculus.TangentCone.Prod
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Endpoint expansions through heat order

We control receiver and source action on wide solenoidal tests
as ordinary operator plus heat response, by integrating the
observables' dynamics rather than doing chronological expansion of
the heat equation (Paper IV §CA.5).

Also here: regularity of the source heat kernel arising in source
action on the interaction kernel; this matters for comparing
endpoints whose operators might carry different scalar parts.
-/

open OAI.Analysis NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Observer

open AsymptoticField MaterialKernel Filter Set Metric
open Real (exp)
open scoped Matrix Matrix.Norms.Elementwise Topology
open scoped FastNormed FastCol FastMatrix MaterialKernel.Fast

variable [Scale]

variable {a : Aperture} {m : Motion} {γ t : 𝓡} {x y : AsymptoticVector3} {N C : ℝ} {u v : Velocity}

/-! ## Receiver heat response from moments -/

namespace Duo
variable (d : Duo)

def atField (x : AsymptoticVector3) (u : Velocity) : Ops :=
  d.operator (u x) (jac u x) (Hess u x)

/-- Instantaneous heat operator. -/
def instant (m : Motion) (x : AsymptoticVector3) (t : 𝓡) : Ops :=
  ∑ i, d.atField x (b m t i)

/-- Integrated heat operator. -/
def response (m : Motion) (x : AsymptoticVector3) (t : 𝓡) : Ops :=
  intervalIntegral m.star t (d.instant m x)

lemma regular_atField {u : 𝓡 → Velocity} (hu : AsymptoticField.Regular (Function.uncurry u)) :
    AsymptoticField.Regular (fun t => d.atField x (u t)) := by
  have sl : AsymptoticField.Regular (fun t : 𝓡 => (t, x)) := RegularOn.id.prod (.const x)
  have z := hu.comp sl (mapsTo_univ ..)
  have k := Bundle.univ.jac hu
  have r (i) : AsymptoticField.Regular (fun t => Hess (u t) x i) := by
    have k' := Bundle.univ.diff (k := fun t => jac (u t)) k (asymptoticUnitVec i)
    exact without_expected_type k'.comp sl (mapsTo_univ ..)
  have lo := d.reg_lower (D := fun t => Hess (u t) x) z (k.comp sl (mapsTo_univ ..)) r
  exact without_expected_type ((z.vecMulVec z).linear (topMap d.heats)).add lo

variable (h : Venue a m γ)
include h

lemma regular_instant : AsymptoticField.Regular (d.instant m x) := by
  unfold instant
  exact .sum fun i _ =>
    d.regular_atField (u := fun t => b m t i) (h.regular_b i)

lemma regular_response : AsymptoticField.Regular (d.response m x) :=
  regular_intervalIntegral_right (d.regular_instant h) _

lemma hasCI : HasCI m.star t (d.instant m x) (d.response m x t) :=
  ((d.regular_instant h).ni.mono (subset_univ _)).hasCI

lemma hasCI_act (v : Velocity) :
    HasCI m.star t (fun s => action x v (d.instant m x s)) (action x v (d.response m x t)) :=
  (d.hasCI h).linear (action x v)

private abbrev tensor (m : Motion) (x : AsymptoticVector3) (t : 𝓡) := (m.A t x)⁻¹ * ((m.A t x)⁻¹)ᵀ

private lemma tensor_eq (ht : t ∈ m.I) (hx : x ∈ a.domain) :
    tensor m x t = ∑ i, square (b m t i x) := by
  rw [tensor, inv_of_det_one (h.det t ht x hx)]
  ext i j
  rw [Matrix.mul_apply, Matrix.sum_apply]
  rfl

private lemma ci_top (ht : t ∈ m.I) (hx : x ∈ a.domain) :
    HasCI m.star t (fun s => topMap d.heats (tensor m x s))
      (topMap d.heats (m.cum t x)) := by
  have r := h.reg_invA.comp ((RegularOn.const x).prod .id)
    (fun _ hs => ⟨hx, uIcc_subset_Icc h.star ht hs⟩)
  exact without_expected_type (r.matMul r.transpose).ni.hasCI.linear (topMap d.heats)

private lemma below (ht : t ∈ m.I) (hx : x ∈ a.domain) (j : Fin 4)
    (hc : 0 ≤ C) (hh : ∀ i, j < i → ‖d.heats i‖ ≤ C) :
    ‖(d.instant m x t - topMap d.heats (tensor m x t)) j‖ ≤ exp (100 * a.q) * C := by
  have hq := Real.exp_pos (-2 * a.q)
  have hq' : closedBall 0 (exp (-2 * a.q)) ⊆ a.dirs a.q := by
    apply ball_into_box <;> trop [a.budget]
  rw [instant, tensor_eq h ht hx, map_sum, ← Finset.sum_sub_distrib, Finset.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by trop) (fun i _ => ?_)
  rw [atField, operator, add_sub_cancel_left]
  have hb := h.jet_b ht hx i
  have hk := hb.cjac hq hq'
  apply (d.lower_le
    (hb.norm.trans (show _ ≤ exp (7 * a.q) by trop [lin% a.q_pos]))
    (hk.norm.trans (by trop [lin% a.q_pos])) ?_ j hc hh).trans
  · trop [hc, lin% a.q_pos]
  · intro k
    exact (hk.dirDerivWithin_of_ball_subset hq hq' (asymptoticUnitVec k)).norm.trans
      (by trop [AsymptoticField.norm_asymptoticUnitVec k])

lemma top (ht : t ∈ m.I) (hx : x ∈ a.domain) (j : Fin 4)
    (hc : 0 ≤ C) (hh : ∀ i, j < i → ‖d.heats i‖ ≤ C) :
    ‖d.response m x t j - topMap d.heats (m.cum t x) j‖ ≤ exp (100 * a.q) * C := by
  have hi := ((d.hasCI h (x := x)).sub (d.ci_top h ht hx)).linear (LinearMap.proj j)
  exact h.integral_le h.star ht hi fun _ hs => d.below h hs hx j hc hh

lemma response_ok (hx : x ∈ a.domain) (cheap : ‖d.heats‖ ≤ 1) :
    HeatResponse a m x (d.response m x) d.heats where
  reg := (d.regular_response h).mono (subset_univ _)
  canon := d.canon
  support := d.support
  bound_T := cheap.trans (by trop [lin% a.p_pos])
  top _ ht j _ := d.top h ht hx j
  bound t ht := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr fun j => ?_
    have e := d.top h ht hx j zero_le_one (fun _ _ => (norm_le_pi_norm ..).trans cheap)
    have f := (norm_le_pi_norm _ j).trans (topMap_le d.heats (m.cum t x))
    trop [a.budget, e, f, cheap, (h.jet_cum ht hx).norm]

end Duo

/-! ## Endpoint action on tests -/

section

variable {R : 𝓡 → Probe} {tx : Prop} {B : Two}

/-- Ordinary operator associated to the anchor probe. -/
def anchor (m : Motion) (x : AsymptoticVector3) (R : 𝓡 → Probe) := ordinary x (R m.star)

lemma RateLaw.cost (hr : RateLaw a m γ tx C x R B) :
    Cost a x (R m.star) (vpow a 0.001 * C) :=
  ⟨mul_nonneg vpos.le hr.nonneg, hr.loc⟩

lemma RateLaw.cubic (hr : RateLaw a m γ tx C x R B)
    (hv : BallJet x (wide a) v N) (sv : Sol a x v) :
    ‖R m.star v - action x v (anchor m x R)‖ ≤ vpow a (-2.34) * C * N :=
  (hr.cost.cubic hv sv).trans (by trop [hr.nonneg, hv.nonneg, lin% a.p_pos])

lemma RateLaw.freeze_error (hr : RateLaw a m γ tx C x R B)
    (hv : BallJet x (wide a) v N) :
    ‖R m.star v - mass (anchor m x R) *ᵥ v x‖ ≤ vpow a (-0.65) * C * N := by
  rw [anchor, mass_mulVec, ← map_sub]
  exact (hr.loc (hv.vary vpos fine_le_wide)).trans (by trop [hr.nonneg, hv.nonneg, lin% a.p_pos])

variable (h : Venue a m γ) (hx : x ∈ a.domain)

/-! ## Receivers -/

namespace RateLaw
variable (hr : RateLaw a m γ False C x R B)
include hr

lemma twoCost : TwoCost a x B (vpow a (-1.329) * C) :=
  ⟨mul_nonneg vpos.le hr.nonneg, hr.symm id, hr.bound⟩

include h hx

lemma heat_ok (hc : C ≤ vpow a 1.05) :
    HeatResponse a m x ((duo x B).response m x) (duo x B).heats :=
  (duo x B).response_ok h hx
    (hr.twoCost.cheap.bound.trans (by trop [hc, lin% a.p_pos]))

lemma rate_error (ht : t ∈ m.I) (hv : BallJet x (wide a) v N) (sv : Sol a x v) :
    ‖heatRate m B v t - action x v ((duo x B).instant m x t)‖ ≤
      vpow a (-2.34) * C * N := by
  have hn := hv.nonneg
  have hc := hr.nonneg
  rw [heatRate, Duo.instant, map_sum, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by trop) (fun i _ => ?_)
  have hb := h.test_b ht hx i
  have sb : Sol a x (b m t i) := h.sol_b i
  have hk := h.test_br ht hx hv i
  rw [Duo.atField, Duo.decompose _ hv.centerJet.reg hb.centerJet.reg sv.eventually]
  exact (hr.twoCost.error hb sb hk (sv.bracket sb hv.reg hb.reg)).trans
    (by trop [hc, hn, lin% a.p_pos])

/-- Receiver expansion, including receiver heat. -/
lemma expand_receiver (ht : t ∈ m.I) (hv : BallJet x (wide a) v N) (sv : Sol a x v) :
    ‖R t v - action x v (anchor m x R + (duo x B).response m x t)‖ ≤
      vpow a (-2.34) * C * N := by
  rw [map_add]
  exact (hr.evolves hv False.elim).advance h ht (hr.cubic hv sv)
    ((duo x B).hasCI_act h v) (fun _ hs => hr.rate_error h hx hs hv sv) le_rfl

lemma steady (ht : t ∈ m.I) (hv : BallJet x (wide a) v N) :
    ‖R t v - R m.star v‖ ≤ vpow a (-1.32) * C * N := by
  have hn := hv.nonneg
  have hc := hr.nonneg
  rw [← add_zero (R m.star v)]
  refine (hr.evolves hv False.elim).advance h ht ?_ (.zero ..) ?_
    (by trop [hc, hn, lin% a.p_pos])
  · rw [sub_self, norm_zero]
    trop
  · intro s hs
    rw [heatRate, sub_zero]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by trop) (fun i _ => ?_)
    exact (hr.bound (h.test_b hs hx i).toFine (h.test_br hs hx hv i).toFine).trans
      (by trop [hn, hc, lin% a.p_pos])

lemma mass_error (ht : t ∈ m.I) (hv : BallJet x (wide a) v N) :
    ‖R t v - mass (anchor m x R) *ᵥ v x‖ ≤ vpow a (-0.65) * C * N :=
  um_trans ((hr.steady h hx ht hv).trans
    (by trop [hv.nonneg, hr.nonneg, lin% a.p_pos])) (hr.freeze_error hv)

end RateLaw

include h hx in
/-- Nominal receiver, even on nonsolenoidal tests. -/
lemma Interpolates.eval_receiver {r} (hp : Interpolates a m γ False x r)
    (ht : t ∈ m.I) (hv : BallJet x (wide a) v N) :
    ‖r.nom t v - v x‖ ≤ vpow a (-1.32) * N := by
  obtain ⟨_, hr⟩ := hp.nominal
  have e := hr.steady h hx ht hv
  rw [mul_one] at e
  apply um_trans e
  rw [← hp.exact.series (v := v)]
  exact (hr.cost.error hv 4).trans (by trop [hv.nonneg, lin% a.p_pos])

/-! ## Sources -/

variable {S : 𝓡 → Probe}

/-- Source heat on a test (before viscosity and mass). -/
def correction (m : Motion) (t : 𝓡) (v : Velocity) (x : AsymptoticVector3) :=
  intervalIntegral m.star t fun s => diffuse m s v x

namespace Venue
include h

lemma hasCI_correction (hv : BallJet x (wide a) v N) :
    HasCI m.star t (fun s => diffuse m s v x) (correction m t v x) := by
  have d := Bundle.prod (univ : Set 𝓡)
    (test_open (x := x) (r := wide a) vpos)
  have r := h.reg_diffuse d (θ := id) (f := fun _ => v) RegularOn.id.fst
    (hv.reg.comp RegularOn.id.snd (fun _ hp => hp.2))
  have ri := r.comp (S := uIcc m.star t) (RegularOn.id.prod (.const x))
    (fun _ _ => ⟨trivial, center vpos⟩)
  exact ri.ni.hasCI

include hx in
lemma correction_le (ht : t ∈ m.I) (hv : BallJet x (wide a) v N) :
    ‖correction m t v x‖ ≤ vpow a 0.0004 * N :=
  h.integral_le h.star ht (h.hasCI_correction hv)
    fun _ hs => (h.test_diffuse hs hx hv).centerJet.norm

end Venue

include h hx

private lemma RateLaw.source_rate (hs : RateLaw a m γ True C x S B)
    (ht : t ∈ m.I) (hv : BallJet x (wide a) v N) (sv : Sol a x v) :
    heatRate m B v t = γ • S m.star (diffuse m t v) := by
  rw [heatRate, diffuse, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have sb : Sol a x (b m t i) := h.sol_b i
  have jb := h.test_b ht hx i
  exact hs.source trivial jb (hv.bracket jb) sb (sv.bracket sb hv.reg jb.reg)

/-- Source expansion. -/
lemma Admissible.expand_source (hs : Admissible a m γ True C x S) (ht : t ∈ m.I)
    (hv : BallJet x (wide a) v N) (sv : Sol a x v) :
    ‖S t v - (action x v (anchor m x S) +
      γ • (mass (anchor m x S) *ᵥ correction m t v x))‖ ≤ vpow a (-2.34) * C * N := by
  let M := mass (anchor m x S)
  have hi : HasCI m.star t (fun s => M *ᵥ diffuse m s v x) (M *ᵥ correction m t v x) :=
    (h.hasCI_correction hv).const_mulVec M
  obtain ⟨_, hs⟩ := hs
  refine (hs.evolves hv (fun _ => sv)).advance h ht (hs.cubic hv sv) (hi.smul γ) ?_ le_rfl
  intro s hs'
  rw [hs.source_rate h hx hs' hv sv, ← smul_sub]
  have he := hs.freeze_error (h.test_diffuse hs' hx hv)
  trop [he, h.viscosity, hv.nonneg, hs.nonneg, lin% a.p_pos]

lemma Admissible.reduced (hs : Admissible a m γ True C x S) (ht : t ∈ m.I)
    (hv : BallJet x (wide a) v N) (sv : Sol a x v) :
    ‖S t v - action x v (anchor m x S)‖ ≤
      max (vpow a (-2.34) * C * N) (vpow a (-1.998) * ‖anchor m x S‖ * N) := by
  apply um_trans ((hs.expand_source h hx ht hv sv).trans (le_max_left _ _))
  rw [add_sub_cancel_left]
  apply le_max_of_le_right
  trop [h.correction_le hx ht hv, h.viscosity, hv.nonneg,
    mass_le (anchor m x S), norm_mulVec_le (mass (anchor m x S)) (correction m t v x),
    lin% a.p_pos]

lemma Interpolates.expand_source {s} (hs : Interpolates a m γ True x s) (ht : t ∈ m.I)
    (hv : BallJet x (wide a) v N) (sv : Sol a x v) :
    ‖s.nom t v - (v x + γ • correction m t v x)‖ ≤ vpow a (-2.34) * N := by
  have e := hs.nominal.expand_source h hx ht hv sv
  rw [anchor, hs.exact.ordinary, action_mult, mass, Ops.mult, ite_eq_left rfl,
    one_smul, one_smul, Matrix.one_mulVec, mul_one] at e
  exact e

lemma Interpolates.eval_source {s} (hs : Interpolates a m γ True x s) (ht : t ∈ m.I)
    (hv : BallJet x (wide a) v N) (sv : Sol a x v) :
    ‖s.nom t v - v x‖ ≤ vpow a (-1.998) * N := by
  have hn := hv.nonneg
  apply um_trans ((hs.expand_source h hx ht hv sv).trans (by trop [hn, lin% a.p_pos]))
  rw [add_sub_cancel_left]
  trop [h.correction_le hx ht hv, h.viscosity, hn, lin% a.p_pos]

end

/-! ## Smoothness of source heat -/

private def integrand (m : Motion) (x : AsymptoticVector3)
    (i) (t : 𝓡) (y : AsymptoticVector3) (s : 𝓡) :=
  diffuse m s (fun z => (m.K t x z).row i) y

/-- Source heat before viscosity. -/
def warm (m : Motion) (t : 𝓡) (x y : AsymptoticVector3) : AsymptoticMatrix3 :=
  .of fun i => correction m t (fun z => (m.K t x z).row i) y

/-- Smooth error in the cross-patch comparison. -/
def smooth (m : Motion) (γ c d : 𝓡) (x y : AsymptoticVector3) :=
  ((c - d) * γ) • intervalIntegral m.t₀ m.t₁ (fun t => warm m t x y)

abbrev region (a : Aperture) (x : AsymptoticVector3) := {y | (x, y) ∈ a.pairs}

lemma region_open : IsOpen (region a x) :=
  a.isOpen_pairs.preimage (continuous_const.prodMk continuous_id)

namespace Venue
variable (h : Venue a m γ)
include h

lemma uniq : UniqueDiffOn 𝓡 m.I := col_uniqueDiffOn_Icc h.time

private lemma reg_warm_integrand (i) :
    RegularOn (fun p => integrand m x i p.1.1 p.2 p.1.2)
      ((m.I ×ˢ m.I) ×ˢ region a x) := by
  have d := Bundle.prod (m.I ×ˢ m.I) (region_open (x := x) (a := a))
  have k := h.reg_K.comp (S := (m.I ×ˢ m.I) ×ˢ region a x)
    (((RegularOn.const x).prod RegularOn.id.snd).prod RegularOn.id.fst.fst)
      (fun _ hp => ⟨hp.2, hp.1.1⟩)
  exact without_expected_type h.reg_diffuse d (θ := Prod.snd)
    (f := fun p y => (m.K p.1 x y).row i) RegularOn.id.fst.snd (k.row i)

private lemma reg_warm_row (i) :
    RegularOn (fun p => intervalIntegral m.star p.1 (integrand m x i p.1 p.2))
      (m.I ×ˢ region a x) := by
  let S : Set ((𝓡 × AsymptoticVector3) × 𝓡) := {p | p.1 ∈ m.I ×ˢ region a x ∧ p.2 ∈ uIcc m.star p.1.1}
  have d := (h.reg_warm_integrand (x := x) i).comp (S := S)
    ((RegularOn.id.fst.fst.prod RegularOn.id.snd).prod RegularOn.id.fst.snd)
    fun _ hp => ⟨⟨hp.1.1, uIcc_subset_Icc h.star hp.1.1 hp.2⟩, hp.1.2⟩
  exact without_expected_type RegularOn.ci (S := m.I ×ˢ region a x) (l := fun _ => m.star)
    (r := Prod.fst) (f := fun p => integrand m x i p.1 p.2) d
    (.const m.star) RegularOn.id.fst
    ((StarLocal.of_convex (convex_Icc _ _)).prod (.of_isOpen region_open))
    (h.uniq.prod region_open.uniqueDiffOn)

lemma reg_warm :
    RegularOn (fun p => warm m p.2 x p.1) (region a x ×ˢ uIcc m.t₀ m.t₁) := by
  have r : RegularOn (fun p => warm m p.1 x p.2) (m.I ×ˢ region a x) := by
    unfold warm
    apply RegularOn.matrix_of
    apply RegularOn.pi
    exact fun i => h.reg_warm_row (x := x) i
  rw [h.interval]
  exact without_expected_type r.comp (S := region a x ×ˢ m.I)
    (RegularOn.id.snd.prod RegularOn.id.fst) fun _ hp => ⟨hp.2, hp.1⟩

variable {l s : ℝ}

omit h in
lemma sizes (f : a.Gap x y l s) :
    closedBall 0 (exp (-3 * a.q)) ⊆ boxAt a l s ∧ boxAt a l s ⊆ a.dirs a.q := by
  constructor
  · apply ball_into_box <;> trop [a.budget, lin% f.lower, lin% f.le]
  · intro z hz
    exact ⟨hz.1.trans (by trop [a.budget, lin% f.scale_le]),
      hz.2.trans (by trop [a.budget, lin% f.normal_scale_le])⟩

private lemma jet_integrand (f : a.Gap x y l s) (ht : t ∈ m.I) (i) {d} (hd : d ∈ m.I) :
    JetBound (boxAt a l s) (fun z => integrand m x i t z d) y (exp (19 * a.q)) := by
  simp only [integrand, diffuse, Finset.sum_apply]
  refine .sum (Real.exp_nonneg _) fun j _ => ?_
  obtain ⟨hr, hq⟩ := sizes f
  have hb := (h.jet_b hd f.tx j).mono_set hq
  have j : JetBound (boxAt a l s) (m.K t x) y (exp (7 * a.q)) :=
    (h.box_K ht f).right (fun _ hz => ⟨zero_mem_box, hz⟩)
  exact (box_br (Real.exp_pos _) hr
    (box_br (Real.exp_pos _) hr (j.row i) hb) hb).mono (by trop)

lemma jet_warm (f : a.Gap x y l s) (ht : t ∈ m.I) :
    JetBound (boxAt a l s) (warm m t x) y (exp (19 * a.q)) := by
  unfold warm
  apply JetBound.matrix_of
  refine JetBound.pi (Real.exp_nonneg _) fun i => ?_
  have r := (h.reg_warm_integrand (x := x) i).comp (S := region a x ×ˢ uIcc m.star t)
    (((RegularOn.const t).prod RegularOn.id.snd).prod RegularOn.id.fst)
    (fun _ hp => ⟨⟨ht, uIcc_subset_Icc h.star ht hp.2⟩, hp.1⟩)
  have j := JetBound.ci (f := integrand m x i t) r region_open (x := y) f.pairs
    (fun _ hd => h.jet_integrand f ht i (uIcc_subset_Icc h.star ht hd))
  exact j.mono (by trop [h.short h.star ht])

variable {c d : 𝓡}

lemma smooth_ok (hc : ‖c‖ ≤ vpow a 1.05) (hd : ‖d‖ ≤ vpow a 1.05) :
    SmoothError a x (smooth m γ c d x) where
  reg := by
    have r := (h.reg_warm (x := x)).intervalIntegral_const (f := fun y t => warm m t x y)
      (.of_isOpen region_open) region_open.uniqueDiffOn
    exact without_expected_type (RegularOn.const ((c - d) * γ)).smul r
  jet y l s f := by
    have j := JetBound.ci (f := fun z t => warm m t x z) h.reg_warm region_open (x := y) f.pairs
      (fun t ht => h.jet_warm f (h.interval ▸ ht))
    have j' := (JetBound.const ((c - d) * γ)).smul j
    exact j'.mono (by trop [a.budget, h.viscosity, hc, hd, h.length])

lemma ci_smooth (f : Far a x y) :
    HasCI m.t₀ m.t₁ (fun t => ((c - d) * γ) • warm m t x y) (smooth m γ c d x y) := by
  have r := (h.reg_warm (x := x)).comp (S := uIcc m.t₀ m.t₁)
    ((RegularOn.const y).prod .id) (fun _ ht => ⟨f.pairs, ht⟩)
  exact without_expected_type r.ni.hasCI.smul ((c - d) * γ)

end Venue

end StableCascade.Observer

end

end OAI.MathematicalPhysics.NavierStokes
