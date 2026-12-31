module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPClosedExterior
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPClosedGeometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.SobBundleFoundation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.PClosedCurve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality

-- internal

/-!
# Transforming the semilinear constraints in closed charts

* Going between physical data and (H, K) commutes with going to charts
  (assuming positivity).
* On sound (positive, regular symmetric) pairs, the constraints are
  covariant by the physical computation. Thus the arbitrarily-charted
  global constraints agree with local formulas (`Sound.coord`).
* So too for linearization on regular directions (`Sound.coord_lin`):
  differentiate on short straight lines, which stay sound by compactness.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep

set_option autoImplicit false
open scoped Accelerate FastAdditive
open Filter Topology

open Global Global.HK

variable {M : Atlas 3}

/-- Pointwise positivity of the first field. -/
def Positive {P : Type} (v : CData P) : Prop := ∀ p, (v.1 p).PosDef

namespace Positive

variable {P : Type} {v : CData P} (hv : Positive v)
include hv

lemma encode_pos : Positive (encode v) := fun p => posDef_encH (hv p)

lemma decode_pos : Positive (decode v) := fun p => posDef_decH (hv p)

lemma enc_dec : encode (decode v) = v :=
  Prod.ext (funext fun p => encH_decH (hv p).det_pos) (funext fun p => encK_decK (hv p) _)

lemma dec_enc : decode (encode v) = v :=
  Prod.ext (funext fun p => decH_encH (hv p).det_pos) (funext fun p => decK_encK (hv p) _)

end Positive

structure RegAt (u : CData (X 3)) (x : X 3) : Prop where
  H : CAt 2 u.1 x
  K : CAt 1 u.2 x

/-- Enough classical regularity to evaluate constraints. -/
structure Regular (M : Atlas 3) (v : CData M) : Prop where
  symmH : ∀ p, (v.1 p).Symm
  symmK : ∀ p, (v.2 p).Symm
  reg : ∀ ⦃c⦄, c ∈ M.charts → ∀ ⦃x⦄, x ∈ c.box → RegAt (ecoord M c v) x

structure Sound (M : Atlas 3) (v : CData M) : Prop extends Regular M v where
  pos : Positive v

variable {c b : Chart 3 M} {x : X 3} {p : M} {v w : CData M}

namespace Positive

variable (hv : Positive v) (h : M.Closed) (hc : c ∈ M.charts)
include hv h hc

lemma ecoord_pos (hx : x ∈ c.box) : ((ecoord M c v).1 x).PosDef :=
  h.densForm.pos_coord hc hx hv

lemma metric_pos (hx : x ∈ c.box) : (c.metric v.1 x).PosDef :=
  h.covForm.pos_coord hc hx hv

lemma ecoord_encodeH (hx : x ∈ c.box) :
    (ecoord M c (encode v)).1 x = encH (c.metric v.1 x) := by
  rw [Chart.metric, encH_pull (hv _) (by rw [Mat.det_inv]; exact inv_ne_zero (h.det_pt hc hx)),
    Mat.inv_inv (h.det_pt hc hx)]
  rfl

lemma ecoord_encodeK (hx : x ∈ c.box) :
    (ecoord M c (encode v)).2 x = encK (c.metric v.1 x) (c.metric v.2 x) := by
  rw [Chart.metric, Chart.metric, encK_pull (hv _) _ (by
    rw [Mat.det_inv]; exact inv_ne_zero (h.det_pt hc hx)), Mat.inv_inv (h.det_pt hc hx)]
  rfl

lemma ecoord_H (hx : x ∈ c.box) :
    (ecoord M c v).1 x = encH (c.metric (decode v).1 x) := by
  rw [← hv.decode_pos.ecoord_encodeH h hc hx, hv.enc_dec]

lemma ecoord_K (hx : x ∈ c.box) :
    (ecoord M c v).2 x = encK (c.metric (decode v).1 x) (c.metric (decode v).2 x) := by
  rw [← hv.decode_pos.ecoord_encodeK h hc hx, hv.enc_dec]

lemma metric_decodeH (hx : x ∈ c.box) :
    c.metric (decode v).1 x = decH ((ecoord M c v).1 x) := by
  rw [hv.ecoord_H h hc hx, decH_encH (hv.decode_pos.metric_pos h hc hx).det_pos]

lemma metric_decodeK (hx : x ∈ c.box) :
    c.metric (decode v).2 x = decK ((ecoord M c v).1 x) ((ecoord M c v).2 x) := by
  rw [hv.ecoord_H h hc hx, hv.ecoord_K h hc hx, decK_encK (hv.decode_pos.metric_pos h hc hx)]

lemma phi_decode (Λ : ℝ) (hx : x ∈ c.box) :
    phi Λ (ecoord M c v) x =
    phi Λ (encode (c.metric (decode v).1, c.metric (decode v).2)) x :=
  phi_congr Λ ((eventually_mem_set.mpr (h.box hc hx)).mono fun _ hy => hv.ecoord_H h hc hy)
    ((eventually_mem_set.mpr (h.box hc hx)).mono fun _ hy => hv.ecoord_K h hc hy)

end Positive

namespace RegAt
variable {u w : CData (X 3)}

lemma h (hu : RegAt u x) : CAt 1 u.1 x := hu.H.lower (by decide)

lemma add (hu : RegAt u x) (hw : RegAt w x) : RegAt (u+w) x :=
  ⟨hu.H.add hw.H, hu.K.add hw.K⟩

lemma smul (hu : RegAt u x) (r : ℝ) : RegAt (r • u) x :=
  ⟨contDiffAt_const.smul hu.H, contDiffAt_const.smul hu.K⟩

end RegAt

namespace Regular

lemma add (hv : Regular M v) (hw : Regular M w) : Regular M (v+w) where
  symmH p := (hv.symmH p).add (hw.symmH p)
  symmK p := (hv.symmK p).add (hw.symmK p)
  reg _ hc _ hx := by rw [ecoord_add]; exact (hv.reg hc hx).add (hw.reg hc hx)

lemma smul (hv : Regular M v) (r : ℝ) : Regular M (r • v) where
  symmH p := (hv.symmH p).smul r
  symmK p := (hv.symmK p).smul r
  reg _ hc _ hx := by rw [ecoord_smul]; exact (hv.reg hc hx).smul r

lemma decode_symm (hv : Regular M v) (p : M) : ((decode v).2 p).Symm :=
  symm_decK (hv.symmH p) (hv.symmK p)

end Regular

namespace Sound

variable (hv : Sound M v) (h : M.Closed)
include hv h

lemma metric_reg (hc : c ∈ M.charts) (hx : x ∈ c.box) :
    RegAt (c.metric (decode v).1, c.metric (decode v).2) x := by
  have hp := (hv.pos.ecoord_pos h hc hx).det_pos
  have hr := hv.reg hc hx
  constructor
  · exact (((smooth_decH hp).lower le_top).chain hr.H).congr
      ((eventually_mem_set.mpr (h.box hc hx)).mono fun _ hy => hv.pos.metric_decodeH h hc hy)
  · exact (((smooth_decK hp _).lower le_top).chain
        (f := fun y => ((ecoord M c v).1 y, (ecoord M c v).2 y)) (hr.h.prodMk hr.K)).congr
      ((eventually_mem_set.mpr (h.box hc hx)).mono fun _ hy => hv.pos.metric_decodeK h hc hy)

lemma metric_near (hc : c ∈ M.charts) (hx : x ∈ c.box) :
    ∀ᶠ y in 𝓝 x, (c.metric (decode v).1 y).PosDef ∧ (c.metric (decode v).2 y).Symm :=
  (eventually_mem_set.mpr (h.box hc hx)).mono fun _ hy =>
    ⟨hv.pos.decode_pos.metric_pos h hc hy, h.covForm.symm_coord hv.decode_symm⟩

lemma phi_zero_iff (Λ : ℝ) (hc : c ∈ M.charts) (hx : x ∈ c.box) :
    phi Λ (ecoord M c v) x = 0 ↔
    ConstraintsAt Λ (c.metric (decode v).1) (c.metric (decode v).2) x := by
  have hr := hv.metric_reg h hc hx
  rw [hv.pos.phi_decode h hc Λ hx]
  exact phi_encode_eq_zero Λ (hv.metric_near h hc hx) hr.H hr.K

lemma phi (Λ : ℝ) (hc : c ∈ M.charts) (hx : x ∈ c.box) :
    let g := c.metric (decode v).1
    let k := c.metric (decode v).2
    HK.phi Λ (ecoord M c v) x =
      (-(g x).det * (hamilton g k x - 2 * Λ), (g x).inv.mv (momentum g k x)) := by
  have hr := hv.metric_reg h hc hx
  rw [hv.pos.phi_decode h hc Λ hx]
  exact phi_encode Λ (hv.metric_near h hc hx) hr.H hr.K

end Sound

private theorem trans_constraint {g k g' k' : X 3 → Mat 3} {F : X 3 → X 3}
    (hF : CAt 3 F x) (hd : (jac F x).det ≠ 0)
    (hg : CAt 2 g (F x)) (hk : CAt 1 k (F x))
    (hp : ∀ᶠ y in 𝓝 (F x), (g y).PosDef ∧ (k y).Symm)
    (hg' : g' =ᶠ[𝓝 x] pullMetric F g)
    (hk' : k' =ᶠ[𝓝 x] pullMetric F k) :
    hamilton g' k' x = hamilton g k (F x) ∧
    momentum g' k' x = (jac F x).tp.mv (momentum g k (F x)) := /-impl-/ by
  have hm : MetricAt 2 g (F x) :=
    ⟨hg, hp.mono fun _ hy => hy.1.symm, hp.self_of_nhds.1.det_pos.ne'⟩
  rw [hamilton_congr hg' hk', momentum_congr hg' hk']
  exact ⟨hamilton_pull hm k hF hd,
    momentum_pull (hm.lower (by decide)) hk (hF.lower (by decide)) hd⟩

private lemma trans_metric (h : M.Closed) (hc : c ∈ M.charts) (hb : b ∈ M.charts)
    (hx : x ∈ c.overlap b) (g : M → Mat 3) :
    c.metric g =ᶠ[𝓝 x] pullMetric (b.coord ∘ c.pt) (b.metric g) := by
  filter_upwards [(h.overlap_open hc hb).mem_nhds hx] with y hy
  rw [pullMetric, h.trans_jac hc hb hy, Chart.transJac, Function.comp_apply, Chart.metric,
      Chart.metric, h.left hb hy.2, ← Mat.pull_mm, ← Mat.mm_assoc,
      Mat.inv_mm_self (h.det hb hy.2), Mat.one_mm]

/-- Constraint expressions transport between charts. -/
lemma transport (h : M.Closed) (hc : c ∈ M.charts) (hb : b ∈ M.charts)
    (hp : p ∈ c.dom) (hq : p ∈ b.dom)
    {g k : M → Mat 3}
    (hg : CAt 2 (b.metric g) (b.coord p)) (hk : CAt 1 (b.metric k) (b.coord p))
    (hne : ∀ᶠ y in 𝓝 (b.coord p), (b.metric g y).PosDef ∧ (b.metric k y).Symm) :
    hamilton (c.metric g) (c.metric k) (c.coord p) =
      hamilton (b.metric g) (b.metric k) (b.coord p) ∧
    (c.jac p).tp.mv (momentum (c.metric g) (c.metric k) (c.coord p)) =
      (b.jac p).tp.mv (momentum (b.metric g) (b.metric k) (b.coord p)) := by
  have he : (b.coord ∘ c.pt) (c.coord p) = b.coord p := congrArg b.coord (h.left hc hp)
  rw [← he] at hg hk hne
  have hx := h.overlap hc hp hq
  obtain ⟨he₁, he₂⟩ := trans_constraint ((h.trans_cOn hc hb _ hx).lower le_top)
    (by rw [h.trans_jac hc hb hx]; exact h.trans_det hc hb hx) hg hk hne
    (trans_metric h hc hb hx g) (trans_metric h hc hb hx k)
  rw [he] at he₁ he₂
  refine ⟨he₁, ?_⟩
  rw [he₂, ← Mat.mm_mv, ← Mat.tp_mm, h.trans_jac hc hb hx, Chart.transJac, h.left hc hp,
    Mat.mm_assoc, Mat.inv_mm_self (h.det hc hp), Mat.mm_one]

namespace Sound
variable (hv : Sound M v) (h : M.Closed) (Λ : ℝ)
include hv h

lemma ijac_phi (hc : c ∈ M.charts) (hp : p ∈ c.dom) :
    (yBundle M).ijac c p (HK.phi Λ (ecoord M c v) (c.coord p)) =
    (-((decode v).1 p).det *
      (hamilton (c.metric (decode v).1) (c.metric (decode v).2) (c.coord p) - 2 * Λ),
     ((decode v).1 p).inv.mv ((c.jac p).tp.mv
       (momentum (c.metric (decode v).1) (c.metric (decode v).2) (c.coord p)))) := by
  refine Eq.trans (congrArg _ ?_) (h.y.left hc hp _)
  rw [hv.phi h Λ hc (h.maps hc hp), y_jac,
    show c.metric (decode v).1 (c.coord p) = ((decode v).1 p).pull (c.jac p).inv by
      rw [Chart.metric, h.left hc hp]]
  refine Prod.ext ?_ ?_
  · simp only [Mat.det_pull]
    ring
  · simp only [Mat.inv_pull, Mat.inv_inv (h.det hc hp)]
    simp only [Mat.pull, Mat.tp_tp, Mat.mm_mv]

lemma eq_ijac (hc : c ∈ M.charts) (hp : p ∈ c.dom) :
    ePhi M Λ v p = (yBundle M).ijac c p (HK.phi Λ (ecoord M c v) (c.coord p)) := by
  have hx := h.maps hc hp
  have hr := hv.metric_reg h hc hx
  have he := transport h (h.chart p) hc (h.dom p) hp hr.H hr.K (hv.metric_near h hc hx)
  unfold ePhi
  dsimp only
  rw [hv.ijac_phi h Λ (h.chart p) (h.dom p), hv.ijac_phi h Λ hc hp, he.1, he.2]

lemma coord (hc : c ∈ M.charts) (hx : x ∈ c.box) :
    (yBundle M).coord c (ePhi M Λ v) x = HK.phi Λ (ecoord M c v) x := by
  have hp := h.into hc hx
  rw [Atlas.Bundle.coord, hv.eq_ijac h Λ hc hp, h.y.right hc hp, h.right hc hx]

lemma zero_iff :
    ePhi M Λ v = 0 ↔ ∀ c ∈ M.charts, ∀ x ∈ c.box,
      ConstraintsAt Λ (c.metric (decode v).1) (c.metric (decode v).2) x := by
  refine ⟨fun h0 c hc x hx => (hv.phi_zero_iff h Λ hc hx).mp ?_, fun h0 => funext fun p => ?_⟩
  · rw [← hv.coord h Λ hc hx, h0, Atlas.Bundle.coord_zero]; rfl
  · have hc := h.chart p
    have hx := h.maps hc (h.dom p)
    rw [hv.eq_ijac h Λ hc (h.dom p), (hv.phi_zero_iff h Λ hc hx).mpr (h0 _ hc _ hx), map_zero]
    rfl

end Sound

lemma tube {α β : Type*} [TopologicalSpace β] {l : Filter α} {K : Set β} {P : α → β → Prop}
    (hK : IsCompact K) (hP : ∀ y ∈ K, ∀ᶠ z in l ×ˢ 𝓝 y, P z.1 z.2) :
    ∀ᶠ x in l, ∀ y ∈ K, P x y := by
  obtain ⟨_, hs, _, ht, h⟩ := mem_prod_iff.mp (hK.mem_prod_nhdsSet_of_forall hP)
  exact mem_of_superset hs fun x hx y hy =>
    h (a := (x, y)) ⟨hx, subset_of_mem_nhdsSet ht hy⟩

lemma Positive.eventually (hv : Positive v) (h : M.Closed)
    {α : Type*} {l : Filter α} {f : α → CData M}
    (hs : ∀ᶠ i in l, ∀ p, ((f i).1 p).Symm)
    (ht : ∀ c ∈ M.charts, ∀ x ∈ c.box, Tendsto (fun z => (ecoord M c (f z.1)).1 z.2)
      (l ×ˢ 𝓝 x) (𝓝 ((ecoord M c v).1 x))) :
    ∀ᶠ i in l, Positive (f i) := by
  suffices ∀ᶠ i in l, ∀ p ∈ M.pts, ((f i).1 p).PosDef from
    this.mono fun i hi p => hi _ (h.mem p)
  refine tube h.compact fun p _ => ?_
  have hc := h.chart p
  have hp := h.dom p
  have hx := h.maps hc hp
  have hu : Tendsto (fun z : α × M => (z.1, (M.chart p).coord z.2)) (l ×ˢ 𝓝 p)
      (l ×ˢ 𝓝 ((M.chart p).coord p)) :=
    tendsto_fst.prodMk ((h.nhds_coord hc hp).tendsto.comp tendsto_snd)
  filter_upwards [((ht _ hc _ hx).comp hu).eventually (hv.ecoord_pos h hc hx).eventually,
    tendsto_fst.eventually hs, tendsto_snd ((h.dom_open hc).mem_nhds hp)] with z hz hs' hm
  exact (h.densForm.pos_at hc hm).mp (hz (h.densForm.symm_coord hs'))

lemma Sound.line (hv : Sound M v) (h : M.Closed) (hw : Regular M w) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Sound M (v + t • w) := by
  have hr (t : ℝ) := hv.add (hw.smul t)
  refine (hv.pos.eventually h (Eventually.of_forall fun t => (hr t).symmH) ?_).mono
    fun t hp => ⟨hr t, hp⟩
  intro c hc x hx
  have h1 := (hv.reg hc hx).H.continuousAt
  have h2 := (hw.reg hc hx).H.continuousAt
  simpa only [ecoord_add, ecoord_smul, zero_smul, add_zero] using!
    (h1.tendsto.comp tendsto_snd).add ((tendsto_fst (f := 𝓝 (0 : ℝ))).smul
      (h2.tendsto.comp tendsto_snd))

private lemma linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
    HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a

lemma RegAt.deriv {u w : CData (X 3)} (hu : RegAt u x) (Λ : ℝ)
    (hp : 0 < (u.1 x).det) (hw : RegAt w x) :
    HasDerivAt (fun t : ℝ => phi Λ (u + t • w) x) (dphi Λ u w x) 0 := by
  have dJ : HasDerivAt (fun t : ℝ => valJet (u + t • w) x) (valJet w x) 0 := by
    refine (linear (valJet u x) _).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [valJet_add hu.h (hw.smul t).h, valJet_smul]
  have dL : HasDerivAt (fun t : ℝ => L (u + t • w) x) (L w x) 0 := by
    refine (linear (L u x) _).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [L_add hu.H hu.K (hw.smul t).H (hw.smul t).K, L_smul]
  simpa only [zero_smul, add_zero] using dphi_deriv_of_jet Λ
    (v := fun t => u + t • w) (by simpa only [zero_smul, add_zero]) dJ dL

/-- Linearization of the constraints in H,K. -/
def eLinPhi (M : Atlas 3) (Λ : ℝ) (v w : CData M) (p : M) : Y :=
  let c := M.chart p
  (yBundle M).ijac c p (dphi Λ (ecoord M c v) (ecoord M c w) (c.coord p))

lemma eLinPhi_add (h : M.Closed) (Λ : ℝ) (v : CData M) {z : CData M}
    (hw : Regular M w) (hz : Regular M z) :
    eLinPhi M Λ v (w+z) = eLinPhi M Λ v w + eLinPhi M Λ v z := by
  funext p
  have hc := h.chart p
  have hx := h.maps hc (h.dom p)
  have hw' := hw.reg hc hx
  have hz' := hz.reg hc hx
  simp only [eLinPhi, ecoord_add, dphi_add _ _ hw'.H hw'.K hz'.H hz'.K, map_add, Pi.add_apply]

namespace Sound
variable (hv : Sound M v) (h : M.Closed) (Λ : ℝ) (hw : Regular M w)
include hv h hw

lemma deriv_phi (hc : c ∈ M.charts) (hx : x ∈ c.box) :
    HasDerivAt (fun t : ℝ => HK.phi Λ (ecoord M c (v + t • w)) x)
      (dphi Λ (ecoord M c v) (ecoord M c w) x) 0 := by
  simp only [ecoord_add, ecoord_smul]
  exact (hv.reg hc hx).deriv Λ (hv.pos.ecoord_pos h hc hx).det_pos (hw.reg hc hx)

lemma deriv (p : M) :
    HasDerivAt (fun t : ℝ => ePhi M Λ (v + t • w) p) (eLinPhi M Λ v w p) 0 :=
  ((yBundle M).ijac _ p).hasFDerivAt.comp_hasDerivAt 0
    (hv.deriv_phi h Λ hw (h.chart p) (h.maps (h.chart p) (h.dom p)))

lemma coord_lin (hc : c ∈ M.charts) (hx : x ∈ c.box) :
    (yBundle M).coord c (eLinPhi M Λ v w) x =
    dphi Λ (ecoord M c v) (ecoord M c w) x := by
  have d := ((yBundle M).jac c (c.pt x)).hasFDerivAt.comp_hasDerivAt 0
    (hv.deriv h Λ hw (c.pt x))
  exact d.unique ((hv.deriv_phi h Λ hw hc hx).congr_of_eventuallyEq
    ((hv.line h hw).mono fun _ hs => hs.coord h Λ hc hx))

end Sound

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep
