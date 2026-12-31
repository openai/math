module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment.BridgeAPMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AtMinus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic

/-!
# The scri extension for a P metric
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-!
## Reflection through past scri

We have metrics genuinely smooth up to scri at the minus end.
Extend them smoothly to get a manifold without boundary. We
want agreement (through scri) with any smooth local representative,
and a consistent choice of time orientation including on the
extension.

Here we use a Seeley operator in the radial variable *in Cartesian
tensor components*. This has a bonus: since the depth tangent vector
is unchanged as we vary depth, cross-term constraints used for the
orientation hold through the extension, so time orientation is easy.

Input: a metric defined at positive depth, with some good local
representative at each point of scri (no continuous choice needed).
-/

section
open Kerr Ferry AP
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

section
variable (h : Lor (flat 4))

/-- The metric on half-space at a scri point. -/
def Half (z : V 4) (g : V 4 → Mat 4 4) : Prop :=
  ∀ᶠ y in 𝓝 z, 0 ≤ x y → Color g y ∧ ContDiffAt ℝ ∞ g y ∧
    (0 < x y → h.cone y = (oriented g).cone y)

def down (z : V 4 × ℝ) := polar (z.1 0) z.2 (ang z.1)

def stop (z : V 4 × ℝ) : Mat 4 4 :=
  if 0 < z.2 then h.mat (down z)
  else limUnder (𝓝[>] (0:ℝ)) fun t => h.mat (down (z.1, t))

def extend (z : V 4) := Seeley.extend (stop h) (z, x z)

/-- Brush on the continuation, preserving the original cone at positive depth. -/
def finish : Lor (flat 4) :=
  ⟨fun z => if 0 < x z then h.cone z else (oriented (extend h)).cone z⟩

lemma finish_pos {z : V 4} (hz : 0 < x z) : (finish h).cone z = h.cone z := ite_eq_left hz

end

variable {h : Lor (flat 4)} {z : V 4} {g : V 4 → Mat 4 4}

namespace Half
open SmoothBranching.Extensions

lemma cd {p : V 4 × ℝ} (hp : x p.1 < 2) : ContDiffAt ℝ ∞ down p :=
  contDiffAt_polar (cd_then contDiffAt_fst cd_time) contDiffAt_snd
    (cd_then contDiffAt_fst (contDiffAt_ang hp))

lemma stop_eq {p : V 4 × ℝ} (hc : ContinuousAt g (down p))
    (hh : ∀ᶠ y in 𝓝 (down p), 0 < x y → h.mat y = g y)
    (hp : x p.1 < 2) (hw : p.2 ∈ Ico 0 2) : stop h p = g (down p) := by
  rcases p with ⟨z, t⟩
  have hx : x (down (z, t)) = t := x_polar _ hw.2 (rad_ang hp)
  rcases hw.1.eq_or_lt with (e : 0 = t) | e
  · subst t
    rw [stop, ite_eq_right (show ¬0 < (0:ℝ) from lt_irrefl _)]
    have ht : Tendsto (fun t => down (z, t)) (𝓝[>] 0) (𝓝 (down (z, 0))) :=
      (cd hp).continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds)
    refine Tendsto.limUnder_eq ((hc.tendsto.comp ht).congr' ?_)
    filter_upwards [ht.eventually hh, Ioo_mem_nhdsGT (show (0:ℝ)<2 by norm_num)] with t hm hw
    have ht : 0 < x (down (z, t)) := hw.1.trans_eq (x_polar _ hw.2 (rad_ang hp)).symm
    exact (hm ht).symm
  · rw [stop, ite_eq_left e]
    exact hh.self_of_nhds (hx.symm ▸ e)

noncomputable def rule (d : V 4) : Submodule ℝ (Mat 4 4) where
  carrier := {G | G.IsSymm ∧ ∀ v, bil G d v = bil G d 1 * v 0}
  zero_mem' := ⟨Matrix.isSymm_zero, fun _ => by simp [bil]⟩
  add_mem' {a b} ha hb := by
    refine ⟨ha.1.add hb.1, fun v => ?_⟩
    simp only [bil, Matrix.add_mulVec, dotProduct_add, add_mul]
    exact congrArg₂ (·+·) (ha.2 v) (hb.2 v)
  smul_mem' c a ha := by
    refine ⟨ha.1.smul _, fun v => ?_⟩
    simp only [bil, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
    exact congrArg (c * ·) (ha.2 v)

variable (hh : Half h z g) (hz : x z = 0)
include hh hz

lemma stop_near :
    ∀ᶠ p : V 4 × ℝ in 𝓝 (z, x z), 0 ≤ p.2 →
      stop h p = g (down p) ∧ ContDiffAt ℝ ∞ (g ∘ down) p ∧
      stop h p ∈ rule (depthVec p.1) := by
  have hx := hz.trans_lt (by norm_num : (0:ℝ)<2)
  have hd : Tendsto down (𝓝 (z, x z)) (𝓝 z) := by
    simpa only [down, polar_repr] using (cd (p := (z, x z)) hx).continuousAt.tendsto
  filter_upwards [hd.eventually hh.eventually_nhds,
    continuousAt_fst.eventually (continuous_x.continuousAt.eventually (eventually_lt_nhds hx)),
    continuousAt_snd.eventually (eventually_lt_nhds hx)] with p hp h₂ hw
  intro hw₀
  have he : x (down p) = p.2 := x_polar _ hw (rad_ang h₂)
  have he' : depthVec (down p) = depthVec p.1 := by
    rw [depthVec, down, ang_polar _ hw (rad_ang h₂)]
    rfl
  obtain ⟨h, c, -⟩ := hp.self_of_nhds (he.symm ▸ hw₀)
  rw [stop_eq c.continuousAt (hp.mono fun _ h hx => congrArg Cone.g ((h hx.le).2.2 hx))
    h₂ ⟨hw₀, hw⟩]
  refine ⟨rfl, c.comp p (cd h₂), h.lor.isSymm, fun v => ?_⟩
  obtain ⟨L, -, e⟩ := h.affine
  rw [← he', e, e, Pi.one_apply, mul_one, neg_mul]

lemma agreement : ∀ᶠ y in 𝓝 z, 0 ≤ x y → extend h y = g y := by
  filter_upwards [(tendsto_id.prodMk_nhds continuous_x.continuousAt).eventually
    (hh.stop_near hz)] with y he
  intro hy
  dsimp only [id_eq] at he
  rw [extend, Seeley.extend_nonneg hy, (he hy).1, down, polar_repr]

lemma coincides : (finish h).cone =ᶠ[𝓝 z] (oriented (extend h)).cone := by
  filter_upwards [hh, hh.agreement hz] with y hy he
  by_cases hx : 0 < x y
  · rw [finish_pos _ hx, (hy hx.le).2.2 hx]
    exact oriented_cone_congr (he hx.le).symm
  · exact ite_eq_right hx

lemma agrees : ∀ᶠ y in 𝓝 z, 0 ≤ x y → (finish h).mat y = g y := by
  filter_upwards [eq_mat (hh.coincides hz), hh.agreement hz] with y he h
  exact fun hx => he.trans (h hx)

lemma nonnegative :
    ∀ᶠ y in 𝓝 z, 0 ≤ x y → Color (extend h) y := by
  filter_upwards [hh, (hh.agreement hz).eventually_nhds] with y h he
  intro hx
  exact (h hx).1.congr (he.self_of_nhds hx) fun hy =>
    (he.and (continuous_x.continuousAt.eventually (eventually_ge_nhds hy))).mono
      fun _ h => h.1 h.2

variable [Seeley.Theory]

lemma reflected :
    ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (extend h) y ∧ extend h y ∈ rule (depthVec y) := by
  have ht : ∀ᶠ p in 𝓝 (z, x z), ∀ t ∈ Seeley.touch p.2,
      ContDiffWithinAt ℝ ∞ (stop h) (univ ×ˢ Ici 0) (p.1, t) ∧
      stop h (p.1, t) ∈ rule (depthVec p.1) := by
    rw [← nhdsWithin_univ, ← univ_prod_univ]
    let P (q : V 4 × ℝ) :=
      ContDiffWithinAt ℝ ∞ (stop h) (univ ×ˢ Ici 0) q ∧ stop h q ∈ rule (depthVec q.1)
    apply Seeley.eventually_touch (P := P)
    rw [Seeley.touch_nonneg hz.ge]
    rintro _ rfl
    rw [eventually_nhdsWithin_iff]
    filter_upwards [(hh.stop_near hz).eventually_nhds] with p h
    intro hp
    obtain ⟨-, hc, hr⟩ := h.self_of_nhds hp.2
    refine ⟨hc.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hp, hr⟩
    exact eventually_nhdsWithin_iff.mpr (h.mono fun _ h hq => (h hq.2).1)
  filter_upwards [(tendsto_id.prodMk_nhds continuous_x.continuousAt).eventually ht,
    continuous_x.continuousAt.eventually (eventually_lt_nhds (hz.trans_lt (show 0 < (2:ℝ) by norm_num)))]
    with y hy hx
  refine ⟨cd_then (contDiffAt_id.prodMk (contDiffAt_x hx))
    (Seeley.contDiffAt_extend le_rfl (fun t ht => (hy t ht).1)), ?_⟩
  rcases le_or_gt 0 (x y) with hy₀|hy₀
  · rw [extend, Seeley.extend_nonneg hy₀]
    exact (hy _ (by rw [Seeley.touch_nonneg hy₀]; exact rfl)).2
  · rw [extend, Seeley.extend_neg hy₀]
    exact Submodule.sum_mem _ (fun j hj => Submodule.smul_mem _ _ (hy _ (Seeley.sample_mem hj)).2)

lemma color : ∀ᶠ y in 𝓝 z, Color (extend h) y := by
  have c := (hh.nonnegative hz).self_of_nhds hz.ge
  have hc := (hh.reflected hz).self_of_nhds.1.continuousAt
  have hd : ContinuousAt depthVec z :=
    continuousAt_const.tx (contDiffAt_ang (k := 0) c.domain).continuousAt.neg
  have hneg : bil (extend h z) (depthVec z) 1 < 0 := by
    obtain ⟨L, hl, e⟩ := c.affine
    rwa [e, Pi.one_apply, mul_one, neg_lt_zero]
  filter_upwards [hh.nonnegative hz, hh.reflected hz,
    hc.eventually c.lor.eventually_symm,
    (hc.bil hd continuousAt_const).eventually (eventually_lt_nhds hneg)] with y hy hr hs hn
  rcases le_or_gt 0 (x y) with hx|hx
  · exact hy hx
  · exact {
      domain := hx.trans (by norm_num)
      lor := hs hr.2.1
      affine := ⟨_, neg_pos.mpr hn, fun w => by rw [neg_mul, neg_neg]; exact hr.2.2 w⟩
      past := fun he => (hx.ne he).elim
      vacuum := fun he => (hx.not_ge he.le).elim }

end Half

lemma finish_eq (hz : 0 ≤ x z) (hc : ContinuousAt g z)
    (hh : ∀ᶠ y in 𝓝 z, 0 < x y → h.mat y = g y) : (finish h).mat z = g z := by
  rcases hz.eq_or_lt with e|e
  · have hx : x z < 2 := e ▸ (by norm_num)
    have he : down (z, x z) = z := polar_repr _
    unfold Lor.mat
    simp only [finish, ite_eq_right e.not_lt]
    change extend h z = _
    rw [← he] at hc hh
    rw [extend, Seeley.extend_nonneg hz,
      Half.stop_eq hc hh hx ⟨hz, hx⟩, he]
  · exact (congrArg Cone.g (finish_pos h e)).trans (hh.self_of_nhds e)

/-- Through-face geometry in P. -/
structure Luster (m : Lor (flat 4)) (z : V 4) : Prop where
  port : Port m z
  smooth : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ m.mat y
  past : ∀ᶠ y in 𝓝 z, x y = 0 → WeakAt m x y
  coming : Incoming m z

lemma Half.luster [Seeley.Theory] [PhysicalAPI] (hh : Half h z g) (hz : x z = 0) :
    Luster (finish h) z where
  port := (color_port (((hh.color hz).and (hh.reflected hz)).mono
    fun _ h => ⟨h.1, h.2.1.of_le (by decide)⟩)).congr (hh.coincides hz)
  smooth := by
    filter_upwards [(eq_mat (hh.coincides hz)).eventuallyEq_nhds, hh.reflected hz] with y he h
    exact h.1.congr_of_eventuallyEq he
  past := by
    filter_upwards [hh.color hz, hh.coincides hz] with y h he
    exact fun hy => (h.weak hy).of_cone he
  coming := (hh.color hz).self_of_nhds.incoming.congr (hh.coincides hz).eq_of_nhds

end

/-!
## AP seam at past null infinity

Criterion to continue a metric (defined at positive depth)
through scri and certify the AP trace there. We ask for AP
representatives `u` in spin coordinates at each point (spin-frame),
and individual smoothness up to scri (via another representative
`U` agreeing at nonnegative depth).
-/

open Kerr Ferry AP AP.Scri
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

structure Glint (L : Tilt) (S : Beam) (h : Lor (flat 4)) (u U : Pt → State) (p : Pt)
    : Prop extends Tinted (lapse L) u p where
  trace : p.w = 0 → Encodes 1 L S (p.v, p.u) (u p)
  metric : 0 < p.w → h.cone (event p) = (oriented (cg (AP.Scri.lapse L) u)).cone (event p)
  agrees : u p = U p
  smooth : ContDiffAt ℝ ∞ U p

def Shiny (L : Tilt) (S : Beam) (h : Lor (flat 4)) (p : Pt) : Prop :=
  ∃ u U, IsEquiv u ∧ IsEquiv U ∧ ∀ᶠ q in 𝓝 p, 0 ≤ q.w → Glint L S h u U q

structure Shimmer (a : ℝ) (L : Tilt) (S : Beam) (h : Lor (flat 4)) : Prop where
  live : Live L S (Ici a)
  shiny {p : Pt} : p.u ≠ 0 → p.w = 0 → a ≤ p.v → Shiny L S h p

variable [PhysicalAPI] {L : Tilt} {S : Beam} {h : Lor (flat 4)}
    {u U : Pt → State} {p : Pt}

lemma Shiny.congr {m : Lor (flat 4)} (hs : Shiny L S h p) (hu : p.u ≠ 0)
    (he : ∀ᶠ y in 𝓝 (event p), 0 < x y → m.cone y = h.cone y) : Shiny L S m p := by
  obtain ⟨u, U, i, I, hg⟩ := hs
  refine ⟨u, U, i, I, ?_⟩
  filter_upwards [hg, (cont_event hu).eventually he] with q hg he
  intro hw
  have g := hg hw
  exact { g with
    metric := fun hx =>
      (he (x_event g.valid g.domain ▸ hx)).trans (g.metric hx) }

section

variable (eu : IsEquiv u) (eU : IsEquiv U)
include eu eU

lemma glint_cg (g : Glint L S h u U p) :
    cg (lapse L) U (event p) = cg (lapse L) u (event p) := by
  have i := isInv_lapse L p g.valid
  rw [cg_event g.valid g.domain i (eU p g.valid),
    cg_event g.valid g.domain i (eu p g.valid), g.agrees]

lemma glint_half (hg : ∀ᶠ q in 𝓝 p, 0 ≤ q.w → Glint L S h u U q) (hp : 0 ≤ p.w) :
    Half h (event p) (cg (lapse L) U) := by
  have g := hg.self_of_nhds hp
  refine event_open g.valid g.domain ?_
  filter_upwards [parameters_near g.valid g.domain, hg.eventually_nhds] with q hq hg
  intro hx
  have ex := x_event hq.1 hq.2
  have near (hw : 0 < q.w) : ∀ᶠ q' in 𝓝 q, Glint L S h u U q' :=
    (hg.and (cont_w.eventually (eventually_ge_nhds hw))).mono fun _ h => h.1 h.2
  have g := hg.self_of_nhds (hx.trans_eq ex)
  have c := g.color (fun hw => (near hw).mono fun _ g => g.toTinted) (isInv_lapse L) eu
  have e := glint_cg eu eU g
  refine ⟨c.congr e (fun hw => event_open hq.1 hq.2
      ((near (hw.trans_eq ex)).mono fun _ => glint_cg eu eU)),
    cd_cg hq.1 hq.2 g.lapse g.smooth le_rfl ?_,
    fun hw => (g.metric (hw.trans_eq ex)).trans (oriented_cone_congr e.symm)⟩
  exact (valid_near hq.1).mono fun _ h => ⟨isInv_lapse L _ h, eU _ h⟩

end

variable [Seeley.Theory] {a : ℝ}

lemma Shiny.luster (hs : Shiny L S h p) (hp : p.w = 0) :
    Luster (finish h) (event p) := by
  obtain ⟨_, _, eu, eU, hg⟩ := hs
  have g := hg.self_of_nhds hp.ge
  exact (glint_half eu eU hg hp.ge).luster ((x_event g.valid g.domain).trans hp)

lemma Shimmer.luster (hs : Shimmer a L S h) {z : V 4} (hz : x z = 0) (ha : a ≤ z 0) :
    Luster (finish h) z := by
  have hx := hz.trans_lt (by norm_num : (0:ℝ)<2)
  exact event_liftPt hx ▸ (hs.shiny (liftPt_ne hx) hz ha).luster hz

lemma Shimmer.minus (hs : Shimmer a L S h) : AtMinus a L S (finish h).mat where
  live := hs.live
  germ p hu hw ha := by
    have sh := hs.shiny hu hw ha
    have lus := sh.luster hw
    obtain ⟨u, U, eu, eU, hg⟩ := sh
    refine ⟨lus.port.metric (lus.smooth.self_of_nhds.of_le (by decide)), u, eu, ?_⟩
    have hx := (x_event hu (hw.trans_lt (by norm_num))).trans hw
    filter_upwards [hg, (cont_event hu).eventually ((glint_half eu eU hg hw.ge).agrees hx)]
      with q hg he
    intro hw
    have g := hg hw
    refine ⟨g.field.of_le (by decide), g.full, ?_, g.trace⟩
    rw [he (x_event g.valid g.domain ▸ hw), glint_cg eu eU g]
    exact cg_event g.valid g.domain (isInv_lapse L q g.valid) (eu q g.valid)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment
