module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.BaseSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Wave.WaveSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Base.Realize
import OAI.MathematicalPhysics.NewtonianGravity.Triple.BasicProps
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.FastCoord

/-!
# Ports at positive escape speed

We realize spatial and planar ports, and late cuts, from the full wave
sections in `WaveSpec`. The outgoing section itself is an apocenter cut
(the first of a sequence of cuts). The domain will be a product band
with ample room in phase; no periodicity needed here. We use `Realize`
to make a harbor, transferring the wave results (including NC and
transversality) to its planar and spatial labels.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Base

open Set Filter Symp Triple Geographic FullPort Wave NC
open scoped ContDiff FastNormed FastBox FastCoord Topology Real

namespace Hyperbolic

variable {G : Grid} {s : Split} {d : ℕ}

/-! ### Apo sections as attitude charts -/

lemma pt_nc {x : Input} (hx : G.Good s x) (n : ℕ) :
    NCAt (G.pt s n) x :=
  (s.ncAt_ord hx.mass (hx.laws n).apo.dom).comp
    (f := fun z : Input => (z.1, G.cut n z)) (NCAt.id.fst.pair (hx.laws n).nc)

lemma mapZ_yaw (x : Input) (a : ℝ) :
    x.mapZ (Osc.yaw a) = (x.1, x.2.1, yaw a x.2.2) := by
  change (_, _, _, _, x.2.2.2.2) = (x.1, x.2.1, _, _, x.2.2.2.2 + 0)
  rw [add_zero]
  rfl

lemma pt_at {x : Input} (lat : |x.2.2.1.2.1| < π / 2)
    (hg : ∀ᶠ y in 𝓝 x, G.Good s y) (n : ℕ) :
    At ω (G.pt s n) x := by
  have hx := hg.self_of_nhds
  have t : ContDiff ℝ ω (fun z : FullPort => (x.1, x.2.1, z)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have eg := (t.continuous.tendsto x.2.2).eventually hg
  refine ⟨(pt_nc hx n).analyticAt.contDiffAt, one_pos, ?_, lat, ?_, ?_, ?_, ?_⟩
  · rw [formAt_one]
    refine CutAt.of_ord (s := s) (A := fun z => G.cut n (x.m, x.h, z))
      le_top hx.mass isSymp_fullPortForm (.inr rfl) finrank_fullPort ?_
    filter_upwards [eg] with y hy
    have h := hy.laws n
    exact ⟨h.nc.analyticAt.contDiffAt.comp (f := fun z => (x.m, x.h, z)) _ t.contDiffAt,
      h.apo.dom, h.energy, h.preserves⟩
  · filter_upwards [eg] with y hy
    rw [Grid.pt, s.regJ_ord hy.mass (hy.laws n).apo.dom, (hy.laws n).angular, mom, one_mul]
    rfl
  · have b : ∀ᶠ r in 𝓝 0, |r| < G.buffer :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using G.buffer_pos))
    filter_upwards [continuousAt_fst.eventually b, continuousAt_snd.eventually eg] with p hb hp
    have hp' := (hp.laws n).yaw _ hb
    rw [mapZ_yaw] at hp'
    rw [Grid.pt, Grid.pt, s.mapR_ord hp.mass (isRot_azimuth (.inr rfl) _).isOrth.norm_map, ← hp']
  · filter_upwards [eg] with y hy
    rw [Grid.pt, Grid.pt, s.mapR_ord hy.mass (isOrth_flipAxis _ _).norm_map,
      ← (hy.laws n).meridian]
    rfl
  · filter_upwards [eg] with y hy
    rw [Grid.pt, Grid.pt, s.mapR_ord hy.mass (isOrth_flipAxis _ _).norm_map,
      ← (hy.laws n).equator]
    rfl

/-! ### NC for the coordinate changes -/

lemma raise_nc {u : ℝ × Port d} (hu : Liftable u) : NCAt (raise d) u := by
  have hu' : NCAt (fun v => v) u := NCAt.id
  rcases hu.hd with rfl | rfl
  · change NCAt (F := FullPort) (fun v => (((0, v.1), 0), (v.2.1, 0), v.2.2)) u
    exact (((NCAt.zero.pair hu'.fst).pair NCAt.zero).pair
      ((hu'.snd.fst.pair NCAt.zero).pair hu'.snd.snd))
  · have ha := NCAt.Geographic_reducedAtt NCAt.zero hu'.fst hu'.snd.fst.Center_area hu.bound
    refine (ha.pair hu'.snd).congr ?_
    exact .of_forall fun v => Prod.ext (att_raise v).symm rfl

lemma lift_nc {p : Vars (Port d)} (hu : Liftable p.2.2) :
    NCAt liftLabel p :=
  NCAt.id.fst.pair (NCAt.id.snd.fst.pair
    ((raise_nc hu).comp (f := fun v : Vars (Port d) => v.2.2) NCAt.id.snd.snd))

lemma down_nc (hd : d = 2 ∨ d = 3) : NCConst (down d) := by
  rcases hd with rfl | rfl
  · change NCConst (vadj planeIncl)
    nc
  · change NCConst (ContinuousLinearMap.id ℝ (V 3))
    nc

lemma down_apply_nc (hd : d = 2 ∨ d = 3)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
    {A : (V 3 →L[ℝ] V d) → E →L[ℝ] F} (hA : NCAt A (down d))
    {p : Vars (Port d)} {f : Vars (Port d) → E} (hf : NCAt f p) :
    NCAt (fun x => A (down d) (f x)) p :=
  (hA.comp (f := fun _ => down d) (NCAt.const (down_nc hd))).clm_apply hf

def rvLabel (p : Vars (Port d)) : Vars (Port d) :=
  (p.1, p.2.1, rv p.2.2)

lemma rvLabel_nc (p : Vars (Port d)) :
    NCAt rvLabel p :=
  have hp : NCAt (fun v => v) p := NCAt.id
  have hw := hp.snd.snd.snd.snd
  have hr : NCConst (Center.rev d) := by nc
  have hz := (NCAt.const hr).clm_apply hp.snd.snd.snd.fst
  hp.fst.pair (hp.snd.fst.pair
    (hp.snd.snd.fst.neg.pair (hz.pair (hw.fst.pair hw.snd.neg))))

/-! ### Transport to the past -/

variable {m : M} {h w : ℝ} {u : ℝ × Port d} {H : Harbor}

lemma shore_past (hu : H.safe d m h u) :
    revR d (H.shore d .future m h (rv u)) = H.shore d .past m h u :=
  (congrArg _ (H.shore_rev hu .past)).trans (revR_revR _)

lemma nc_past (hu : H.safe d m h u)
    (hp : NCAt (H.entry d .future) (m, h, rv u)) :
    NCAt (H.entry d .past) (m, h, u) := by
  refine ((NCAt.const (ncConst_revR d)).clm_apply
    (hp.comp (f := rvLabel) (rvLabel_nc (m, h, u)))).congr ?_
  exact ((H.isOpen_safe d).eventually_mem hu).mono fun _ hv => shore_past hv

def late_past (C : H.LateCuts d .future) : H.LateCuts d .past where
  pt n := rev d ∘ C.pt n ∘ rvLabel
  elapsed n := C.elapsed n ∘ rvLabel
  tends hu := C.tends (H.safe_rev hu)
  apo hu n := (C.apo (H.safe_rev hu) n).reverse
  pass hu n := by
    have hm := (H.slice hu .past).pos
    rw [← shore_past hu, Function.comp_apply, ← H.split.revR_ord hm]
    exact (pass_rev_iff hm).mpr (C.pass (H.safe_rev hu) n)
  regular := by
    intro m h u hu n
    have p := C.regular (H.safe_rev hu) n
    have rv := rvLabel_nc (m, h, u)
    exact ⟨(NCAt.const (ncConst_rev d)).clm_apply (p.1.comp (f := rvLabel) rv),
      p.2.1.comp (f := rvLabel) rv, p.2.2⟩
  transverse := by
    intro m h j z L β hu n
    let f (t : ℝ) := ‖(C.pt n (m, h, -j, Center.rev d z, L, t)).1.1‖
    change 0 < -deriv (fun t => f (-t)) β
    rw [deriv_comp_neg, neg_neg]
    exact C.transverse (H.safe_rev hu) n

/-! ### Terminals from a grid, on a regular window -/

def raw (s : Split) (G : Grid) (S : Set Label) : Raw where
  split := s
  out := G.pt s 0
  domain := S
  tau _ := 0

structure Regular (s : Split) (G : Grid) (S : Set Label) : Prop where
  valid : (raw s G S).Valid ω
  good : ∀ x ∈ S, G.Good s x

namespace Regular

variable {S : Set Label} (hS : Regular s G S)

def pt (G : Grid) (n : ℕ) (p : Vars (Port d)) : Pt d :=
  mapPt (down d) (G.cut n (liftLabel p))

include hS

lemma up_pt (hu : (raw s G S).Safe d m h u) (n : ℕ) :
    mapPt (up d) (pt G n (m, h, u)) = G.cut n (liftLabel (m, h, u)) := by
  rcases hu.ok.hd with rfl | rfl
  · refine up_down_pt (((hS.good _ hu.mem).laws n).equator.symm.trans ?_)
    exact congrArg (fun z => G.cut n (m, h, z)) (equator_plane u)
  · rfl

lemma transverse {j L β : ℝ} {z : Center d}
    (hu : (raw s G S).Safe d m h (j, z, L, β)) (n : ℕ) :
    0 < deriv (fun t => ‖(pt G n (m, h, j, z, L, t)).1.1‖) β := by
  let p (t : ℝ) := (m, h, j, z, L, t)
  have hp : ContinuousAt p β :=
    continuousAt_const.prodMk (continuousAt_const.prodMk (continuousAt_const.prodMk
      (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))))
  have e : (fun t => ‖(pt G n (m, h, j, z, L, t)).1.1‖) =ᶠ[𝓝 β]
      (fun t => ‖(G.cut n (liftLabel (p t))).1.1‖) := by
    filter_upwards [hp.eventually ((hS.valid.isOpen d).eventually_mem hu)] with t ht
    rw [← hS.up_pt ht]
    exact (norm_up hu.ok.hd _).symm
  rw [e.deriv_eq]
  exact ((hS.good _ hu.mem).laws n).transverse

def late (d : ℕ) : hS.valid.harbor.LateCuts d .future where
  pt := pt G
  elapsed n := G.elapsed n ∘ liftLabel
  tends := by
    intro m h u (hu : (raw s G S).Safe d m h u)
    exact (hS.good _ hu.mem).elapsed
  apo := by
    intro m h u (hu : (raw s G S).Safe d m h u) n
    apply (Split.isApo_map_iff (norm_up hu.ok.hd)).mp
    rw [hS.up_pt hu]
    exact ((hS.good _ hu.mem).laws n).apo
  pass := by
    intro m h u (hu : (raw s G S).Safe d m h u) n
    change Pass m h ((raw s G S).shore d .future m h u) (s.ord m _) _
    have hm : m.Pos := (hS.good _ hu.mem).mass
    apply (pass_map_iff hm (norm_up hu.ok.hd)).mp
    rw [hS.valid.up_shore hu, s.mapR_ord hm (norm_up hu.ok.hd), hS.up_pt hu]
    exact ((hS.good _ hu.mem).laws n).pass
  regular := by
    intro m h u (hu : (raw s G S).Safe d m h u) n
    have g := (hS.good _ hu.mem).laws n
    have l := lift_nc (p := (m, h, u)) hu.ok
    exact ⟨down_apply_nc hu.ok.hd (ncAt_mapPt _) (g.nc.comp l), g.nc_elapsed.comp l, g.nonneg⟩
  transverse hu n := hS.transverse hu n

lemma nc_future (hu : (raw s G S).Safe d m h u) :
    NCAt (hS.valid.harbor.entry d .future) (m, h, u) :=
  down_apply_nc hu.ok.hd (ncAt_mapR _)
    ((pt_nc (hS.good _ hu.mem) 0).comp (lift_nc hu.ok))

lemma wave : hS.valid.harbor.IsWave where
  action_pos := by
    intro d m h u (hu : (raw s G S).Safe d m h u)
    exact (hS.good _ hu.mem).action_pos
  speed_pos := by
    intro d m h u (hu : (raw s G S).Safe d m h u)
    exact (hS.good _ hu.mem).speed_pos
  escape := by
    intro d m h j z L β hu dir
    apply hS.valid.escape hu dir (escapeSpeed s m h L)
    intro z hz (he : _ = L)
    rw [← he]
    exact (hS.good _ hz).escape
  nc hu dir := by
    cases dir with
    | future => exact hS.nc_future hu
    | past => exact nc_past hu (hS.nc_future (hS.valid.safe_rev hu))
  family := hS.valid.family
  late d _ dir := by
    cases dir with
    | future => exact ⟨hS.late d⟩
    | past => exact ⟨late_past (hS.late d)⟩

lemma at_wave (hg : G.Valid s m h w)
    (hin : ∀ᶠ L in 𝓝 (binaryAction s m h w), ∀ β, |β| ≤ 2 * π →
      label m h 0 L β ∈ S) :
    hS.valid.harbor.WaveAt m h w := by
  have zero : |(0 : ℝ)| ≤ 2 * π := by rw [abs_zero]; positivity
  refine ⟨hS.wave, hS.valid.cartanic,
    ⟨plane_liftable _, hin.self_of_nhds _ zero⟩, ?_, ?_⟩
  · rw [← Probe.filter_three_eq_two]
    filter_upwards [hg.covers _ hin] with v hv
    obtain ⟨L, hL, β, hb, t, ht, hp⟩ := hv
    have hu : (raw s G S).Safe 2 m h (0, 0, L, β) :=
      ⟨plane_liftable _, hL β hb⟩
    exact ⟨L, β, t, hu, ht, hS.valid.probe hu hp⟩
  · intro u (hu : (raw s G S).Safe 2 m h u) t ht y hp
    exact hS.valid.remote hu hp ((hS.good _ hu.mem).remote t ht)

end Regular

/-! ### Picking the window -/

lemma realize (hg : G.Valid s m h w) :
    ∃ H : Harbor, H.split = s ∧ H.WaveAt m h w := by
  let a : Foot := (m, h, 0, binaryAction s m h w)
  let P (x : Label) := G.Good s x ∧ At ω (G.pt s 0) x ∧ DetectPlane (G.pt s 0) x
  have ev (β : ℝ) (hb : β ∈ Icc (-(4 * π)) (4 * π)) :
      ∀ᶠ x in 𝓝 (whole a β), P x := by
    have lat : ∀ᶠ x in 𝓝 (whole a β), |x.2.2.1.2.1| < π / 2 :=
      (continuous_snd.snd.tendsto (whole a β)).eventually
        (latitude_axial (binaryAction s m h w, β))
    have eg : ∀ᶠ x in 𝓝 (whole a β), G.Good s x :=
      hg.domain β (abs_le.mpr hb)
    have ef : equator (whole a β).2.2 = (whole a β).2.2 :=
      equator_axial (binaryAction s m h w, β)
    filter_upwards [eg.eventually_nhds, lat,
      (pt_at lat.self_of_nhds eg 0).eventually_detect ef] with x hx hl hd
    exact ⟨hx.self_of_nhds, pt_at hl hx 0, hd⟩
  obtain ⟨r, hr, hP⟩ := uniform_band isCompact_Icc ev
  let S := band a r (Ioo (-(4 * π)) (4 * π))
  have p (x) (hx : x ∈ S) : P x :=
    hP x ⟨hx.1, Ioo_subset_Icc_self hx.2⟩
  have hS : Regular s G S :=
    { good := fun x hx => (p x hx).1
      valid := {
        high := le_top
        window := band_isWindow _ _ _ _ isOpen_Ioo
          (fun _ hb => abs_lt.mp ((abs_neg _).trans_lt (abs_lt.mpr hb)))
        at_mem := fun x hx => (p x hx).2.1
        detect := fun x hx => (p x hx).2.2
      } }
  refine ⟨hS.valid.harbor, rfl, hS.at_wave hg ?_⟩
  have t : Tendsto (fun L => (m, h, (0 : Angles), L)) (𝓝 (binaryAction s m h w)) (𝓝 a) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_id))
  have lt : 2 * π < 4 * π := mul_lt_mul_of_pos_right (by norm_num) Real.pi_pos
  exact (t.eventually (Metric.eventually_nhds_iff.mpr ⟨r, hr, fun _ hz => hz⟩)).mono
    fun _ hx _ hb => ⟨hx, abs_lt.mp (hb.trans_lt lt)⟩

end Hyperbolic

/-- Wave section theorem ⇒ hyperbolic port theorem. -/
public theorem wave (hg : Wave.Spec) (s : Split) {m : M} {h w : ℝ}
    (hm : m.Pos) (hw : 0 < w) (he : 0 < w^2 - 2*h) :
    ∃ H : Harbor, H.split = s ∧ H.WaveAt m h w :=
  let ⟨_, hG⟩ := hg s m h w hm hw he
  Hyperbolic.realize hG

end OAI.MathematicalPhysics.NewtonianGravity.Two.Base
