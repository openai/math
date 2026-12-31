module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBuildCorridor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.ROutcome
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasChart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.GeoAtlasMaps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasNear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasTensor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCauchy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalEndpoints
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalGlobal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.Cauchy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGlueRelative
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalHLGeom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoMGAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTCurvature
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTInduced
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTIso
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalREarlyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far.OK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRSignals
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalRTrimAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

/-!
# One-sided placement and full level at the edge

* `ST.edge_lift`: obtain actual level-J coordinates through the edge
  whenever we have local isometries into a manifold with level charts.
  We can make such coordinates temporal and they still describe
  a one-sided chart of the source with full null boundary structure.
* `mf_level`: for the wider middle-far gluing use the expanded fold
  data, MG, and recovery of regularity (V Q–R).
* `Harbor.place`: with the past path information of `Corridor`,
  place the strict pre-horizon piece in MG.
* `Mounted`: such a placement contains a collapse patch with closed
  past-stable core. Given the `Echoes`, we can now rule out ambient
  accumulation towards the tip or horizon.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter Topology

namespace ST

variable {S T : ST} {J : ℕ} {p : S}

variable {U : Set (X 4)} {G : X 4 → Mat 4} {τ : X 4 → X 4}

theorem castJ (hJ : 100 ≤ J) : (100 : ℕ∞) ≤ J := by exact_mod_cast hJ

private theorem chart_high (hJ : 100 ≤ J) (ho : IsOpen U)
    (high : ∀ x ∈ U, HLAt J G x)
    {c} (hc : (Atlas.euclid U).IsChart ⊤ c) :
    ∀ x ∈ c.box, HLAt J (c.metric G) x := by
  have good := Atlas.good_euclid (k := ⊤) (thick_of_isOpen ho)
  have op := hc.open_box good (Atlas.open_euclid ho)
  obtain ⟨m, r⟩ := Atlas.map_euclid.mp (hc.embedding_pt good).toMap
  have reg x (hx : x ∈ c.box) := (r x hx).cAt (op.mem_nhds hx)
  have eq x (hx : x ∈ c.box) := calc
    jac c.pt x = eJac c.box c.pt x :=
      (eJac_of_cAt (thick_of_isOpen op) hx ((reg x hx).lower le_top)).symm
    _ = _ := (Atlas.diff_euclid hx (m hx)).symm.trans (hc.diff_pt good hx)
  intro x hx
  apply ((high _ (m hx)).pullMetric (hlAt_of_cAt ?_) ((castJ hJ).trans' (by decide)) ?_).congr
  · filter_upwards [op.mem_nhds hx] with y hy
    rw [Chart.metric, pullMetric, eq y hy]
  · filter_upwards [op.mem_nhds hx] with y hy using (reg y hy).lower le_top
  · rw [eq x hx, Mat.det_inv]
    exact inv_ne_zero (hc.det _ (hc.inv_maps hx))

private theorem PieceAt.inChart (hs : S.Regular 40) (ht : T.Regular 40) (hp : p ∈ S.pts)
    {f} (hf : S.PieceAt T 40 f p) {c} (hc : T.IsChart 41 c)
    (hx : f p ∈ c.dom) :
    S.PieceAt (T.inChart c) 40 (c.coord ∘ f) p :=
  PieceAt.comp ⟨ht.isoAt_coord (hc.of_le (by decide)) hx, hc.mapAt_coord ht.good hx⟩
    hf hs ht (ht.chart hc) (by decide) hp

/-- A level-J coordinate ambient, with time coordinate temporal here. -/
private def Deep (S : ST) (J : ℕ) (p : S) : Prop :=
  ∃ U G τ f, IsOpen U ∧ (coord U G τ).Regular 40 ∧
    (∀ x ∈ U, HLAt J G x) ∧ S.PieceAt (coord U G τ) 40 f p ∧
    (coord U G τ).IsTime (f p) dtCov

private theorem deep_aux (hs : S.Regular 40) (hp : p ∈ S.pts) (hJ : 100 ≤ J)
    (ho : IsOpen U) (hi : (coord U G τ).Regular 40)
    (high : ∀ x ∈ U, HLAt J G x)
    {f} (hf : S.PieceAt (coord U G τ) 40 f p) :
    Deep S J p := by
  have hx := mem_of_mem_nhdsWithin hp hf.reg.mem
  obtain ⟨b, hb, hxb, t⟩ := hi.exists_temporal_chart hx
  have good := Atlas.good_euclid (k := ⊤) (thick_of_isOpen ho)
  obtain ⟨c, hc, hxc, _, e⟩ := good.exists_chart_jac le_top hx (hb.det _ hxb)
  have d : (coord U G τ).IsChart 41 c := hc.of_le le_top
  refine ⟨_, _, _, _, hc.open_box good (Atlas.open_euclid ho), hi.chart d,
    chart_high hJ ho high hc, hf.inChart hs hi hp d hxc, ?_⟩
  change StableAttractors.IsTime (c.metric G _) (c.cov τ _) dtCov
  have tx := t _ (hb.maps hxb)
  rw [hb.metric_coord hxb, hb.cov_coord hxb] at tx
  rw [Function.comp_apply, hc.metric_coord hxc, hc.cov_coord hxc, e]
  exact tx

private theorem deep_of_level (hs : S.Regular 40) (ht : T.Regular 40)
    (hJ : 100 ≤ J) (hp : p ∈ S.pts)
    {f} (hf : S.PieceAt T 40 f p) (hl : T.LevelAt J (f p)) :
    Deep S J p := by
  obtain ⟨_, hc, hx⟩ := hl
  exact deep_aux hs hp hJ hc.open_box (ht.chart hc.chart) hc.reg
    (hf.inChart hs ht hp hc.chart hx)

variable {c : Chart 4 S}

private theorem edge_piece (hs : S.Regular 40) (hi : (coord U G τ).Regular 40)
    (hc : S.IsChart 41 c) (r : (coord c.box G).Regular 40) (sub : c.box ⊆ U)
    (ht : ∀ x ∈ c.box, StableAttractors.IsTime (G x) (τ x) dtCov)
    (iso : ∀ x ∈ c.box, S.IsoAt (coord U G τ) c.coord (c.pt x)) :
    (coord c.box G).OpenPiece S 40 c.pt := by
  have emb := hc.embedding_pt hs.good
  have idiso : (coord c.box G).Iso (coord U G τ) id := by
    refine iso_coord_iff.mpr ⟨sub, cNear_id, ?_, ?_⟩
    · intro x hx
      rw [eJac_id hc.thick hx, Mat.pull_one, id_eq]
    · intro x hx v h
      rw [eJac_id hc.thick hx, Mat.one_mv]
      exact ((hi.oriented _ (sub hx)).future_iff (ht x hx)).mpr h
  have pt : (coord c.box G).Iso S c.pt := by
    have both := idiso.congr r (show EqOn (c.coord ∘ c.pt) id c.box from hc.right)
    exact (iso_iff r).mpr fun x hx =>
      (iso x hx).of_comp r hs hi hx (emb.relEmbedding.tendsto hx) (both.isoAt hx)
  refine ⟨⟨pt.isoEmb (emb.of_le (by decide)), emb.toMap⟩, ?_⟩
  rw [show c.pt '' (coord c.box G).pts = c.dom from hc.inv_maps.image_subset.antisymm
    (fun _ hx => ⟨_, hc.maps hx, hc.left hx⟩)]
  exact hc.isOpen

variable {foot edge : Set S} {Λ : ℝ}

def ReachAt (S : ST) (foot edge : Set S) (Λ : ℝ) (J : ℕ) (p : S) : Prop :=
  ∃ V G d f, S.EdgeChart foot edge Λ J V G d f ∧ p ∈ f '' {x ∈ V | d x ≤ 0}

/-- Pointwise boundary information on the S side:
`ℓ` inward face, `a` its value. -/
private structure FaceInfo (S : ST) (foot edge : Set S) (ℓ : S → ℝ) (p : S) (a : ℝ) : Prop where
  value : a = ℓ p
  off : p ∉ foot
  test : p ∈ edge ↔ a = 0
  reg : S.FuncAt 1 ℓ p
  null : a = 0 → S.Lightlike p ((S.g p).inv.mv (S.grad ℓ p))

/-- With a temporal box in hand and the nonnegative side mapping
to S with matching edge, transport the null and vacuum properties. -/
private theorem edge_box (hs : S.Regular 40) (vac : S.Vacuum Λ)
    {f : X 4 → S} {F : X 4 → ℝ} {ℓ : S → ℝ}
    (op : IsOpen U) (rf : COn 41 F U)
    (tm : ∀ x ∈ U, TemporalAt 40 G x) (high : ∀ x ∈ U, HAt J G x)
    (th : Thick {x ∈ U | -F x ≤ 0})
    (pi : (coord {x ∈ U | -F x ≤ 0} G).OpenPiece S 40 f)
    (match_face : ∀ x ∈ {x ∈ U | -F x ≤ 0}, FaceInfo S foot edge ℓ (f x) (F x)) :
    S.EdgeChart foot edge Λ J U G (fun x => -F x) f := by
  let side := {x ∈ U | -F x ≤ 0}
  have r := regular_coord_temporal th (fun x m => tm x m.1)
  refine ⟨op, fun x m => (tm x m).metricAt, fun x m => (tm x m).temporal,
    high, ?_, fun x m => (rf x m).neg, ?_, pi, th,
    fun x m l => (match_face x ⟨m, l⟩).off,
    fun x m l => (match_face x ⟨m, l⟩).test.trans neg_eq_zero.symm⟩
  · have z := vac.of_iso pi.iso r.rTwo hs.rTwo
    have ric := (r.rTwo.vacuum_coord (fun x m => (tm x m.1).metricAt.lower
      (by decide))).mp z
    exact fun x m l => ric x ⟨m, l⟩
  · intro x m e
    have mx : x ∈ side := ⟨m, e.le⟩
    have iso := pi.isoAt mx
    have grad : (coord side G).grad (ℓ ∘ f) x = fun i => pd i F x := by
      funext i
      change (Atlas.euclid _).deriv _ _ _ = _
      rw [Atlas.deriv_euclid mx, eDeriv_eq th mx
        ((rf x m).lower (by decide)) (by
          filter_upwards [self_mem_nhdsWithin] with z hz using (match_face z hz).value)]
      rfl
    rw [show (fun i => pd i (fun x => -F x) x) =
      -(fun i => pd i F x) from funext (fun _ => pd_neg _), Mat.mv_neg, neg_neg, ← grad]
    apply (iso.lightlike_iff r hs mx).mp
    rw [iso.diff_grad r hs mx (match_face x mx).reg]
    exact (match_face x mx).null (neg_eq_zero.mp e)

private theorem edge_deep (hs : S.Regular 40) (h : S.Panel foot edge)
    (vac : S.Vacuum Λ) (hJ : 100 ≤ J) (hp : p ∈ edge) (dp : Deep S J p) :
    S.ReachAt foot edge Λ J p := by
  obtain ⟨U, G, τ, f, op, hi, high, piece, ht⟩ := dp
  have pt := h.edge_sub hp
  have loc := mem_of_mem_nhdsWithin pt piece.reg.mem
  -- The local piece map to U is itself a chart coordinate.
  obtain ⟨c, hc, hp', rfl⟩ := ((Atlas.mapAt_to_euclid hs.good pt).mp piece.reg).2.exists_chart
    hs.good (by decide) pt (by
      intro v w eq
      apply Mat.mv_injective (piece.det hs pt)
      rw [Atlas.diff_to_euclid loc, Atlas.diff_to_euclid loc, eq])
  have hx := hc.maps hp'
  -- In this chart the domain is (locally) one-sided.
  obtain ⟨ℓ, face, func, null⟩ := h.edgeAt p hp
  obtain ⟨F, eF, rF⟩ := func.in_chart hs.good hc hp'
  have rf : CAt 41 F (c.coord p) := mem_of_mem_nhdsWithin hx rF
  have box := face.box hs.rOne (hc.of_le (by decide)) hp' (rf.lower (by decide)) eF
  have lim := (hc.embedding_pt hs.good).relEmbedding.tendsto hx
  rw [hc.left hp'] at lim
  have inside : ∀ᶠ x in 𝓝[c.box] (c.coord p),
      S.IsoAt (coord U G τ) c.coord (c.pt x) ∧
        FaceInfo S foot edge ℓ (c.pt x) (F x) := by
    have off := h.offFoot.2 p ⟨pt, Set.disjoint_right.mp h.disjoint hp⟩
    filter_upwards [lim.eventually (piece.toIsoAt.eventually hs.rOne hi.rOne pt),
      eF, lim off, lim.eventually face.defines,
      lim.eventually (face.reg.eventually (hs.good.of_le (by decide)) pt), lim.eventually null]
      with x iso e m test reg n
    rw [show F x = ℓ (c.pt x) from e]
    exact ⟨iso, rfl, m.2, test, reg, fun l => n (test.mpr l)⟩
  have time := hi.isTime_coord loc ht tendsto_id tendsto_const_nhds
  rw [op.nhdsWithin_eq loc] at time
  -- Shrink for all conditions, giving chart c' on the side.
  obtain ⟨V, k, v, b⟩ := mem_nhds_iff.mp
    ((box.and (((eventually_mem_set.mpr (op.mem_nhds loc)).and time).and
      (rf.eventually (by decide)))).and (eventually_nhdsWithin_iff.mp inside))
  let c' := c.inner V
  have hc' : S.IsChart 41 c' := hc.inner hs.good (relOpen_inter v)
  have split : {x ∈ V | -F x ≤ 0} = c'.box := by
    ext x
    exact ⟨fun h => ⟨(k h.1).1.1.mpr (neg_nonpos.mp h.2), h.1⟩,
      fun h => ⟨h.2, neg_nonpos.mpr ((k h.2).1.1.mp h.1)⟩⟩
  have sub : V ⊆ U := fun _ m => (k m).1.2.1.1
  have tm (x) (m : x ∈ V) : TemporalAt 40 G x := by
    refine ⟨(high x (sub m)).cAt ((castJ hJ).trans' (by decide)), ?_⟩
    filter_upwards [v.mem_nhds m] with y hy
    exact (hi.oriented _ (sub hy)).oriented (k hy).1.2.1.2
  have r := regular_coord_temporal hc'.thick (fun x m => tm x m.2)
  have facts x (m : x ∈ c'.box) := (k m.2).2 m.1
  have pi := edge_piece hs hi hc' r (fun _ m => sub m.2)
    (fun _ m => (k m.2).1.2.1.2) (fun x m => (facts x m).1)
  exact ⟨V, G, (fun x => -F x), c'.pt,
    edge_box hs vac v (fun _ m => (k m).1.2.2) tm (fun x m => high x (sub m))
      (split.symm ▸ hc'.thick) (split.symm ▸ pi)
      (fun x m => (facts x (split.le m)).2),
    _, split.ge ⟨hx, b⟩, hc.left hp'⟩

/-- Temporal level-J chart through edge from embedding germ.
Pass to level coordinates and change chart smoothly to make the first
coordinate temporal (`deep_aux`); then cut out the one-sided domain
(`edge_deep`). -/
theorem edge_lift (hs : S.Regular 40) (h : S.Panel foot edge)
    (vac : S.Vacuum Λ) (hJ : 100 ≤ J) (hp : p ∈ edge)
    (ht : T.Regular 40)
    {f} (hf : S.PieceAt T 40 f p) (hl : T.LevelAt J (f p)) :
    S.ReachAt foot edge Λ J p :=
  edge_deep hs h vac hJ hp (deep_of_level hs ht hJ (h.edge_sub hp) hf hl)

end ST

/-! ## Realization helpers -/

namespace Dev

variable {M : Atlas 3} {D : Dev M} {d : CData M}

private theorem realizes_iff :
    D.Realizes d ↔ M.Embedding D.toAtlas 40 D.mark ∧ D.Spacelike M D.mark ∧
      EqOn (D.induced M D.mark).eval d.eval M.pts := by
  constructor
  · exact fun h => ⟨h.emb, h.space, fun _ m => Prod.ext (h.h m) (h.k m)⟩
  · exact fun ⟨e, s, j⟩ => ⟨e, s, fun _ m => congrArg Prod.fst (j m),
      fun _ m => congrArg Prod.snd (j m)⟩

theorem realizes_iso {T : ST} {i : D → T}
    (hi : D.Piece T 40 i)
    (good : M.Good ⊤) (hs : D.Regular 40) (ht : T.Regular 40)
    (he : M.Embedding D.toAtlas 40 D.mark) :
    D.Realizes d ↔ (Dev.mk T (i ∘ D.mark)).Realizes d := by
  have ie : D.Embedding T.toAtlas 40 i :=
    { hi.emb with toMap := hi.reg.of_le (by decide) }
  have both := ie.comp he good hs.good ht.good (by decide)
  have space := hi.iso.spacelike_iff (he.toMap.of_le (by decide)) good hs ht
  rw [realizes_iff, realizes_iff, and_iff_right he, and_iff_right both]
  rw [← space, and_congr_right_iff]
  intro sp
  have eq := hi.iso.induced_map (space.mp sp) (he.toMap.of_le (by decide))
    (good.of_le le_top) hs.rOne ht.rOne
  exact ⟨eq.trans, eq.symm.trans⟩

private theorem realizes_coord {A : Set (X 3)} {U : Set (X 4)}
    {G : X 4 → Mat 4} {τ : X 4 → X 4} {f : X 3 → X 4} {v : CData (X 3)}
    (ha : Thick A) (hs : (ST.coord U G τ).Regular 1)
    (metric : ∀ x ∈ U, MetricAt 1 G x)
    (e : StableAttractors.RelEmbedding A U f) (r : COn 40 f A)
    (pos : ∀ x ∈ A, (pullMetric f G x).PosDef)
    (data : EqOn (induced f G τ).eval v.eval A) :
    (Dev.mk (M := Atlas.euclid A) (ST.coord U G τ) f).Realizes v := by
  have sp x hx := (ST.spacelikeAt_coord (τ := τ) ha hx (e.maps hx)
    ((r x hx).lower (by decide))).mpr (pos x hx)
  refine realizes_iff.mpr ⟨?_, sp, EqOn.trans ?_ data⟩
  · exact (Atlas.map_euclid.mpr ⟨e.maps, r.cNear⟩).embedding_of_relEmbedding e
      (fun x hx => (sp x hx).immersion)
  · exact fun x hx => ST.induced_coord ha hx
      (mem_of_superset self_mem_nhdsWithin e.maps)
      ((r x hx).lower (by decide)) hs (metric _ (e.maps hx)) (pos x hx)

end Dev

theorem ST.Vacuum.image_eq {S T : ST} {i : S → T} {Λ}
    (hv : S.Vacuum Λ) (hi : S.IsoEmb T i)
    (hs : S.Regular 40) (ht : T.Regular 40) :
    ∀ p ∈ i '' S.pts, T.ric p = Λ • T.g p := by
  rintro _ ⟨p, m, rfl⟩
  exact ((hi.isoAt m).vacuum_iff hs.rTwo ht.rTwo m).mp (hv p m)

/-! ## Full level in the overlapping middle-far gluing -/

namespace Global

open EarlySlab

variable {P : Pieces} {J : ℕ}

theorem AtGate.vac {W : ST} {B : Set (X 3)} {m n : X 4 → W}
    (h : AtGate P B W m n) (s : P.Sound J) (hb : NiceBand P.d B)
    (hw : W.Regular 40) :
    ∀ p ∈ (m '' Middle.region B) ∪ (n '' P.far.region B), W.ric p = (0 : ℝ) • W.g p := by
  have l := s.mid.regular hb
  have r := s.far.regular hb
  rintro p (x | x)
  · refine ST.Vacuum.image_eq (Λ := 0) ?_ h.left.toIsoEmb l hw p x
    apply (l.rTwo.vacuum_coord (fun _ m =>
      (s.mid.good _ (hb.mid_domain m)).reg.lower (by decide))).mpr
    exact fun _ m => (s.mid.good _ (hb.mid_domain m)).vac.trans (zero_smul ..).symm
  · refine ST.Vacuum.image_eq (Λ := 0) ?_ h.right.toIsoEmb r hw p x
    apply (r.rTwo.vacuum_coord (fun _ m =>
      (s.far.metric (hb.far_domain m) m.1.2).lower (by decide))).mpr
    exact fun _ m => (s.far.vac_g (hb.far_domain m) m.1.2).trans (zero_smul ..).symm

private abbrev Pieces.foldAtlas (P : Pieces) : Atlas 3 := Atlas.euclid (P.mid.labels P.d)

private abbrev MF.foldDev (G : MF P) : Dev P.foldAtlas :=
  ⟨G.world, G.mid ∘ P.mid.start⟩

namespace Pieces.Sound

variable (s : P.Sound J) {z : X 3}
include s

private theorem start_mem (hz : z ∈ P.mid.labels P.d) :
    P.mid.start z ∈ Middle.region P.band := by
  rw [Middle.start]
  exact ⟨left_mem_Icc.mpr zero_le_one, by rw [X.tail_cons]; exact s.mid.loc_mem hz⟩

private theorem start_good (hz : z ∈ P.mid.labels P.d) : P.mid.GoodAt (P.mid.start z) :=
  s.mid.good _ ((niceBand_wide _).mid_domain (s.start_mem hz))

private theorem start_reg (hz : z ∈ P.mid.labels P.d) : CAt 100 P.mid.start z := by
  unfold Middle.start
  have := s.mid.loc_reg z hz
  exact X.contDiff_cons.contDiffAt.comp z (contDiffAt_const.prodMk this)

private theorem start_pos (hz : z ∈ P.mid.labels P.d) :
    (pullMetric P.mid.start P.mid.g z).PosDef := by
  rw [show P.mid.start = X.cons 0 ∘ P.mid.loc from rfl, pullMetric_comp,
    pullMetric, pullMetric_cons]
  · exact (s.start_good hz).temporal.slice_posDef.pull (s.mid.det_loc hz)
  · fun_prop
  · exact (s.mid.loc_reg z hz).diff (by decide)

private theorem good : P.foldAtlas.Good ⊤ := Atlas.good_euclid (thick_of_isOpen s.mid.isOpen_labels)

private theorem valid : P.mid.foldData.Valid P.foldAtlas 0 J where
  pos _ := s.start_pos
  symm _ hz := induced_symm _ ((s.start_reg hz).lower (by decide))
    ((s.start_good hz).reg.lower (by decide))
  hreg := by
    rintro _ rfl z hz
    rw [Chart.euclid_metric]
    exact (s.level z hz).1
  kreg := by
    rintro _ rfl z hz
    rw [Chart.euclid_metric, show (J : ℕ∞)-1 = ↑(J-1 : ℕ) from (ENat.natCast_sub _ _).symm]
    exact (s.level z hz).2
  constraints := by
    rintro _ rfl z hz
    rw [Chart.euclid_metric, Chart.euclid_metric]
    have a := s.start_good hz
    exact induced_constraints ((s.start_reg hz).lower (by decide))
      (a.reg.lower (by decide)) a.temporal continuousAt_const (s.start_pos hz)
      (a.vac.trans (zero_smul ..).symm)

private theorem realizes :
    (Dev.mk (M := P.foldAtlas) (P.mid.world P.band) P.mid.start).Realizes P.mid.foldData := by
  have w := niceBand_wide P.d
  apply Dev.realizes_coord (thick_of_isOpen s.mid.isOpen_labels) (s.mid.regular w).rOne
    (fun _ h => (s.mid.good _ (w.mid_domain h)).reg.lower (by decide))
    _ (fun _ h => (s.start_reg h).lower (by decide)) (fun _ => s.start_pos) (fun _ _ => rfl)
  refine StableAttractors.RelEmbedding.of_leftInv (fun _ => s.start_mem)
    (fun _ h => (s.start_reg h).continuousAt.continuousWithinAt)
    (i := P.mid.label ∘ X.tail) ?_ ?_
  · apply (s.mid.label_reg.continuousOn.comp X.continuous_tail.continuousOn)
    rintro _ ⟨z, h, rfl⟩
    exact (s.start_mem h).2
  · intro z h
    rw [Function.comp_apply, Middle.start, X.tail_cons]
    exact s.mid.label_loc h

variable {G : MF P}

private theorem forward (g : G.Sound) :
    G.foldDev.Forward 0 P.mid.foldData := by
  have w := niceBand_wide P.d
  refine ⟨(Dev.realizes_iso g.gate.left.toPiece s.good (s.mid.regular w)
    g.reg s.realizes.emb).mp s.realizes, g.reg, g.sc,
    fun p hp => g.gate.vac s w g.reg p (g.cover.ge hp), ?_, g.based s⟩
  have e : G.foldDev.base = G.foot := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, m, rfl⟩
      exact ⟨_, s.mid.loc_mem m, rfl⟩
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨P.mid.label x, ⟨x, m, rfl⟩, congrArg (G.mid ∘ X.cons 0) (s.mid.loc_label m)⟩
  rw [e]; exact g.base

/-- Level-J atlas at interior points of MF: realize as a forward development
for data on the expanded fold (`valid`, `forward`), then use MG. -/
theorem mf_level (g : G.Sound) (hJ : 100 ≤ J)
    {p : G.world} (hp : G.world.Interior p) : G.world.LevelAt J p := by
  have hi := ST.castJ hJ
  have o := Atlas.open_euclid s.mid.isOpen_labels
  have ne : P.foldAtlas.pts.Nonempty := by
    obtain ⟨x, hx⟩ := nonempty_shell (d := 3) (by decide)
    exact ⟨P.mid.label x, x, preBand_subset s.far.d_pos (le_of_eq hx.symm), rfl⟩
  obtain ⟨D, hD⟩ := Dev.exists_MG s.good o ne
    (inferInstanceAs (SecondCountableTopology (P.mid.labels P.d))) hi s.valid
  obtain ⟨f, hf, -⟩ := hD.of_forward s.good o ne (s.forward g)
  have path := hD.atLevel s.good o hi s.valid
  have m := hp.1
  exact (ST.levelAt_iff_of_isoAt g.reg hD.reg hp (hf.isoAt m)).mpr
    (path.cover _ (hf.emb.maps m))

/-- Restricting back from MF to the open strip in the far piece. -/
theorem far_level (g : G.Sound) (hJ : 100 ≤ J) :
    (ST.coord (P.far.strip P.d) P.far.g).Level J := by
  have o : IsOpen (P.far.strip P.d) :=
    (isOpen_Ioo.preimage (continuous_apply _)).inter (isOpen_lt continuous_const Cyl.continuous_rad)
  have sub : P.far.strip P.d ⊆ P.far.region P.band :=
    fun _ h => ⟨⟨h.1.1.le, h.1.2⟩, h.2⟩
  have w := niceBand_wide P.d
  have r := s.far.regular w
  have t := thick_of_isOpen o
  have rr : (ST.coord (P.far.strip P.d) P.far.g).Regular 40 := by
    apply ST.regular_coord_temporal t
    intro x m
    have y := w.far_domain (sub m)
    exact .of_metricAt ((s.far.metric y m.1.2).lower (by decide)) (s.far.temporal y m.1.2)
  apply ST.Level.of_cover (ST.castJ hJ) rr
  have i := g.gate.right.toPiece.comp (S := ST.coord (P.far.strip P.d) P.far.g)
    (ST.pieceCoordIncl t (w.far_thick _) sub) rr r g.reg (by decide)
  intro x m
  have hx : (ST.coord (P.far.strip P.d) P.far.g).Interior x :=
    Atlas.interior_euclid.mpr (o.interior_eq.ge m)
  have f := i.isoAt m
  exact (ST.levelAt_iff_of_isoAt rr g.reg hx f).mpr (s.mf_level g hJ (f.interior rr g.reg hx))

end Pieces.Sound

/-! ## The one-sided development -/

/-- Ready for placement. Adds the regularity, vacuum, panel
and through-edge charts. -/
structure Harbor (E : EarlySlab) (Λ : ℝ) (J : ℕ)
    (W : ST) (foot edge : Set W) (start : X 4 → W) : Prop
    extends Rampart E W foot edge start where
  early : E.Regular
  reg : W.Regular 40
  sc : W.SC
  vac : W.Vacuum Λ
  panel : W.Panel foot edge
  deep : ∀ p ∈ edge, W.ReachAt foot edge Λ J p

variable {E : EarlySlab} {Λ : ℝ}

open Cyl

private theorem strip_edge (h : E.Regular) : E.edge.Nonempty := by
  obtain ⟨x, hx⟩ := nonempty_shell (d := 3) (by decide)
  change len x = 1 at hx
  let r := E.cap 0 x
  have hr : 0 < r := lt_trans (by norm_num) (h.cap_range (by norm_num) x).1
  have a : len (r • x) = r := by rw [len_smul, hx, abs_of_pos hr, mul_one]
  let y := X.cons r (r • x)
  have n : rad y = r := by rw [rad, show X.tail y = _ from X.tail_cons ..]; exact a
  have m : t y = 0 := sub_eq_zero.mpr n
  refine ⟨y, hr.le, m.trans_lt (by norm_num), ?_⟩
  rw [EarlySlab.gap, m, n, ite_eq_left hr, show X.tail y = _ from X.tail_cons ..,
    ang, a, inv_smul_smul₀ hr.ne']
  exact sub_self _

variable {W : ST} {foot edge : Set W} {start : X 4 → W}

namespace Harbor

variable (h : Harbor E Λ J W foot edge start)
include h

theorem nonempty : edge.Nonempty :=
  let ⟨_, m⟩ := strip_edge h.early
  ⟨_, (h.edge_test _ (E.edge_sub_strip m)).mpr m⟩

theorem preReg : (W.sub edgeᶜ).Regular 40 := h.panel.preReg h.reg

/-- No past escape on the pre side. A path there cannot escape
in the whole world, since it would meet the edge; and a past endpoint
in that world must likewise be pre by past stability. -/
theorem based : (W.sub edgeᶜ).Based := by
  intro x hx
  have m : 0 ∈ Iic (0 : ℝ) := mem_Iic.mpr le_rfl
  rw [← botOf_Iic 0]
  have path := ((ST.sub_causal h.reg.rOne h.preReg.rOne).mp hx).1
  have ends : W.Ends x (botOf (Iic 0)) := by
    by_contra n
    obtain ⟨t, ht, g⟩ := (h.past ⟨path, ordConnected_Iic, ⟨_, m⟩, n⟩).1
    exact (hx.maps ht).2 g
  obtain ⟨p, hp, e⟩ := ends
  exact ⟨p, h.panel.inside h.reg (path.le_bot h.reg.rOne ordConnected_Iic m hp e)
    (hx.maps m), e⟩

variable {N : Atlas 3} {mark : N → W} {d : CData N}

private theorem forward (good : N.Good ⊤)
    (realizes : (Dev.mk W mark).Realizes d)
    (base : mark '' N.pts = foot) :
    (Dev.mk (W.sub edgeᶜ) mark).Forward Λ d := by
  have i := h.panel.incl h.reg
  have m := realizes.emb.sub_cod good h.reg.good (V := edgeᶜ)
    (fun _ hx => (h.panel.foot_inside (base.le ⟨_, hx, rfl⟩)).2) (by decide)
  refine ⟨(Dev.realizes_iso (D := Dev.mk (W.sub edgeᶜ) mark) i.toPiece good h.preReg h.reg m).mpr
    realizes, h.preReg, ?_, h.vac.of_iso i.iso h.preReg.rTwo h.reg.rTwo, ?_, h.based⟩
  · let := h.sc
    have ind : IsInducing (Set.inclusion (show (W.sub edgeᶜ).pts ⊆ W.pts from inter_subset_left)) :=
      ⟨by unfold instTopologicalSpaceSubtype; rw [induced_compose]; rfl⟩
    exact ind.secondCountableTopology
  · change (W.sub edgeᶜ).Base (mark '' N.pts)
    rw [base]
    exact h.panel.preBase h.reg

/-- Apply MG to the pre side. Starts and marks:
* the strip maps by `start` into W;
* initial slice N maps by `mark` into W;
* N also maps by f into ambient initial slice M.
The output placement is used on the pre side only. -/
theorem place (good : N.Good ⊤) (open_ : N.Open)
    (realizes : (Dev.mk W mark).Realizes d)
    (base : mark '' N.pts = foot)
    {M : Atlas 3} (hM : M.Good ⊤) (ho : M.Open) (hne : M.pts.Nonempty)
    {D : Dev M} {v : CData M} (hD : D.MG Λ v)
    {f : N → M} (hf : N.Embedding M ⊤ f)
    (data : EqOn d.eval (N.pullData M f v).eval N.pts) :
    ∃ into : W → D, (Bridge.mk (S := D.toST) W foot edge into).Window D.base Λ J ∧
      EqOn (into ∘ mark) (D.mark ∘ f) N.pts := by
  obtain ⟨i, hi, e⟩ := hD.of_forward_on hM ho hne good open_ hf
    (h.forward good realizes base)
    (fun _ hx => congrArg Prod.fst (data hx)) (fun _ hx => congrArg Prod.snd (data hx))
  refine ⟨i, ⟨h.reg, h.sc, h.vac, h.panel, h.nonempty, h.deep, h.strong,
    h.based, hi.toIsoEmb, hi.reg, hi.relOpen, ?_, hi.relOpen.1,
    fun _ _ m l n => hi.past l n m⟩, e⟩
  exact fun _ m => (hi.base _ m).trans (Set.ext_iff.mp base _)

end Harbor

private theorem early_level (h : E.Sound Λ J) (hJ : 100 ≤ J)
    {p : X 4} (hp : E.aux.Interior p) : E.aux.LevelAt J p := by
  have r := h.aux_regular
  obtain ⟨c, k, m, _⟩ := ST.levelChart_of_coordIso r r (Atlas.interior_euclid.mp hp)
    ((r.openPiece_id (by decide)).isoAt hp.1)
    (J := (J : ℕ∞)) (h.hAt hJ hp.1)
  exact ⟨c, k, m⟩

private theorem early_vac (h : E.Sound Λ J) {A}
    (r : (ST.coord A E.g orient).Regular 40)
    (sub : A ⊆ E.throughSet) :
    (ST.coord A E.g orient).Vacuum Λ :=
  (r.rTwo.vacuum_coord (fun _ m =>
    (h.useAt (sub m).1).metric.lower (by decide))).mpr
    (fun _ m => h.ric (sub m))

theorem strip_harbor (h : E.Sound Λ J) (hJ : 100 ≤ J) :
    Harbor E Λ J E.strip (X.cons 0 '' disc) E.edge id := by
  have r := h.strip_regular
  have v := early_vac h r h.strip_sub_through
  refine ⟨strip_rampart h.toRegular h.shield, h.toRegular, r, ?_, v, h.strip_panel, ?_⟩
  · exact inferInstanceAs (SecondCountableTopology E.stripSet)
  intro p hp
  have m := E.edge_sub_strip hp
  have u := (h.strip_sub_through m).1
  have i : E.strip.Piece E.aux 40 id := ST.pieceCoordIncl h.strip_thick thick_zone
    (fun _ x => (h.strip_sub_through x).1)
  exact ST.edge_lift r h.strip_panel v hJ hp h.aux_regular (i.pieceAt m)
    (early_level h hJ (Atlas.interior_euclid.mpr
      (mem_interior_iff_mem_nhds.mpr (h.zone_nhds_edge u hp.2.2))))

theorem strip_realizes (h : E.Regular) :
    (Dev.mk (M := Atlas.euclid disc) E.strip (X.cons 0)).Realizes E.data := by
  have maps : MapsTo (X.cons 0) disc E.stripSet := fun _ => h.strip_initial.mpr
  have eq : EqOn (induced (X.cons 0) E.g orient).eval E.data.eval disc := by
    intro x hx
    have u := h.useAt (h.strip_sub_through (maps hx)).1
    have hr : rad (X.cons 0 x) < 0.46 := by rw [rad, X.tail_cons]; exact hx
    exact induced_congr .rfl (u.eq_inner (hr.trans (by norm_num)))
      (orient_inner (hr.le.trans (by norm_num)))
  apply Dev.realizes_coord (thick_of_isOpen isOpen_disc) h.strip_regular.rOne
    (fun _ m => (h.useAt (h.strip_sub_through m).1).metric.lower (by decide))
    _ (fun _ _ => by unfold CAt; fun_prop) _ eq
  · exact StableAttractors.RelEmbedding.of_leftInv maps (by fun_prop)
      X.continuous_tail.continuousOn (fun _ _ => X.tail_cons ..)
  · intro x m
    have e : pullMetric (X.cons 0) E.g x = E.data.1 x := congrArg Prod.fst (eq m)
    exact e.symm ▸ h.data_pos ((show len x < _ from m).le.trans (by norm_num))

/-- Verify the regularity and edge requirements for the principal
assembly. Each edge point has an isometric embedding germ into a level
ambient: the auxiliary early zone or MF. -/
theorem Corridor.harbor {G : Joined P} {v} (h : Corridor P J G v) (hJ : 100 ≤ J) :
    Harbor P.early 0 J G.world G.foot G.edge G.early := by
  have s := h.source.early
  have vac : G.world.Vacuum 0 := by
    intro p m
    rcases h.cover.ge m with a | b
    · exact (early_vac s s.trim_regular s.trim_sub).image_eq
        h.early.toIsoEmb s.trim_regular h.reg p a
    · exact h.gate.vac h.source h.source.pre h.reg p b
  refine ⟨h.rampart, h.e, h.reg, h.sc, vac, h.panel, ?_⟩
  intro p m
  rcases h.across p m with ⟨_, f, i⟩ | ⟨_, f, i⟩
  · exact ST.edge_lift h.reg h.panel vac hJ m s.aux_regular f (early_level s hJ i)
  · exact ST.edge_lift h.reg h.panel vac hJ m h.mf.reg f (h.source.mf_level h.mf hJ i)

end Global

namespace Global

open EarlySlab

/-! ## A placed bridge and its collapse patch -/

variable {S : ST}

def inlet (B : Bridge S) (E : EarlySlab) (start : X 4 → B.world) :
    CollapsePatch S :=
  ⟨E, B.into ∘ start⟩

/-- A placed assembly with ambient hypotheses. -/
structure Mounted (base : Set S) (Λ : ℝ) (J : ℕ)
    (B : Bridge S) (E : EarlySlab) (start : X 4 → B.world) : Prop extends B.Window base Λ J where
  rampart : Rampart E B.world B.foot B.edge start
  early : E.Regular
  regular : S.Regular 40
  open_ : S.Open
  ambient_sc : S.SC
  cauchy : S.Cauchy base

theorem located_core {P : CollapsePatch S} {p : S} {t : ℝ} :
    P.Located p t ↔ ∃ x ∈ core, P.place x = p ∧ x 0 = t := by
  constructor
  · rintro ⟨a, x, b, e⟩
    exact ⟨_, mem_core.mpr ⟨a, b⟩, e, rfl⟩
  · rintro ⟨x, m, rfl, rfl⟩
    exact ⟨m.1, _, m.2, congrArg _ (X.cons_tail _)⟩

variable {base : Set S} {Λ : ℝ} {J : ℕ} {B : Bridge S} {E : EarlySlab} {start : X 4 → B.world}

local notation "P" => inlet B E start

namespace Mounted

variable (h : Mounted base Λ J B E start)
include h

theorem maps : MapsTo start E.domain B.inside := by
  intro x m
  obtain ⟨s, o⟩ := mem_domain.mp m
  exact ⟨h.rampart.piece.reg.maps s, fun a => o ((h.rampart.edge_test x s).mp a)⟩

theorem embedded : (P).Embedded base := by
  have i := h.rampart.piece
  have r := h.early.pre_regular
  have k : E.pre.OpenPiece E.strip 40 id :=
    ST.openPieceCoordIncl h.early.strip_thick h.early.pre_strip_open
  have a := i.toIsoEmb.comp k.toIsoEmb r h.early.strip_regular h.reg
  have b := a.sub_cod r h.reg (E := B.edgeᶜ) (fun _ m => (h.maps m).2)
  refine ⟨r, h.isoEmb.comp b r h.preReg h.regular, ?_⟩
  exact fun _ m => (h.initial _ (h.maps m)).trans (h.rampart.foot_test _ (mem_domain.mp m).1)

variable {x y : X 4} {t u v : ℝ} {p q : S}

theorem in_core (m : x ∈ core) : start x ∈ B.inside := h.maps (h.early.core_sub_domain m)

theorem here (l : (P).Located p t) : p ∈ B.region := by
  obtain ⟨x, m, e, _⟩ := located_core.mp l
  exact ⟨_, h.in_core m, e⟩

theorem unique (l : (P).Located p t) (r : (P).Located p v) : t = v := by
  obtain ⟨x, m, rfl, rfl⟩ := located_core.mp l
  obtain ⟨y, n, e, rfl⟩ := located_core.mp r
  rw [h.embedded.isoEmb.emb.inj (h.early.core_sub_domain n) (h.early.core_sub_domain m) e]

theorem zero (l : (P).Located p t) : p ∈ base ↔ t = 0 := by
  obtain ⟨x, m, rfl, rfl⟩ := located_core.mp l
  exact h.embedded.initial _ (h.early.core_sub_domain m)

/-- Ambient predecessors (above base) of a core point are in
the core, with their τ no greater. First use prefix property to
the window, then downward closure inside it. -/
theorem rewind (hP : p ∈ S.J base) (le : S.Le p q) (l : (P).Located q t) :
    ∃ u ≤ t, (P).Located p u := by
  obtain ⟨y, my, rfl, rfl⟩ := located_core.mp l
  obtain ⟨a, m, rfl⟩ := h.down hP le (h.here l)
  obtain ⟨x, mx, rfl, k⟩ := h.rampart.core_down my
    ((h.le_iff h.regular m (h.in_core my)).mp le)
  exact ⟨_, k, located_core.mpr ⟨_, mx, rfl, rfl⟩⟩

/-- Crossing intermediate slices, by lifting a path within the core. -/
theorem between (le : S.Le p q) (a : (P).Located p u) (b : (P).Located q v)
    (t' : t ∈ Icc u v) : ∃ z, (P).Located z t ∧ S.Le p z ∧ S.Le z q := by
  have path : S.LeIn ((P).place '' core) p q := by
    apply le.shrink
    intro z l r
    obtain ⟨_, _, m⟩ := h.rewind (ST.Le.mem_J l (h.above (h.here a))) r b
    obtain ⟨x, m, e, _⟩ := located_core.mp m
    exact ⟨x, m, e⟩
  obtain ⟨x, m, rfl, rfl⟩ := located_core.mp a
  obtain ⟨y, n, rfl, rfl⟩ := located_core.mp b
  have r := h.early.pre_regular.rOne
  have s := h.regular.rOne
  have i := h.embedded.isoEmb.coneEmb r s
  have sub := h.early.core_sub_domain
  obtain ⟨w, c, hw, rfl, rfl⟩ := (i.leIn r s sub (sub m) (sub n)).mp path
  obtain ⟨k, hk, e⟩ := intermediate_value_Icc zero_le_one
    ((continuous_apply (0 : Fin 4)).comp_continuousOn c.cont) t'
  exact ⟨_, located_core.mpr ⟨_, hw hk, rfl, e⟩,
    i.le r s (c.le hk.1 (Icc_subset_Icc le_rfl hk.2)),
    i.le r s (c.le hk.2 (Icc_subset_Icc hk.1 le_rfl))⟩

private theorem initial_loc (m : p ∈ base) (le : S.Le p q) (a : (P).Located q t) :
    (P).Located p 0 := by
  obtain ⟨_, _, b⟩ := h.rewind (ST.subset_J h.cauchy.sub m) le a
  rwa [← (h.zero b).mp m]

theorem rooted : (P).Rooted base where
  above _ _ a := h.above (h.here a)
  down _ _ _ m l a := h.rewind m l a
  mono _ _ _ _ a b l := by
    obtain ⟨_, k, a'⟩ := h.rewind (h.above (h.here a)) l b
    exact (h.unique a a').trans_le k
  before _ _ _ n le a := by
    have s := h.regular.rOne
    obtain ⟨z, m, l, r⟩ := h.cauchy.cross s h.open_ h.ambient_sc le
      (((h.cauchy.union s h.open_ h.ambient_sc).ge le.left_mem).resolve_left n)
      (h.above (h.here a))
    exact ⟨z, h.initial_loc m r a, l, r⟩
  earlier _ _ _ a t' := by
    obtain ⟨_, m, l⟩ := h.above (h.here a)
    obtain ⟨z, b, _, r⟩ := h.between l (h.initial_loc m l a) a t'
    exact ⟨z, b, r⟩

theorem starts_compact : ∃ K ⊆ base, IsCompact K ∧
    ∀ p t, (P).Located p t → p ∈ S.J K := by
  let A := X.cons (d := 3) 0 '' {x | len x ≤ 0.45}
  have cp : IsCompact A := (isCompact_len_le _ _).image (by fun_prop)
  have sub : A ⊆ E.domain := by
    rintro _ ⟨x, m, rfl⟩
    exact h.early.core_sub_domain (mem_core.mpr ⟨le_rfl, m⟩)
  have eq (p) : p ∈ (P).place '' A ↔ (P).Located p 0 := by
    unfold A
    rw [image_image]
    exact (and_iff_right (le_refl _)).symm
  refine ⟨_, fun p m => (h.zero ((eq p).mp m)).mpr rfl,
    cp.image_of_continuousOn (h.embedded.isoEmb.emb.cont.mono sub), ?_⟩
  intro p t a
  obtain ⟨q, b, l⟩ := h.rooted.earlier a (left_mem_Icc.mpr a.1)
  exact ⟨q, (eq q).mpr b, l⟩

theorem gated_ambient : S.Gated := h.regular.rOne.gated h.open_

/-- A compact neighborhood within the ambient spacetime. -/
theorem neighborhood (m : p ∈ S.pts) :
    ∃ K ∈ 𝓝[S.pts] p, K ⊆ S.pts ∧ IsCompact K := by
  obtain ⟨K, g, s, c⟩ := (h.gated_ambient.lc _ m).exists_compact m self_mem_nhdsWithin
  exact ⟨K, g, s.trans inter_subset_left, c⟩

variable {es : Emitters S} {c κlo κstar : ℝ}

/-- Very late core avoids ambient past of compact. Else:
choose a peak that can reach an earlier slice of the core.
In particular the peak gets into a compact (truncated past),
contrary to curvature. -/
theorem escape (e : (P).Echoes base es c κlo κstar) (hc : 0 < c) : (P).Escape := by
  intro K m cp
  have r := h.regular.rOne
  have k := h.cauchy.compact_trunc_past r h.open_ h.ambient_sc m cp
  obtain ⟨b, hb⟩ := k.bddAbove_image
    (h.regular.rTwo.continuousOn_kretsch.abs.mono (inter_subset_right.trans ST.J_subset))
  obtain ⟨C, hC, test⟩ := e.peak
  have lim : Tendsto (fun t => C * Real.exp (4 * (c * t))) atTop atTop :=
    Tendsto.const_mul_atTop hC (Real.tendsto_exp_atTop.comp
      ((tendsto_id'.mpr le_rfl).const_mul_atTop hc |>.const_mul_atTop (by norm_num)))
  filter_upwards [test 0, lim.eventually (eventually_gt_atTop b)] with t peak lt
  intro p a q mq l
  obtain ⟨σ, _, pos, x, mx, bd, s, hs, f⟩ := peak
  obtain ⟨_, ⟨_, y, my, rfl⟩, le⟩ := h.rooted.earlier a
    (show s ∈ Icc 0 t from ⟨pos.trans hs.1, hs.2⟩)
  have atσ : (P).Located ((P).place (X.cons σ x)) σ := ⟨pos, x, mx, rfl⟩
  exact lt.not_ge (bd.trans (hb ⟨_, ⟨(ST.mem_J_rev r).mpr
    ⟨q, mq, (f y my).1.trans (le.trans l)⟩, h.rooted.above atσ⟩, rfl⟩))

theorem edge_closed : RelClosed B.world.pts B.edge := by
  simpa only [sdiff_sdiff_cancel_left h.panel.edge_sub] using h.panel.offEdge.relClosed_diff

theorem edge_path {a b : B.world} (m : a ∈ B.edge) (l : B.world.Le a b) :
    B.world.LeIn B.edge a b :=
  l.shrink fun _ k _ => h.edge_future k m

/-- From the edge, follow an endless edge path backwards.
By path analysis it passes through the early strip, meeting all
sufficiently early t cuts. -/
private theorem cuts {p : B.world} (m : p ∈ B.edge) :
    ∀ᶠ b in atBot, ∃ x ∈ E.edge, EarlySlab.t x = b ∧ B.world.Le (start x) p := by
  have step q (a : q ∈ B.edge) : ∃ z, z ≠ q ∧ B.world.LeIn B.edge z q := by
    obtain ⟨z, n, g, l⟩ := h.edge_pred a self_mem_nhdsWithin
    exact ⟨z, n, h.edge_path g l⟩
  obtain ⟨w, cw, mw, rfl, n⟩ := ST.exists_endless_of_pred h.reg.rOne
    (h.panel.lc h.reg) h.sc h.edge_closed step m
  rw [← botOf_Iic 0] at n
  filter_upwards [(h.rampart.past ⟨cw, ordConnected_Iic, nonempty_Iic, n⟩).2] with b k
  obtain ⟨z, mz, x, mx, t', eq⟩ := k
  exact ⟨x, (h.rampart.edge_test x mx).mp (eq.symm ▸ mw mz), t',
    eq.symm ▸ cw.le mz Icc_subset_Iic_self⟩

theorem of_lt {x y} (l : E.strip.Lt x y) : B.world.Lt (start x) (start y) :=
  let r := h.early.strip_regular.rOne
  (h.rampart.piece.coneEmb r h.reg.rOne).lt r h.reg.rOne l

/-- Emitters reach every edge point, via a timelike signal to
a sufficiently early edge cut. They also escape compact sets of
the window itself: intersect such a set with the closed core image
and consider its placement. -/
theorem reaches (e : (P).Echoes base es c κlo κstar) (hc : 0 < c) :
    B.Reaches es.Event where
  send p τ ev := by
    obtain ⟨x, m, rfl, hx⟩ := e.reach p τ ev
    refine ⟨_, h.in_core (mem_core.mpr ⟨(e.good.located ev).1, m⟩), rfl, ?_⟩
    intro r mr
    obtain ⟨b, hb⟩ := eventually_atBot.mp (h.cuts mr)
    obtain ⟨t, lt, g⟩ := hx b
    obtain ⟨z, mz, tz, l⟩ := hb t lt.le
    exact (h.of_lt (g z mz tz)).trans_le h.reg.rOne h.gated l
  escapes K m cp := by
    have sub : K ∩ start '' core ⊆ B.inside := by
      rintro _ ⟨_, x, m, rfl⟩
      exact h.in_core m
    have k := (h.rampart.core_closed.restrict m).isCompact cp
    have cmp := k.image_of_continuousOn (h.isoEmb.emb.cont.mono sub)
    filter_upwards [h.escape e hc _ (h.isoEmb.emb.maps.mono_left sub).image_subset cmp]
      with τ g
    intro p mp ev bad
    have a := e.good.located ev
    have pt := h.isoEmb.emb.maps mp
    refine g _ a _ ⟨p, ⟨bad, ?_⟩, rfl⟩ (ST.LeIn.refl pt pt)
    obtain ⟨x, mx, eq, _⟩ := located_core.mp a
    exact ⟨x, mx, h.isoEmb.emb.inj (h.in_core mx) mp eq⟩

/-- No ambient accumulation at the edge, since late emissions
can't send timelike signals (in ambient) to a fixed compact, yet
they can to any given edge point and thus to points nearby. -/
theorem portal (e : (P).Echoes base es c κlo κstar) (hc : 0 < c) :
    B.Portal base Λ J where
  toWindow := h.toWindow
  away p mp q mq := by
    obtain ⟨K, k, m, cp⟩ := h.neighborhood mq
    obtain ⟨U, g, Uq, sub⟩ := mem_nhdsWithin.mp k
    have late := e.good.ray.late.eventually (h.escape e hc K m cp)
    obtain ⟨s, ms, n⟩ := ((eventually_mem_set.mpr (Ico_mem_nhdsLT e.good.ray.life)).and late).exists
    obtain ⟨r, mr, eq, lt⟩ := (h.reaches e hc).send _ _ (es.event_ray ms)
    refine ⟨U, g.mem_nhds Uq, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono p sdiff_subset
      ((lt p mp).eventually_right h.reg.rOne h.gated)] with y my l bad
    exact n _ (e.good.ray.located s ms) _ (sub ⟨bad, h.isoEmb.emb.maps my⟩)
      (eq ▸ (h.lt h.regular l my).le h.regular.rOne)

theorem boundary (e : (P).Echoes base es c κlo κstar) (hc : 0 < c) :
    (P).FutureBoundary := by
  intro x a b n q m
  have g : x ∈ E.edge := ⟨a, b, n⟩
  have r := E.edge_sub_strip g
  obtain ⟨U, k, d⟩ := (h.portal e hc).away _ ((h.rampart.edge_test x r).mpr g) q m
  exact ⟨U, k, (((h.rampart.piece.reg.cont x r).mono E.domain_sub_strip)
    |>.tendsto_nhdsWithin h.maps).eventually d⟩

end Mounted
end Global

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
