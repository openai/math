module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalGlobalDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTIso -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.NullGap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalGlobal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- internal

/-!
# Bridge lemmas

A panel has the ordinary causality API (including push-up),
and the interior side off the edge is past-invariant. Thus in a
bridge the physical embedding even preserves and reflects causality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section

open Set Filter Topology

namespace ST

variable {S T : ST} {p q : S} {foot edge : Set S}

theorem EdgeAt.pt (h : S.EdgeAt edge p) : p ∈ S.pts := /-impl-/
  h.choose_spec.1.pt

theorem EdgeAt.mem (h : S.EdgeAt edge p) : p ∈ edge := /-impl-/
  h.choose_spec.1.mem

theorem Regular.rOne (h : S.Regular 40) : S.Regular 1 := /-impl-/ h.of_le (by decide)

theorem Regular.rTwo (h : S.Regular 40) : S.Regular 2 := /-impl-/ h.of_le (by decide)

theorem EdgeAt.not_interior (h : S.EdgeAt edge p) (hs : S.Regular 40) : ¬ S.Interior p := /-impl-/
  h.choose_spec.1.not_interior hs.rOne

/-- The null edge acts as an entrance gate in reversed time. -/
theorem EdgeAt.inGate (h : S.EdgeAt edge p) (hs : S.Regular 40) : S.rev.InGate p := /-impl-/ by
  obtain ⟨f, hf, -, hn⟩ := h
  apply hf.rev.inGate hs.rOne.rev
  filter_upwards [self_mem_nhdsWithin, hn] with q hq hn he v hv
  have o := hs.oriented q hq
  have hl := (hn he).neg
  have b := o.rev.bil_neg hv hl.future hl.ne
  rw [Mat.bil_neg_right, o.isMetric.bil_inv_mv_right, dotProduct_comm, Atlas.grad_dot,
    neg_lt_zero] at b
  exact b

theorem EdgeAt.noLt (h : S.EdgeAt edge p) (hs : S.Regular 40) : ¬ S.Lt p q := /-impl-/
  fun e => h.not_interior hs ((h.inGate hs).interior (rev_lt.mpr e))

-- begin internal

private theorem edgeAt_pull {F : S → T} (hf : S.OpenPieceAt T 40 F p)
    (hs : S.Regular 40) (ht : T.Regular 40) (hp : p ∈ S.pts)
    {B : Set T} (he : ∀ᶠ q in 𝓝[S.pts] p, q ∈ edge ↔ F q ∈ B)
    (h : T.EdgeAt B (F p)) : S.EdgeAt edge p := by
  obtain ⟨f, h, hr, hn⟩ := h
  have c := hf.coneIsoAt hs.rOne ht.rOne hp
  refine ⟨_, h.of_map hs.rOne ht.rOne hp c.map c.det hf.onto he,
    hr.comp hf.reg hs.good ht.good hp, ?_⟩
  filter_upwards [self_mem_nhdsWithin, he, hf.eventually hs ht (by decide) hp,
    hf.reg.tendsto.eventually hn, hf.reg.tendsto.eventually (h.eventually ht.rOne)]
    with q hq he hf hn h hqe
  have hb := he.mp hqe
  rw [← hf.lightlike_iff hs.rOne ht.rOne hq, hf.diff_grad hs.rOne ht.rOne hq (h hb).reg]
  exact hn hb

-- end internal

/-- Transport the edge condition across an open isometric piece. -/
theorem OpenPieceAt.edgeAt {F : S → T} (hf : S.OpenPieceAt T 40 F p)
    (hs : S.Regular 40) (ht : T.Regular 40) (hp : p ∈ S.pts)
    {B : Set T} (he : ∀ᶠ q in 𝓝[S.pts] p, q ∈ edge ↔ F q ∈ B) :
    S.EdgeAt edge p ↔ T.EdgeAt B (F p) := /-impl-/ by
  refine ⟨fun h => ?_, edgeAt_pull hf hs ht hp he⟩
  obtain ⟨i, hi, e, e'⟩ := hf.exists_inverse hs ht (by decide) hp
  have ie : i (F p) = p := e.eq_of_nhdsWithin hp
  have hl := hi.reg.tendsto
  rw [ie] at hl
  apply edgeAt_pull hi ht hs (hf.reg.mem.self_of_nhdsWithin hp) (B := edge)
  · filter_upwards [hl.eventually he, e'] with q he hq
    rw [he, show F (i q) = q from hq]
  · rwa [ie]

theorem edgeAt_coord {s A : Set (X 4)} {G : X 4 → Mat 4} {τ : X 4 → X 4}
    {x : X 4} {f : X 4 → ℝ} (hs : (coord s G τ).Regular 40)
    (hx : x ∈ s) (ha : x ∈ A) (hf : CAt 41 f x)
    (null : ∀ᶠ y in 𝓝[s] x, y ∈ A →
      StableAttractors.Lightlike (G y) (τ y) ((G y).inv.mv (fun i => pd i f y)))
    (box : ∀ᶠ y in 𝓝 x, y ∈ s ↔ 0 ≤ f y)
    (defines : ∀ᶠ y in 𝓝[s] x, y ∈ A ↔ f y = 0) :
    (coord s G τ).EdgeAt A x := /-impl-/ by
  have hr : CAt 1 f x := hf.of_le (by norm_cast)
  have ne : fderiv ℝ f x ≠ 0 := by
    intro e
    have z : (fun i => pd i f x) = 0 := by funext i; rw [pd, e]; rfl
    exact (null.self_of_nhdsWithin hx ha).ne (by rw [z, Mat.mv_zero])
  refine ⟨_, inFace_coord hs.rOne hx ha hr ne box defines, (Atlas.funcAt_euclid hx).mpr ?_, ?_⟩
  · exact ⟨_, .rfl, (hf.eventually (by simp)).filter_mono nhdsWithin_le_nhds⟩
  have ht : Thick s := (hs.good.valid Atlas.euclid_mem).thick
  filter_upwards [self_mem_nhdsWithin, null, eventually_eDeriv_eq ht hr .rfl] with y hy hn he ha
  have e : (coord s G τ).grad f y = fun i => pd i f y := by
    funext i
    change (Atlas.euclid s).deriv _ _ _ = _
    rw [Atlas.deriv_euclid hy, he]
    rfl
  rw [e]
  exact hn ha

namespace Panel

variable (h : S.Panel foot edge)
include h

theorem foot_inside : foot ⊆ S.pts \ edge := /-impl-/
  fun _ hp => ⟨h.foot_sub hp, Set.disjoint_left.mp h.disjoint hp⟩

variable (hs : S.Regular 40)
include hs

-- begin internal

private theorem gateInside (hp : p ∈ S.pts) (he : p ∉ edge) : S.InGate p := by
  by_cases hf : p ∈ foot
  · exact (h.baseAt _ hf).inGate hs.rOne
  · exact hs.rOne.inGate (h.interior _ hp hf he)

-- end internal

theorem gated : S.Gated := /-impl-/ by
  intro p hp
  by_cases he : p ∈ edge
  · exact .inr ((h.edgeAt _ he).inGate hs)
  · exact .inl (h.gateInside hs hp he)

theorem lc : S.LC := /-impl-/
  (h.gated hs).lc

theorem preReg : (S.sub edgeᶜ).Regular 40 := /-impl-/
  hs.sub (Atlas.thickSub_of_relOpen h.offEdge)

theorem incl : (S.sub edgeᶜ).OpenPiece S 40 id := /-impl-/
  ⟨hs.piece_incl (by decide) ((h.preReg hs).good.thickSub hs.good),
    by rw [image_id]; exact h.offEdge⟩

theorem preBase : (S.sub edgeᶜ).Base foot := /-impl-/ by
  have ht := h.preReg hs
  refine ⟨h.foot_inside, fun p hf => ?_, fun p hp hnot => ?_⟩
  · have hp := h.foot_inside hf
    have ho := (h.incl hs).openPieceAt hp
    exact ((ho.coneIsoAt ht.rOne hs.rOne hp).baseAt ht.rOne hs.rOne hp ho.onto
      (.of_forall fun _ => Iff.rfl)).mpr (h.baseAt _ hf)
  · exact (((h.incl hs).openPieceAt hp).interior_iff ht hs (by decide) hp).mp
      (h.interior p hp.1 hnot hp.2)

theorem noLt (hp : p ∈ edge) : ¬ S.Lt p q := /-impl-/
  (h.edgeAt _ hp).noLt hs

/-- No causal return from the edge, by push-up. -/
theorem edge_future (hpq : S.Le p q) (hp : p ∈ edge) : q ∈ edge := /-impl-/ by
  by_contra hnot
  have hq := hpq.right
  have hi := h.gateInside hs hq hnot
  obtain ⟨_, _, e⟩ := (hi.freq_lt hs.rOne hq).exists
  exact h.noLt hs hp (hpq.trans_lt hs.rOne (h.gated hs) e)

theorem inside (hpq : S.Le p q) (hq : q ∈ S.pts \ edge) : p ∈ S.pts \ edge := /-impl-/
  ⟨hpq.left, fun hp => hq.2 (h.edge_future hs hpq hp)⟩

theorem convex : S.CausalConvex (S.pts \ edge) := /-impl-/
  fun _ _ _ _ hr _ hqr => h.inside hs hqr hr

end Panel

namespace EdgeChart

variable {Λ : ℝ} {J : ℕ} {U : Set (X 4)} {G : X 4 → Mat 4} {d : X 4 → ℝ} {f : X 4 → S}
  (h : S.EdgeChart foot edge Λ J U G d f) {x : X 4}
include h

theorem temporalAt (hx : x ∈ U) : TemporalAt 40 G x := /-impl-/
  .of_metricAt (h.regular x hx) (h.temporal x hx)

theorem coord_reg : (coord {x ∈ U | d x ≤ 0} G).Regular 40 := /-impl-/
  regular_coord_temporal h.thick (fun _ hx => h.temporalAt hx.1)

-- begin internal

private theorem gap (hx : x ∈ U) (hd : d x = 0) : Loc.NullGap G (fun x => -d x) univ x := by
  have r : CAt 2 d x := (h.reg _ hx).of_le (by norm_cast)
  refine ⟨trivial, neg_eq_zero.mpr hd, r.neg, ?_⟩
  filter_upwards [h.isOpen.mem_nhds hx] with y hy _ he
  have e : (fun i => pd i (fun x => -d x) y) = -(fun i => pd i d y) :=
    funext fun i => pd_neg i
  rw [e, Mat.mv_neg]
  exact h.null _ hy (neg_eq_zero.mp he)

-- end internal

/-- The edge has local predecessors and successors: use its null generators. -/
theorem progress (hs : S.Regular 1) (hp : p ∈ edge) (hx : p ∈ f '' {x ∈ U | d x ≤ 0})
    {V : Set S} (hv : V ∈ 𝓝[S.pts] p) :
    (∃ q ≠ p, q ∈ edge ∧ S.LeIn V q p) ∧ (∃ q ≠ p, q ∈ edge ∧ S.LeIn V p q) := /-impl-/ by
  let T := coord {x ∈ U | d x ≤ 0} G
  have ht : T.Regular 1 := h.coord_reg.rOne
  obtain ⟨x, hx, rfl⟩ := hx
  have hd := (h.edge_at _ hx.1 hx.2).mp hp
  have hf : f ⁻¹' V ∈ 𝓝[T.pts] x := (h.piece.reg.mapAt hx).tendsto hv
  obtain ⟨W, hw, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hf
  obtain ⟨a, b, hi, gen⟩ := (h.gap hx.1 hd).generator ((h.temporalAt hx.1).of_le (by decide))
    ordConnected_univ (inter_mem (h.isOpen.mem_nhds hx.1) hw)
  obtain ⟨-, z, v, hz, hv⟩ := gen.self_of_nhds trivial
  rw [inter_univ] at hv
  have he (t : ℝ) (ht : t ∈ Ioo a b) : d (z t) = 0 := by
    simpa [hd] using (hv t ht).2.2.2.2
  have hm : MapsTo z (Ioo a b) T.pts := fun t ht => ⟨(hv t ht).2.1.1, (he t ht).le⟩
  have hc := Causal.of_tangent ht ordConnected_Ioo
    (Atlas.tangent_euclid.mpr ⟨hm, fun t h => (hv t h).2.2.1.hasDerivWithinAt⟩)
    (fun t h => (hv t h).2.2.2.1.future)
  have cone := h.piece.coneEmb ht hs
  have c := hc.map ht hs (fun _ h => (cone.cone _ (hm h)).toConeMapAt)
  have le {t u} (ht : t ∈ Ioo a b) (hu : u ∈ Ioo a b) (htu : t ≤ u) :
      S.LeIn V (f (z t)) (f (z u)) := by
    have sub := ordConnected_Ioo.out ht hu
    exact c.leIn htu sub fun _ h => hsub ⟨(hv _ (sub h)).2.1.2, hm (sub h)⟩
  have ne {t} (ht : t ∈ Ioo a b) (hne : t ≠ x 0) : f (z t) ≠ f x :=
    fun e => hne ((hv t ht).1.symm.trans (congrFun (cone.emb.inj (hm ht) hx e) 0))
  have edge' {t} (ht : t ∈ Ioo a b) : f (z t) ∈ edge :=
    (h.edge_at _ (hm ht).1 (hm ht).2).mpr (he t ht)
  constructor
  · obtain ⟨t, hl, hr⟩ := exists_between hi.1
    have ht : t ∈ Ioo a b := ⟨hl, hr.trans hi.2⟩
    exact ⟨_, ne ht hr.ne, edge' ht, hz ▸ le ht hi hr.le⟩
  · obtain ⟨t, hl, hr⟩ := exists_between hi.2
    have ht : t ∈ Ioo a b := ⟨hi.1.trans hl, hr⟩
    exact ⟨_, ne ht hl.ne', edge' ht, hz ▸ le hi ht hl.le⟩

end EdgeChart

namespace IsoEmb

variable {f : S → T} (hf : S.IsoEmb T f) (hs : S.Regular 1) (ht : T.Regular 1)
  (hc : T.CausalConvex (f '' S.pts)) (hp : p ∈ S.pts) (hq : q ∈ S.pts)
include hf hs ht hc hp hq

theorem le_convex : T.Le (f p) (f q) ↔ S.Le p q := /-impl-/ by
  have h := hf.coneEmb hs ht
  exact ⟨fun e => (h.leIn hs ht Subset.rfl hp hq).mp (hc.leIn ⟨_, hp, rfl⟩ ⟨_, hq, rfl⟩ e),
    h.le hs ht⟩

theorem lt_convex : T.Lt (f p) (f q) ↔ S.Lt p q := /-impl-/ by
  have h := hf.coneEmb hs ht
  exact ⟨fun e => (h.ltIn hs ht Subset.rfl hp hq).mp (hc.ltIn ht ⟨_, hp, rfl⟩ ⟨_, hq, rfl⟩ e),
    h.lt hs ht⟩

end IsoEmb
end ST

namespace Global.Bridge

variable {S : ST}

namespace Window

variable {B : Bridge S} {base₀ : Set S} {Λ : ℝ} {J : ℕ}
  (h : B.Window base₀ Λ J) {p q : B.world}
include h

theorem foot_inside : B.foot ⊆ B.inside := /-impl-/ h.panel.foot_inside

theorem preReg : B.pre.Regular 40 := /-impl-/ h.panel.preReg h.reg

theorem base : B.pre.Base B.foot := /-impl-/ h.panel.preBase h.reg

theorem gated : B.world.Gated := /-impl-/ h.panel.gated h.reg

theorem piece : B.pre.Piece S 40 B.into := /-impl-/
  ⟨h.isoEmb, h.map⟩

theorem edge_future (hpq : B.world.Le p q) (hp : p ∈ B.edge) : q ∈ B.edge := /-impl-/
  h.panel.edge_future h.reg hpq hp

theorem noLt (hp : p ∈ B.edge) : ¬ B.world.Lt p q := /-impl-/
  h.panel.noLt h.reg hp

theorem inside (hpq : B.world.Le p q) (hq : q ∈ B.inside) : p ∈ B.inside := /-impl-/
  h.panel.inside h.reg hpq hq

theorem region_convex : S.CausalConvex B.region := /-impl-/
  fun _ _ _ hp hr hpq hqr => h.down (hpq.mem_J (h.above hp)) hqr hr

theorem edge_pred (hp : p ∈ B.edge) {U} (hu : U ∈ 𝓝[B.world.pts] p) :
    ∃ q ≠ p, q ∈ B.edge ∧ B.world.LeIn U q p := /-impl-/ by
  obtain ⟨_, _, _, _, hc, hx⟩ := h.level p hp
  exact (hc.progress h.reg.rOne hp hx hu).1

theorem edge_succ (hp : p ∈ B.edge) {U} (hu : U ∈ 𝓝[B.world.pts] p) :
    ∃ q ≠ p, q ∈ B.edge ∧ B.world.LeIn U p q := /-impl-/ by
  obtain ⟨_, _, _, _, hc, hx⟩ := h.level p hp
  exact (hc.progress h.reg.rOne hp hx hu).2

-- begin internal

private theorem incl_convex : B.world.CausalConvex (id '' B.pre.pts) := by
  rw [image_id]
  exact h.panel.convex h.reg

-- end internal

variable (hs : S.Regular 40)
include hs

/-- The pre-horizon embedding preserves and reflects causality. -/
theorem le_iff (hp : p ∈ B.inside) (hq : q ∈ B.inside) :
    S.Le (B.into p) (B.into q) ↔ B.world.Le p q := /-impl-/
  (h.isoEmb.le_convex h.preReg.rOne hs.rOne h.region_convex hp hq).trans
    ((h.panel.incl h.reg).le_convex h.preReg.rOne h.reg.rOne h.incl_convex hp hq).symm

theorem lt_iff (hp : p ∈ B.inside) (hq : q ∈ B.inside) :
    S.Lt (B.into p) (B.into q) ↔ B.world.Lt p q := /-impl-/
  (h.isoEmb.lt_convex h.preReg.rOne hs.rOne h.region_convex hp hq).trans
    ((h.panel.incl h.reg).lt_convex h.preReg.rOne h.reg.rOne h.incl_convex hp hq).symm

theorem le (hpq : B.world.Le p q) (hq : q ∈ B.inside) : S.Le (B.into p) (B.into q) := /-impl-/
  (h.le_iff hs (h.inside hpq hq) hq).mpr hpq

theorem lt (hpq : B.world.Lt p q) (hq : q ∈ B.inside) : S.Lt (B.into p) (B.into q) := /-impl-/
  (h.lt_iff hs (h.inside (hpq.le h.reg.rOne) hq) hq).mpr hpq

theorem convex {D} (sub : D ⊆ B.inside) (conv : B.world.CausalConvex D) :
    S.CausalConvex (B.into '' D) := /-impl-/ by
  rintro _ y _ ⟨p, hp, rfl⟩ ⟨r, hr, rfl⟩ hpq hqr
  obtain ⟨q, hq, rfl⟩ := h.region_convex ⟨_, sub hp, rfl⟩ ⟨_, sub hr, rfl⟩ hpq hqr
  exact ⟨q, conv hp hr ((h.le_iff hs (sub hp) hq).mp hpq) ((h.le_iff hs hq (sub hr)).mp hqr), rfl⟩

end Window
end Global.Bridge

namespace CollapsePatch

variable {S : ST} (P : CollapsePatch S)

theorem bridge_inside : P.bridge.inside = P.domain := /-impl-/
  Set.ext fun _ => EarlySlab.mem_domain.symm

theorem bridge_region : P.bridge.region = P.region := /-impl-/ by
  rw [Global.Bridge.region, P.bridge_inside]
  rfl

end CollapsePatch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
