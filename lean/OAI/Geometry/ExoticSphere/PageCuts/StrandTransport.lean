import OAI.Geometry.ExoticSphere.PageCuts.SeparatingDiagrams
import OAI.Geometry.Skein.FramedCurve.Pushforward

/-!
The two cuts transport the endpoint rows and framed strands at every level.
-/

/-! `SeparatingDiagram` frame facts. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Collars.InteriorCuts Skein.SeamAction Skein.TangleCategory Skein.FramedCurve
  Skein.FramedFamily
open Manifold.Gluing Manifold.Cutting Set Function
open scoped _root_.Topology

variable {L : EndpointPairings} {C : SeparatingDiagram L}

lemma PairedColorings.shift {X J I : Type} [TopologicalSpace X] [TopologicalSpace I]
    [PreconnectedSpace I] {f : I → J → X} {i} {S : Set X} {tau}
    (h : PairedColorings S (f i) tau)
    (ct : ∀ x, Continuous (fun t => f t x))
    (mem : ∀ t x, f t x ∈ S)
    (t) : PairedColorings S (f t) tau := by
  have e (c : X → Bool) (hc : ContinuousOn c S) : c ∘ f i = c ∘ f t :=
    funext fun x => (isPreconnected_range (hc.comp_continuous
      (ct x) (fun t => mem t x))).subsingleton (mem_range_self i) (mem_range_self t)
  refine ⟨mem t, fun c d hc hd he => h.separates c d hc hd (by rw [e c hc, e d hd]; exact he), ?_⟩
  intro a
  rw [← h.attainable]
  constructor <;> rintro ⟨c, hc, hca⟩ <;> refine ⟨c, hc, ?_⟩
  · exact (e c hc).trans hca
  · exact (e c hc).symm.trans hca

lemma SeparatingDiagram.Compatible.supp_band (h : C.Compatible) (ν) (y t) :
    C.cut.band.f (y, t) ∈ Skein.TangleCategory.support (C.links ν).w ↔ y ∈ Skein.TangleCategory.support (C.endpoints.endpoints ν).w := by
  rw [← (placeHere _ _).supp_iff, h.through]
  exact not_congr (cancel_d (b' := 0) (by
    erw [d_fst]
    exact fun x => ⟨(x, 0), rfl⟩))

lemma SeparatingDiagram.Compatible.supp_rise (h : C.Compatible) (d ν) (y t) :
    (C.collar d).innerCollar (y, t) ∈ Skein.TangleCategory.support (C.strand d ν) ↔ y ∈
      Skein.TangleCategory.support (C.endpoints.endpoints ν).w := by
  rw [SeparatingDiagram.strand, (placeHere _ _).supp_iff, C.meet, h.supp_band]

lemma SeparatingDiagram.Compatible.allPairedColorings (h : C.Compatible) (d ν : Bool)
    (t : OpenUnit) :
    PairedColorings (Skein.TangleCategory.support (C.strand d ν)) (fun x => (C.collar d).innerCollar
        (C.endpoints.point ν x, t))
      (L.tau d ν) := by
  have : PreconnectedSpace OpenUnit := Subtype.preconnectedSpace isPreconnected_Ioo
  let u : OpenUnit := ⟨1/2, by constructor <;> norm_num⟩
  refine (h.pairedColorings d ν).shift (i := u)
    (f := fun t x => (C.collar d).innerCollar (C.endpoints.point ν x, t)) ?_ ?_ t
  · exact fun _ => (C.collar d).embedding.continuous.comp (continuous_const.prodMk continuous_id)
  · exact fun t x => (h.supp_rise ..).mpr
      ((h.supp_rise _ _ _ u).mp ((h.pairedColorings d ν).mem x))

namespace DiagramEmbedding.Compatible
variable {A B : SeparatingDiagram L} {f : DiagramEmbedding A B} (h : f.Compatible)

private lemma axis {Y : Manifold.Collars.OrientedManifold 2} :
    ∀ y, SmoothAt Y.toOpenManifold (slab Y).toOpenManifold (fun y => (y, 0)) y :=
  fun _ => smoothAt_id.pair (smoothAt_const _)

private lemma heart_smooth (C : SeparatingDiagram L) (y) :
    SmoothAt _ _ C.cut.midsection y :=
  (placeHere C.cut.band _).smoothAt.comp (axis _)

lemma heart_read (u : C.Compatible) (ν) :
    pullFrame _ C.cut.midsection (C.links ν).w = (C.endpoints.endpoints ν).w :=
  funext fun y => ((axis y).pullFrame_comp (placeHere C.cut.band _).smoothAt _).symm.trans (by
    rw [u.through, (axis y).pullFrame_comp smoothAt_fst]
    exact congrFun (pullFrame_id _) _)

lemma carries_row (h : f.Compatible) (u : A.Compatible) (v : B.Compatible) (ν) :
    PushesFrame f.port.inc (A.endpoints.endpoints ν).w (B.endpoints.endpoints ν).w where
  back' := funext fun y => by
    rw [← heart_read v, ← heart_read u, ← h.pull,
      (placeHere _ _).smoothAt.pullFrame_comp (heart_smooth B _),
      (heart_smooth A _).pullFrame_comp (placeHere _ _).smoothAt]
    exact congrArg (fun j => pullFrame _ j _ y) (funext fun y => (h.over y 0).symm)
  off z hz := zero_of_off fun ha => by
    obtain ⟨x, e⟩ := h.reach ν ((v.supp_band _ _ 0).mpr ha)
    obtain ⟨⟨y, t⟩, rfl⟩ := h.preimage_band_subset (a := x) ⟨_, e.symm⟩
    exact hz ⟨y, congrArg Prod.fst (B.cut.band.inj ((h.over ..).symm.trans e))⟩

private lemma not_heart {d} {x} (hx : x ∈ range (C.side d).f) : x ∉ range C.cut.midsection := by
  rw [← mem_compl_iff, ← C.cut.cover]
  cases d
  · exact .inl hx
  · exact .inr hx

lemma reflects (h : f.Compatible) (d : Bool) :
    f.embed.f ⁻¹' range (B.side d).f ⊆ range (A.side d).f := by
  intro x hx
  have hc : x ∈ (range A.cut.midsection)ᶜ := by
    rintro ⟨y, rfl⟩
    exact not_heart hx ⟨_, (h.over y 0).symm⟩
  rw [← A.cut.cover] at hc
  cases d <;> rcases hc with l|r
  · exact l
  · exact (disjoint_left.mp B.cut.disj hx (h.sides true r)).elim
  · exact (disjoint_left.mp B.cut.disj (h.sides false l) hx).elim
  · exact r

lemma carries_strand (d ν) : PushesFrame (h.step d) (A.strand d ν) (B.strand d ν) where
  back' := funext fun x => by
    rw [SeparatingDiagram.strand, SeparatingDiagram.strand, ← h.pull,
      (placeHere _ _).smoothAt.pullFrame_comp (placeHere _ _).smoothAt,
      (placeHere _ _).smoothAt.pullFrame_comp (placeHere _ _).smoothAt]
    rw [show f.embed.f ∘ _ = _ from funext (h.eqn d)]
    rfl
  off z hz := zero_of_off fun ha => by
    obtain ⟨x, e⟩ := h.reach ν ((placeHere (B.side d) z).supp_iff.mp ha)
    obtain ⟨y, rfl⟩ := h.reflects d (a := x) ⟨_, e.symm⟩
    rw [h.eqn] at e
    exact hz ⟨y, (B.side d).inj e⟩

end DiagramEmbedding.Compatible
end PageCuts

end

end OAI.Geometry.ExoticSphere
