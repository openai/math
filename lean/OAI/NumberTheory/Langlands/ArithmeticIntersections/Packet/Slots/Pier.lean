module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Primary
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Draw

/-!
# Boarding at a ballot pier
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open TimeGroup _root_.Filter
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space} {A : Slots G ι S} {P Q R : Chart G ι} {z : TimeGroup G}
variable {X Y : MP G ι} {x y : Cut S}

private def slip (v : Vote G ι) : MP G ι := Finsupp.single v.i v.s.profile

namespace Pair

variable (p : A.Pair P Q) (r : A.Pair R Q) {a : Cut S} {u : Set (Vote G ι)}
include p r

private lemma paddle (ha : a.Hom (A.obj P) (A.obj R)) (d : Apart Q a)
    (test : ∀ v ∈ u, A.Keeps P R a (slip v)) :
    (A.crew P R Q a).image (A.draw P Q u) ≤ A.draw R Q u := by
  have hom := p.crew_hom r ha d
  rw [hom.image_le_iff (A.has_draw ..) (A.has_draw ..)]
  refine A.draw_le _ _ (hom.rel.rev.has_image _).1 ?_
  intro v hv
  rw [← hom.image_le_iff (A.has_piece ..) (A.has_draw ..)]
  apply le_trans _ (A.piece_le_draw R Q hv)
  have sy := p.mobile.supports_slot Q (Finsupp.single v.i v.t.profile)
  rw [crew,piece,tile,rect,ha.image_rect (p.mds.has_slot ..) (p.mds.has_slot ..)
    (A.bare_obj _) (p.away sy p.wa) (r.away sy r.wa) (p.away sy d) (p.away sy (p.ws _))]
  exact Ivl.rect_mono _ _ (test v hv) le_rfl

variable [Zoom]
private lemma paddleZ {u : ZIdx → Set (Vote G ι)} {x y : Cut (zoom S 1)}
    (hx : x.ZRep (fun i => A.draw P Q (u i))) (hy : y.ZRep (fun i => A.draw R Q (u i)))
    (ha : a.Hom (A.obj P) (A.obj R)) (d : Apart Q a)
    (test : ∀ X ∈ ⋃ i, slip '' u i, A.Keeps P R a X) :
    (A.crewZ P R Q a).image x ≤ y := by
  apply ((Cut.ZRep.std _ _).image hx).le hy
  exact .of_forall fun i => p.paddle r ha d (fun v hv =>
    test _ (Set.mem_iUnion.mpr ⟨i, _, hv, rfl⟩))

end Pair

private lemma extract {α β : Type} {f : α → β} {l : Filter α} {r : Filter β}
    [l.NeBot] [r.IsCountablyGenerated] (h : Tendsto f l r) :
    ∃ g : ℕ → α, Tendsto (f ∘ g) atTop r := by
  have : (comap f r).NeBot := neBot_of_le (map_le_iff_le_comap.mp h)
  obtain ⟨g,c⟩ := (comap f r).exists_seq_tendsto
  exact ⟨_,tendsto_comap_iff.mp c⟩

private lemma thin_draw (A : Slots G ι S) (P Q) (u : Set (Vote G ι)) :
    ∃ v : Set (Vote G ι), v.Countable ∧ v ⊆ u ∧ A.draw P Q u = A.draw P Q v := by
  obtain ⟨f,c⟩ := extract (A.tendsto_draw P Q u)
  let t i := (f i).map (Function.Embedding.subtype _)
  let v := ⋃ i, (t i : Set (Vote G ι))
  have vu : v ⊆ u := Set.iUnion_subset (fun i _ h => by
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp h
    exact x.property)
  exact ⟨v,Set.countable_iUnion (fun i => (t i).countable_toSet), vu,
    le_antisymm (le_of_tendsto' c (fun i => A.draw_mono _ _ (Set.subset_iUnion (fun j => (t j : Set (Vote G ι))) i)))
      (A.draw_mono _ _ vu)⟩

variable [LinearOrder ι]
structure Pier (A : Slots G ι S) (P Q : Chart G ι) (z : TimeGroup G)
    extends Coast A P Q z where
  σ : ZIdx → ι
  ballot : A.Ballot P Q band σ
  draw (i) : D i = A.draw P Q (ballot.votes i)

lemma Survey.pier (r : A.Survey) (d : P.wire ≠ Q.wire) (hq : 0 < Q.width)
    (w : scale z * Q.width < P.width)
    {σ : ZIdx → ι} (esc : Tendsto σ thinU.f atBot)
    {f} (b : Band thinU.f z f zMass) : ∃ c : A.Pier P Q z, c.f = f := by
  obtain ⟨s⟩ := r.ballot d b esc
  refine ⟨⟨⟨⟨⟨r.mds,r.mobile,d⟩,?_,hq,_,b,_,s.lace⟩,w⟩,σ,s,fun _ => rfl⟩,rfl⟩
  exact (mul_pos (scale_pos z) hq).trans w

namespace Pier

variable (c : A.Pier P Q z)

lemma flat {h : S.Gauge} {j} (r : A.Period h j) (hp : P.Fresh j) (hq : Q.Fresh j) :
    ∀ᶠ i in thinU.f, h.Flat (c.D i) := by
  filter_upwards [c.ballot.flat r hp hq] with i k
  rwa [c.draw]

lemma late (X : MP G ι) :
    ∀ᶠ i in thinU.f, ∀ v ∈ c.ballot.votes i, X v.i = 0 := by
  have k : ∀ᶠ i in thinU.f, ∀ j ∈ X.support, c.σ i ≤ j :=
    (eventually_all_finset _).mpr fun j _ => c.ballot.escape.eventually (eventually_le_atBot j)
  exact k.mono fun i hi v hv => Finsupp.notMem_support_iff.mp fun x =>
    (c.ballot.early i v hv).not_ge (hi _ x)

variable [Zoom] [Infinite ι] [T2Space G]

lemma manifest : c.Manifest := by
  choose u cnt sub eq using fun i => thin_draw A P Q (c.ballot.votes i)
  have h := c.rep.congr (.of_forall fun i => (c.draw i).trans (eq i))
  have g t : (c.ship t).ran.ZRep (fun i => A.draw (c.west t) Q (u i)) := by
    rw [(c.facet t).ran]
    refine (h.sup (.std 1 (c.bay t).lo)).congr ?_
    filter_upwards [c.late (c.land t)] with i f
    simpa using (c.p.mds.draw_cut c.p.mobile c.p.sep (X := c.land t) (Y := 0)
      (u := u i) (fun v hv => ⟨f v (sub i hv),rfl⟩)).symm
  exact ⟨_,Set.countable_iUnion (fun i => (cnt i).image slip),
    fun _ => c.p.paddleZ c.p h h,
    fun s t _ => (c.pair s).paddleZ (c.pair t) (g s) (g t)⟩

end Pier
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
