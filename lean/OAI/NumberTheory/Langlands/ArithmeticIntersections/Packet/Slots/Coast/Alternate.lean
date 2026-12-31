module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Anchor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.ReefEqual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MPSmall

/-!
# Phasing between alternate tickets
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

namespace Coast

open Langlands

variable (c : A.Coast P Q z) (t : Ticket Q)
variable [Zoom] [Infinite ι] [T2Space G]
variable (u : Ticket Q)

/-- A countable manifest ensuring functoriality of the net and of
its shipped projection. -/
def Manifest (c : A.Coast P Q z) : Prop :=
  ∃ E : Set (MP G ι), E.Countable ∧
  (∀ a : Cut S, a.Hom (A.obj P) (A.obj P) → Apart Q a →
    (∀ X ∈ E, A.Keeps P P a X) → (A.crewZ P P Q a).image c.net.hi ≤ c.net.hi) ∧
  (∀ u t, ∀ a : Cut S, a.Hom (A.obj (c.west u)) (A.obj (c.west t)) → Apart Q a →
    (∀ X ∈ E, A.Keeps (c.west u) (c.west t) a X) →
      (A.crewZ (c.west u) (c.west t) Q a).image (c.ship u).ran ≤ (c.ship t).ran)

omit [Zoom] [T2Space G] in
private lemma sublist {E : Set (MP G ι)} (he : E.Countable)
    {δ : ℝ} (d : 0 < δ) :
    ∃ F : Set (MP G ι), F.Countable ∧
      (∀ X ∈ F, X.mass < δ) ∧
      ∀ J : MP G ι → Prop, (∀ X Y, J X → J Y → J (X ⊔ Y)) →
        (∀ X ∈ F, J X) → ∀ X ∈ E, J X := by
  have h : ∀ X : MP G ι, ∃ F : Set (MP G ι), F.Countable ∧
      (∀ Y ∈ F, Y.mass < δ) ∧
      ∀ J : MP G ι → Prop, (∀ X Y, J X → J Y → J (X ⊔ Y)) → (∀ Y ∈ F, J Y) → J X := by
    refine MP.single_induction d ?_ ?_
    · rintro _ _ ⟨_,ca,sa,ja⟩ ⟨_,cb,sb,jb⟩
      exact ⟨_,ca.union cb,fun Y => Or.rec (sa Y) (sb Y),fun J g m =>
        g _ _ (ja J g (fun _ y => m _ (.inl y))) (jb J g (fun _ y => m _ (.inr y)))⟩
    intro i f hf
    exact ⟨_,Set.countable_singleton (Finsupp.single i f), by simpa,
      fun _ _ m => m _ rfl⟩
  choose F c p j using h
  refine ⟨_,he.biUnion (fun X _ => c X), ?_, fun J g m X hx => j X J g
    (fun Y hy => m Y (Set.mem_biUnion hx hy))⟩
  intro Y hy
  obtain ⟨X,_,hx⟩ := Set.mem_iUnion₂.mp hy
  exact p X Y hx

/-- Lift a change-of-ship to compare inputs. -/
private lemma bridge {a : Cut (zoom S 1)}
    (ha : a.Hom (c.port u) (c.port t))
    (ra : a.image (c.ship u).ran ≤ (c.ship t).ran) :
    ∃ b : Cut (zoom S 1), b.Hom (c.p.side u).up (c.p.side t).up ∧
      ∀ x, (c.ship t).image (b.image x) = a.image ((c.ship u).image x) := by
  refine ⟨_,((c.hom u).seq ha).lift_rev (c.hom t) (c.facet t).ker
    ((Cut.ran_seq ..).trans_le ra), ?_⟩
  intro x
  rw [Cut.image_seq,Cut.image_seq]
  rw [(c.hom t).image_rev_image (ha.rel.has_image _)]
  exact inf_of_le_left ((Cut.image_mono_right (Cut.image_le_ran ..)).trans ra)
private lemma connect (mf : c.Manifest) (rep : A.Replacements)
    (hy : (A.obj Q).Has y) (sy : Supports {Q.wire} y)
    {E : Set (MP G ι)} (he : E.Countable) :
    ∃ b : Cut (zoom S 1), b.Hom (c.p.side u).up (c.p.side t).up ∧
      (∀ X ∈ E, b.image (c.p.flag u X) ≤ c.p.flag t X) ∧
      ∀ x, c.Afloat t (b.image x) y → c.Afloat u x y := by
  obtain ⟨M,m,_,r⟩ := mf
  obtain ⟨F,f,g,extend⟩ := sublist he (c.pos u)
  have e := (c.width u).trans (c.width t).symm
  have p := c.pair u
  have q := c.pair t
  obtain ⟨a,ha,d,test⟩ := rep (c.pos u) e p.apart.symm q.apart.symm (m.union f)
  have ra := r u t a ha.hom d (fun X hx => (test X (.inl hx)).le)
  let e₀ := A.crewZ (c.west u) (c.west t) Q a
  have iso : e₀.Iso (c.port u) (c.port t) := (p.crew_iso q ha d).map _
  obtain ⟨b,hb,img⟩ := c.bridge t u iso.hom ra
  refine ⟨b,hb,extend _ ?_ ?_,?_⟩
  · intro X Y hx hy
    rw [Pair.flag_sup,hb.image_sup (c.p.has_flag ..),Pair.flag_sup]
    exact sup_le_sup hx hy
  · intro X hx
    rw [← c.spurs t ((g X hx).trans_eq e),
      ← (c.hom t).image_le_iff (hb.rel.has_image _) ((c.has_spur ..).map _),img]
    have k : (c.ship u).image (c.p.flag u X) ≤ (c.spur u X).map (zStd 1) := by
      rw [(c.hom u).image_le_iff (c.p.has_flag ..) ((c.has_spur ..).map _),
        c.spurs u (g X hx)]
    apply (Cut.image_mono_right k).trans
    unfold e₀ crewZ crew spur slotIn
    rw [← Cut.map_image,ha.rel.image_wk (p.mds.has_slot ..) (A.bare_obj _)
      p.wa' q.wa' (p.mobile.apart_obj d.symm).symm
      (p.mobile.apart_obj (p.ws _).symm).symm,test X (.inr hx)]
  intro x h
  have thru : e₀.image ((c.hold u y).map (zStd 1)) = (c.hold t y).map (zStd 1) := by
    unfold e₀ crewZ crew hold
    rw [← Cut.map_image,ha.image_cyl_right hy (A.bare_obj _)
      (p.away sy p.wa) (q.away sy q.wa) (p.away sy d)]
  rw [Afloat,img,← thru] at h
  rw [Afloat,← iso.rev_image_image ((c.hom u).rel.has_image _),
    ← iso.rev_image_image ((c.has_hold u hy).map _)]
  exact Cut.image_mono_right h
/-- Carrying is independent of ticket. -/
lemma alternate [Replay S 1] (sat : Sat S) (mf : c.Manifest) (rep : A.Replacements)
    (hy : (A.obj Q).Has y) (sy : Supports {Q.wire} y)
    (hx : (A.obj P).Has x) (dx : Apart Q x)
    (h : c.Carries t x y) : c.Carries u x y := by
  obtain ⟨M,m,base,_⟩ := id mf
  have f := m.insert (c.land t)
  obtain ⟨w,hw,dw,cw,anchor⟩ := c.enclose t hy sy hx dx h (Set.mem_insert _ M)
    (fun a ha d test => base a ha d (fun X hx => test X (.inr hx)))
  obtain ⟨b,hb,test,through⟩ := c.connect t u mf rep hy sy f
  obtain ⟨_,⟨a,k⟩,i,j,x₀,w₀⟩ := ((sat.play.ev_replay _ _ hb.rel).and
    ((c.p.ev_flag u sat.play f).and ((c.p.ev_flag t sat.play f).and
      ((sat.play.ev_payload (c.p.side u) hx (c.p.apart_side u dx)).and
        (sat.play.ev_payload (c.p.side t) hw (c.p.apart_side t dw)))))).exists
  have m := anchor a (k.hom hb)
    (fun X hx => (Replay.le_iff (k.image (i X hx)) (j X hx)).mp (test X hx))
  exact through _ ((Cut.image_mono_right ((Replay.le_iff (k.image x₀) w₀).mpr m)).trans cw)

end Coast
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
