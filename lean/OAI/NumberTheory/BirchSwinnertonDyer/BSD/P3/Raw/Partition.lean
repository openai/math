module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Slice

/-!
Atlases which partition each rational place; sector decomposition on laurent stars.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw


open Common _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}

namespace Atlas
variable (A : Atlas K S)

/-- On the S-places, an atlas with the property used for principal-parts
comparison. -/
structure Partitions : Prop where
  mem (w : SPlace K S) : A.down w.val ∈ Splaces ℚ S
  partition (v : SPlace ℚ S) {F : Finset ℝ} : F.Nonempty → ∀ x, A.glob.Hit F x →
    ∃! w : {w : SPlace K S // (⟨A.down w.val, mem w⟩ : SPlace ℚ S) = v},
      (A.laur w.val.val).Hit F x

namespace Partitions

variable {A} (h : A.Partitions)

abbrev dest (w : SPlace K S) : SPlace ℚ S :=
  ⟨_, h.mem w⟩

end Partitions

end Atlas

lemma rational_partitions (S : Finset Nat.Primes) : (rational S).Partitions where
  mem w := w.property
  partition v _ _ _ _ :=
    ⟨⟨v, rfl⟩, Seat.hit_full rfl, fun w _ => Subtype.ext w.property⟩

namespace Atlas

variable {C : Type*} [Category* C] [Abelian C] {live : Set ℝ}
  (A : Atlas K S)
  (Q : ∀ v : Place ℚ, Venue live C (.laur v))
  (N : FRep (GalS K S))

/-- Global label sector of the v-local system, on global stars. -/
abbrev dock (v : Place ℚ) :=
  (A.M N).transport.system ((Q v).narrowTo (Node.toLaur S v))

/-- Pick a local sector within the global sector. -/
abbrev pick (w : Place K) :
    A.dock Q N (A.down w) ⟶ (narrow (Node.toLaur S (A.down w))).obj
      ((A.L N w).transport.system (Q (A.down w))) :=
  (A.locRoute N w).transport.systemMap ((Q _).widenFlow _)

lemma loc_coeff (w) {F : Finset ℝ} {i} (hi : i ∈ F) (x) :
    (A.locRoute N w).transport.coeff F i x =
      (A.laur w).marker F N.ab x :=
  ((A.locRoute_matched N w).turn hi x).trans (Category.id_comp _)

lemma pick_slot (w) (a) :
    (A.M N).transport.Slot (Q (A.down w)) (Node.toLaur ..) a ((A.pick Q N w).app a)
      ((A.laur w).marker a.val.face N.ab) := by
  refine (A.locRoute N w).transport.slot _ _ _ (fun _ => 𝟙 _) (.const _) ?_ ?_
  · intro x
    rw [loc_coeff _ _ _ a.val.root_mem, Category.id_comp, Station.transport_turn _ a.val.root_mem]
    exact Seat.marker_idem _
  · intro x
    rw [loc_coeff _ _ _ a.val.root_mem, Category.id_comp, Station.transport_turn _ a.val.root_mem]
    by_cases e : (A.laur w).Hit a.val.face x
    · rw [Seat.marker_hit _ ((A.locChange w).hit e), Category.comp_id]
    · rw [Seat.marker_miss _ e, zero_comp]

lemma Partitions.pick_split {A : Atlas K S} (h : A.Partitions) :
    SplitsOver (fun v => A.dock Q N v.val) h.dest (fun w => A.pick Q N w.val) := by
  refine SplitsOver.of_app fun a v => ?_
  refine Transport.Slot.presents_disjoint
    (X := (A.M N).transport) (Q := Q v.val) (h := Node.toLaur ..) (a := a)
    (fun j => (A.laur j.val.val).marker a.val.face N.ab) ?_ ?_ ?_
  · rintro ⟨w,rfl⟩
    rw [eqToHom_refl, Category.id_comp]
    exact A.pick_slot Q N w.val a
  · rintro ⟨w,rfl⟩; exact Seat.label_marker ..
  · intro x
    rw [Station.transport_turn _ a.val.root_mem]
    by_cases e : A.glob.Hit a.val.face x
    · obtain ⟨i,hi,u⟩ := h.partition v a.val.nonempty x e
      exact .inr ⟨i,(Seat.marker_hit _ hi).trans (Seat.marker_hit _ e).symm,
        fun j ne => Seat.marker_miss _ (fun hj => ne (u j hj))⟩
    exact .inl ⟨Seat.marker_miss _ e,
      fun j => Seat.marker_miss _ (fun hj => e ((A.locChange _).hit hj))⟩

end Atlas

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
