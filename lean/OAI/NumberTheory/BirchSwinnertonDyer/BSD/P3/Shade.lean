module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Measured
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shade

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndBasic

/-!
# Canonical unary phase events
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
open _root_.CategoryTheory CategoryTheory Limits MeasureTheory Filter
open SharedCat SharedCat.QSlot P2
open scoped ENNReal NNReal Cut
variable {p : Nat.Primes}

namespace Duration
variable {s t : Set (Phase p)}

def piece (s : Set (Phase p)) (d : Cut (Duration p)) : Cut (Duration p) :=
  ⟨cut s d.val, _root_.map_nonneg _ d.2⟩

@[simp] lemma piece_empty (d : Cut (Duration p)) : piece ∅ d = 0 := Subtype.ext (cut_empty _)
@[simp] lemma piece_univ (d : Cut (Duration p)) : piece Set.univ d = d := Subtype.ext (cut_univ _)
lemma piece_le (s : Set (Phase p)) (d : Cut (Duration p)) : piece s d ≤ d := cut_le d.2

lemma piece_add_compl (hs : MeasurableSet s) (d : Cut (Duration p)) :
    piece s d + piece sᶜ d = d := Subtype.ext (cut_add_cut_compl hs _)

lemma piece_apart (h : Disjoint s t) (d e : Cut (Duration p)) :
    apart (piece s d).val (piece t e).val :=
  (supported_cut s _).apart (supported_cut t _) h

lemma piece_inter (hs : MeasurableSet s) (ht : MeasurableSet t) (d : Cut (Duration p)) :
    piece (s ∩ t) d = piece s (piece t d) := Subtype.ext (cut_inter hs ht _)

lemma piece_mono (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t)
    (d : Cut (Duration p)) : piece s d ≤ piece t d := by
  simpa [← piece_inter hs ht, Set.inter_eq_left.mpr h] using piece_le s (piece t d)

lemma piece_congr (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s =ᵐ[volume] t)
    (d : Cut (Duration p)) : piece s d = piece t d := by
  have e : cut s d.val =ᵐ[volume] cut t d.val := by
    refine (cut_ae hs _).trans (.trans ?_ (cut_ae ht _).symm)
    filter_upwards [h] with q hq
    classical
    apply if_congr hq.to_iff rfl rfl
  exact Subtype.ext (le_antisymm (le_iff.mpr e.le) (le_iff.mpr e.ge))

end Duration

section generic
variable {U C : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable [Category* C] [Preadditive C] [HasCokernels C] {F : U ⥤ C}

omit [HasCokernels C] in
private lemma dark_iff (e : F ⟶ F) (d : Cut U) :
    (∀ x, Dark F d (e.app x)) ↔ ∀ x, inc F d x ≫ e.app x = 0 := by
  constructor
  · intro h x
    rw [inc, e.naturality]
    exact (h _).eq_of_le _ (sub_add_cancel ..).le
  · intro h x
    unfold Dark
    rw [← e.naturality]
    let a : x ⟶ x + d - d := eqToHom (add_sub_cancel_right ..).symm

    calc
      _ = F.map a ≫ inc F d _ ≫ e.app _ := by rw [inc, ← Category.assoc, ← F.map_comp]; congr 2
      _ = 0 := by rw [h, comp_zero]

private lemma descend_dark {ps qs} (r : Restr F ps qs) (e : End (QSlot F ps))
    (d : Cut U) (h : ∀ x, Dark (QSlot F ps) d (e.app x)) (x : U) :
    Dark (QSlot F qs) d ((descend r e).app x) := by
  unfold Dark
  rw [← cancel_epi ((res F _ _ r).app x), comp_zero, ← Category.assoc,
    ← NatTrans.comp_app, res_descend, NatTrans.comp_app, Category.assoc,
    ← (res F _ _ r).naturality, ← Category.assoc, (h x).eq, zero_comp]

end generic

variable {I : Type} [Finite I] [LinearOrder I]
variable {M A : Type*} [Category* M] [Category* A] [Preadditive M] [Abelian A] [LengthInf A]
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)} {Q : Obj M ⥤ A}
variable {i : I}
local notation "T" => Twist I (RefinedPole p) Seam
open Duration (piece)


/-- A unary event has the expected effect on the phase durations. -/
def Shaded (E : Events (Phase p) (TowerEnd X [expPin p i 1])) : Prop :=
  ∀ ⦃s⦄, MeasurableSet s → ∀ (d : Cut (Duration p)) (qs)
    (l : Live X [expPin p i 1] qs) (_ : Killed (QSlot X qs) (durationPin i d)),
    Shade (durationPin i (piece s d)) (durationPin i (piece sᶜ d))
      (TowerEnd.slot qs l (E s))

namespace Shaded

variable {E : Events (Phase p) (TowerEnd X [expPin p i 1])}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PhaseEvents.shaded
    {I : Type} [Finite I] [LinearOrder I] {M : Type*} [Category* M] [Preadditive M]
    {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}
    (A : PhaseEvents p X) (i : I) :
    Shaded (A.event i) := by
  intro s hs d qs l h
  constructor
  · exact (dark_iff ..).mpr (A.event_kill i hs d qs l h)
  · intro x
    have e : (TowerEnd.slot qs l (A.event i sᶜ)).app x =
        𝟙 _ - (TowerEnd.slot qs l (A.event i s)).app x := by
      rw [Events.compl _ hs, map_sub, map_one]
      rfl
    rw [← e]
    exact (dark_iff ..).mpr (A.event_kill i hs.compl d qs l h) x

lemma kill
    {I : Type} [Finite I] [LinearOrder I] {M : Type*} [Category* M] [Preadditive M]
    {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)} {i : I}
    {E : Events (Phase p) (TowerEnd X [expPin p i 1])}
    (H : Shaded E) {s} (hs : MeasurableSet s) (d : Cut (Duration p))
    (qs) (l : Live X [expPin p i 1] qs) (h : Killed (QSlot X qs) (durationPin i d))
    (x : Twist I (RefinedPole p) Seam) :
    inc (QSlot X qs) (durationPin i (piece s d)) x ≫ (TowerEnd.slot qs l (E s)).app x = 0 :=
  (dark_iff ..).mp (H hs d qs l h).left x

end Shaded

lemma live_duration
    {I : Type} [Finite I] [LinearOrder I] {M : Type*} [Category* M] [Preadditive M]
    {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)} {i : I}
    (d : Cut (Duration p)) :
    Live X [expPin p i 1] [durationPin i d] :=
  live_expPin X i d (QSlot.killed _ List.mem_cons_self)

lemma exists_duration
    {I : Type} [Finite I] [LinearOrder I] {M : Type*} [Category* M] [Preadditive M]
    {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)} {i : I}
    (qs) (l : Live X [expPin p i 1] qs) :
    ∃ d : Cut (Duration p), Killed (QSlot X qs) (durationPin i d) := by
  obtain ⟨k,hk⟩ := l _ List.mem_cons_self
  rw [← map_nsmul] at hk
  exact ⟨Duration.exp p _, hk⟩

lemma duration_ext {a b : TowerEnd X [expPin p i 1]}
    (h : ∀ d, TowerEnd.slot _ (live_duration d) a = TowerEnd.slot _ (live_duration d) b) : a = b := by
  apply TowerEnd.slot_ext
  intro qs l
  obtain ⟨d,hd⟩ := exists_duration qs l
  exact TowerEnd.slot_eq_of_res (live_duration d) (by simpa [Restr]) (h d)

namespace PhaseSetting

variable (S : PhaseSetting X Q)

include S in
lemma cart_piece (i : I) (qs) (hr : Regular X qs) (s : Set (Phase p)) (d e : Cut (Duration p)) :
    CartSq (QSlot X qs) (durationPin i (piece s d)) (durationPin i (piece sᶜ e)) :=
  S.cart i qs hr (Duration.piece_apart disjoint_compl_right d e)

include S

lemma shaded_eq (i : I) {E F : Events (Phase p) (TowerEnd X [expPin p i 1])}
    (H : Shaded E) (K : Shaded F)
    {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s =ᵐ[volume] t) :
    E s = F t := by
  apply duration_ext
  intro d
  have hk : Killed (QSlot X [durationPin i d]) (durationPin i d) := QSlot.killed _ List.mem_cons_self
  have hc := S.cart_piece i _ (S.regular_duration i d) s d d
  have hf := K ht d _ (live_duration d) hk
  have h' : sᶜ =ᵐ[volume] tᶜ := h.mono (fun _ h => propext (not_congr h.to_iff))
  rw [← Duration.piece_congr hs ht h, ← Duration.piece_congr hs.compl ht.compl h'] at hf
  exact (H hs d _ (live_duration d) hk).eq hf hc hc


private lemma exists_op (i : I) {s : Set (Phase p)} (hs : MeasurableSet s) :
    ∃ a : TowerEnd X [expPin p i 1], ∀ (d : Cut (Duration p)) (qs)
      (l : Live X [expPin p i 1] qs) (_ : Killed (QSlot X qs) (durationPin i d)),
      Shade (durationPin i (piece s d)) (durationPin i (piece sᶜ d)) (TowerEnd.slot qs l a) := by
  have hex (d : Cut (Duration p)) :
      ∃ e : End (QSlot X [durationPin i d]),
        Shade (durationPin i (piece s d)) (durationPin i (piece sᶜ d)) e := by
    apply (S.cart_piece i _ (S.regular_duration i d) s d d).exists_shade
    rw [← map_add, Duration.piece_add_compl hs d]
    exact QSlot.killed _ List.mem_cons_self
  choose e he using hex
  have hmono (d d') (h : d ≤ d') : Restr X [durationPin i d'] [durationPin i d] := by
    simpa [Restr] using (QSlot.killed X (List.mem_cons_self (a := durationPin i d) (l := []))).mono
      ((durationPin i).monotone' h)
  have hco (k : ℕ) : ∃ d, Restr X [durationPin i d] (level [expPin p i 1] k) := by
    rw [level_singleton, ← map_nsmul]
    exact ⟨Duration.exp p (k • 1), Restr.refl X _⟩
  obtain ⟨a,ha⟩ := TowerEnd.exists_cofinal _ hmono hco e (by
    intro d d' h
    rw [descend_eq_iff]
    exact ((he d').natural (he d)
      (S.cart_piece i _ (S.regular_duration i d) s _ _)
      (S.cart_piece i _ (S.regular_duration i d) s _ _) _).symm)
  refine ⟨a,fun d qs l h => ?_⟩
  have r : Restr X [durationPin i d] qs := by simpa [Restr]
  rw [ha qs l d r]
  constructor
  · exact descend_dark r (e d) _ (he d).left
  · intro x
    have := descend_dark r (1 - e d) _ (he d).flip.left x
    rw [map_sub, map_one] at this
    exact this

lemma exists_event (i : I) :
    ∃ E : Events (Phase p) (TowerEnd X [expPin p i 1]), Shaded E := by
  choose a ha using fun (s) (hs : MeasurableSet s) => S.exists_op i hs
  have he (s) (hs : MeasurableSet s) (d : Cut (Duration p)) :=
    ha s hs d _ (live_duration d) (QSlot.killed _ List.mem_cons_self)
  refine ⟨Events.ofMeasurable a ?_ ?_ ?_, fun s hs => ?_⟩
  · apply duration_ext
    intro d
    have h := he _ MeasurableSet.univ d
    rw [Set.compl_univ, Duration.piece_empty, _root_.map_zero] at h
    exact h.of_zero_right
  · intro s hs
    apply duration_ext
    intro d
    have h := he _ hs.compl d
    have hc := S.cart_piece i _ (S.regular_duration i d) sᶜ d d
    rw [compl_compl] at h hc
    exact h.eq (he _ hs d).flip hc hc

  · intro s t hs ht
    apply duration_ext
    intro d
    have hc := S.cart_piece i _ (S.regular_duration i d) (s ∩ t) d d
    refine (he _ (hs.inter ht) d).eq ?_ hc hc
    refine (he _ ht d).comp (he _ hs d) (r := durationPin i (piece sᶜ (piece t d))) ?_ ?_ ?_ ?_
    · rw [← map_add, Duration.piece_inter hs ht, Duration.piece_add_compl hs]
    · apply S.cart i _ (S.regular_duration i d)
      exact Duration.piece_apart disjoint_compl_left _ _
    · exact (durationPin i).monotone' (Duration.piece_mono ht.compl (hs.inter ht).compl
        (Set.compl_subset_compl.mpr Set.inter_subset_right) _)
    · exact (durationPin i).monotone' (Duration.piece_mono hs.compl (hs.inter ht).compl
        (Set.compl_subset_compl.mpr Set.inter_subset_left) _)
  · simp only [Events.ofMeasurable_apply _ _ _ _ hs]
    exact ha _ hs

def event (i : I) : Events (Phase p) (TowerEnd X [expPin p i 1]) :=
  (S.exists_event i).choose

lemma shaded (i : I) : Shaded (S.event i) := (S.exists_event i).choose_spec

end PhaseSetting
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
