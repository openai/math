module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Valuation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.EventsDefs
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Interface to exact phase actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open CategoryTheory Limits MeasureTheory Filter
open SharedCat SharedCat.QSlot P2 Common.Hodge
open scoped Cut

variable {C S : Type*} [Category* C] [Preadditive C] [HasCokernels C]

namespace SharedCat.TowerEnd

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] {F : T ⥤ C}

/-- At every level this operator is a homogeneous unit times the shift by `d`. -/
def Duration {ps : List (Cut T)} (a : TowerEnd F ps) (d : Cut T) : Prop :=
  ∀ k : ℕ, ∃ f : Sat (QSlot F (level ps k)) (QSlot F (level ps k)) (-d.val),
    IsIso f.asNat ∧ (f.relax (neg_nonpos.mpr d.2)).nat = atLevel k a

end SharedCat.TowerEnd

namespace P3

variable {I J K : Type} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]
variable (p : Nat.Primes) (n : ℕ)

namespace PhaseActions

def order (J : Type) [Finite J] : List J :=
  letI := Fintype.ofFinite J
  Finset.univ.toList


@[simp] theorem mem_order [Finite J] (j : J) : j ∈ order J := by simp [order]

theorem nodup_order [Finite J] : (order J).Nodup := by unfold order; exact Finset.nodup_toList _

/-- Cuts for the joint tower along an injection of axes. -/
def axes [Finite J] (a : J ↪ I) : List (Cut (Twist I (RefinedPole p) S)) :=
  (order J).map fun j => expPin p (a j) 1

theorem mem_axes [Finite J] {a : J ↪ I} {d : Cut (Twist I (RefinedPole p) S)} :
    d ∈ axes p a ↔ ∃ j, expPin p (a j) 1 = d := by
  simp [axes]

theorem single_subset_axes [Finite J] (a : J ↪ I) (j : J) :
    [expPin (S := S) p (a j) 1] ⊆ axes p a := by
  simp [mem_axes]

theorem axes_subset [Finite J] [Finite K] (a : J ↪ I) (b : K ↪ J) :
    axes (S := S) p (b.trans a) ⊆ axes p a := by
  intro d h
  obtain ⟨k, rfl⟩ := (mem_axes p).mp h
  exact (mem_axes p).mpr ⟨b k, rfl⟩

end PhaseActions


open PhaseActions

/-- Unary and joint Boolean phase projections on a scalar sheaf. -/
structure PhaseEvents (X : Twist I (RefinedPole p) S ⥤ C) where
  event (i : I) : Events (Phase p) (TowerEnd X [expPin p i 1])
  joint {J : Type} [Finite J] (a : J ↪ I) : Events (J → Phase p) (TowerEnd X (axes p a))
  event_ae (i : I) {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s =ᵐ[volume] t) :
    event i s = event i t
  event_kill (i : I) {s} (hs : MeasurableSet s) (d : Cut (Duration p)) (qs)
      (l : Live X [expPin p i 1] qs) (h : Killed (QSlot X qs) (durationPin i d)) (D) :
    inc (QSlot X qs) (durationPin i ⟨Duration.cut s d.val, _root_.map_nonneg _ d.2⟩) D ≫
      (TowerEnd.slot qs l (event i s)).app D = 0
  joint_ae {J : Type} [Fintype J] (a : J ↪ I) {s t}
      (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s =ᵐ[volume] t) :
    joint a s = joint a t

  joint_event {J : Type} [Finite J] (a : J ↪ I) (j : J) {s} (hs : MeasurableSet s) :
    joint a ((fun f => f j) ⁻¹' s) =
      TowerEnd.widen (single_subset_axes p a j) (event (a j) s)
  joint_sub {J K : Type} [Finite J] [Finite K] (a : J ↪ I) (b : K ↪ J) {s}
      (hs : MeasurableSet s) :
    joint a ((fun f => f ∘ b) ⁻¹' s) =
      TowerEnd.widen (axes_subset p a b) (joint (b.trans a) s)

/-- Joint phase events and actions by normalized Witt scalars. -/
structure PhaseActions (p : Nat.Primes) (n : ℕ) (X : Twist I (RefinedPole p) S ⥤ C)
    extends PhaseEvents p X where
  act (i : I) : SimpleFunc (Phase p) (WInt p n) →+* TowerEnd X [expPin p i 1]
  act_on (i : I) {s} (_ : MeasurableSet s) {b b' : SimpleFunc (Phase p) (WInt p n)}
      (h : ∀ᵐ q, q ∈ s → b q = b' q) :
    act i b * event i s = act i b' * event i s
  duration (i : I) (b : SimpleFunc (Phase p) (TiltInt p)) (hb : ∀ᵐ q, b q ≠ 0) :
    (act i (b.map (WInt.teich p n))).Duration (durationPin i (Duration.valuationCut b))

  act_comm (i i' : I) (b b') : (act i b).Comm (act i' b')
  joint_act_comm {J : Type} [Finite J] (a : J ↪ I) (i : I) (s b) :
    (joint a s).Comm (act i b)

variable {p n} {X : Twist I (RefinedPole p) S ⥤ C}

namespace PhaseActions

variable (A : PhaseActions p n X)

theorem act_ae (i : I) {b b' : SimpleFunc (Phase p) (WInt p n)} (h : b =ᵐ[volume] b') :
    A.act i b = A.act i b' := by
  simpa using A.act_on i MeasurableSet.univ (b := b) (b' := b') (h.mono fun _ h _ => h)

theorem act_indicator (i : I) {s : Set (Phase p)} (hs : MeasurableSet s) :
    A.act i ((1 : SimpleFunc (Phase p) (WInt p n)).restrict s) = A.event i s := by
  let b := (1 : SimpleFunc (Phase p) (WInt p n)).restrict s
  calc
    _ = A.act i b * (A.event i s + A.event i sᶜ) := by rw [Events.compl _ hs]; simp [b]
    _ = _ := by
      rw [mul_add, A.act_on i hs (b' := 1), A.act_on i hs.compl (b' := 0)]
      · simp
      · exact Eventually.of_forall fun q h => by simp [b, SimpleFunc.restrict_apply _ hs, show q ∉ s from h]
      · exact Eventually.of_forall fun q h => by simp [b, SimpleFunc.restrict_apply _ hs, h]


theorem event_act_comm (i i' : I) (s b) : (A.event i s).Comm (A.act i' b) := by
  by_cases hs : MeasurableSet s
  · rw [← A.act_indicator i hs]
    exact A.act_comm _ _ _ _
  · rw [Events.not_measurable _ hs]
    intro qs l l'
    simp

theorem duration_z (i : I) :
    (A.act i (SimpleFunc.const _ (WInt.z p n))).Duration (expPin p i 1) := by
  have hne : pFlat p ≠ 0 := fun h =>
    (by simpa [h] using v_pFlat p)
  simpa only [durationPin_valuationCut_pFlat] using!
    A.duration i (SimpleFunc.const _ (pFlat p)) (Eventually.of_forall fun _ => hne)

def scalar (i : I) : AInf p →+* TowerEnd X [expPin p i 1] :=
  (A.act i).comp (algebraMap _ _)

theorem scalar_eq (i : I) (x : AInf p) :
    A.scalar i x = A.act i (SimpleFunc.const _ (WInt.map p n x)) := rfl

end PhaseActions


namespace PhaseEvents

variable (E : PhaseEvents p X) {i j : I}

def pairIndices (h : i ≠ j) : Fin 2 ↪ I where
  toFun := ![i, j]
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [h, Ne.symm h]

theorem axes_pair_subset (p : Nat.Primes) (h : i ≠ j) :
    axes (S := S) p (pairIndices h) ⊆ [expPin p i 1, expPin p j 1] := by
  intro d hd
  obtain ⟨k, rfl⟩ := (mem_axes p).mp hd
  fin_cases k <;> simp [pairIndices]

/-- Joint system of two axes. -/
def pair (h : i ≠ j) : Events (Phase p × Phase p) (TowerEnd X [expPin p i 1, expPin p j 1]) :=
  ((E.joint (pairIndices h)).push (fun f => (f 0, f 1)) (by fun_prop)).map
    (TowerEnd.widen (axes_pair_subset p h))

theorem pair_eq (h : i ≠ j) {s} (hs : MeasurableSet s) :
    E.pair h s = TowerEnd.widen (axes_pair_subset p h)
      (E.joint (pairIndices h) ((fun f => (f 0, f 1)) ⁻¹' s)) := by
  simp [pair, Events.push_apply _ _ _ hs]


theorem pair_ae (h : i ≠ j) {s t : Set (Phase p × Phase p)} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (he : s =ᵐ[volume] t) : E.pair h s = E.pair h t := by
  rw [pair_eq _ _ hs, pair_eq _ _ ht]
  congr 1
  have mp : MeasurePreserving (fun f : Fin 2 → Phase p => (f 0, f 1)) volume volume :=
    volume_preserving_piFinTwo (fun _ => Phase p)
  exact E.joint_ae _ (hs.preimage mp.measurable) (ht.preimage mp.measurable)
    (mp.quasiMeasurePreserving.ae he)

theorem pair_fst (h : i ≠ j) {s} (hs : MeasurableSet s) :
    E.pair h (Prod.fst ⁻¹' s) = TowerEnd.widen (by simp) (E.event i s) := by
  rw [pair_eq _ _ (hs.preimage measurable_fst), ← Set.preimage_comp]
  simp only [Function.comp_def]
  rw [E.joint_event _ 0 hs]
  rfl

theorem pair_snd (h : i ≠ j) {s} (hs : MeasurableSet s) :
    E.pair h (Prod.snd ⁻¹' s) = TowerEnd.widen (by simp) (E.event j s) := by
  rw [pair_eq _ _ (hs.preimage measurable_snd), ← Set.preimage_comp]
  simp only [Function.comp_def]
  rw [E.joint_event _ 1 hs]
  rfl


theorem pair_subset_axes [Finite J] (p : Nat.Primes) (a : J ↪ I) (r t : J) :
    [expPin p (a r) 1, expPin p (a t) 1] ⊆ axes (S := S) p a := by
  intro d hd
  rw [mem_axes]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact ⟨r, rfl⟩
  · exact ⟨t, rfl⟩

theorem joint_sub_eq [Finite J] [Finite K] (a : J ↪ I) (b : K ↪ J) {c : K ↪ I}
    (e : b.trans a = c) {s} (hs : MeasurableSet s) :
    E.joint a ((fun f => f ∘ b) ⁻¹' s) =
      TowerEnd.widen (by rw [← e]; exact axes_subset p a b) (E.joint c s) := by
  subst c
  exact E.joint_sub a b hs

theorem joint_pair [Finite J] (a : J ↪ I) {r t : J} (h : r ≠ t) {s} (hs : MeasurableSet s) :
    E.joint a ((fun f => (f r, f t)) ⁻¹' s) =
      TowerEnd.widen (pair_subset_axes p a r t) (E.pair (a.injective.ne h) s) := by
  rw [pair_eq _ _ hs]
  have e : (pairIndices h).trans a = pairIndices (a.injective.ne h) := by
    ext x
    fin_cases x <;> rfl
  have m : Measurable (fun f : Fin 2 → Phase p => (f 0, f 1)) := by fun_prop
  exact E.joint_sub_eq a _ e (hs.preimage m)


theorem joint_comm [Finite J] [Finite K] (a : J ↪ I) (b : K ↪ I) (s t) :
    (E.joint a s).Comm (E.joint b t) := by
  intro qs la lb
  by_cases hs : MeasurableSet s
  swap
  · rw [Events.not_measurable _ hs, _root_.map_zero]
    simp
  by_cases ht : MeasurableSet t
  swap
  · rw [Events.not_measurable _ ht, _root_.map_zero]
    simp
  let U := Set.range a ∪ Set.range b
  have : Finite U := ((Set.finite_range a).union (Set.finite_range b)).to_subtype
  let c : U ↪ I := Function.Embedding.subtype _
  let a' : J ↪ U := a.codRestrict U fun j => Or.inl ⟨_, rfl⟩
  let b' : K ↪ U := b.codRestrict U fun k => Or.inr ⟨_, rfl⟩
  have lc : Live X (axes p c) qs := by
    intro d hd
    obtain ⟨⟨i, hi⟩, rfl⟩ := (mem_axes p).mp hd
    rcases hi with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · exact la _ ((mem_axes p).mpr ⟨j,rfl⟩)
    · exact lb _ ((mem_axes p).mpr ⟨k,rfl⟩)
  have e := (E.joint c).commute ((fun f => f ∘ a') ⁻¹' s) ((fun f => f ∘ b') ⁻¹' t)
  rw [E.joint_sub c a' hs, E.joint_sub c b' ht] at e
  exact e.map (TowerEnd.slot qs lc)


theorem event_slot_one (i : I) {s} (hs : MeasurableSet s) {d : Cut (Duration p)}
    (hd : d.val.Supported s) (qs) (l : Live X [expPin p i 1] qs)
    (h : Killed (QSlot X qs) (durationPin i d)) :
    TowerEnd.slot qs l (E.event i s) = 1 := by
  have ec : Duration.cut sᶜ d.val = 0 := by
    rw [← (Duration.supported_iff hs).mp hd]
    simp [← Duration.cut_inter hs.compl hs]
  have eq : TowerEnd.slot qs l (E.event i sᶜ) = 0 := by
    apply NatTrans.ext; funext D
    have e := E.event_kill i hs.compl d qs l h D
    have ep : (durationPin (S := S) i ⟨Duration.cut sᶜ d.val, _root_.map_nonneg _ d.2⟩) = 0 :=
      (congrArg (durationPin i) (Subtype.ext ec : _ = (0:Cut (Duration p)))).trans (_root_.map_zero _)
    rw [ep] at e
    have : IsIso (inc (QSlot X qs) 0 D) :=
      inferInstanceAs (IsIso ((QSlot X qs).map (eqToHom (sub_zero D))))
    rw [← cancel_epi (inc _ 0 _)]
    exact e.trans (comp_zero ..).symm
  rw [Events.compl _ hs, map_sub, map_one] at eq
  exact (sub_eq_zero.mp eq).symm


end PhaseEvents

theorem PhaseActions.pair_act_comm (A : PhaseActions p n X) {i j : I} (h : i ≠ j) (z : I) (s b) :
    (A.pair h s).Comm (A.act z b) := by
  intro qs l l'
  by_cases hs : MeasurableSet s
  swap
  · rw [Events.not_measurable _ hs]
    simp
  rw [PhaseEvents.pair_eq _ _ hs]
  exact A.joint_act_comm _ _ _ _ qs (l.subset (PhaseEvents.axes_pair_subset p h)) l'

theorem live_expPin (X : Twist I (RefinedPole p) S ⥤ C) (i : I) {qs} (d : Cut (Duration p))
    (h : Killed (QSlot X qs) (durationPin i d)) :
    Live X [expPin p i 1] qs := by
  obtain ⟨k, hk⟩ := exists_durationPin_le_expPin_nat (S := S) i d
  apply Live.single
  refine ⟨k, h.mono ?_⟩
  simpa [← map_nsmul] using hk

end P3
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
