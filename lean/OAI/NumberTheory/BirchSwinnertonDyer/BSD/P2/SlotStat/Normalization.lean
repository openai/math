module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Cover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Roster


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat

open BSD.SharedCat Filter Finset Twist
open scoped Classical

variable {I P S : Type*} [Fintype I]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
  [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
variable {b : SlotStat (Twist I P S)} {s t v : Finset I} {q k : ℤ} {c : ℝ}
variable {Ω : Set (Twist I P S)} {D E : Twist I P S} {i j : I}
variable {ps qs : List (Cut (Twist I P S))} {A : Cut (Twist I P S)}

local notation "T" => Twist I P S

-- Uniform blocks of assumptions in this proof.

/-- Persistent invariant: inventory and normalization. -/
structure Marked (K : b.Rig) (s : Finset I) (ps : List (Cut T)) (c : ℝ) : Prop
    extends Normal b Set.univ s ps 0 c where
  roster : Roster K ps sᶜ

variable {K : b.Rig}

lemma Roster.stage (h : Roster K ps sᶜ) :
    Stage K.toKit Set.univ s ps 0 := by
  have tk {t : Finset I} (ht : t ⊆ s) : Ticket K.key ps t sᶜ :=
    h.ticket (disjoint_left.mpr fun _ hi hi' => (mem_compl.mp hi') (ht hi))
  refine ⟨.univ, fun ht _ hr => ?_, fun ht _ hr => ?_⟩
  · simpa using K.low (tk ht) hr
  · exact (K.high (tk ht) hr).mono (by rw [← card_add_card_compl s]; omega)

lemma Kit.mixed_cons (L : b.Kit) (x : I → P) :
    mixed s x (b.signed q (A :: ps)) D =
      mixed s x (b.signed q ps) D - mixed s x (b.signed q ps) (D - A) := by
  induction s using Finset.induction_on generalizing D with
  | empty => exact L.signed_cons ..
  | @insert i s hi ih =>
    rw [mixed_insert hi,mixed_insert hi,mixed_insert hi,ih,ih,
      sub_right_comm D]
    abel

namespace Marked

theorem initial (K : b.Rig) : ∃ c, Marked K univ [] c := by
  have h : Roster K [] univᶜ := by simpa using Roster.nil K
  obtain ⟨c,hc⟩ := h.stage.initial
  exact ⟨c,hc,h⟩

variable (h : Marked K s ps c)
include h

lemma canvas : Canvas K.toKit Set.univ s ps 0 c :=
  ⟨h.roster.stage,h.toNormal⟩

lemma exterior (hn : D.seam.NullOn s) :
    b.euler ps D = c * volume s D := by
  simpa using h.canvas.null trivial hn

lemma perm (hp : ps.Perm qs) : Marked K s qs c where
  roster := h.roster.perm hp
  nonneg := h.nonneg
  normalized _ hu := (K.toKit.signed_perm hp.symm).trans (h.normalized trivial hu)

/-- Root. Vertex cover difference in the root vertex. -/
lemma root (hi : i ∈ s) (p : Cut P) :
    Marked K (s.erase i) (unaryCut i p :: ps) (c * mass p.val) where
  roster := by rw [compl_erase]; exact h.roster.root (by simpa) p
  nonneg := mul_nonneg h.nonneg (map_nonneg _ p.2)
  normalized {D} _ hu := by
    have he := h.canvas.cover (Set.mem_univ D) (singleton_subset_iff.mpr hi)
      (by rw [sdiff_singleton_eq_erase]; exact hu.null) (fun _ => p.val)
    rw [sdiff_singleton_eq_erase, hu.volume, mul_one, prod_singleton,
      mixed_erase (mem_singleton_self _), erase_singleton,mixed_empty] at he
    exact (K.toKit.signed_cons ..).trans he

/-- Adding a child. Read the normalization by filling all remaining
exterior axes; commute the fillings to before the edge cut. With
just i left, the change in its width reads the mass. -/
theorem leaf (hi : i ∈ s) (hj : j ∉ s) (r : Cut S)
    (hk : K.key [seamCut i j r] i {j}) :
    Marked K (s.erase i) (seamCut i j r :: ps) (c * mass r.val) := by
  have hr : Roster K (seamCut i j r :: ps) (s.erase i)ᶜ := by
    rw [compl_erase]
    exact h.roster.leaf (by simpa) (by simpa) hk
  refine ⟨⟨mul_nonneg h.nonneg (map_nonneg _ r.2),?_⟩,hr⟩
  intro D _ hu
  obtain ⟨p,-,hp⟩ := K.toKit.exists_pin 0 zero_le_one
  have old (E : T) :
      mixed (s.erase i) (fun _ => p.val) (b.signed 0 ps) E = c * E.width i := by
    have e : s \ s.erase i = {i} := by ext; simp; grind
    rw [h.canvas.cover trivial (erase_subset ..) (by simp [e]),e]
    simp [volume,hp]
  rw [hr.stage.fill trivial hu.null (fun _ => p.val) (fun _ _ => hp),
    hu.volume,mul_one,K.toKit.mixed_cons,old,old]
  simp [ne_of_mem_of_not_mem hi hj]
  ring

end Marked

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat
