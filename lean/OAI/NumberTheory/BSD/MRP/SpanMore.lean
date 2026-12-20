module

public import OAI.NumberTheory.BSD.MRP.Span
public import OAI.NumberTheory.BSD.C05.Sep.StageFlag

/-!
# More on grading via spans

Lift layer cuts back into the filtration, functoriality under
intertwining maps, and calculations on lengths and distances.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.MRP.SpanFil

variable {C : Stage} {X : C.Obj} {R : Type}
section lift
variable [C.Full] [LinearOrder R] (s : SpanFil X R)

/-- Lift a layer cut back into X between prior and bound. -/
def lift (r : R) (U : (s.layer r).Cut) : X.Cut :=
  s.prior r ⊔ (s.incl r).map ((s.proj r).comap U)

lemma prior_le_lift (r : R) (U) : s.prior r ≤ s.lift r U :=
  le_sup_left

lemma lift_le_bound (r : R) (U) : s.lift r U ≤ s.bound r :=
  sup_le_sup le_rfl ((s.incl r).map_mono (show _ ≤ ⊤ from le_top))

lemma lift_top (r : R) : s.lift r ⊤ = s.bound r := by
  rw [lift, Hom.comap_top, Hom.map_top]
  rfl

lemma lift_mono (r : R) : Monotone (s.lift r) :=
  fun _ _ h => sup_le_sup le_rfl ((s.incl r).map_mono ((s.proj r).comap_mono h))


namespace Valid
variable {s} (h : s.Valid)
include h

lemma lift_gradeCut (r : R) (U) :
    s.lift r (s.gradeCut r U) = s.bound r ⊓ (s.prior r ⊔ U) := by
  rw [lift, h.comap_gradeCut, Hom.map_comap, bound,
    sup_inf_assoc_of_le _ le_sup_left, sup_comm U]

variable [Finite R]

lemma gradeCut_lift (r : R) (U) :
    s.gradeCut r (s.lift r U) = U := by
  rw [gradeCut, sup_eq_left.mpr (s.prior_le_lift ..),
    lift, Hom.comap_sup_map, h.comap_prior, ← Hom.comap_bot,
    sup_eq_right.mpr ((s.proj r).comap_mono bot_le),
    Hom.map_comap_of_surjective (h.surj _)]

lemma lift_inf (r : R) (U V) :
    s.lift r (U ⊓ V) = s.lift r U ⊓ s.lift r V := by
  refine le_antisymm (le_inf (s.lift_mono _ inf_le_left) (s.lift_mono _ inf_le_right)) ?_
  calc
    _ ≤ s.lift r (s.gradeCut r (s.lift r U ⊓ s.lift r V)) := by
      rw [h.lift_gradeCut]
      exact le_inf (inf_le_left.trans (s.lift_le_bound ..)) le_sup_right
    _ ≤ _ := s.lift_mono _ (le_inf
      ((s.gradeCut_mono _ inf_le_left).trans (h.gradeCut_lift ..).le)
      ((s.gradeCut_mono _ inf_le_right).trans (h.gradeCut_lift ..).le))


lemma gap_lift (r : R) (U) :
    gap (s.lift r U) (s.prior r) = len U := by
  rw [gap_of_ge (s.prior_le_lift ..), lift, sup_comm, ← gap_eq_sup, Hom.gap_map,
    h.comap_prior, ← Hom.comap_bot, ← Hom.gap_map,
    Hom.map_comap_of_surjective (h.surj _)]
  rw [gap_of_ge bot_le, Cut.len_bot, sub_zero]

end Valid
end lift

section Intertwines
variable {Y : C.Obj}

/-- A map on the ambient objects, compatible maps on layers, and existence
of the corresponding maps of presentations (commuting squares). -/
def Intertwines (s : SpanFil X R) (t : SpanFil Y R)
    (f : X ⟶ₒ Y) (g : ∀ r, s.layer r ⟶ₒ t.layer r) : Prop :=
  ∀ r, ∃ p : s.pre r ⟶ₒ t.pre r,
    (t.incl r).comp p = f.comp (s.incl r) ∧
    (t.proj r).comp p = (g r).comp (s.proj r)

namespace Intertwines
variable {s : SpanFil X R} {t : SpanFil Y R}
  {f : X ⟶ₒ Y} {g : ∀ r, s.layer r ⟶ₒ t.layer r} (h : s.Intertwines t f g)
include h

lemma map_range (r : R) :
    f.map (s.incl r).range ≤ (t.incl r).range := by
  obtain ⟨_, h1, _⟩ := h r
  rw [← Hom.map_top, ← Hom.comp_map, ← h1, Hom.comp_map]
  exact (t.incl r).map_mono le_top


variable [C.Full] [Preorder R]

lemma map_prior (r : R) :
    f.map (s.prior r) ≤ t.prior r := by
  simp only [prior, Hom.map_iSup]
  exact iSup_mono fun i => iSup_mono fun _ => h.map_range i

lemma map_bound (r : R) :
    f.map (s.bound r) ≤ t.bound r := by
  rw [bound, bound, Hom.map_sup]
  exact sup_le_sup (h.map_prior _) (h.map_range _)

lemma map_gradeCut_le (r : R) {U V} (hu : f.map U ≤ V) :
    (g r).map (s.gradeCut r U) ≤ t.gradeCut r V := by
  obtain ⟨_, h1, h2⟩ := h r
  rw [gradeCut, gradeCut, ← Hom.comp_map, ← h2, Hom.comp_map]
  apply (t.proj r).map_mono
  rw [← (t.incl r).gc, ← Hom.comp_map, h1, Hom.comp_map,
    Hom.map_comap]
  refine (f.map_mono inf_le_right).trans ?_
  rw [Hom.map_sup]
  exact sup_le_sup hu (h.map_prior _)

end Intertwines
end Intertwines

/-! ## Metric calculations -/

namespace Valid

variable [C.Full] [LinearOrder R] {s : SpanFil X R} (h : s.Valid)
include h

lemma push_gradeAll [Finite R] (F : X.Flt) :
    pushF s.gradeAll F = Flt.pi (fun r => s.gradeFlag r F) := by
  apply cut_ext
  intro t
  rw [pushF, h.grade_gradeAll.toPush.cut_push, Flt.cut_pi]
  simp_rw [h.cut_gradeFlag]
  rfl

variable [Fintype R]


lemma sum_len_gradeCut (U) :
    ∑ r, len (s.gradeCut r U) = len U := by
  rw [← finsum_eq_sum_of_fintype, h.finsum_len_gradeCut]

lemma sum_len_gradeFlag (F : X.Flt) :
    ∑ r, len (s.gradeFlag r F) = len F := by
  rw [← Flt.len_pi, ← h.push_gradeAll, pushF,
    h.grade_gradeAll.len_push, one_mul]

lemma sum_size_sq_gradeFlag (F : X.Flt) :
    ∑ r, size (s.gradeFlag r F) ^ 2 = size F ^ 2 := by
  rw [← Flt.size_sq_pi, ← h.push_gradeAll, pushF,
    h.grade_gradeAll.size_push_sq, one_mul]

lemma sum_pair_gradeFlag (F G : X.Flt) :
    pair F G ≤ ∑ r, pair (s.gradeFlag r F) (s.gradeFlag r G) := by
  rw [← Flt.pair_pi, ← h.push_gradeAll, ← h.push_gradeAll, ← one_mul (pair F G)]
  exact h.grade_gradeAll.le_pair_push (Y := (C.pi s.layer).Flt) F G

lemma sum_dist_sq_gradeFlag (F G : X.Flt) :
    ∑ r, dist (s.gradeFlag r F) (s.gradeFlag r G) ^ 2 ≤ dist F G ^ 2 := by
  rw [← Flt.dist_sq_pi, ← h.push_gradeAll, ← h.push_gradeAll, ← one_mul (dist F G ^ 2)]
  exact h.grade_gradeAll.toPush.dist_push_sq_le (Y := (C.pi s.layer).Flt) F G

end Valid
end OAI.NumberTheory.BSD.MRP.SpanFil
