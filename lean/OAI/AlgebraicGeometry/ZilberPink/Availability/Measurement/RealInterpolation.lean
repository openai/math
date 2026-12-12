module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.Activity

/-!
# Real blend and box coherence
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ ℝ} {a : ★ Arena} {c : ℕ}

namespace OrientationData
variable (e : OrientationData k β a c)
variable {I J : Type} [DecidableEq I] [Fintype I] [FrameIx I]
  [DecidableEq J] [Fintype J] [FrameIx J]
variable {P Q : ℕ} {F G : ModuleFlag (★ℂ) I} {F' G' : ModuleFlag (★ℂ) J}

def blend (P : ℕ) (F G : ModuleFlag (★ℂ) I) :=
  e.branch P F G ⊔ conj (e.branch P F G)

lemma duo (P : ℕ) : Duo (e.lo P) (e.edge P) (conj (e.edge P)) := by
  have h : -(P:ℤ) ≤ P := by omega
  rw [Duo,edge,GridSystem.lo,e.conj_node, ← e.node_inf]
  congr 1; ext <;> simp [h]

lemma stage (P : ℕ) : e.edge P ⊔ conj (e.edge P) = e.hi P := by
  have h : -(P:ℤ) ≤ P := by omega
  rw [edge,e.conj_node,← e.node_sup, GridSystem.hi]
  congr 1; ext <;> simp [h]

lemma conj_lo (P) : conj (e.lo P) = e.lo P := by simp [GridSystem.lo,south]

lemma conj_hi (P) : conj (e.hi P) = e.hi P := by simp [GridSystem.hi,north]

omit [DecidableEq I] in
lemma conj_mem {H : e.Orb Unit} {x : e.Orb I}
    (h : x ∈ Set.Icc (padSections I (e.lo P)) (padSections I H)) :
    conj x ∈ Set.Icc (padSections I (e.lo P)) (padSections I (conj H)) :=
  ⟨by simpa only [conj_tutti,e.conj_lo] using conj_mono h.1, by simpa using conj_mono h.2⟩

lemma branch_box (h : Fits P F) (t : Fits P G) :
    e.branch P F G ∈ e.box P I :=
  ⟨(e.branch_mem h t).1, (e.branch_mem h t).2.trans (tutti_mono _ (e.edge_le _))⟩

lemma blend_box (h : Fits P F) (t : Fits P G) :
    e.blend P F G ∈ e.box P I := by
  have a := e.branch_box h t
  have b := e.conj_mem a
  rw [e.conj_hi] at b
  exact ⟨a.1.trans le_sup_left, sup_le a.2 b.2⟩

lemma ht_blend (h : Fits P F) (t : Fits P G) :
    tally (e.blend P F G) = 2 * (e.eta β * FlagInterpolation.ht F + (1-e.eta β)*FlagInterpolation.ht G) := by
  have d : Duo (padSections I (e.lo P)) (padSections I (e.edge P)) (padSections I (conj (e.edge P))) :=
    by rw [Duo,← tutti_inf,(e.duo P).eq]
  have w := e.branch_mem h t
  rw [blend, (d.sub w (e.conj_mem w)).cost,ht_conj,e.ht_branch h t,
    ht_tutti,e.ht_lo,Nat.card_eq_fintype_card]
  ring

/-- Compare in one direction; height gives equality. -/
lemma blend_coherent (h : Fits P F) (t : Fits P G) (l : P ≤ Q) :
    e.blend Q F G = e.blend P F G := by
  have w := e.branch_anti (good_of_fits h) (good_of_fits t) l
  apply eq_of_ht_le
  · exact sup_le_sup w (conj_mono w)
  · rw [e.ht_blend h t,e.ht_blend (h.mono l) (t.mono l)]

omit [BandRules M] [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
 [FrameIx I] [FrameIx J] in
lemma real_matrix (f : Matrix J I (★ℝ)) : (f.map cxMap).map star = f.map cxMap := by
  ext i j
  exact ComplexAPI.star_real _

lemma blend_maps (P) (h : F.Good) (t : G.Good) (h' : F'.Good) (t' : G'.Good)
    {f : Matrix J I (★ℂ)} (r : f.map star = f)
    (a : MaxEntry (Subpower k) f)
    (w : FlagInterpolation.Maps F F' f) (z : FlagInterpolation.Maps G G' f) :
    Maps f (e.blend P F G) (e.blend P F' G') :=
  have b := (e.bright_maps P h h' a w).sup (e.dimmed_maps P t t' a z)
  b.sup (by rw [← r]; exact b.conjugate)

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
