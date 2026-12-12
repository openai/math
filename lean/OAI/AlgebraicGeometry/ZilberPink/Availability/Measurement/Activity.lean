module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.Orientation

/-!
# Split between active and dormant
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

lemma ht_tame {g : GL I (★ℂ)} (b : Both (Subpower k) g) (x : e.Orb I) :
    tally (act g x) = tally x := by
  have tame : FitsFrame k 0 g := ⟨b.val,b.back⟩
  have y := ht_act g (padSections I (e.lo 0))
  rw [fixes_tutti tame] at y
  rw [ht_act]
  linarith only [y]

lemma ht_row (P) (h : F.Good) :
    tally (e.row P F) = FlagInterpolation.ht F - Fintype.card I * (P : ★ℝ) := by
  obtain ⟨d,g,s,b,w⟩ := e.picture P h
  rw [w,e.ht_tame b,ht_stack,s.ht]
  simp [Finset.sum_add_distrib,sub_eq_add_neg]

def bright (P : ℕ) (F : ModuleFlag (★ℂ) I) :=
  active (pulse k β) (padSections I (e.lo P)) (e.row P F)

def dimmed (P : ℕ) (G : ModuleFlag (★ℂ) I) :=
  dormant (pulse k β) (padSections I (e.lo P)) (e.row P G)

def branch (P : ℕ) (F G : ModuleFlag (★ℂ) I) :=
  e.bright P F ⊔ e.dimmed P G

lemma slit (P) : Cuts (pulse k β) (e.lo P) (e.edge P) :=
  (e.generic.cut P).shrink le_rfl (e.edge_order _) (e.edge_le _)

omit [DecidableEq I] in
lemma slits (P) : Cuts (pulse k β) (padSections I (e.lo P)) (padSections I (e.edge P)) :=
  (e.generic.cuts P I).shrink le_rfl (tutti_mono I (e.edge_order _)) (tutti_mono I (e.edge_le _))

lemma branch_mem (h : Fits P F) (t : Fits P G) :
    e.branch P F G ∈ Set.Icc (padSections I (e.lo P)) (padSections I (e.edge P)) :=
  (e.slits P).mem ((e.slits P).active_mem (e.row_mem h)) ((e.slits P).dormant_mem (e.row_mem t))

lemma branch_self (h : Fits P F) : e.branch P F F = e.row P F :=
  (e.slits P).recombine (e.row_mem h)

lemma ht_bright (h : Fits P F) :
    tally (e.bright P F) = tally (padSections I (e.lo P)) +
      e.eta β * ((FlagInterpolation.ht F : ★ℝ) + Fintype.card I * P) := by
  obtain ⟨d,g,s,b,w⟩ := e.picture P (good_of_fits h)
  have tame : FitsFrame k 0 g := ⟨b.val,b.back⟩
  unfold bright
  rw [w,s.ht,active,act_apply, ← play_scale (pulse_ne _ _) g.det_ne_zero]
  conv => lhs; rw [← fixes_tutti tame, act_apply]
  rw [← play_sup g.det_ne_zero, ← act_apply,e.ht_tame b, ← active,
    padSections,active_stack (pulse_ne _ _),ht_stack,ht_stack]

  have en (i : I) : tally (active (pulse k β) (e.lo P) (e.node (d i,-(P:ℤ)))) =
      tally (e.lo P) + e.eta β * ((d i : ★ℝ) + P) := by
    rw [GridSystem.lo, e.generic.active_nodes (show south P ≤ (d i,-(P:ℤ)) from ⟨(s.fits_iff.mp h i).1, le_rfl⟩)]
    congr 2
    simp [south]
  simp only [en,Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Int.cast_sum]

lemma ht_branch (h : Fits P F) (t : Fits P G) :
    tally (e.branch P F G) = e.eta β * FlagInterpolation.ht F + (1-e.eta β) * FlagInterpolation.ht G
      - Fintype.card I * P := by
  have add {F} (h : Fits P F) :
      tally (e.branch P F G) = tally (e.bright P F) + tally (e.dimmed P G)
        - tally (padSections I (e.lo P)) :=
    ((e.slits P).duo.sub ((e.slits P).active_mem (e.row_mem h))
      ((e.slits P).dormant_mem (e.row_mem t))).cost
  have z := add t
  rw [e.branch_self t,e.ht_row P (good_of_fits t),e.ht_bright t] at z
  rw [add h,e.ht_bright h]
  linarith only [z]

lemma branch_anti (h : F.Good) (t : G.Good) (l : P ≤ Q) :
    e.branch Q F G ≤ e.branch P F G :=
  have z := e.slits (I := I) P
  have low := tutti_mono I (e.lo_anti l)
  sup_le_sup (z.active_mono low (e.row_anti h l)) (z.dormant_mono low (e.row_anti t l))

lemma bright_maps (P) (h : F.Good) (t : F'.Good)
    {f} (a : MaxEntry (Subpower k) f) (w : FlagInterpolation.Maps F F' f) :
    Maps f (e.bright P F) (e.bright P F') :=
  (e.row_maps P h t a w).active (pulse_ne _ _) (maps_tutti a _)

lemma dimmed_maps (P) (h : F.Good) (t : F'.Good)
    {f} (a : MaxEntry (Subpower k) f) (w : FlagInterpolation.Maps F F' f) :
    Maps f (e.dimmed P F) (e.dimmed P F') :=
  (e.row_maps P h t a w).dormant (pulse_ne _ _) (maps_tutti a _)

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
