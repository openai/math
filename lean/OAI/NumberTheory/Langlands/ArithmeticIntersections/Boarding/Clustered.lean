module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Load
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.Clustered.Clusters
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Lanes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ClusterSplit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

/-!
# Primal cluster splitting and crossings
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding

open scoped Ac
open Arith

variable {R : Arith}

open Filter
noncomputable section

variable {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
  {F : GField} {c : t.Color F} (hc : c.Valid)
  {R' : Arith} (r : Reversal R R') (Q : PrimePlaces R')

theorem clear_slot (ht : t.Valid) {ν ν' q}
    (h : r.Reflects ν ν') (cop : (P.place q).Coprime ν) (B) :
    (slot (t.rev r Q) B).Clear ν' q :=
  (fullRay t B).clear h (ht.lane_good cop B)

theorem clear (ht : t.Valid) {ν ν' q}
    (h : r.Reflects ν ν') (cop : (P.place q).Coprime ν) (B s) :
    ((load hc r Q).port B s).Clear ν' q :=
  (ray hc B s).clear h (hc.lane_good ht.toLaws cop B s)

open ETape Reversal.Reflects Cargo

variable {r} {A : Palette R F} {A' : Palette R' F} {v : FinPlace F}
  [(A.spec v).Good] [(A'.spec v).Good]
  (h : r.Reflects (A.place v) (A'.place v))

include hc in
private theorem local_eq (a b B w s) :
    localCell (c.rev r Q) A' v a b B w s =
      h.windowCut (neg_add_cancel b) (neg_add_cancel a) (t.S B w)
        (c.sectorCell A v (-b) (-a) B w sᶜ) := by
  have g := h.windowCut_specBack (A'.spec v) (neg_add_cancel b) (neg_add_cancel a)
    (t.S B w) (c.cell B w sᶜ)
  have rat := hc.rational B w sᶜ
  rw [(h.specBack _).sp_eq_spRat _ _ rat, ← (A.spec v).sp_eq_spRat _ _ rat] at g
  exact g.symm

private theorem whole_compl {z : FinPlace F} {s} (hs : whole z s) : Color.Whole z sᶜ := by
  intro g hg σ hσ e
  have m := hs _ e _ ((z.inertia ℚ).inv_mem hσ)
  rw [mul_inv_cancel_right] at m
  exact hg m

include h in
theorem clustered (ht : t.Valid) (cl : c.Clustered A)
    (cop : ∀ q, q ≠ v.p → (P.place q).Coprime (A.place v)) :
    (load hc r Q).Clustered (c.rev r Q) A' v where
  slot_clear B _ ne := clear_slot r Q ht h (cop _ ne) B
  clear B s _ ne := clear hc r Q ht h (cop _ ne) B s
  ker a b B w s := by
    rw [local_eq hc Q h, compl_compl, hc.sectorCell_range]
    dsimp only [load, Palette.reduce]
    rw [← h.windowMap_map (neg_add_cancel b) (neg_add_cancel a), windowMap_ker]
  compl {a b} le B w {s} hs := by
    have k : IsCompl (c.sectorCell A v (-b) (-a) B w s)
        (c.sectorCell A v (-b) (-a) B w sᶜ) := hc.sectorCell_compl cl (neg_le_neg le) hs
    rw [local_eq hc Q h, local_eq hc Q h, compl_compl]
    apply IsCompl.symm
    constructor
    · rw [disjoint_iff, ← windowCut_sup, k.sup_eq_top, windowCut_top]
    · rw [codisjoint_iff, ← windowCut_inf, k.inf_eq_bot, windowCut_bot]
  union le B w _ _ hs := by
    rw [local_eq hc Q h, local_eq hc Q h, local_eq hc Q h,
      Set.compl_union, hc.sectorCell_inter cl (neg_le_neg le) (whole_compl hs), windowCut_inf]
  inter le B w _ _ hs := by
    rw [local_eq hc Q h, local_eq hc Q h, local_eq hc Q h,
      Set.compl_inter, hc.sectorCell_union cl (neg_le_neg le) (whole_compl hs), windowCut_sup]
  crosses {j B C s s' a b} le k := by
    rw [← neg_sub_neg a b] at k
    obtain ⟨_,hf⟩ := cl.sends (neg_le_neg le) k
    exact ⟨_,(ray hc B s).crosses h (ray hc C s') hf (neg_add_cancel b) (neg_add_cancel a)⟩

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding
