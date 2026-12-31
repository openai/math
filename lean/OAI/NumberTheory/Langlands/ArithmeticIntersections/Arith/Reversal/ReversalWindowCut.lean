module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalTorCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen

/-!
# Transport subobjects of reduced bundles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open scoped Ac

variable {R : Arith} {S : Arith} (r : Reversal R S)

variable {X X' : R.C} [IsTorsion X] [IsTorsion X'] {Y Y' : S.C}

theorem pull_torCut_push (f : Mor X X') (g : Mor Y' Y)
    (i : IsoA Y (r.tor X)) (j : IsoA Y' (r.tor X'))
    (e : g ≫ₐ i.hom = j.hom ≫ₐ r.tmap f) (U : Sb X) :
    j.hom.pull (r.torCut (f.push U)) = g.pull (i.hom.pull (r.torCut U)) := by
  rw [torCut_push, ← Mor.seq_pull, ← e, Mor.seq_pull]

theorem pull_torCut_pull (f : Mor X X') (g : Mor Y' Y)
    (i : IsoA Y (r.tor X)) (j : IsoA Y' (r.tor X'))
    (e : g ≫ₐ i.hom = j.hom ≫ₐ r.tmap f) (U : Sb X') :
    i.hom.pull (r.torCut (f.pull U)) = g.push (j.hom.pull (r.torCut U)) := by
  apply i.sub.injective
  change i.hom.push _ = i.hom.push _
  rw [torCut_pull, i.hom_epic.push_pull, ← Mor.seq_push, e, Mor.seq_push, j.hom_epic.push_pull]

namespace Reflects

variable {r} {v : R.Place} {w : S.Place} (h : r.Reflects v w)
  {a b c d : ℝ} (had : a + d = 0) (hbc : b + c = 0)
  (A B : R.Bundle) (U V : Sb (v.reduce a b A.obj))

/-- Annihilator in a window. -/
def windowCut : Sb (w.reduce c d (r.bundle A).obj) :=
  (h.reduceIso had hbc A).hom.pull (r.torCut U)

def windowCutEquiv :
    Sb (v.reduce a b A.obj) ≃o (Sb (w.reduce c d (r.bundle A).obj))ᵒᵈ :=
  (r.torCutEquiv _).trans (h.reduceIso had hbc A).sub.symm.dual

theorem windowCut_surjective : Function.Surjective (h.windowCut had hbc A) :=
  (h.windowCutEquiv had hbc A).surjective

theorem windowCut_injective : Function.Injective (h.windowCut had hbc A) :=
  (h.windowCutEquiv had hbc A).injective

theorem windowCut_le_windowCut :
    h.windowCut had hbc A U ≤ h.windowCut had hbc A V ↔ V ≤ U :=
  (h.windowCutEquiv had hbc A).le_iff_le (x := V) (y := U)

theorem symm_windowCut_windowCut (hcb : c + b = 0) (hda : d + a = 0) :
    h.symm.windowCut hcb hda (r.bundle A) (h.windowCut had hbc A U) =
      ((v.reduce a b).map (r.bounceBundle A).hom).push U := by
  rw [windowCut, windowCut, IsoA.pull_eq_push (h.reduceIso ..), torCut_push,
    ← Mor.seq_pull, r.symm_torCut_torCut]
  rw [← h.reduceIso_bounce had hbc A hcb hda, Mor.seq_push]
  exact ((h.symm.reduceIso hcb hda (r.bundle A)).hom_monic.seq
    ((r.symm.tmap_isIso (h.reduceIso had hbc A).inv_isIso).monic)).pull_push _

@[simp] theorem windowCut_bot : h.windowCut had hbc A ⊥ = ⊤ :=
  (h.windowCutEquiv had hbc A).map_bot

@[simp] theorem windowCut_top : h.windowCut had hbc A ⊤ = ⊥ :=
  (h.windowCutEquiv had hbc A).map_top

@[simp] theorem windowCut_inf :
    h.windowCut had hbc A (U ⊓ V) = h.windowCut had hbc A U ⊔ h.windowCut had hbc A V :=
  (h.windowCutEquiv had hbc A).map_inf U V

@[simp] theorem windowCut_sup :
    h.windowCut had hbc A (U ⊔ V) = h.windowCut had hbc A U ⊓ h.windowCut had hbc A V :=
  (h.windowCutEquiv had hbc A).map_sup U V

theorem windowCut_push (f : Mor A.obj B.obj) :
    h.windowCut had hbc B (((v.reduce a b).map f).push U) =
      ((w.reduce c d).map (r.map A B f)).pull (h.windowCut had hbc A U) :=
  r.pull_torCut_push _ _ _ _ (h.reduceIso_nat had hbc A B f) U

theorem windowCut_pull (f : Mor B.obj A.obj) :
    h.windowCut had hbc B (((v.reduce a b).map f).pull U) =
      ((w.reduce c d).map (r.map B A f)).push (h.windowCut had hbc A U) :=
  r.pull_torCut_pull _ _ _ _ (h.reduceIso_nat had hbc B A f) U

variable {a' b' c' d' : ℝ} (had' : a' + d' = 0) (hbc' : b' + c' = 0)

theorem windowCut_push_slide (ha : a ≤ a') (hb : b ≤ b') :
    h.windowCut had' hbc' A ((v.slide a b a' b' A.obj).push U) =
      (w.slide c' d' c d (r.bundle A).obj).pull (h.windowCut had hbc A U) :=
  r.pull_torCut_push _ _ _ _ (h.reduceIso_slide had hbc A had' hbc' ha hb) U

theorem windowCut_pull_slide (ha : a' ≤ a) (hb : b' ≤ b) :
    h.windowCut had' hbc' A ((v.slide a' b' a b A.obj).pull U) =
      (w.slide c d c' d' (r.bundle A).obj).push (h.windowCut had hbc A U) :=
  r.pull_torCut_pull _ _ _ _ (h.reduceIso_slide had' hbc' A had hbc ha hb) U

theorem windowCut_eq_range :
    h.windowCut had hbc A U = (r.tmap U.proj ≫ₐ (h.reduceIso had hbc A).inv).range := by
  rw [windowCut, IsoA.pull_eq_push, torCut, Mor.range_seq]

theorem windowCut_eq_ker :
    h.windowCut had hbc A U = ((h.reduceIso had hbc A).hom ≫ₐ r.tmap U.incl).ker := by
  rw [windowCut, torCut_eq_ker, Mor.ker_seq]

def windowCutObjIso : IsoA (r.tor U.quot) (h.windowCut had hbc A U).obj :=
  ((r.monic_tmap.mpr U.proj_epic).seq (h.reduceIso had hbc A).inv_monic).iso
    (Sb.incl_monic _) (by rw [Sb.range_incl, windowCut_eq_range])

theorem windowCutObjIso_incl :
    (h.windowCutObjIso had hbc A U).hom ≫ₐ (h.windowCut had hbc A U).incl =
      r.tmap U.proj ≫ₐ (h.reduceIso had hbc A).inv :=
  Mor.Monic.iso_hom ..

def windowCutQuotIso : IsoA (h.windowCut had hbc A U).quot (r.tor U.obj) :=
  (Sb.proj_epic _).iso
    ((h.reduceIso had hbc A).hom_epic.seq (r.epic_tmap.mpr U.incl_monic))
    (by rw [Sb.ker_proj, windowCut_eq_ker])

theorem proj_windowCutQuotIso :
    (h.windowCut had hbc A U).proj ≫ₐ (h.windowCutQuotIso had hbc A U).hom =
      (h.reduceIso had hbc A).hom ≫ₐ r.tmap U.incl :=
  Mor.Epic.iso_hom ..

theorem len_windowCut :
    w.len (h.windowCut had hbc A U).obj = width a b * A.rank - v.len U.obj := by
  have e := v.len_exact U.short
  rw [v.len_reduce, show R.rk A.obj = A.rank from R.rank_iso A.iso] at e
  rw [← w.len_iso (h.windowCutObjIso had hbc A U), h.len_tor, e]
  abel

theorem rk_windowCut :
    Ranked.rk (h.windowCut had hbc A U) = R.deg (v.reduce a b A.obj) - Ranked.rk U := by
  rw [rk_sb, rk_sb, ← S.deg_iso (h.windowCutObjIso had hbc A U), deg_tor, R.deg_quot]

theorem gap_windowCut :
    gap (h.windowCut had hbc A U) (h.windowCut had hbc A V) = gap V U := by
  rw [gap_eq, ← windowCut_inf, rk_windowCut, rk_windowCut, gap, inf_comm]
  abel

theorem isometry_windowCut : Isometry (h.windowCut had hbc A) :=
  Isometry.of_dist_eq fun U V => by
    change gap _ _ + gap _ _ = gap _ _ + gap _ _
    rw [gap_windowCut, gap_windowCut, add_comm]

end Reflects

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
