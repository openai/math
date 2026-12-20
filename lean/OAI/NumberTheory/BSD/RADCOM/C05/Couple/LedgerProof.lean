module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Ledger
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Freeze
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Std

/-! Tests in the ledger: bounds and spectator invariance. -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet Couple
open scoped Classical

namespace Grid.Runs

variable {T : Tower} {C : Sheet} {k : Kinds}
  {W : Grid T C} {L R R' : Slot k} {S : ScoreTest}

variable [Ambient C] [T.Laws] [HMat.RegionTheory] [SectionsTheory]

variable (g : W.Runs (L+R))
include g

theorem score_freeze {P A} (hs : S.Balanced L.shape)
    (hp : R.shape.Point P) (ha : R.shape.Valid false A) :
    W.scoreAt S L R = S.eval (W.freeze P A) ((W.freeze P A).massAt L) := by
  rw [scoreAt, Grid.after, g.flip.bar.mass_freeze hp ha,
    g.flip.bar.mass_freeze g.ind.right.point R.valid_width, add_comm R L]
  exact hs.spectator g.ind.apart g.toIsGrid (fun _ h =>
    g.bar.bi_grid h.face (h.ortho L.pairing) hs.width)
    g.ind.right.point R.valid_width hp ha

theorem score_spectator (hs : S.Balanced L.shape) (h : R.Same R') :
    W.scoreAt S L R = W.scoreAt S L R' :=
  g.score_freeze hs (h.shape.point.mpr (g.ind.right.congr h).point) h.valid_width

omit [T.Laws] [SectionsTheory] in
theorem mass_std :
    (W.freeze R.shape.std 0).massAt L = W.massAt (L+R) := by
  rw [g.flip.bar.mass_freeze R.shape.point_std .zero, R.shape.cap_std, mul_one, add_comm]

theorem score_std (hs : S.Balanced L.shape) :
    W.scoreAt S L R = S.eval (W.freeze R.shape.std 0) (W.massAt (L+R)) := by
  rw [g.score_freeze hs R.shape.point_std .zero, g.mass_std]

theorem deficit_std {L'} (h : L.Same L') :
    L.width.relDelta L'.width * (1 - W.response L' R) ≤
      W.deficit (L+R).shape (W.massAt (L+R)) R.shape.std L'.width := by
  have hp := R.shape.point_std
  have ha : R.shape.Valid false 0 := .zero
  have z := g.flip.freeze hp ha
  have cap := g.flip.bar.apart.cap_union hp.face L.shape.face_empty ha h.valid_width
  rw [Finset.union_empty, zero_add, R.shape.cap_std, one_mul, ← Slot.shape_add, add_comm R L] at cap
  have le := g.flip.bar.vol_le_freeze hp ha L.shape.face_empty h.valid_width
  rw [Finset.union_empty, zero_add, add_comm R L] at le
  rw [← (g.change (h.add_right _)).bar.dens_freeze hp ha, z.dens_deficit_change z.ind h,
    g.mass_std, deficit, deficit, cap]
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right le g.pos.le)

end Grid.Runs

namespace Couple

open Grid

public theorem ledger [HMat.RegionTheory] [SectionsTheory] [ScoreDetection] :
    LedgerTheory where
  bounded hs := ⟨_, fun _ _ g =>
    (le_abs_self _).trans (hs.abs_eval_le g.flip.after.toIsGrid)⟩
  detect {T} _ {C} _ _ _ _ hs _ he := by
    obtain ⟨δ,p,d⟩ := hs.detect T (Ambient.scales (C := C)) he
    refine ⟨δ,p, fun W R g h => ?_⟩
    rw [response, dens_ratio]
    exact d g.flip.after.toIsGrid g.flip.after.pos h
  spectator g _ hs h := g.score_spectator hs h
  std g _ hs := g.score_std hs
  deficit g _ hb _ h := (g.deficit_std h).trans (hb _ (h.valid_width.mono (Shape.fits_add_left ..)))

end Couple
end OAI.NumberTheory.BSD.RADCOM.C05
