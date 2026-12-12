module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Evaluation

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice
variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : PadCalculus k a t}
variable {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]

open Matrix OAI.NumberTheory.Transcendence.Groups

variable {d : ℕ} {K : Band}

theorem FitsFrame.at_focused {D : GL I (★ ℂ)} (hd : FitsFrame k d D)
    {w : ★ ℝ} {L : b.Orb Unit} (h : Focused w L) :
    Focused (w+d) (act D (PadCalculus.padSections I L)) :=
  hd.focused h h ⟨le_rfl,le_rfl⟩

theorem FitsFrame.resolved {D : GL I (★ ℂ)} (hd : FitsFrame k d D)
    {w : ★ ℝ} {L H : b.Orb Unit} (hl : Focused w L) (hh : Focused w H)
    (lh : L ≤ H) (wide : K.Holds (sLog k) (w+d)) :
    Resolved K (act D (PadCalculus.padSections I L)) (act D (PadCalculus.padSections I H)) :=
  (hd.at_focused hl wide).resolved (hd.at_focused hh wide)
    ((act D).monotone (tutti_mono _ lh))

variable {J : Type} [FrameIx J] [Fintype J] [DecidableEq J]
variable {L H : b.Orb Unit} {X : b.Orb I} {Y : b.Orb (I ⊕ J)}
variable {f : Matrix (I ⊕ J) I (★ ℂ)} {r : Matrix I (I ⊕ J) (★ ℂ)}
variable {D : GL I (★ ℂ)} {E : GL (I ⊕ J) (★ ℂ)}

private theorem read {w : ★ ℝ} (s : Sections f L H X Y)
    (hl : Focused w L) (hh : Focused w H)
    (hd : FitsFrame k d D) (he : FitsFrame k d E)
    (eq : matInl I J _ * D.val = E.val * f)
    (wide : K.Holds (sLog k) (w + d))
    (le : pull (K.inl (ixOf I) (ixOf J)) (band K (act E Y)) ≤ band K (act D (padSections I H))) :
    pull (K.inl (ixOf I) (ixOf J)) (band K (act E Y)) ≤ band K (act D X) :=
  s.read (g:=matInl I J _) (by rw [map_matInl,eq])
    (hd.resolved hl hh s.order wide) (he.resolved hl hh s.order wide) le
    (by rw [Band.zMap_matInl,← le_pull])

private theorem coarse (hd : FitsFrame k d D) (he : FitsFrame k d E) (H : b.Orb Unit) :
    pull (K.inl (ixOf I) (ixOf J)) (band K (act E (padSections (I ⊕ J) H))) ≤
      band K (act D (padSections I (tune (d+d) H))) := by
  refine le_trans (pull_mono _ (band_mono K (he.padSections H).2)) ?_
  refine le_trans ?_ (band_mono K (hd.padSections _).1)
  rw [← tune_add, neg_add_cancel_left, tutti_sum,band_tensor]
  exact (pull_inl_pair ..).le

theorem Sections.pull_inl {w : ★ ℝ} (s : Sections f L H X Y)
    (hl : Focused w L) (hh : Focused w H)
    (hd : FitsFrame k d D) (he : FitsFrame k d E)
    (eq : matInl I J _ * D.val = E.val * f)
    (hr : Limits k 0 r) (rf : r * f = 1)
    (wide : K.Holds (sLog k) (w + 3 * d)) :
    pull (K.inl (ixOf I) (ixOf J)) (band K (act E Y)) ≤ band K (act D X) := by
  have nn : 0 ≤ (d : ★ ℝ) := by positivity
  refine PadCalculus.read s hl hh hd he eq (wide.mono (by linarith)) ?_
  refine le_trans (pull_mono _ (band_mono _ ((act E).monotone s.target.2))) ?_
  have h : H ≤ tune (d+d) H := by
    simpa using tune_mono (d:=0) (e:=d+d) (by omega) (le_refl H)
  have q := sections_of_retraction s.tame h
    ⟨le_rfl,tutti_mono I h⟩ ⟨le_rfl,tutti_mono (I ⊕ J) h⟩ rf (maps_tutti hr H)
  exact PadCalculus.read q (hh.mono (v:=w+2*(d:★ ℝ)) (by linarith))
    (hh.tune (by push_cast; rw [abs_of_nonneg (by linarith)]; linarith))
    hd he eq (wide.mono (by linarith)) (coarse hd he H)

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
