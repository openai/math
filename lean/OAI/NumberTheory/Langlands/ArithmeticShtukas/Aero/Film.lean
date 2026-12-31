module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Matin
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.Stock.Inert
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GalleryWash
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Skip
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest

/-!
# Era exposures
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications Pair Illum
open Emission Supply PIT Cuisine Tide
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}
variable [Serre.Available.{0}]
variable {t : Stereo.Twin} {p : (f.years I).Buttons} {d : ℕ → ℕ}

lemma exposes (re : Tide.Ready U p d t m) (hi : f.W.Inert)
    (e : Echo U f.W) :
    Exposure (f := f) t U m where
  clip a _ _ V unt := ⟨_,clip_exact e hi a V unt⟩
  frames {x y} a b ha hb _ := by
    obtain ⟨_,_,ha⟩ := ha
    obtain ⟨_,_,hb⟩ := hb
    have h : a.Splits b :=
      Slate.splits re (ha.swarm le_rfl) (hb.swarm le_rfl)
    refine ⟨h.fuse, ?_, fun _ _ _ _ => fuse_rect e h⟩
    intro V unt
    let ps := h.poses
    refine Starlight.develops ⟨ps.band.pull (ps.slate.clip V), ?_⟩
    rw [(f.scales_see U).exact.sub_pull, clip_exact e hi ps.slate V unt,
      ps.fuse, Mor.seq_pull]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
