module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp.CuspArc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Hol

/-!
# Trivial rank-one Seed
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Seed
open BSD.Common.TruncPath Matrix VHS
open scoped Matrix.Norms.Operator

private lemma ortho_triv :
    Ortho (0 : Unit → ℤ) 1 (colFil 0 1) 1 where
  toFrames := frames_colFil _ isUnit_one
  pairing := by
    simp [signature]

private lemma opposed_triv :
    Opposed (0 : Unit → ℤ) 1 (colFil 0 1) := by
  refine ⟨_,ortho_triv,?_⟩
  rintro ⟨⟩
  refine Submodule.subset_span ⟨(),by simp,?_⟩
  ext ⟨⟩; simp

variable (L : Latch) (t : Tip L.U) (a : Arc t.base L.one)

def trivial : Seed L t a Unit where
  w := 0
  B := 1
  F := fun _ => colFil 0 1
  M := 1
  opposed _ := by rw [map_one]; exact opposed_triv
  invariant γ := by simp
  equivariant γ u := by simp [pushFil_one]
  regular {_} {z} _ := by
    have h : Frames (0 : Unit → ℤ) (colFil 0 1) 1 := ortho_triv.toFrames
    refine ⟨⟨fun _ => 1, analyticAt_const, .of_forall fun _ => h⟩, ?_⟩
    refine (horizAt_iff_columns analyticAt_const (.of_forall fun _ => h)).mpr ?_
    simp
  gal := 1
  auxGal := 1
  arith := Lantern.unit

lemma trivial_ortho (u : Univ t.base) :
    Ortho (trivial L t a).w (trivial L t a).BC ((trivial L t a).F u) 1 := by
  simpa [trivial, System.BC] using ortho_triv

lemma trivial_generates : (trivial L t a).Generates := by
  refine ⟨fun _ => 1, ?_, .of_forall fun _ => one_mulVec _, ?_⟩
  · rw [(trivial_ortho L t a _).eq_top (p := 0) fun _ => le_rfl]
    exact Submodule.mem_top
  · refine top_unique fun y _ => ?_
    have h : Set.range (fun γ => fun i => (((trivial L t a).M γ *ᵥ (fun _ => 1)) i : ℚ))
        (fun _ => 1) := ⟨1, by ext; simp⟩
    rw [show y = y () • fun _ => (1 : ℚ) by ext ⟨⟩; simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h)

lemma trivial_limit (p : ℤ) : (trivial L t a).limit p = if p ≤ 0 then ⊤ else ⊥ := by
  obtain ⟨g,hg⟩ := (trivial L t a).cusp.frames_limit
  split
  · exact hg.eq_top fun _ => by assumption
  · exact hg.eq_bot fun _ => lt_of_not_ge (by assumption)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Seed
