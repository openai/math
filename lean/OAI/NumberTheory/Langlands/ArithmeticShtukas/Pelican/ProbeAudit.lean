module

import OAI.NumberTheory.Langlands.DG.TwHull
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Octave
import OAI.NumberTheory.Langlands.ProbePeak

/-!
# Auditing a probe stage
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory DG Probe LatticeModifications

variable {X Y : DGCat.{0}} [Stable X] [Stable Y] {σ : Type} {d : σ → ℕ}
    {P : Price X.triCat} {Q : Price Y.triCat}

abbrev probeAudit (d : σ → ℕ) (Y : DGCat.{0}) :=
  Audit.vertices (shape ℚ d) Y

abbrev screen (d : σ → ℕ) (Y : DGCat.{0}) (t : σ → ℚ) :=
  (vert Y (corner d t)).enh

lemma safe_of_corners {F : Enh X (cat ℚ d Y)}
    (h : ∀ t, P.MapBounded Q ((screen d Y t).comp F).h) :
    (probeAudit d Y).Safe P Q F := by
  rintro _ ⟨i,rfl⟩
  let p (i : (shape ℚ d).Obj) := P.MapBounded Q ((vert Y i).enh.comp F).h
  suffices t : (cpx (Line ℚ d)).triCat.Thick p from
    tw.ι_gen _ t.toStable (by rintro ⟨⟨x⟩⟩; exact h x) i
  exact Price.MapBounded.thick _ (fun x => (spec ℚ d).read (F.ob x))
    (fun _ _ => rfl) (fun _ => ((spec ℚ d).under _).exact)

variable (d) in
theorem Audit.Safe.probePost {Z : DGCat.{0}} [Stable Z] {R : Price Z.triCat}
    {F : Enh X (cat ℚ d Y)} {G : Enh Y Z}
    (h : (probeAudit d Y).Safe P Q F) (b : Q.MapBounded R G.h) :
    (probeAudit d Z).Safe P R ((G.post (shape ℚ d)).comp F) := by
  rintro _ ⟨i,rfl⟩
  rw [← DGCat.Obj.comp_assoc, Strict.enh_comp, DGCat.Obj.vert_post,
    DGCat.Obj.comp_assoc, DGCat.Obj.comp_h]
  exact (h _ ⟨i,rfl⟩).trans b

variable [Fintype σ] [PricingAPI]

lemma Dash.safe {L : Metal} {j : Light X L d} (h : Dash P j) :
    (probeAudit d L.C).Safe P L.price j.rep :=
  safe_of_corners h.bounded

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
