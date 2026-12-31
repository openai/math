module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.VIJointTipEscape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI

/-! Chronology under C¹ conformal embeddings. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.ConEmb

set_option autoImplicit false

public section

open Set Matrix

variable {M N : Mfd 4} {g : Lor M} {h : Lor N}
  {U U' : Set M} {W W' : Set N} {f : M → N} {x y : M}

lemma symm {e : OpenPartialHomeomorph M N} (he : g.ConEmb h e.source W e) :
    h.ConEmb g e.target e.source e.symm := by
  rw [← e.image_source_eq_target]
  exact he.inverse e.leftInvOn

lemma time_iff (hf : g.ConEmb h U W f) (hx : x ∈ U) {v : V 4} :
    h.time (f x) (jac M N f x *ᵥ v) ↔ g.time x v := by
  obtain ⟨_, _, e⟩ := hf.cone x hx
  exact Iff.of_eq (congrArg (·.time v) e)

variable [PathCalc]

lemma map_chron' (hf : g.ConEmb h U W f) (s : U' ⊆ U)
    (m : MapsTo f U' W') (hxy : g.Chron U' x y) :
    h.Chron W' (f x) (f y) :=
  hxy.map m (fun _ hx => hf.iso.cdAt_one (s hx)) (fun _ hx _ => (hf.time_iff (s hx)).mpr)

lemma map_chron (hf : g.ConEmb h U W f) (hxy : g.Chron U x y) :
    h.Chron W (f x) (f y) :=
  hf.map_chron' Subset.rfl hf.mapsTo hxy

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.ConEmb
