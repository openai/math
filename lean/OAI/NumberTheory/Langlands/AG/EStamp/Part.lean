module

public import OAI.NumberTheory.Langlands.AG.EStamp.StampOps

/-!
# Parts of a stamp

Use to split a stamp into its parts on relatively clopen stable subsets
of its support. Here we set up the basic definition and tensor calculations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.EStamp

open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y} {f : Y ⟶ X}
  (a b c : EStamp G)

/-- `b` is a part of `a`: multiplying it by a stamp of disjoint support gives `a`. -/
def Part : Prop := ∃ c, (b.mul c).Same a ∧ Disjoint b.supp c.supp

lemma same_mul_comm : (a.mul b).Same (b.mul a) :=
  ⟨EQC.tensorComm a.L.sheaf b.L.sheaf,
    EQC.hom_ext (QC.tensor_hom_ext fun A x v w =>
      mul_comm (G := A) (b.e.hom.app x w) (a.e.hom.app x v))⟩

lemma same_mul_assoc : ((a.mul b).mul c).Same (a.mul (b.mul c)) :=
  ⟨EQC.tensorAssoc a.L.sheaf b.L.sheaf c.L.sheaf,
    EQC.hom_ext (QC.tensor_hom_ext₃ fun A x u v w =>
      (mul_assoc (G := A) (a.e.hom.app x u) (b.e.hom.app x v) (c.e.hom.app x w)).symm)⟩

variable {a b c} {d : EStamp G}

lemma Same.times (h : a.Same b) (g : c.Same d) : (a.mul c).Same (b.mul d) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  refine ⟨EQC.tensorIso i j, EQC.hom_ext (QC.tensor_hom_ext fun A x v w => ?_)⟩
  exact congrArg₂ (fun (f : a.L.sheaf ⟶ _) (g : c.L.sheaf ⟶ _) =>
    (f.hom.app x v : A) * (g.hom.app x w : A)) hi hj

namespace Part

lemma pull (m : H.Map G f) (h : a.Part b) : (a.pull m).Part (b.pull m) := by
  obtain ⟨c,g,r⟩ := h
  exact ⟨c.pull m, g.pull m, by simp only [pull_supp]; exact r.preimage _⟩

lemma subset (h : a.Part b) : b.supp ⊆ a.supp := by
  obtain ⟨c,g,_⟩ := h
  rw [← g.supp,mul_supp]
  exact Set.subset_union_left

lemma complement (h : a.Part b) :
    ∃ c, a.Part c ∧ (b.mul c).Same a ∧ c.supp = a.supp \ b.supp := by
  obtain ⟨c,g,r⟩ := h
  refine ⟨c,⟨b,(same_mul_comm ..).trans g,r.symm⟩,g,?_⟩
  rw [← g.supp,mul_supp]
  exact Set.Subset.antisymm (Set.subset_sdiff.mpr ⟨Set.subset_union_right,r.symm⟩)
    (fun _ hx => hx.1.resolve_left hx.2)

lemma congr (h : a.Part b) (ac : a.Same c) (bd : b.Same d) : c.Part d := by
  obtain ⟨p,g,r⟩ := h
  exact ⟨p,(bd.symm.times (.refl p)).trans (g.trans ac), bd.supp ▸ r⟩

lemma trans (h : a.Part b) (g : b.Part c) : a.Part c := by
  obtain ⟨d,i,r⟩ := h
  have rd := r.mono_left g.subset
  obtain ⟨e,j,s⟩ := g
  exact ⟨e.mul d, (same_mul_assoc ..).symm.trans ((j.times (.refl d)).trans i),
    by rw [mul_supp]; exact s.union_right rd⟩

end Part
end OAI.NumberTheory.Langlands.AG.EStamp
