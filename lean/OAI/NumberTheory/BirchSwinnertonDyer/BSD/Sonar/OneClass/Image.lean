module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Tables
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion

/-!
# Isogenies with the same kernel

Two isogenies out of one abelian variety with the same kernel on
geometric points have isomorphic targets (characteristic zero).
We give a short proof of this standard fact, using quasi-inverses
and descent through multiplication.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

open Common CategoryTheory

variable {K : Type} [Field K] [CharZero K]
    {X A B : GS K} [X.IsAV] [A.IsAV] [B.IsAV]

local notation "Ω" => AlgebraicClosure K

omit [X.IsAV] in
lemma point_surj {f : X ⟶ A} (hf : f.IsIsogeny) :
    Function.Surjective (f.onPts Ω) := by
  obtain ⟨n,hn,g,-,e⟩ := hf
  have : NeZero n := ⟨hn.ne'⟩
  intro x
  obtain ⟨y,hy⟩ := A.surjective_nsmul _ n x
  refine ⟨g.onPts Ω y, ?_⟩
  change (g ≫ f).onPts Ω y = x
  simpa [e] using hy

lemma factor_points {f : X ⟶ A} (hf : f.IsIsogeny)
    (u : X ⟶ B) (h : ∀ x, f.onPts Ω x = 0 → u.onPts Ω x = 0) :
    ∃ v : A ⟶ B, ∀ x, v.onPts Ω (f.onPts Ω x) = u.onPts Ω x := by
  obtain ⟨n,hn,g,d,e⟩ := hf
  have eq (x) : f.onPts Ω (g.onPts Ω x) = n • x := by
    change (g ≫ f).onPts Ω x = _
    simp [e]
  obtain ⟨v,hv⟩ := (GS.exists_divisor_ac (by exact_mod_cast hn.ne') (g ≫ u)
    (algebraMap K Ω)).mpr fun x hx => h _ ((eq x).trans hx)
  refine ⟨v, fun x => ?_⟩
  obtain ⟨z,rfl⟩ := point_surj (f := g) ⟨n,hn,f,e,d⟩ x
  rw [eq, map_nsmul]
  change _ = (g ≫ u).onPts Ω z
  simp [← hv]

lemma same_image {f : X ⟶ A} {g : X ⟶ B} (hf : f.IsIsogeny) (hg : g.IsIsogeny)
    (h : ∀ x, f.onPts Ω x = 0 ↔ g.onPts Ω x = 0) :
    Nonempty (A ≅ B) := by
  obtain ⟨v,hv⟩ := factor_points hf g fun x => (h x).mp
  obtain ⟨w,hw⟩ := factor_points hg f fun x => (h x).mpr
  refine ⟨v, w, GS.hom_ext_ac (a := algebraMap K Ω) ?_,
    GS.hom_ext_ac (a := algebraMap K Ω) ?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := point_surj hf x
    exact (congrArg (w.onPts Ω) (hv y)).trans (hw y)
  · intro x
    obtain ⟨y,rfl⟩ := point_surj hg x
    exact (congrArg (v.onPts Ω) (hw y)).trans (hv y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass
