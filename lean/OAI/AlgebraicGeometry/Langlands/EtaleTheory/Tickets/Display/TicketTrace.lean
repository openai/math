module

public import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Locus
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tickets
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tickets.DisplayEtale

import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial

/-!
# Trace of scalar functions in a finite ticket display
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false
open CategoryTheory Site NumberTheory.Langlands.AG Space

namespace Tickets.Display

open NumberTheory.Langlands

variable {X : Spc} {I : Type 1} {T : Tickets etale X I}
    (D : T.Display)
variable {A B : CommAlgCat.{0} ℤ}

/-- A list of points enumerating one fiber on every probe. -/
structure Lineup (x : Spec A ⟶ X) (y : I → (Spec A ⟶ D.Y)) : Prop where
  proj (i) : y i ≫ D.f = x
  bij (p : etale.Pt (Spec A)) :
    Function.Bijective (fun i => D.taut (p.map (y i)))

variable {D} {x : Spec A ⟶ X} {y z : I → (Spec A ⟶ D.Y)}

lemma Lineup.pull (h : D.Lineup x y) (u : Spec B ⟶ Spec A) :
    D.Lineup (u ≫ x) (fun i => u ≫ y i) where
  proj i := by rw [Category.assoc,h.proj]
  bij p := h.bij (p.map u)

def total [Fintype I] (b : (QC.unit D.Y).Sec) (y : I → (Spec A ⟶ D.Y)) : A :=
  ∑ i, (b.eval ((y i).app (𝟙 _)) : A)

variable [Fintype I] (b : (QC.unit D.Y).Sec)

lemma map_total (φ : A ⟶ B) :
    φ (total b y) = total b (fun i => Spec.map φ ≫ y i) := by
  unfold total
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => b.naturality_unit _ ?_)
  exact ((y i).naturality φ _).symm

variable [Concrete]

open Filter Topology

private lemma locally_perm (hy : D.Lineup x y) (hz : D.Lineup x z)
    (w : (Spec A).Pt) :
    ∃ (c : AG.Chart (Spec A)) (_ : w ∈ Set.range (ptMap c.ι)) (e : Equiv.Perm I),
      ∀ i, c.ι ≫ y i = c.ι ≫ z (e i) := by
  obtain ⟨p,rfl⟩ := etale.loc_surjective _ w
  let e := (Equiv.ofBijective _ (hy.bij p)).trans (Equiv.ofBijective _ (hz.bij p)).symm
  have h : ∀ᶠ q in 𝓝 p, ∀ i, D.taut (q.map (y i)) = D.taut (q.map (z (e i))) := by
    refine eventually_all.mpr fun i => ?_
    have a := T.pull D.mem (y i)
    have g := T.pull D.mem (z (e i))
    rw [hy.proj] at a
    rw [hz.proj] at g
    exact (T.agree a g).mem_nhds
      ((Equiv.ofBijective _ (hz.bij p)).apply_symm_apply _).symm
  obtain ⟨c,hc,k⟩ := p.affine_near h
  refine ⟨c,by rwa [c.range_ptMap],e,fun i =>
    D.ext (by rw [Category.assoc,hy.proj,Category.assoc,hz.proj])
      (fun q => k q i)⟩

private lemma total_eq (hy : D.Lineup x y) (hz : D.Lineup x z) :
    total b y = total b z := by
  choose c hc e k using locally_perm hy hz
  have j : ZarJoint (fun w => (c w).ι) :=
    .of_open (fun _ => (c _).openImm) (fun w => ⟨_,hc w⟩)
  refine FLocal.ring_eq ((j.fpqc (𝟙 A)).mono ?_)
  rintro B φ ⟨w,q,g⟩
  rw [map_total,map_total]
  unfold total
  refine Fintype.sum_equiv (e w) _ _ (fun i => ?_)
  have t : ofPoint q ≫ (c w).ι = Spec.map φ := by rw [ofPoint_comp,g]; rfl
  beta_reduce
  rw [← t, Category.assoc, Category.assoc, k]

variable [IsScheme X]

omit [Fintype I] in
private lemma lineups (x : Spec A ⟶ X) :
    FLocal A fun φ => ∃ y, D.Lineup (Spec.map φ ≫ x) y := by
  obtain ⟨_,u,j,_,k⟩ := T.frames_affine
  refine (j (x.app (𝟙 _))).mono ?_
  rintro B φ ⟨w,q,g⟩
  obtain ⟨e,h⟩ := k w
  choose y f m using fun i => D.lift (h i)
  have l : D.Lineup (u w) y := ⟨f,fun p => by simpa only [m] using
    (show Function.Bijective (fun i => e p i) from (e p).bijective)⟩
  have v : ofPoint q ≫ u w = Spec.map φ ≫ x := by
    rw [ofPoint_comp,g,ofPoint_map,ofPoint_app_id]
  rw [← v]; exact ⟨_,l.pull _⟩

lemma trace (x : Spec A ⟶ X) :
    ∃ r : A, ∀ {B} (φ : A ⟶ B) y, D.Lineup (Spec.map φ ≫ x) y →
      φ r = total b y := by
  let S : Subsp (Spec A) :=
    { mem := fun φ => ∃ y, D.Lineup (Spec.map φ ≫ x) y
      map := fun ψ _ h => ⟨_,h.choose_spec.pull (Spec.map ψ)⟩ }
  have l {B} (φ : A ⟶ B) (h : S.mem φ) : ∃ y, D.Lineup (Spec.map φ ≫ x) y := h
  choose y k using @l
  obtain ⟨r,g⟩ := FLocal.ring_glue S (lineups x)
    (fun _ φ h => total b (y φ h))
    (fun _ _ φ ψ h => (map_total b ψ).trans
      (total_eq b ((k φ h).pull (Spec.map ψ)) (k _ (S.map ψ h))))
  exact ⟨r,fun φ _ h => (g φ ⟨_,h⟩).trans (total_eq b (k _ ⟨_,h⟩) h)⟩

end Tickets.Display
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
