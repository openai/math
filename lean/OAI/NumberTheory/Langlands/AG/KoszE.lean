module

public import OAI.NumberTheory.Langlands.AG.Groupoid
public import OAI.NumberTheory.Langlands.AG.Equivariant
public import OAI.NumberTheory.Langlands.AG.EStamp.StampOps

import OAI.NumberTheory.Langlands.HasRankExact

/-! # Lines and stamps in WK -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space BComplex Mesh

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {f : Y ⟶ X} (m : GD.Map H G f)
  {A : CommAlgCat.{0} k} (L N : ELine G) (s : EStamp G)

lemma ELine.bun : L.sheaf.md.Bun :=
  ⟨L.sheaf.cart_md,L.bund.property⟩

namespace WPerf

def line : WPerf X G.steps := moduleObj L.bun

lemma line_one : line (ELine.one G) = unit X G.steps := rfl

def koszE : WPerf X G.steps := pair s.e.md s.L.bun (ELine.one G).bun

lemma koszE_triangle :
    Triangle (line s.L) (unit X G.steps) (koszE s) :=
  pair_triangle s.e.md s.L.bun (ELine.one G).bun

lemma koszE_supp : (koszE s).Supp s.supp := by
  intro A h x p hx
  have ha : s.ideal.val x = ⊤ := by
    have hh : point x p ∈ s.ideal.good := not_not.mp hx
    rw [QIdeal.mem_good] at hh
    let := h.toField
    exact (@Ideal.eq_bot_or_top A _ (s.ideal.val x)).resolve_left (fun e => hh (by rw [e]; exact bot_le))
  have surj : Function.Surjective (s.e.hom.appL x) := fun v =>
    show v ∈ s.ideal.val x from ha.symm ▸ trivial
  apply isZero_pair _ _ _ _
  exact ⟨(s.L.isLine x).injective_of_surjective ((ELine.one G).isLine x) surj,surj⟩


lemma line_iso (i : L.sheaf ≅ N.sheaf) : (line L).Iso (line N) := by
  rw [iso_iff_cd]
  refine ⟨i.hom.md.single 0,fun _ x => isEqv_of_bijective ?_⟩
  exact ((EQC.forget G).mapIso i).hom.app_bijective x

end WPerf

namespace WK

def LE : WK (Set.univ : Set X.Pt) G.steps := of (WPerf.line L) (WPerf.supp_univ _)

lemma LE_one : LE (ELine.one G) = 1 := rfl

def koszE {t} (h : s.supp ⊆ t) : WK t G.steps :=
  of (WPerf.koszE s) ((WPerf.koszE_supp s).mono h)

lemma koszE_univ : koszE s (Set.subset_univ _) = 1 - LE s.L :=
  eq_sub_of_add_eq' (of_triangle _ _ _ (WPerf.koszE_triangle _)).symm

lemma LE_iso (i : L.sheaf ≅ N.sheaf) : LE L = LE N := of_iso (WPerf.line_iso _ _ i) _ _


end WK

lemma EQC.md_map_pull (M : EQC G)
    {B : CommAlgCat.{0} k} {φ : A ⟶ B} {x : Y A} {y : Y B}
    (a : H.Step φ x y) (z) :
    M.md.map (a.push m) z = ((EQC.pull m).obj M).md.map a z :=
  M.stepMap_eq (a.push m) (f.naturality φ x).symm z

namespace WPerf

lemma pull_line : pullF m.steps (line L) = line (L.pull m) := by
  change WPerf.mk _ _ _ _ _ = WPerf.mk _ _ _ _ _
  congr 1
  funext _ _ _ _ _ a
  exact map_ext (EQC.md_map_pull m L.sheaf a)

lemma pull_koszE : pullF m.steps (koszE s) = koszE (s.pull m) := by
  change WPerf.mk _ _ _ _ _ = WPerf.mk _ _ _ _ _
  congr 1
  funext _ _ _ _ _ a
  exact map_ext (fun _ => Prod.ext rfl (EQC.md_map_pull m s.L.sheaf a _))

lemma forget_line : pullF G.plainSteps (line L) = bundle L.val.bund := by
  change WPerf.mk _ _ _ _ _ = WPerf.mk _ _ _ _ _
  congr 1
  funext _ _ _ _ _ a
  exact map_ext (EQC.md_map_step L.sheaf a.down)


lemma forget_koszE :
    pullF G.plainSteps (koszE s) =
      pair (QC.mdHom s.e.hom) s.L.val.bund.bun (Bund.unit X).bun := by
  change WPerf.mk _ _ _ _ _ = WPerf.mk _ _ _ _ _
  congr 1
  funext _ _ _ _ _ a
  exact map_ext (fun _ => Prod.ext rfl (EQC.md_map_step s.L.sheaf a.down _))

end WPerf

namespace WK

lemma pull_LE : pullG m (Set.subset_univ _) (LE L) = LE (L.pull m) := by
  rw [LE, LE, pullG_of]
  congr 1
  exact WPerf.pull_line ..

lemma pull_koszE {t} (h : s.supp ⊆ t) {u} (e : ptMap f ⁻¹' t ⊆ u) :
    pullG m e (koszE s h) =
      koszE (s.pull m) (by rw [EStamp.pull_supp]; exact (Set.preimage_mono h).trans e) := by
  rw [koszE,koszE,pullG_of]
  congr 1
  exact WPerf.pull_koszE ..

lemma forget_LE : forget (LE L) = bundle L.val.bund := by
  rw [LE,bundle,forget,pullF_of]
  congr 1
  exact WPerf.forget_line ..

end WK
end OAI.NumberTheory.Langlands.AG
