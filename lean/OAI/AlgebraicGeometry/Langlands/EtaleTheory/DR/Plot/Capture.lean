module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Plot
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm
public import OAI.NumberTheory.Langlands.AG.SpaceRed
import OAI.NumberTheory.Langlands.AG.Section

/-! # Functions on plots -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Plot

open CategoryTheory NumberTheory.Langlands.AG Space Gm

variable {X Y : Spc} (a : Plot X) (b : Plot Y)

def capture : Func X →+* a.A := Func.test a.x

lemma capture_bij : Function.Bijective a.capture := by
  have h : Function.Bijective (Func.pull a.x) := by
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨Func.pull (inv a.x),fun z => ?_,fun z => ?_⟩
    · change Func.pull (inv a.x ≫ a.x) z = _
      rw [IsIso.inv_hom_id]; rfl
    · change Func.pull (a.x ≫ inv a.x) z = _
      rw [IsIso.hom_inv_id]; rfl
  exact (Func.eval_id_bijective _).comp h

lemma capture_map (f : Y ⟶ X) (s : Func X) :
    a.ringMap b f (a.capture s) = b.capture (Func.pull f s) :=
  (Func.test_sp _ _ _).trans (congrArg (fun z => Func.test z s) (a.w b f).symm)

def pt : X (aff a.A) := a.x.app (𝟙 _)

lemma ofPoint_pt : ofPoint a.pt = a.x := ofPoint_app_id _

lemma capture_eval (s : Func X) : a.capture s = Func.eval a.pt s := rfl

lemma pt_surj : Function.Surjective (point a.pt) := by
  intro p
  refine ⟨ptSpec _ (ptMap (inv a.x) p),?_⟩
  rw [← ptMap_ofPoint,ofPoint_pt,← ptMap_comp,IsIso.inv_hom_id,ptMap_id]

lemma zero_on_dense {d : Set X.Pt} (hx : Reduced X) (hd : Dense d)
    (c : a.A) (h : ∀ p ∈ d, ∃ (Y : Spc) (f : Y ⟶ X) (b : Plot Y),
      p ∈ Set.range (ptMap f) ∧ a.ringMap b f c = 0) : c = 0 := by
  obtain ⟨s,rfl⟩ := a.capture_bij.2 c
  have : s = 0 := by
    refine (QC.Line.one X).zero_of_dense_zeroSet s hx (hd.mono ?_)
    intro p hp
    obtain ⟨_,f,b,⟨q,rfl⟩,e⟩ := h p hp
    obtain ⟨r,rfl⟩ := b.pt_surj q
    rw [ptMap_point]
    rw [capture_map] at e
    exact QC.Sec.mem_zeroSet s e r
  rw [this,map_zero]

lemma ringMap_injective (hx : Reduced X) (f : Y ⟶ X)
    (hd : DenseRange (ptMap f)) : Function.Injective (a.ringMap b f) :=
  (injective_iff_map_eq_zero _).mpr fun c e =>
    a.zero_on_dense hx hd c fun _ h => ⟨_,f,b,h,e⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Plot
