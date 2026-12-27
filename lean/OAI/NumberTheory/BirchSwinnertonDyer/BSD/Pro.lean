module
public import OAI.NumberTheory.BirchSwinnertonDyer.IndBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.Constants
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Stabilize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Stencil

/-!
# Constants for the outer pro formalism

Wrappers in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Pro` allow reasoning by exact sequences and parts.
Apply to formal cochain homology in the stable range, and low cycles.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ZeroObject

namespace BSD.SharedCat

variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z T U : Pro C}

local notation "K" => Pro.const.essImage

namespace Pro

theorem constant_retract (r : Retract X Y) (hy : K Y) : K X := by
  obtain ⟨A,⟨e⟩⟩ := hy
  exact essImage_of_retract_obj _ (r.trans ⟨e.inv,e.hom,by simp⟩)

theorem constant_zero (hx : IsZero X) : K X :=
  ⟨0,⟨(Pro.const.map_isZero (isZero_zero _)).iso hx⟩⟩

theorem constant_five {a : X ⟶ Y} {b : Y ⟶ Z} {c : Z ⟶ T} {d : T ⟶ U}
    (e : ExactPair a b) (f : ExactPair b c) (g : ExactPair c d)
    (hx : K X) (hy : K Y) (ht : K T) (hu : K U) : K Z := by
  rw [← isIso_dup_iff] at hx hy ht hu ⊢
  exact (e.map _).five (f.map _) (g.map _) (e.map _) (f.map _) (g.map _) _ _ _ _ _
    (dup.naturality _).symm (dup.naturality _).symm (dup.naturality _).symm
    (dup.naturality _).symm inferInstance hy ht inferInstance

private lemma z : K (0 : Pro C) := constant_zero (isZero_zero _)

private lemma ep (f : X ⟶ Y) [h : Epi f] : ExactPair f (0 : Y ⟶ 0) :=
  ⟨comp_zero,(ShortComplex.exact_iff_epi _ rfl).mpr h⟩

private lemma mon (f : X ⟶ Y) [h : Mono f] : ExactPair (0 : 0 ⟶ X) f :=
  ⟨zero_comp,(ShortComplex.exact_iff_mono _ rfl).mpr h⟩

theorem constant_kernel {a : X ⟶ Y} {b : Y ⟶ Z} (e : ExactPair a b) [Mono a]
    (hy : K Y) (hz : K Z) : K X :=
  constant_five ⟨zero_comp,ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _)⟩
    (mon _) e z z hy hz

theorem constant_cokernel {a : X ⟶ Y} {b : Y ⟶ Z} (e : ExactPair a b) [Epi b]
    (hx : K X) (hy : K Y) : K Z :=
  constant_five e (ep _)
    ⟨comp_zero,ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _)⟩ hx hy z z

variable (L : CochainComplex (Pro C) ℤ) (i : ℤ)

theorem constant_cycles (h : K (L.X i)) (h' : K (L.X (i+1))) :
    K (L.cycles i) :=
  constant_kernel (.of_isKernel _ (L.cyclesIsKernel i (i+1) (by simp))) h h'

theorem constant_homology (p : K (L.X (i-1))) (h : K (L.X i)) (h' : K (L.X (i+1))) :
    K (L.homology i) :=
  constant_cokernel (.of_isCokernel _ (L.homologyIsCokernel (i-1) i (by simp))) p
    (constant_cycles _ _ h h')

theorem constant_cycles_next (c : K (L.cycles (i-1))) (h : K (L.X (i-1)))
    (H : K (L.homology i)) : K (L.cycles i) := by
  refine constant_five (a := L.iCycles _) ?_
    (.of_isCokernel _ (L.homologyIsCokernel (i-1) i (by simp))) (ep _) c h H z
  apply (exactPair_comp_mono_iff (L.iCycles i)).mp
  rw [L.toCycles_i]
  exact .of_isKernel _ (L.cyclesIsKernel (i-1) i (by simp))

theorem constant_cycles_first (h : IsZero (L.X (i-1))) (H : K (L.homology i)) :
    K (L.cycles i) :=
  constant_cycles_next L i (constant_zero (IsZero.of_mono (L.iCycles _) h)) (constant_zero h) H

end Pro

theorem Parts.constant {I : Type*} {A : I → Pro C}
    (p : Parts A X) (h : ∀ i, K (A i)) : K X := by
  simp_rw [← Pro.isIso_dup_iff] at h ⊢
  exact (p.map _).isIso_diag (p.map _)
    (fun i => asIso (Pro.dup.app (A i))) (fun i => Pro.dup.naturality _)

end BSD.SharedCat

namespace BSD.P3.Stars
open SharedCat
universe v u

variable {ι G : Type} [LinearOrder ι] [Group G] {p : Aster ι G → Prop}
variable {C : Type u} [Category.{v} C] [Abelian C] (X : Subtype p ⥤ C)

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Sample

variable (S : Sample p) (d i : ℤ)

theorem constant_term :
    Pro.const.essImage (((S.cochain d).obj (X ⋙ Pro.const)).X i) :=
  (((simplex S.block).offset d).parts (S.stars ⋙ X ⋙ Pro.const) i).constant
    (fun _ => ⟨_,⟨Iso.refl _⟩⟩)

theorem constant_cycles :
    Pro.const.essImage (((S.cochain d).obj (X ⋙ Pro.const)).cycles i) :=
  Pro.constant_cycles _ _ (S.constant_term ..) (S.constant_term ..)

theorem constant :
    Pro.const.essImage (((S.cochain d).obj (X ⋙ Pro.const)).homology i) :=
  Pro.constant_homology _ _ (S.constant_term ..) (S.constant_term ..) (S.constant_term ..)

end Sample

namespace FaceLimit

variable {X} (F : FaceLimit (X ⋙ Pro.const)) {b : Base ι G} {ℓ : ℝ} {bw : ι → ℝ}
variable (h : Stable (X ⋙ Pro.const) b ℓ bw) {J : Finset ι} (hj : ↑J ⊆ b.axes)

include h hj

theorem constant (d i : ℤ) (size : i - d + 2 ≤ J.card) :
    Pro.const.essImage (((faceCochain d J).obj F.diagram).homology i) := by
  have : AB5OfSize.{0,0} (Ind Cᵒᵖ) := AB5OfSize_shrink.{0,0,v,v} _
  obtain ⟨m,s,t⟩ := exists_firm b J hj h.stage.pos bw
  let A : Sample p := ⟨J,⟨m,fun x => h.stage.short_le _ (s x)⟩⟩
  obtain ⟨⟨r,w⟩⟩ := F.split_eval h A t d i size
  exact Pro.constant_retract ⟨_,r,w⟩ (A.constant ..)

theorem constant_vertices :
    Pro.const.essImage ((F.low J).X 0) := by
  have hi : ∀ i : J, p (.single i.val) := by
    intro i
    refine h.stage.short_le _ ⟨⟨?_,fun _ => b.palette.const _⟩,?_⟩
    · simpa [Aster.single] using hj i.prop
    · simp [Aster.Leaf,Aster.single]
  exact (F.vertParts J hi).constant (fun _ => ⟨_,⟨Iso.refl _⟩⟩)

theorem constant_cycles_zero (size : 3 ≤ J.card) :
    Pro.const.essImage ((F.low J).cycles 0) := by
  refine Pro.constant_cycles_first _ _ ?_ (F.constant h hj _ _ (by omega))
  rw [IsZero.iff_id_eq_zero]
  refine faceCochain.π_ext _ _ _ fun s e => ?_
  have := Finset.card_pos.mpr s.prop.2
  omega

theorem constant_cycles_one (size : 4 ≤ J.card) :
    Pro.const.essImage ((F.low J).cycles 1) :=
  Pro.constant_cycles_next _ _ (F.constant_cycles_zero h hj (by omega))
    (F.constant_vertices h hj) (F.constant h hj _ _ (by omega))

end FaceLimit
end BSD.P3.Stars

end OAI.NumberTheory.BirchSwinnertonDyer
