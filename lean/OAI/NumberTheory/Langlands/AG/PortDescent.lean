module

public import OAI.NumberTheory.Langlands.AG.Cup.Port
public import OAI.NumberTheory.Langlands.AG.EQCDescent
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.PicEquivalence
import OAI.NumberTheory.Langlands.AG.Cup.Factor

/-!
# Port descent

An fpqc equivalence which preserves irreducibility and the charted
condition on tests reflects port membership.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space GD

section

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
variable {f : X ⟶ Y} (F : Map G H f) [(EQC.pull F).IsEquivalence]

open scoped TensorProduct in
lemma GD.linePull_bijective : Function.Bijective (linePull F) := by
  let q : EPic H ≃ₗ[ℤ] EPic G :=
    LinearEquiv.ofBijective (EPic.pull F).toIntLinearMap (EPic.pull_bijective F)
  let e := TensorProduct.congr (LinearEquiv.refl ℤ ℝ) q
  have : (linePull F : H.lineR → G.lineR) = e := by
    funext z
    induction z using TensorProduct.inductionOn with
    | add _ _ ih ih' => rw [map_add,map_add,ih,ih']
    | tmul r x =>
      rw [linePull_tmul]
      unfold e
      rw [TensorProduct.congr_tmul]
      rfl
  rw [this]
  exact e.bijective

set_option backward.isDefEq.respectTransparency.types false in
lemma Cup.Stroke.exists_desc (D : Stroke G) :
    ∃ E : Stroke H, (E.pull F).Same D := by
  obtain ⟨L,⟨e⟩⟩ := D.L.exists_descEquiv F
  let s : EQC.unit G ⟶ D.L.sheaf := ⟨D.s.hom, by
    intro _ _ _ _ h v
    change _ • D.s.eval _ = D.L.sheaf.act h (v • D.s.eval _)
    rw [map_smul,D.invariant h]; rfl⟩
  obtain ⟨t,ht⟩ := (EQC.pull F).map_surjective
    (X := EQC.unit H) (Y := L.sheaf) (s ≫ e.inv)
  have eq : (EQC.pull F).map t ≫ e.hom = s := by rw [ht]; simp
  let E : Stroke H := ⟨L, .ofHom t.hom, fun _ _ _ _ h => (t.app_act h 1).symm⟩
  refine ⟨E,e,?_⟩
  change QC.Sec.ofHom (((EQC.pull F).map t ≫ e.hom).hom) = D.s
  rw [eq]
  exact QC.Sec.ofHom_hom _

end

namespace Cup

variable {k : Type} [Field k] {X Y Z : Space k} {G : GD X} {H : GD Y}
variable {f : X ⟶ Y}

/-- Cover preserving irreducible tests. -/
structure PortCover (f : X ⟶ Y) : Prop where
  surj : FpqcSurj f
  tests {Z W : Space k} {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}
    (s : IsPullback a b f g) (hz : Charted Z) (hi : IrreducibleSpace Z.Pt) :
    Charted W ∧ IrreducibleSpace W.Pt

lemma PortCover.base (h : PortCover f) {W : Space k}
    {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z} (s : IsPullback a b f g) :
    PortCover b where
  surj := h.surj.base s
  tests t := h.tests (t.paste_horiz s)

open Port

private def candidate : Family k := fun Y H =>
  {z | ∃ (X : Space k) (G : GD X) (f : X ⟶ Y) (F : Map G H f),
    PortCover f ∧ F.FF ∧ linePull F z ∈ port G}

variable [ChartDimAPI k]

private lemma mem_from (hc : PortCover f) {F : Map G H f} (hF : F.FF)
    {z : H.lineR} (hz : linePull F z ∈ port G)
    (hx : Charted X) [IrreducibleSpace X.Pt]
    {y : Y.Pt} (hy : Dense ({y} : Set Y.Pt)) :
    z ∈ fromStrokes (candidate Y H) y := by
  have := hF.pull_isEquivalence hc.surj
  have := hx.quasiSober
  let x := genericPoint X.Pt
  have sub : port G ≤ (fromStrokes (candidate Y H) y).map (linePull F) := by
    refine (port_span G hx x (dense_iff_closure_eq.mpr (genericPoint_closure _))).trans
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨hd,D,rfl,hD⟩
    obtain ⟨E,e⟩ := D.exists_desc F
    rw [← e.cl_eq,E.cl_pull] at hd ⊢
    refine ⟨_,fromStrokes_mem E ⟨X,G,f,F,hc,hF,hd⟩ ?_,rfl⟩
    intro h
    rw [← e.zeros_eq,E.zeros_pull] at hD
    exact hD (closure_minimal (Set.singleton_subset_iff.mpr h) E.closed (hy _))
  obtain ⟨_,hz',e⟩ := sub hz
  exact (linePull_bijective F).injective e ▸ hz'

private lemma candidate_le : candidate ≤ step (candidate (k := k)) := by
  rintro Y H y ⟨X,G,f,F,hc,hF,hy⟩ Z I g P hz z hd
  have hi : IrreducibleSpace Z.Pt := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hd.closure_eq]
    exact isIrreducible_singleton.closure
  have s := pb.isPullback f g
  obtain ⟨hw,_⟩ := hc.tests s hz hi
  let R := I.restrictMap (pb.snd f g)
  obtain ⟨L,e⟩ := hF.exists_lift (R.trans P) (pb.fst ..) s.w
  have he : Agree (L.trans F) (R.trans P) := ⟨s.w,e⟩
  refine mem_from (hc.base s) (F := R) (ff_restrict ..) ?_ hw hd
  rw [← linePull_trans, ← he.line, linePull_trans]
  exact port_pull hy L

lemma PortCover.iff (hc : PortCover f) {F : Map G H f} (hF : F.FF) {z : H.lineR} :
    linePull F z ∈ port G ↔ z ∈ port H := by
  refine ⟨fun h => ?_, fun h => port_pull h F⟩
  change z ∈ (port H : Set H.lineR)
  rw [port_eq]
  exact step.le_gfp candidate_le Y H ⟨_,_,_,_,hc,hF,h⟩

end Cup
end OAI.NumberTheory.Langlands.AG
