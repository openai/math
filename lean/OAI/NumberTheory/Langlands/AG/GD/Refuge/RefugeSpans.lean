module

public import OAI.NumberTheory.Langlands.AG.GD.Refuge
public import OAI.NumberTheory.Langlands.AG.EQC.Spans
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.EQCDescent
import OAI.NumberTheory.Langlands.AG.GD.Transform.EQCTransform
import OAI.NumberTheory.Langlands.FiniteDesc
import OAI.NumberTheory.Langlands.AG.QC.TensorExact

/-! # Generation after refuge -/

public section

namespace OAI.NumberTheory.Langlands.AG.GD.Refuge
open _root_.CategoryTheory Filter

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}
  {f : X ⟶ Y} {a : Map G H f}


lemma discrete_spans {M : EQC (discrete X)} {n : ℕ} {s : Fin n → M.val.Sec}
    (g : QC.Generates s) : M.Spans n := by
  let t : Fin n → (EQC.unit (discrete X) ⟶ M) := fun i =>
    ⟨(s i).hom, by
      rintro _ _ _ x ⟨rfl,rfl⟩ v
      exact (M.act_id ((s i).hom.app x v)).symm⟩
  refine ⟨t, fun _ x => ?_⟩
  change Submodule.span _ (Set.range fun i => (s i).hom.app x 1) = _
  simpa using g x

variable [AmpleAPI]

lemma ample_spans {M : EQC (discrete X)} (hf : M.val.IsFinite)
    {L : ELine (discrete X)} (h : Ample L.val) :
    ∀ᶠ n : ℤ in atTop, ∃ d, (M.tensor (L.pow n).sheaf).Spans d := by
  have := h.isScheme
  have := h.compact
  filter_upwards [h.eventually_generated hf] with n g
  obtain ⟨d,_,s⟩ := g.finite (hf.tensor (fun _ x => ((L.pow n).isLine.isBundle x).finite))
  exact ⟨d,discrete_spans s⟩



lemma Polar.spans {s : Refuge a} {L : ELine H} (p : s.Polar L)
    (M : EQC H) (hf : M.val.IsFinite) :
    ∀ᶠ n : ℤ in atTop, ∃ d, ((EQC.pull a).obj (M.tensor (L.pow n).sheaf)).Spans d := by
  obtain ⟨K,h,⟨e⟩⟩ := p
  let F := EQC.pull s.r.forget
  let N := (EQC.pull s.r.map).obj M
  have : F.IsEquivalence := (ff_restrict ..).pull_isEquivalence s.r.cover
  let P := F.objPreimage N
  let r : F.obj P ≅ N := F.objObjPreimageIso N
  have f : P.val.IsFinite := by
    refine s.r.cover.joint.isFinite fun _ A x => ?_
    have : Module.Finite A (((EQC.forget _).obj N).obj x) := (hf.pull s.r.tgt) x
    exact Module.Finite.equiv (QC.appEquiv ((EQC.forget _).mapIso r).symm x)
  filter_upwards [ample_spans f h] with n g
  obtain ⟨d,w⟩ := g
  obtain ⟨i⟩ : Nonempty (((K.pow n).pull s.r.forget).sheaf ≅
      ((L.pow n).pull s.r.map).sheaf) :=
    (ELine.cls_eq_iff _ _).mp (by
      rw [ELine.pull_pow, ELine.pull_pow, ELine.cls_pow, ELine.cls_pow,
          (ELine.cls_eq_iff _ _).mpr ⟨e⟩])
  have v := ((w.pull s.r.forget).iso (EQC.tensorIso r i)).pull s.map
  exact ⟨d,v.iso (s.agrees.some.iso.app (M.tensor (L.pow n).sheaf))⟩

end OAI.NumberTheory.Langlands.AG.GD.Refuge
