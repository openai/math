module

public import OAI.NumberTheory.Langlands.AG.Bev.Cuts
public import OAI.NumberTheory.Langlands.AG.Grass.Pullback
import OAI.NumberTheory.Langlands.AG.Grass.Lift
import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.AG.QC.LocalTest
import OAI.NumberTheory.Langlands.AG.QC.TensorIso
import OAI.NumberTheory.Langlands.HasRankExact

/-! Exceptional line and open complement of a blowup. -/

namespace OAI.NumberTheory.Langlands.AG.Bev

open _root_.CategoryTheory Space QC

variable {k : Type} [CommRing k] {C Z : Space k} {i : C ⟶ Z} {Q : QC Z} {m : Q ⟶ unit Z}

private lemma cross (h : Cuts i m) {A} {x : Z A} (v w : Q.obj x) :
    (show A from m.app x v) • w = (show A from m.app x w) • v := by
  have := h.mono
  have e : tensorHom m (𝟙 Q) ≫ (tensorLid Q).hom =
      tensorHom (𝟙 Q) m ≫ (tensorRid Q).hom := by
    apply (cancel_mono m).mp
    apply tensor_hom_ext
    intro B y a b
    change m.app y ((show B from m.app y a) • b) = m.app y ((show B from m.app y b) • a)
    rw [m.app_smul, m.app_smul]
    exact mul_comm (G := B) _ _
  exact congrArg (fun f => f.app x (tmul v w)) e

private lemma ker_local (h : Cuts i m) {A : CommAlgCat.{0} k} [IsLocalRing A] (x : ProjB Q A) (v)
    (h0 : (Grass.q Q 1).app x v = 0) : m.app x.base v = 0 := by
  obtain ⟨e⟩ := Line.Frame.nonempty ⟨_,Grass.hasRank_Q Q 1⟩ x
  obtain ⟨w, hw⟩ := Grass.surjective_q Q 1 x e.vec
  let b : A := m.app x.base w
  let a : A := m.app x.base v
  have : a • e.vec = 0 := by
    rw [← hw, ← Hom.app_smul]
    rw [show a • w = b • v from cross h (x := x.base) v w, Hom.app_smul, h0, smul_zero]
  have h' := (e.coeff_smul e.vec a).symm.trans ((congrArg e.coeff this).trans e.coeff_zero)
  rw [e.coeff_vec, mul_one] at h'
  exact h'

public lemma Cuts.exceptional (h : Cuts i m) :
    ∃ χ : Grass.Q Q 1 ⟶ unit (ProjB Q), (imageIdeal χ).Defines (Grass.pullback i Q 1) := by
  let f := (QC.pull (Grass.π Q 1)).map m
  have e ⦃A⦄ (x : ProjB Q A) : ((Grass.q Q 1).appL x).ker ≤ (f.appL x).ker := by
    intro v hv
    change f.app _ _ = _
    apply eq_of_map_local
    intro B _ φ
    rw [← f.naturality, map_zero']
    apply ker_local h
    rw [QC.Hom.naturality, show (Grass.q Q 1).app x v = 0 from hv, map_zero']
  have s := Grass.surjective_q Q 1
  exact ⟨s.desc f e, by
    erw [← s.imageIdeal_comp, s.comp_desc]
    exact h.defines.pull (Grass.isPullback i Q 1).flip⟩

private lemma rank_one (h : Cuts i m) {A} (x : Z A) (hx : Function.Surjective (m.app x)) :
    HasRank A (Q.obj x) 1 := by
  refine (HasRank.self A).equiv (LinearEquiv.ofBijective (m.appL x) ⟨?_, hx⟩).symm
  obtain ⟨w, hw⟩ := hx (1 : A)
  intro a b e
  have hu v : (show A from (m.appL x) v) • w = v := by
    change (show A from m.app x v) • w = v
    rw [cross h, hw]
    exact one_smul A v
  exact (hu a).symm.trans ((congrArg (fun c : A ↦ c • w) e).trans (hu b))

private lemma uniq {A} {x y : ProjB Q A} (e : x.base = y.base)
    (r : HasRank A (Q.obj x.base) 1) : x = y := by
  obtain ⟨z,p⟩ := x; obtain ⟨z',q⟩ := y
  obtain rfl : z = z' := e
  have H (p : QuotientPoint A (Q.obj z) 1) : p.kernel = ⊥ := by
    apply bot_unique
    intro v hv
    change v = 0
    apply r.injective_of_surjective p.hasRank p.kernel.mkQ_surjective
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hv
  rw [QuotientPoint.ext ((H p).trans (H q).symm)]

public lemma Cuts.away (h : Cuts i m) :
    ∃ (U : Space k) (u : U ⟶ Z) (v : U ⟶ ProjB Q),
      OpenImm u ∧ Set.range (ptMap u) = (Set.range (ptMap i))ᶜ ∧
      IsPullback v (𝟙 U) (Grass.π Q 1) u := by
  let U := Z.onSet (imageIdeal m).good
  have e : Set.range (ptMap U.ι) = _ := range_ptMap_onSet _
  let a := (QC.pull U.ι).map m
  have ha : Surjective a :=
    imageIdeal_eq_top.mp (((imageIdeal m).pull_eq_top U.ι).mpr e.subset)
  let v := Grass.lift U.ι Q (N := unit U.space) (fun _ _ ↦ HasRank.self _) a ha
  refine ⟨_, _, v, openImm_onSet (imageIdeal m).isOpen_good, h.defines.pt_range.symm ▸ e,
    isPullback_of_app rfl (fun _ _ _ _ ↦ id) ?_⟩
  intro A x y w
  exact ⟨y, uniq w.symm (rank_one h _ (ha y)), rfl⟩

end OAI.NumberTheory.Langlands.AG.Bev
