module

public import OAI.NumberTheory.Langlands.AG.Tangent.Dzero
public import OAI.NumberTheory.Langlands.AG.EQC.Dual

/-!
# Dzero: untwisting line targets
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Tangent

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}


open Space
open scoped TensorProduct

section

variable {E F : QC X} {K : Type} [Field K] [Algebra k K]
variable (x : X (CommAlgCat.of k K))

lemma line_locus (h : F.IsLine) (f : E ⟶ F) :
    point x ⊥ ∈ QC.surjLocus f ↔ ¬ ∀ v, f.app x v = 0 := by
  have hr : Module.finrank K (F.obj x) = 1 := by rw [← QC.fiberRank_field, h.fiberRank]
  rw [QC.surjLocus_field]
  constructor
  · intro hs hz
    have : Subsingleton (F.obj x) := ⟨fun v w => by
      obtain ⟨v,rfl⟩ := hs v
      obtain ⟨w,rfl⟩ := hs w
      rw [hz, hz]⟩
    rw [Module.finrank_zero_of_subsingleton] at hr; cases hr
  · intro h y
    obtain ⟨v, hv⟩ := not_forall.mp h
    obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hv).mp hr y
    exact ⟨c • v, f.app_smul x c v⟩

lemma curry_locus {L : Bund X} (h : L.obj.IsLine) (hF : F.IsLine)
    (f : E.tensor L.obj ⟶ F) : QC.surjLocus (QC.curry L f) = QC.surjLocus f := by
  have h' : (QC.homObj L F).IsLine := QC.HasRank.homObj h hF
  ext t
  induction t using Pt.inductionField with
  | _ K x =>
    rw [line_locus x h', line_locus x hF, not_iff_not]
    constructor
    · intro hf v
      induction v using TensorProduct.inductionOn with
      | tmul e l => rw [← QC.happ_curry L, hf, QC.zero_happ]
      | add _ _ ih jh => rw [QC.Hom.app_add, ih, jh, add_zero]
    · intro hf v
      exact QC.happ_ext (fun e => by rw [QC.happ_curry, hf, QC.zero_happ])

lemma surj_iff_locus (h : F.IsBundle) (f : E ⟶ F) :
    QC.Surjective f ↔ ∀ t, t ∈ QC.surjLocus f := by
  constructor
  · intro hf t
    induction t using Pt.inductionField with
    | _ _ x => rw [QC.surjLocus_field]; exact hf x
  · intro hf _ x
    exact (h.isFinite.surj_iff f x).mpr (fun _ => hf _)

lemma locus_comp_le {D : QC X} (f : D ⟶ E) (g : E ⟶ F) :
    QC.surjLocus (f ≫ g) ⊆ QC.surjLocus g := by
  intro t
  induction t using Pt.inductionField with
  | _ _ x =>
    rw [QC.surjLocus_field, QC.surjLocus_field]
    exact fun h y => (h y).imp' (f.app x) (fun _ => id)

end

variable {M : Span G} {N : Span H}

@[simp] lemma wt_mul (L K : ELine G) : wt (L.mul K) = wt L + wt K := by simp [wt]
@[simp] lemma wt_dual (L : ELine G) : wt L.dual = -wt L := by simp [wt]
@[simp] lemma wt_one : wt (ELine.one G) = 0 := by simp [wt]

lemma wt_eq {L K : ELine G} (e : L.sheaf ≅ K.sheaf) : wt L = wt K :=
  congrArg RealCoeff.of (ELine.cls_eq e)

section

variable {E : EQC G}

def toUnit (L : ELine G) (s : E ⟶ L.sheaf) : E.tensor L.dual.sheaf ⟶ EQC.unit G :=
  EQC.uncurry (s ≫ (EQC.bidualIso L.bund).hom)

lemma curry_toUnit (L : ELine G) (s : E ⟶ L.sheaf) :
    s ≫ (EQC.bidualIso L.bund).hom = EQC.curry L.dual.bund (toUnit L s) :=
  (EQC.curry_uncurry _).symm

lemma toUnit_zero {L : ELine G} {s : E ⟶ L.sheaf} (e : (toUnit L s).hom = 0) : s = 0 := by
  have : toUnit L s = 0 := EQC.hom_ext e
  rw [← cancel_mono (EQC.bidualIso L.bund).hom, curry_toUnit, this, Limits.zero_comp]
  exact EQC.curry_zero _

set_option backward.isDefEq.respectTransparency.types false in
lemma locus_toUnit (L : ELine G) (s : E ⟶ L.sheaf) :
    QC.surjLocus (toUnit L s).hom ⊆ QC.surjLocus s.hom := by
  have eq : QC.surjLocus (s ≫ (EQC.bidualIso L.bund).hom).hom =
      QC.surjLocus (toUnit L s).hom := by
    rw [curry_toUnit]
    exact curry_locus (L := L.dual.bund.val) L.dual.isLine (ELine.one G).isLine _
  rw [← eq]
  intro t
  induction t using Pt.inductionField with
  | _ _ x =>
    rw [QC.surjLocus_field, QC.surjLocus_field]
    intro h y
    let e := (EQC.forget G).mapIso (EQC.bidualIso L.bund)
    obtain ⟨z,hz⟩ := h (e.hom.app x y)
    refine ⟨z, ?_⟩
    change e.hom.app x (s.hom.app x z) = e.hom.app x y at hz
    simpa only [← QC.comp_app, Iso.hom_inv_id, QC.id_app, Category.assoc,
      Category.comp_id] using! congrArg (e.inv.app x) hz

def ImageLine (M : Span G) (L : ELine G) (s : E ⟶ L.sheaf) : Prop :=
  s = 0 ∨
    (Dense (QC.surjLocus s.hom) ∧ ∃ (K : ELine G)
      (u : E ⟶ K.sheaf) (v : K.sheaf ⟶ L.sheaf),
      wt K ∈ M ∧ QC.Surjective u.hom ∧ s = u ≫ v)

lemma imageLine_of_principal (L : ELine G) (hL : wt L ∈ M) (s : E ⟶ L.sheaf)
    (h : Principal M (toUnit L s)) : ImageLine M L s := by
  rcases h with h | ⟨hd,K,u,v,hK,hu,e⟩
  · exact .inl (toUnit_zero h)
  let T : ELine G := ⟨EQC.homObj L.dual.bund K.sheaf,
    QC.HasRank.homObj (E := L.dual.bund.val) L.dual.isLine K.isLine⟩
  refine .inr ⟨hd.mono (locus_toUnit L s), T, EQC.curry L.dual.bund u,
    EQC.homObjMap _ _ (𝟙 _) v ≫ (EQC.bidualIso L.bund).inv, ?_, ?_, ?_⟩
  · have : wt T = wt (L.dual.dual.mul K) := wt_eq (EQC.dualTensorIso L.dual.bund K.sheaf).symm
    rw [this, wt_mul, wt_dual, wt_dual, neg_neg]
    exact M.add_mem hL hK
  · apply (surj_iff_locus T.isLine.isBundle _).mpr
    have : QC.surjLocus (EQC.curry L.dual.bund u).hom = QC.surjLocus u.hom :=
      curry_locus (L := L.dual.bund.val) L.dual.isLine K.isLine u.hom
    rw [this]
    exact (surj_iff_locus K.isLine.isBundle _).mp hu
  · erw [← Category.assoc, ← EQC.curry_post, ← e, ← curry_toUnit]
    exact (Iso.eq_comp_inv (EQC.bidualIso L.bund)).mpr rfl

lemma Dzero.image (L : ELine G) (hL : wt L ∈ M) (s : E ⟶ L.sheaf) (hE : E.val.IsBundle)
    {z : Chars M}
    (h : ∀ {Y : Space k} {H : GD Y} {N : Span H} (i : Test M N), Reduced Y →
      ImageLine N (L.pull i.g) ((EQC.pull i.g).map s) → Dzero N (i.pull z)) :
    Dzero M z := by
  apply Dzero.principal (hE.tensor L.dual.isLine.isBundle) (toUnit L s)
  intro Y H N i hy e
  exact h i hy (imageLine_of_principal _ (i.measured hL) _ e)

lemma Dzero.difference (L K : ELine G) (hL : wt L ∈ M) (hK : wt K ∈ M)
    (s : L.sheaf ⟶ K.sheaf) {z : Chars M}
    (h : ∀ {Y : Space k} {H : GD Y} {N : Span H} (i : Test M N), Reduced Y →
      (EQC.pull i.g).map s = 0 → Dzero N (i.pull z)) :
    Dzero M ((charLine L hL - charLine K hK) * z) := by
  have hm : wt (L.mul K.dual) ∈ M := by
    rw [wt_mul, wt_dual]
    exact M.add_mem hL (M.neg_mem hK)
  have : charLine L hL - charLine K hK = charLine (L.mul K.dual) hm := by
    rw [charLine, charLine, charLine, ← map_sub]
    congr 1
    exact Subtype.ext (by simp [sub_eq_add_neg])
  rw [this]
  apply Dzero.append _ _ (toUnit K s)
  intro Y H N i hy e
  exact h i hy (toUnit_zero (L := K.pull i.g) e)

end

end OAI.NumberTheory.Langlands.AG.Tangent
