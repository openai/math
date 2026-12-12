module

public import OAI.AlgebraicGeometry.ZilberPink.AG.QPt
public import OAI.AlgebraicGeometry.ZilberPink.AG.Subtype
import OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.LocallyClosed
import OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.Product

/-!
# Defined subvarieties
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

lemma immersion_iso {A B C : Scheme.{0}} [_root_.AlgebraicGeometry.IsReduced A]
    [_root_.AlgebraicGeometry.IsReduced B] (a : A ⟶ C) (b : B ⟶ C)
    [IsImmersion a] [IsImmersion b] (h : range a = range b) :
    ∃ i : A ⟶ B, IsIso i ∧ i ≫ b = a := by
  obtain ⟨i,hi⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.lift_of_range_subset a b h.subset
  obtain ⟨j,hj⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.lift_of_range_subset b a h.symm.subset
  exact ⟨i, ⟨j, by rw [← cancel_mono a, Category.assoc, hj, hi, Category.id_comp],
    by rw [← cancel_mono b, Category.assoc, hi, hj, Category.id_comp]⟩, hi⟩

variable {X Y : Type} [Var X] [Var Y] [QForm Y]

-- As in Geo.Deligne.BaseChange and many places in release.
lemma range_pull {A B C D : Scheme.{0}} {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    (h : IsPullback a b c d) : range a = c ⁻¹' range d := by
  rw [← Scheme.Pullback.range_fst, ← h.isoPullback_inv_fst]
  exact (h.isoPullback.inv.surjective.range_comp a).symm

lemma QMorph.exists_with_of_comm [QForm X] {f : X → Y} (hf : Morph f)
    (j : qmodel X ⟶ qmodel Y) (h : (qcart X).Comm (qcart Y) hf.arrow j)
    {P : MorphismProperty Scheme.{0}} (hj : P j.hom) :
    ∃ hq : QMorph f, P hq.arrow.hom := by
  have e : qonPts j = f := (qonPts_comm h).trans hf.onPts_arrow
  rw [← e]
  exact ⟨qmorph_qonPts j, by rw [arrow_qonPts]; exact hj⟩

lemma Imm.exists_qform_arrow {f : X → Y} (hf : Imm f) (h : Defined (range f)) :
    ∃ (_ : QForm X) (hq : QMorph f), IsImmersion hq.arrow.hom := by
  obtain ⟨T,j,rT,hj,rj⟩ := exists_reduced_sub _ _ (hf.zlc_range.qsch_lc h)
  let u := Sp.map (algebraMap qbar ℂ)
  let Tc := T.baseChange u
  let c := T.cart u
  let a := c.liftMap (qcart Y) j
  have ha : c.Comm (qcart Y) a j := c.comm_liftMap (qcart Y) j
  have : IsImmersion a.hom := MorphismProperty.of_isPullback ha.pb hj
  have := hf.prop
  have : _root_.AlgebraicGeometry.IsReduced Tc.X := OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.red_prod T u
  obtain ⟨i,hi,ei⟩ := immersion_iso hf.morph.arrow.hom a.hom (by
    rw [range_pull ha.pb.flip, rj, ← h.sch_eq hf.morph.zk_range, sch_range hf.morph])
  have sq : IsPullback i (model X).π Tc.π (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [Category.comp_id, ← a.over, ← Category.assoc, ei, hf.morph.arrow.over]⟩
  let : QForm X := ⟨T, i ≫ c.hom, by simpa only [Category.id_comp] using sq.paste_horiz c.pb⟩
  have comm : (qcart X).Comm (qcart Y) hf.morph.arrow j := by
    rw [SFT.Cart.Comm, ← ei, Category.assoc, ha.eq, ← Category.assoc]
    rfl
  exact ⟨_, QMorph.exists_with_of_comm hf.morph j comm hj⟩

lemma Imm.exists_qform {f : X → Y} (hf : Imm f) (h : Defined (range f)) :
    ∃ _ : QForm X, QMorph f := by
  obtain ⟨q,hq,-⟩ := hf.exists_qform_arrow h
  exact ⟨q,hq⟩

lemma exists_qform_subtype (s : Set Y) [Fact (ZLC s)] [h : Fact (Defined s)] :
    ∃ _ : QForm ↥s, QMorph (Subtype.val : s → Y) :=
  imm_val.exists_qform (Subtype.range_val.symm ▸ h.out)

instance qformSubtype (s : Set Y) [Fact (ZLC s)] [Fact (Defined s)] : QForm ↥s :=
  (exists_qform_subtype s).choose

variable {s : Set Y} [Fact (ZLC s)] [Fact (Defined s)]

@[fun_prop] lemma qmorph_val : QMorph (Subtype.val : s → Y) :=
  (exists_qform_subtype s).choose_spec

@[simp] lemma qconj_val (σ : QGal) (x : s) : (qconj σ x).val = qconj σ x.val :=
  (qmorph_val.qconj_apply σ x).symm

@[simp] lemma qpt_subtype (x : s) : QPt x ↔ QPt x.val :=
  ⟨qmorph_val.map_qpt, fun h σ => Subtype.ext (by rw [qconj_val, h])⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
