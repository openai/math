module

public import OAI.NumberTheory.Langlands.AG.Lyn.Pole
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.StampOps
public import OAI.NumberTheory.Langlands.AG.ImClosed
public import OAI.NumberTheory.Langlands.AG.Cartier
public import OAI.NumberTheory.Langlands.AG.LineFacts
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Scale
import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame

/-! # Sections of the projective line given on a chart -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Lyn

open _root_.CategoryTheory Space QC

variable {k : Type} [CommRing k] {X : Space k} {A : CommAlgCat.{0} k}
variable (i : Fin 2) (s : (unit X).Sec)

def graph : X ⟶ Lyn X := Bar.lift (𝟙 X) s ≫ chart X i

@[simp] lemma graph_π : graph i s ≫ π X = 𝟙 X := rfl

lemma graph_zero : graph i (0 : (unit X).Sec) = pole X i := rfl

def cut : (O1 X).sheaf.Sec :=
  Xc X i.rev - (Xc X i).map ((s.pullUnit (π X)).scaleEnd _)

lemma eval_cut (y : Lyn X A) :
    (cut i s).eval y = (Xc X i.rev).eval y - (s.eval y.base : A) • (Xc X i).eval y := rfl

lemma coeff_cut (x : Bar X A) :
    (frame i x).coeff ((cut i s).eval _) = x.2 () - s.eval x.1 := by
  rw [eval_cut, Line.Frame.coeff_sub, Line.Frame.coeff_smul,
    frame_self, mul_one, frame_ne x (rev_ne i)]
  rfl

lemma graph_mem (y : Lyn X A) :
    (∃ x, (graph i s).app x = y) ↔ (cut i s).eval y = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    let z := (Bar.lift (𝟙 X) s).app x
    change (cut i s).eval ((chart X i).app z) = 0
    apply (frame i z).coeff_injective
    rw [coeff_cut, Line.Frame.coeff_zero]
    exact sub_self _
  · rw [eval_cut, sub_eq_zero]
    intro hy
    have h : (O1 X).IsFrame ((Xc X i).eval y) := by
      refine Line.isFrame_iff_span.mpr (top_unique ?_)
      have hs : Submodule.span A (Set.range fun j => (Xc X j).eval y) = ⊤ :=
        ProjSpace.span_coord y
      rw [← hs, Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      by_cases e : j = i
      · subst j; exact Submodule.subset_span rfl
      beta_reduce
      rw [eq_rev e, hy]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hf : h.frame.coeff ((Xc X i).eval y) = 1 := by
      simpa only [Line.IsFrame.vec_frame] using h.frame.coeff_vec
    refine ⟨y.base, frame_ext i ((Bar.lift (𝟙 X) s).app y.base) y rfl h.frame hf ?_⟩
    intro j e
    rw [eq_rev e, hy, Line.Frame.coeff_smul, hf, mul_one]
    rfl

lemma graph_defines :
    (QIdeal.Stamp.ofSec (O1 X) (cut i s)).ideal.Defines (graph i s) where
  mono := mono_of_mono_fac (graph_π i s)
  mem y := by rw [QIdeal.Stamp.val_ofSec_bot, graph_mem]

lemma graph_ideal :
    imIdeal (graph i s) = (QIdeal.Stamp.ofSec (O1 X) (cut i s)).ideal :=
  (graph_defines i s).imIdeal_eq

lemma graph_closed : ClosedImm (graph i s) :=
  (graph_defines i s).closedImm

lemma graph_val (x : Bar X A) :
    (imIdeal (graph i s)).val ((chart X i).app x) =
      Ideal.span {x.2 () - s.eval x.1} := by
  rw [graph_ideal, QIdeal.Stamp.val_ofSec _ _ (frame i x), coeff_cut]

lemma pole_val (x : Bar X A) :
    (imIdeal (pole X i)).val ((chart X i).app x) = Ideal.span {x.2 ()} := by
  rw [← graph_zero, graph_val]
  exact congrArg (fun y : A => Ideal.span {y}) (sub_zero _)

lemma cut_zero : cut i (0 : (unit X).Sec) = Xc X i.rev := by
  ext A y
  rw [eval_cut]
  change _ - (0 : A) • _ = _
  rw [zero_smul, sub_zero]

lemma pole_ideal :
    imIdeal (pole X i) = (QIdeal.Stamp.ofSec (O1 X) (Xc X i.rev)).ideal := by
  rw [← graph_zero, graph_ideal, cut_zero]

lemma pole_closed : ClosedImm (pole X i) := graph_closed i 0

lemma graph_pic (h : (imIdeal (graph i s)).Stamped) :
    (imIdeal (graph i s)).pic = (O1 X).cls := by
  rw [h.pic_eq _ (graph_ideal i s).symm, QIdeal.Stamp.L_ofSec, Line.cls_dual, neg_neg]

lemma eq_graph_of_chart {a : X ⟶ Bar X} (ha : a ≫ Bar.π X = 𝟙 X) :
    a ≫ chart X i = graph i ((Bar.T X).pullUnit a) := by
  unfold graph
  apply congrArg (· ≫ chart X i)
  exact Space.hom_ext fun _ x => Prod.ext (congrArg (·.app x) ha) rfl

lemma eq_graph_local [LynFacts] [IsLocalRing A]
    {x : Spec A ⟶ Lyn (Spec A)} (hx : x ≫ π _ = 𝟙 _) :
    ∃ i s, x = graph i s := by
  obtain ⟨i,hi⟩ := (facts _).cover (point (x.app (𝟙 A)) (IsLocalRing.closedPoint A))
  obtain ⟨y,hy⟩ := ((facts _).chart_open i).exists_lift_localRing _ hi
  have e : x = ofPoint y ≫ chart _ i := ext_spec (by erw [Space.comp_app, ofPoint_id, hy])
  have he : ofPoint y ≫ Bar.π _ = 𝟙 _ := by rw [← hx, e, Category.assoc, chart_π]
  exact ⟨i, _, e.trans (eq_graph_of_chart i he)⟩

end OAI.NumberTheory.Langlands.AG.Lyn
