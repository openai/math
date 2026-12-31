module

public import OAI.NumberTheory.Langlands.AG.Tiny.Pad
import OAI.NumberTheory.Langlands.AG.QIdealDescent

/-! # Lift ideal from center -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open Filter

variable {k : Type} [Field k] {X Y Z W : Space k}
  {I J : QIdeal X} {z : Z ⟶ X} {ι : Type}

namespace Tiny


variable {A : CommAlgCat.{0} k}

set_option backward.isDefEq.respectTransparency.types false in
lemma closedSpec {f : X ⟶ Spec A} (h : ClosedImm f) :
    ∃ B, ∃ x : X B, Function.Surjective (show A ⟶ B from f.app x) ∧
      ∀ {C} (y : X C), ∃ φ, X.map φ x = y := by
  obtain ⟨B, ⟨e⟩⟩ := h.affine.isAffine (.spec A)
  let x := e.hom.app (𝟙 B)
  refine ⟨_, x, (closedImm_spec _).mp ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := Spec.map_surjective (e.hom ≫ f)
    have r : f.app x = φ :=
      (congrArg (fun g => g.app (𝟙 B)) hφ.symm).trans (Category.comp_id φ)
    rw [r, hφ]
    exact (ClosedImm.of_isIso _).comp h
  · exact fun y => ⟨e.inv.app y, by
      unfold x
      rw [← e.hom.naturality]
      simp⟩

private def constant (t : A) : (unit (Spec A)).Sec where
  eval x := (show A ⟶ _ from x) t
  naturality := by rintro B C x _ φ rfl; rfl

lemma extend {f : X ⟶ Spec A} (h : ClosedImm f) (s : (unit X).Sec) :
    ∃ t : (unit (Spec A)).Sec, t.pull f = s := by
  obtain ⟨B, x, hs, w⟩ := closedSpec h
  obtain ⟨t, ht⟩ := hs (s.eval x)
  refine ⟨constant t, Sec.ext fun C y => ?_⟩
  obtain ⟨φ, rfl⟩ := w y
  rw [← s.naturality φ rfl]
  change (constant t).eval (f.app (X.map φ x)) = (φ (s.eval x) : C)
  erw [f.naturality]
  exact congrArg (φ ·) ht

lemma extend_ideal {f : X ⟶ Spec A} (h : ClosedImm f) (hj : J.FG) :
    ∃ K : QIdeal (Spec A), K.FG ∧ K.pull f = J := by
  obtain ⟨B, x, hs, w⟩ := closedSpec h
  obtain ⟨s, e⟩ := hj x
  choose t ht using fun i : s => hs i
  let K := QIdeal.span fun i => constant (t i)
  have r : (K.pull f).val x = J.val x := by
    rw [QIdeal.val_pull, QIdeal.val_span]
    have hh : Set.range (fun i => ((constant (t i)).eval (f.app x) : B)) = s := by
      change Set.range (fun i => (show A ⟶ B from f.app x) (t i)) = _
      simp [ht]
    rw [hh]
    exact e
  refine ⟨K, QIdeal.fg_span _, QIdeal.ext fun y => ?_⟩
  obtain ⟨φ, rfl⟩ := w y
  rw [(K.pull f).naturality, r, J.naturality]

variable [ChartedAPI k] [ChartedExtra k] {K : QIdeal Z}

lemma fg_lift (hi : I.FG) (h : Center I.vanishing z) (hk : K.FG) :
    ∃ J : QIdeal X, J.FG ∧ J.pull z = K := by
  obtain ⟨_, _⟩ := char h.total
  obtain ⟨A, a, ha, hs⟩ := affine h.total
  have c := ha.domain.charted
  have h₁ := h.pb c a
  obtain ⟨M, hM, e⟩ := extend_ideal h₁.closedImm (hk.pull (pb.fst z a))
  let p := pb.fst a a
  let q := pb.snd a a
  have d := c.pb c h.total a a
  let b := p ≫ a
  let v := pb.snd z b
  have r (g : pb a a ⟶ Spec A) (w : g ≫ a = b) :
      (M.pull g).pull v = K.pull (pb.fst z b) := by
    have eq : pb.fst z b ≫ z = (v ≫ g) ≫ a := by rw [Category.assoc, w]; exact pb.condition ..
    exact congrArg (fun N => N.pull (pb.lift _ _ eq)) e
  obtain ⟨n, en⟩ := ((h.pb d b).merge (hM.pull p) (hM.pull q)
    ((r p rfl).trans (r q (pb.condition _ _).symm).symm)).exists
  obtain ⟨J, hJ⟩ := hs.joint.exists_ideal_pb (fun _ => M ⊔ pad c (I.pull a) n) (by
    intro _ _
    rw [QIdeal.pull_sup, QIdeal.pull_sup, pull_pad _ d, pull_pad _ d]
    rw [← QIdeal.pull_comp, ← QIdeal.pull_comp, ← pb.condition]
    exact en)
  have eJ := hJ ()
  refine ⟨J, hs.joint.ideal_fg fun _ => eJ.symm ▸ hM.sup (fg_pad _ (hi.pull _) _),
    (hs.base (pb.isPullback z a).flip).joint.ideal_ext fun _ => ?_⟩
  rw [← QIdeal.pull_comp, pb.condition, QIdeal.pull_comp, eJ, QIdeal.pull_sup, h₁.pull_pad, sup_bot_eq, e]

lemma ideal_lift (hi : I.FG) (h : Center I.vanishing z) (hk : K.FG) :
    ∃ J, Lift I z K J := by
  obtain ⟨_, _⟩ := char h.total
  obtain ⟨J, hj, rfl⟩ := fg_lift hi h hk
  exact ⟨_, lift_of_fg hi h hj⟩

end Tiny
end OAI.NumberTheory.Langlands.AG
