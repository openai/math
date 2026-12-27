module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Mesh.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Mesh.Box
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Mesh.Optimize
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Net.Slopes
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Lane

/-!
# Transfer of product rule and edge rescaling to graded nets
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Mesh

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Function Keys
universe u v
section
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]
  {D : Type*} [Category* D] [Abelian D] [Length D]
  {X : C} {Y : D} {I : Type}

variable {E F : Type} [Fintype E] [Fintype F]

/-! ## Separate pinching -/

private def side (k : Key) : Zone (E ⊕ F) :=
  if k.1 then high (active .inl) k.2 else high (active .inr) k.2

private lemma active_split :
    (total : Form (E ⊕ F)) = active .inl + active .inr := by
  ext x
  simp [total_apply, active, Fintype.sum_sum_type]

private lemma earlySeparate :
    Separate (.inl : E ↪ E ⊕ F) side where
  cuts k := by
    refine ⟨k.2, ?_⟩
    rw [active_split, add_sub_cancel_left, side]
    split <;> simp
  all t := ⟨(true,t),rfl⟩

private lemma lateSeparate :
    Separate (.inr : F ↪ E ⊕ F) side where
  cuts k := by
    refine ⟨k.2, ?_⟩
    rw [active_split, add_sub_cancel_right, side]
    split <;> simp
  all t := ⟨(false,t),rfl⟩

variable (g : Loupe X Y)

private lemma factor (N : Net (E ⊕ Bool) X) (p : Prepared N)
    (x : Coeff → Term E) (y : Term Bool) (b : Box E Bool) :
    b.Factor (fun i => (gradedNet g N).eval (Term.onAxes .inl (x i)))
      ((gradedNet g N).eval (Term.onAxes .inr y)) := by
  obtain ⟨A, B, h, early, late⟩ := p
  simp only [gr_eval]
  refine b.factor_grade g _ (gates N.toGeometry side)
    (x := fun i => N.eval (Term.onAxes .inl (x i))) (fun _ _ => N.commute ..)
    (fun i => match_axes g N earlySeparate (x i)) (match_axes g N lateSeparate y) h ?_ ?_
  · intro i l
    obtain ⟨s,e⟩ := pinch_axes N earlySeparate (x i) l
    rw [e]
    exact early s
  · intro l
    obtain ⟨s,e⟩ := pinch_axes N lateSeparate y l
    rw [e]
    exact late s

private lemma level [Fintype I] (N : Net I X) (t : Term I) :
    (g.geo N.toGeometry).Level ((gradedNet g N).eval t) total := by
  rw [gr_eval]
  exact full_level _ _ (full_up _ (N.filtered_eval _))

/-! ## Forcing -/

private lemma boundedColumn (N : Net (E ⊕ Bool) X) (p : Prepared N) (x : Term E) :
    BoundedColumn ((gradedNet g N).eval (Term.onAxes .inl x)) := by
  constructor
  · exact (level g N _).finite_col
  intro i k j l h
  by_contra ne
  obtain ⟨_, _, _, early, _⟩ := p
  obtain ⟨a,ha,_⟩ := early x
  have e : (N.eval (Term.onAxes .inl x)).entry (cat (j,l)) (cat (i,k)) = 0 := by
    rw [ha, cat_inl, _root_.ite_eq_right ne]
  apply h
  simp only [gr_eval, entry_grade, Keys.entry_zero _ e]
  exact map_zero g.lim

private lemma crop [Fintype I] (d : Geometry I X) {x : Coeff → LM I (End X)}
    (h : ∀ r, d.Level (x r) total)
    {w} (s : solves x w) (ne : w true ≠ 0) :
    ∃ v, solves x v ∧ v true ≠ 0 ∧ ∀ i, Set.Finite {j | v i j ≠ 0} := by
  obtain ⟨a,lo⟩ := not_forall.mp (mt (d.zero_of_depth) ne)
  let p := d.cut (high total a)ᶜ
  refine ⟨fun i => p.act (w i), ?_, ?_, fun i => (d.bdd_low ..).finite⟩
  · intro r
    have e (j u) : (x j).act (p.act u) = p.act ((x j).act u) := by
      rw [← LM.act_mul, ← LM.act_mul, ((h j).cut_low a).eq]
    rw [e, e, ← map_add, s, map_zero]
  · intro eq
    apply lo
    rw [d.depth_iff, eq_comm, ← sub_eq_zero]
    simpa [p, d.cut_compl] using eq

private lemma force_terms (N : Net (E ⊕ Bool) X) (p : Prepared N)
    (x : Coeff → Term E) (z : Term Bool) :
    let a := fun i => (gradedNet g N).eval (Term.onAxes .inl (x i))
    let c := (gradedNet g N).eval (Term.onAxes .inr z)
    (∃ w, solves a w ∧ w true ≠ 0) →
    (∀ w, solves a w → c.act (w true) = 0) → c = 0 := by
  rintro a c ⟨w,h,ne⟩ kill
  obtain ⟨v,hv,nv,fin⟩ := crop _ (fun i => level g N _) h ne
  exact force (factor g N p x z) (fun i => boundedColumn g N p _) v nv fin hv kill

omit [Fintype E] in
private def three (f g h k : Term E) : Coeff → Term E
  | (none,true) => f
  | (none,false) => -g
  | (some true,true) => h
  | (some false,false) => k
  | _ => 0

omit [Fintype E] [Length C] in
private lemma solves_three (r : Term E →+* LM I (End X)) (f u h k : Term E) (w) :
    solves (fun i => r (three f u h k i)) w ↔
      (r f).act (w true) = (r u).act (w false) ∧
      (r h).act (w true) = 0 ∧ (r k).act (w false) = 0 := by
  simp [solves, Option.forall, Bool.forall_bool, three, ← sub_eq_add_neg, sub_eq_zero, and_comm]

omit [Fintype E] in
private lemma in_region [Fintype I] (N : Net I X) (a : E ↪ I) (e : Edge E)
    {x} (hx : x ∈ N.region (e.map a)) :
    ∃ t, N.eval (Term.onAxes a t) = x := by
  obtain ⟨t,rfl⟩ := hx
  exact ⟨Term.onAxes e.emb t, by rw [Term.onAxes_onAxes, ← Edge.emb_map]; rfl⟩

private lemma gr_passage (N : Net (E ⊕ Bool) X) (p : Prepared N) : (gradedNet g N).Passage := by
  intro e a ha b hb c hc d hd Q hQ
  obtain ⟨f,rfl⟩ := in_region _ .inl e ha
  obtain ⟨u,rfl⟩ := in_region _ .inl e hb
  obtain ⟨h,rfl⟩ := in_region _ .inl e hc
  obtain ⟨k,rfl⟩ := in_region _ .inl e hd
  obtain ⟨z,rfl⟩ := in_region _ .inr duet hQ
  rintro ⟨x,y,ne,ok⟩ kill
  let r := (gradedNet g N).eval.comp (Term.onAxes (.inl : E ↪ E ⊕ Bool))
  refine force_terms g N p (three f u h k) z
    ⟨(fun i => if i then x else y), (solves_three r ..).mpr ok, ne⟩ ?_
  intro w hw
  obtain ⟨i,j,l⟩ := (solves_three r ..).mp hw
  exact kill _ _ i j l

/-! ## Rescaling -/

variable [Fintype I]

private def test (r s a b : ℝ) : Term Bool :=
  (1 - Term.cut (slab (ax false) (a+s-b) (a+s+2*b))) *
    Term.wr (edge (.refl _)) r (a+s-b) *
      Term.cut (slab (ax false) a (a+b))

private lemma test_eval (N : Net I X) (e : Edge I) (r s a b : ℝ) :
    N.eval (Term.onAxes e.emb (test r s a b)) =
    (1 - N.cut (slab (ax e.i) (a+s-b) (a+s+2*b))) *
      N.wr e r (a+s-b) * N.cut (slab (ax e.i) a (a+b)) := by
  simp [test]
  rfl

private lemma test_eq (e : Edge I) (N N' : Net I X) (d) (h : Compatible e N N' d)
    (r s a b) :
    N.eval (Term.onAxes e.emb (test r s a b)) =
    N'.eval (Term.onAxes e.emb (test (d*r) (d*s) (d*a) (d*b))) := by
  have band (x y) :
      N.cut (slab (ax e.i) x y) = N'.cut (slab (ax e.i) (d*x) (d*y)) := by
    simp only [slab, sdiff_eq, Geometry.cut_inf, Geometry.cut_compl, h.leaf]
  rw [test_eval, test_eval, band, band, h.wr]
  ring_nf

private lemma gr_click (e : Edge I) (N N' : Net I X) (d) (h : Compatible e N N' d)
    (r s) :
    (gradedNet g N).Click e r s ↔ (gradedNet g N').Click e (d*r) (d*s) := by
  have surj : Surjective (d * ·) := fun a => ⟨a/d, mul_div_cancel₀ _ h.pos.ne'⟩
  unfold Net.Click
  conv_rhs => rw [surj.forall₂]
  refine forall₂_congr fun a b => ?_
  rw [mul_pos_iff_of_pos_left h.pos, mul_left_comm (8 : ℝ) d, mul_le_mul_iff_right₀ h.pos,
    ← test_eval, ← test_eval, rescale g N N' e.emb h.pos.ne' h.pair _ _ (test_eq e N N' d h ..)]

private def package : Mesh X Y E where
  len_eq := g.len_eq
  killed n h := by simpa using congrArg (param g.lim) h
  gr := gradedNet g
  c_eq := gr_sizes g
  graded := gr_graded g
  box := gr_box g
  stable := gr_stable g
  transitive := gr_trans g
  passage := gr_passage g
  click := gr_click g

end

public theorem grading {C : Type u} [SmallCategory C] [Abelian C] [Length C]
    (X : C) (E : Type) [Fintype E] :
    ∃ (D : Type u) (_ : SmallCategory D) (_ : Abelian D)
      (_ : Length D) (_ : Length.Complete D) (Y : D), Nonempty (Mesh X Y E) := by
  obtain ⟨Q,c,⟨g⟩⟩ := loupe { C, X }
  exact ⟨Q.C, _, _, _, c, Q.X, ⟨package g⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Mesh
