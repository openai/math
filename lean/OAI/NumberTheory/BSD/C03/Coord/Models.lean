module

public import OAI.NumberTheory.BSD.C03.Coord.Lines
import OAI.NumberTheory.BSD.C03.Form.Prod
import OAI.NumberTheory.BSD.C03.Form.TwistMaps
import OAI.NumberTheory.BSD.C03.Interval
import OAI.NumberTheory.BSD.C03.Slope.Sum
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.Cat.Mat.Matrix

namespace OAI.NumberTheory.BSD.C02.CoGraphs
open ShaFiniteness Stage Obj Function HeckeWeil.AR Filter
open AC Graphs Lit Space
open scoped Classical

noncomputable section

variable {F : NF} {A : AC} [A.Tensor] {v : F.Pl → A.Place} {c : CoGraphs F v}
  {X Y Z : Space} {i j k : ℕ} {B D E : A.Bundle}

@[expose] public section

structure Model (c : CoGraphs F v) (i : ℕ) (X : Space) (B : A.Bundle) where
  grade : X.grade = i
  I : Type
  [fin : Fintype I]
  p : I → X.Mat (box i)
  s : I → (box i).Mat X
  pc (a) : (p a).Cost (0 : Budget F.field)
  sc (a) : (s a).Cost (0 : Budget F.field)
  res : ∀ᶠ n in dlarge, (∑ a, s a * p a) n = (1 : X.Mat X) n

  pr : I → (B.fiber ⟶ₒ (c.B i).fiber)
  inc : I → ((c.B i).fiber ⟶ₒ B.fiber)
  ipr (a) : B.form.Integral (c.B i).form (pr a)
  iinc (a) : (c.B i).form.Integral B.form (inc a)
  res' : ∑ a, inc a ∘ₒ pr a = B.fiber.id

  read (a b) : c.Read (p a * s b) (pr a ∘ₒ inc b)

attribute [instance] Model.fin

def Tests (x : c.Model i X B) (y : c.Model i Y D) (M : X.Mat Y)
    (f : B.fiber ⟶ₒ D.fiber) : Prop :=
  ∀ a b, c.Read (y.p a * (M * x.s b)) (y.pr a ∘ₒ f ∘ₒ x.inc b)

def Match (x : c.Model i X B) (y : c.Model j Y D) (M : X.Mat Y)
    (f : B.fiber ⟶ₒ D.fiber) : Prop :=
  i = j ∧ ∀ e : i = j, Tests (e ▸ x) y M f

end

/-- Insert a literal resolution between two rectangular matrices,
realizing the square product as a sum of compositions. -/
lemma Read.splice {I : Type} [Fintype I] {p : I → X.Mat (box i)} {s : I → (box i).Mat X}
    (res : ∀ᶠ n in dlarge, (∑ a, s a * p a) n = (1 : X.Mat X) n)
    {M : X.Mat (box i)} {N : (box i).Mat X} {f g : I → c.Arrow i}
    (hm : ∀ a, c.Read (M * s a) (f a)) (hn : ∀ a, c.Read (p a * N) (g a)) :
    c.Read (M * N) (∑ a, f a ∘ₒ g a) := by
  have h : c.Read (M * ((∑ a, s a * p a) * N)) (∑ a, f a ∘ₒ g a) := by
    rw [Mat.sum_mul, Mat.mul_sum]
    refine Read.sum _ fun a => ?_
    rw [Mat.mul_assoc, ← Mat.mul_assoc]
    exact (hm a).mul (hn a)
  apply h.congr
  filter_upwards [res] with n e
  rw [Mat.mul_apply, Mat.mul_apply, e, Mat.one_apply, Matrix.one_mul, Mat.mul_apply]

namespace Match
variable {x : c.Model i X B} {y : c.Model j Y D} {z : c.Model k Z E}
  {M N : X.Mat Y} {P : Y.Mat Z} {f g : B.fiber ⟶ₒ D.fiber} {h : D.fiber ⟶ₒ E.fiber}

public section

lemma test {y : c.Model i Y D} (m : Match x y M f) : Tests x y M f :=
  m.2 rfl

lemma of_test {y : c.Model i Y D} (m : Tests x y M f) : Match x y M f :=
  ⟨rfl,fun _ => m⟩

theorem unique (m : Match x y M f) (n : Match x y M g) : f = g := by
  cases m.1
  have he (b) : f ∘ₒ x.inc b = g ∘ₒ x.inc b := by
    rw [← Hom.id_comp (f ∘ₒ _), ← Hom.id_comp (g ∘ₒ _), ← y.res', Hom.sum_comp, Hom.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Hom.assoc, Hom.assoc, (m.test a b).unique (n.test a b)]
  rw [← Hom.comp_id f, ← Hom.comp_id g, ← x.res', Hom.comp_sum, Hom.comp_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Hom.assoc, ← Hom.assoc, he]

theorem congr (m : Match x y M f) (e : ∀ᶠ n in dlarge, M n = N n) : Match x y N f := by
  cases m.1
  refine of_test fun a b => (m.test a b).congr (e.mono fun n en => ?_)
  simp only [Mat.mul_apply,en]

theorem one (x : c.Model i X B) : Match x x 1 B.fiber.id := by
  refine of_test fun a b => ?_
  rw [Mat.one_mul, Hom.id_comp]
  exact x.read a b

theorem add (m : Match x y M f) (n : Match x y N g) : Match x y (M + N) (f + g) := by
  cases m.1
  refine of_test fun a b => ?_
  rw [Mat.add_mul, Mat.mul_add, Hom.add_comp, Hom.comp_add]
  exact (m.test a b).add (n.test a b)

theorem mul (n : Match y z P h) (m : Match x y M f) : Match x z (P * M) (h ∘ₒ f) := by
  cases m.1
  cases n.1
  refine of_test fun a b => ?_
  have ht (r) : c.Read (z.p a * P * y.s r) ((z.pr a ∘ₒ h) ∘ₒ y.inc r) := by
    rw [Mat.mul_assoc, Hom.assoc]; exact n.test a r
  have t := Read.splice y.res ht (fun r => m.test r b)
  have e : ∑ r, ((z.pr a ∘ₒ h) ∘ₒ y.inc r) ∘ₒ y.pr r ∘ₒ f ∘ₒ x.inc b =
      z.pr a ∘ₒ (h ∘ₒ f) ∘ₒ x.inc b := by
    rw [show h ∘ₒ f = h ∘ₒ (∑ r, y.inc r ∘ₒ y.pr r) ∘ₒ f by rw [y.res', Hom.id_comp]]
    simp only [Hom.sum_comp, Hom.comp_sum, Hom.assoc]
  rw [e] at t
  rw [Mat.mul_assoc, ← Mat.mul_assoc]
  exact t

end
end Match

omit [A.Tensor] in
lemma int_sum {V W : A.G.Obj} {L : A.Form V} {N : A.Form W}
    {I : Type} {f : I → (V ⟶ₒ W)} (S : Finset I) (hi : ∀ a, L.Integral N (f a)) :
    L.Integral N (∑ a ∈ S, f a) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero ..
  | insert _ _ h ih => rw [Finset.sum_insert h]; exact (hi _).add ih

variable {M : X.Mat Y} {d : Budget F.field}

lemma from_source (x : c.Model i X B) {N : X.Mat (box i)} (hc : N.Cost d) :
    ∃ f : B.fiber ⟶ₒ (c.B i).fiber,
      (∀ a, c.Read (N * x.s a) (f ∘ₒ x.inc a)) ∧
      B.form.Integral ((c.line d).twist (c.B i).form) f := by
  have cost (a) : (N * x.s a).Cost d := by simpa using hc.mul (x.sc a)
  choose f hf using fun a => c.exists_read ((cost a).good rfl)
  refine ⟨∑ a, f a ∘ₒ x.pr a, fun b => ?_, int_sum _ fun a =>
    ((hf a).integral (cost a)).comp (x.ipr a)⟩
  rw [Hom.sum_comp]
  simpa only [Hom.assoc] using Read.splice x.res hf (fun a => x.read a b)

lemma make (x : c.Model i X B) (y : c.Model j Y D) (e : i = j) (hc : M.Cost d) :
    ∃ f, Match x y M f ∧ B.form.Integral ((c.line d).twist D.form) f := by
  subst j
  have cost (a) : (y.p a * M).Cost d := by simpa using (y.pc a).mul hc
  choose f hf hi using fun a => from_source x (cost a)
  refine ⟨∑ a, y.inc a ∘ₒ f a, Match.of_test (fun a b => ?_), int_sum _ fun a =>
    ((y.iinc a).twist _).comp (hi a)⟩
  have en (r) : c.Read (y.p r * (M * x.s b)) (f r ∘ₒ x.inc b) := by
    rw [← Mat.mul_assoc]; exact hf r b
  rw [Hom.sum_comp, Hom.comp_sum]
  simpa only [Hom.assoc] using Read.splice y.res (y.read a) en

public theorem exists_match (x : c.Model i X B) (y : c.Model j Y D) (h : M.Good F.field) :
    ∃ f, Match x y M f := by
  obtain ⟨e,_,hc⟩ := h
  rw [x.grade, y.grade] at e
  obtain ⟨f,hf,-⟩ := make x y e hc
  exact ⟨f,hf⟩

public theorem Match.integral {x : c.Model i X B} {y : c.Model j Y D}
    {f : B.fiber ⟶ₒ D.fiber} (m : Match x y M f) (hc : M.Cost d) :
    B.form.Integral ((c.line d).twist D.form) f := by
  obtain ⟨g,hg,h⟩ := make x y m.1 hc
  rwa [m.unique hg]

/-! Neutral models exist -/

omit [A.Tensor] in
lemma retract {f : B.fiber.End} (hb : B.Neutral) (hf : B.form.Integral B.form f)
    (he : f ∘ₒ f = f) :
    ∃ (S : A.Bundle) (p : B ⟶ᵦ S) (s : S ⟶ᵦ B),
      S.Neutral ∧ s.fiber ∘ₒ p.fiber = f ∧ p.fiber ∘ₒ s.fiber = S.fiber.id := by
  rw [Bundle.form_integral] at hf
  let g := hf.lift
  let p := g.toRange
  let s := g.imageIncl
  have hp : Surjective p.fiber := f.toRange_surjective
  have hs : Injective s.fiber := s.injective_iff.mpr g.imageIncl_injective
  have e : s.fiber ∘ₒ p.fiber = f := rfl
  refine ⟨_,p,s,?_,e,?_⟩
  · rw [Bundle.Neutral, Bundle.semistable_iff_slopes]
    exact ⟨le_antisymm ((s.call_le hs 0).trans_eq hb.slopesLE.call_eq) (Bundle.call_nonneg ..),
      le_antisymm ((p.put_le hp 0).trans_eq hb.slopesGE.put_eq) (Bundle.put_nonneg ..)⟩
  · apply (Hom.cancel_left hs).mp
    apply (Hom.cancel_right hp).mp
    rw [← Hom.assoc, Hom.assoc (s.fiber ∘ₒ _), e, he, Hom.comp_id, e]

variable {I : Type} [Fintype I]

lemma model_of_resolution (c : CoGraphs F v) (e : X.grade = i)
    {p : I → X.Mat (box i)} {s : I → (box i).Mat X}
    (pc : ∀ a, (p a).Cost (0 : Budget F.field))
    (sc : ∀ a, (s a).Cost (0 : Budget F.field))
    (res : ∀ᶠ n in dlarge, (∑ a, s a * p a) n = (1 : X.Mat X) n) :
    ∃ B : A.Bundle, B.Neutral ∧ Nonempty (c.Model i X B) := by
  have cost (a b) : (p a * s b).Cost (0 : Budget F.field) := by
    simpa using (pc a).mul (sc b)
  choose f hf using fun a b => c.exists_read ((cost a b).good rfl)

  let P (_ : I) := c.B i
  let V (_ : I) := (c.B i).fiber
  have hn : (Bundle.pi P).Neutral := by
    rw [Bundle.Neutral, Bundle.semistable_iff_slopes, Bundle.slopesLE_pi, Bundle.slopesGE_pi]
    exact ⟨fun _ => (c.neutral i).slopesLE, fun _ => (c.neutral i).slopesGE⟩

  let g : (A.G.pi V).End := Hom.matrix f
  have hg : (Bundle.pi P).form.Integral (Bundle.pi P).form g := by
    rw [Bundle.pi_form]
    apply Form.integral_matrix_iff.mpr
    intro a b
    simpa only [line_zero, Form.unit_twist] using (hf a b).integral (cost a b)

  have idem : g ∘ₒ g = g := by
    unfold g
    apply Hom.entry_ext
    intro a b
    rw [Hom.entry_comp, Hom.entry_matrix]
    exact (Read.splice res (hf a) (fun r => hf r b)).unique (hf a b)

  obtain ⟨S,u,l,hS,el,eu⟩ := retract hn hg idem
  refine ⟨S,hS,⟨{
    grade := e
    I := I
    p := p
    s := s
    pc := pc
    sc := sc
    res := res
    pr a := eval V a ∘ₒ l.fiber
    inc a := u.fiber ∘ₒ single V a
    ipr a := (Bundle.eval P a ∘ᵦ l).formIntegral
    iinc a := (u ∘ᵦ Bundle.single P a).formIntegral
    res' := ?_
    read := ?_
  }⟩⟩
  · have h : u.fiber ∘ₒ (∑ a, single V a ∘ₒ eval V a) ∘ₒ l.fiber = S.fiber.id := by
      erw [sum_single_eval, Hom.id_comp, eu]
    simpa only [Hom.sum_comp, Hom.comp_sum, Hom.assoc] using h
  · intro a b
    have eg : eval V a ∘ₒ g ∘ₒ single V b = f a b := by
      rw [← Hom.entry_eq, show g.entry = f from Hom.entry_matrix f]
    erw [Hom.assoc, ← Hom.assoc l.fiber, el, eg]
    exact hf a b

public theorem cardinal_resolution (F : NF)
    (h : ∀ᶠ n in dlarge, Fintype.card (X.idx n) ≤ Fintype.card I * Fintype.card (Y.idx n)) :
    ∃ (p : I → X.Mat Y) (s : I → Y.Mat X),
      (∀ a, (p a).Cost (0 : Budget F.field)) ∧ (∀ a, (s a).Cost (0 : Budget F.field)) ∧
      ∀ᶠ n in dlarge, (∑ a, s a * p a) n = (1 : X.Mat X) n := by
  have he : ∀ᶠ n in dlarge, Nonempty (X.idx n ↪ I × Y.idx n) := by
    filter_upwards [h] with n hn
    exact Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_prod])
  let d (n) (x) (b : I × Y.idx n) : ℂ :=
    if e : Nonempty (X.idx n ↪ I × Y.idx n) then
      if b = e.some x then 1 else 0
    else 0
  let p (a : I) : X.Mat Y := ⟨fun n => Matrix.of fun y x => d n x (a,y)⟩
  have hc (a) : (p a).Cost (0 : Budget F.field) := by
    apply (Mat.Cost.one (X := .unit)).of_entries
    filter_upwards [he] with n e y x
    change d n x (a,y) = 0 ∨ ∃ i j, d n x (a,y) = (1 : Space.unit.Mat .unit) n i j
    unfold d
    rw [dite_eq_left e]
    split
    · right; exact ⟨(),(),by simp⟩
    · left; rfl

  refine ⟨p,fun a => (p a).transpose,hc,fun a => (hc a).transpose,?_⟩
  filter_upwards [he] with n e
  refine Matrix.ext fun x x' => ?_
  simp only [Mat.sum_apply, Mat.mul_apply, Mat.transpose_apply, Mat.one_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]
  have hd : ∑ b, d n x b * d n x' b = if x = x' then 1 else 0 := by
    simp [d, e, e.some.injective.eq_iff, eq_comm]
  rw [← hd, Fintype.sum_prod_type]
  rfl

public theorem exists_model (c : CoGraphs F v) (X : Space) :
    ∃ B : A.Bundle, B.Neutral ∧ Nonempty (c.Model X.grade X B) := by
  obtain ⟨r,h⟩ := X.bound
  obtain ⟨p,s,hp,hs,res⟩ := cardinal_resolution F (X := X) (Y := box X.grade)
    (I := Fin r) (by simpa [box])
  exact model_of_resolution c rfl hp hs res

/-- Different models of the same space are isomorphic. -/
public theorem match_id (x : c.Model i X B) (y : c.Model j X D) :
    ∃ e : B ≅ᵦ D, Match x y 1 e.fiber.hom := by
  obtain ⟨f,hf⟩ := exists_match x y .one
  obtain ⟨g,hg⟩ := exists_match y x .one
  have hi := hg.mul hf
  have hj := hf.mul hg
  rw [Mat.one_mul] at hi hj
  have el := hi.unique (.one _)
  have er := hj.unique (.one _)
  have hl : LeftInverse g f := DFunLike.congr_fun el
  have hr : RightInverse g f := DFunLike.congr_fun er
  let e := Iso.mk f ⟨hl.injective,hr.surjective⟩
  have eq : e.symm.hom = g := (Hom.cancel_right e.surjective).mp
    ((Iso.symm_hom_comp e).trans el.symm)

  have af := hf.integral .one
  have ag := hg.integral .one
  rw [line_zero, Form.unit_twist, Bundle.form_integral] at af ag
  rw [← eq] at ag
  refine ⟨B.ofIntegralIso D e af ag, ?_⟩
  rw [Bundle.ofIntegralIso_fiber]
  exact hf

end
end OAI.NumberTheory.BSD.C02.CoGraphs
