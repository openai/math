module

public import OAI.AlgebraicGeometry.ZilberPink.AG.QLocal
public import OAI.AlgebraicGeometry.ZilberPink.AG.Pi
public import OAI.AlgebraicGeometry.ZilberPink.AG.Scalar

/-!
# Local morphism calculus
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Filter

variable {X Y Z : Type} [Var X] [Var Y] [Var Z] {x : X}
  {ι : Type} [Finite ι] {A : ι → Type} [∀ i, Var (A i)]

@[fun_prop] lemma MorphAt.prodMk {f : X → Y} {g : X → Z} (hf : MorphAt f x)
    (hg : MorphAt g x) : MorphAt (fun x => (f x,g x)) x := by
  obtain ⟨s,hs,ho,hx⟩ := mem_znhds.mp (hf.eventually.and hg.eventually)
  have : Fact (ZLC s) := ⟨ho.zlc⟩
  exact .mk ho hx ((morph_restrict (fun _ hy => (hs hy).1)).prodMk
    (morph_restrict (fun _ hy => (hs hy).2)))

lemma MorphAt.fst {f : X → Y × Z} (hf : MorphAt f x) : MorphAt (fun x => (f x).1) x :=
  (morph_fst.morphAt _).comp hf

lemma MorphAt.snd {f : X → Y × Z} (hf : MorphAt f x) : MorphAt (fun x => (f x).2) x :=
  (morph_snd.morphAt _).comp hf

@[fun_prop] lemma morphAt_apply (i) (v : ∀ i, A i) :
    MorphAt (fun x => x i) v :=
  (morph_apply i).morphAt _

lemma MorphAt.apply {f : X → ∀ i, A i} (hf : MorphAt f x) (i) : MorphAt (fun x => f x i) x :=
  ((morph_apply i).morphAt _).comp hf

@[fun_prop] lemma MorphAt.pi {f : X → ∀ i, A i} (h : ∀ i, MorphAt (fun x => f x i) x) :
    MorphAt (fun x i => f x i) x := by
  obtain ⟨s,hs,ho,hx⟩ := mem_znhds.mp (eventually_all.mpr (fun i => (h i).eventually))
  have : Fact (ZLC s) := ⟨ho.zlc⟩
  exact .mk ho hx (.pi (fun i => morph_restrict (fun _ hy => hs hy i)))

lemma morphAt_pi_iff {f : X → ∀ i, A i} : MorphAt f x ↔ ∀ i, MorphAt (fun x => f x i) x :=
  ⟨MorphAt.apply,MorphAt.pi⟩

namespace MorphAt

variable {f g : X → ℂ}

@[fun_prop] lemma add (hf : MorphAt f x) (hg : MorphAt g x) :
    MorphAt (fun x => f x + g x) x :=
  ((morph_fst.add morph_snd).morphAt _).comp (hf.prodMk hg)

@[fun_prop] lemma mul (hf : MorphAt f x) (hg : MorphAt g x) :
    MorphAt (fun x => f x * g x) x :=
  ((morph_fst.mul morph_snd).morphAt _).comp (hf.prodMk hg)

@[fun_prop] lemma sub (hf : MorphAt f x) (hg : MorphAt g x) :
    MorphAt (fun x => f x - g x) x :=
  ((morph_fst.sub morph_snd).morphAt _).comp (hf.prodMk hg)

@[fun_prop] lemma neg (h : MorphAt f x) : MorphAt (fun x => -f x) x :=
  (Morph.id.neg.morphAt _).comp h

@[fun_prop] lemma pow (h : MorphAt f x) (n : ℕ) : MorphAt (fun x => f x ^ n) x :=
  ((Morph.id.pow n).morphAt _).comp h

@[fun_prop] lemma inv (hf : MorphAt f x) (h : f x ≠ 0) : MorphAt (fun x => (f x)⁻¹) x := by
  let s := ({0} : Set ℂ)ᶜ
  have ho : ZO s := zc_singleton.compl
  have : Fact (ZLC s) := ⟨ho.zlc⟩
  have hi : MorphAt (fun y => y⁻¹) (f x) :=
    .mk ho h (morph_val.inv (fun y => y.2))
  exact hi.comp hf

@[fun_prop] lemma div (hf : MorphAt f x) (hg : MorphAt g x) (h : g x ≠ 0) :
    MorphAt (fun x => f x / g x) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

@[fun_prop] lemma finset_sum {α : Type*} {f : α → X → ℂ} (s : Finset α)
    (h : ∀ i ∈ s, MorphAt (f i) x) : MorphAt (fun x => ∑ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self ..)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

@[fun_prop] lemma finset_prod {α : Type*} {f : α → X → ℂ} (s : Finset α)
    (h : ∀ i ∈ s, MorphAt (f i) x) : MorphAt (fun x => ∏ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact .mul (h i (Finset.mem_insert_self ..)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end MorphAt

@[fun_prop] lemma MorphAt.eval₂Hom {ι R : Type*} [CommSemiring R] {f : X → ι → ℂ}
    (h : ∀ i, MorphAt (fun x => f x i) x)
    (a : R →+* ℂ) (p : MvPolynomial ι R) :
    MorphAt (fun x => MvPolynomial.eval₂Hom a (f x) p) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval₂Hom_C]; exact .const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval₂Hom_X']; exact hp.mul (h i)

@[fun_prop] lemma MorphAt.aeval {ι R : Type*} [CommSemiring R] [Algebra R ℂ] {f : X → ι → ℂ}
    (h : ∀ i, MorphAt (fun x => f x i) x)
    (p : MvPolynomial ι R) : MorphAt (fun x => MvPolynomial.aeval (f x) p) x :=
  MorphAt.eval₂Hom h _ p

@[fun_prop] lemma MorphAt.mvPolynomial_eval {ι : Type*} {f : X → ι → ℂ}
    (h : ∀ i, MorphAt (fun x => f x i) x)
    (p : MvPolynomial ι ℂ) : MorphAt (fun x => MvPolynomial.eval (f x) p) x :=
  MorphAt.eval₂Hom h _ p

variable [QForm X] [QForm Y] [QForm Z] [∀ i, QForm (A i)]

@[fun_prop] lemma QMorphAt.prodMk {f : X → Y} {g : X → Z} (hf : QMorphAt f x)
    (hg : QMorphAt g x) : QMorphAt (fun x => (f x,g x)) x := by
  obtain ⟨s,hs,ho,d,hx⟩ := mem_qnhds.mp (hf.eventually.and hg.eventually)
  have : Fact (Defined s) := ⟨d⟩
  have : Fact (ZLC s) := ⟨ho.zlc⟩
  exact .mk ho hx ((qmorph_restrict (fun _ hy => (hs hy).1)).prodMk
    (qmorph_restrict (fun _ hy => (hs hy).2)))

lemma QMorphAt.fst {f : X → Y × Z} (hf : QMorphAt f x) : QMorphAt (fun x => (f x).1) x :=
  (qmorph_fst.qmorphAt _).comp hf

lemma QMorphAt.snd {f : X → Y × Z} (hf : QMorphAt f x) : QMorphAt (fun x => (f x).2) x :=
  (qmorph_snd.qmorphAt _).comp hf

@[fun_prop] lemma qmorphAt_apply (i) (v : ∀ i, A i) :
    QMorphAt (fun x => x i) v :=
  (qmorph_apply i).qmorphAt _

lemma QMorphAt.apply {f : X → ∀ i, A i} (hf : QMorphAt f x) (i) : QMorphAt (fun x => f x i) x :=
  ((qmorph_apply i).qmorphAt _).comp hf

@[fun_prop] lemma QMorphAt.pi {f : X → ∀ i, A i} (h : ∀ i, QMorphAt (fun x => f x i) x) :
    QMorphAt (fun x i => f x i) x := by
  obtain ⟨s,hs,ho,d,hx⟩ := mem_qnhds.mp (eventually_all.mpr (fun i => (h i).eventually))
  have : Fact (Defined s) := ⟨d⟩
  have : Fact (ZLC s) := ⟨ho.zlc⟩
  exact .mk ho hx (.pi (fun i => qmorph_restrict (fun _ hy => hs hy i)))

lemma qmorphAt_pi_iff {f : X → ∀ i, A i} : QMorphAt f x ↔ ∀ i, QMorphAt (fun x => f x i) x :=
  ⟨QMorphAt.apply,QMorphAt.pi⟩

namespace QMorphAt

variable {f g : X → ℂ}

@[fun_prop] lemma add (hf : QMorphAt f x) (hg : QMorphAt g x) :
    QMorphAt (fun x => f x + g x) x :=
  ((qmorph_fst.add qmorph_snd).qmorphAt _).comp (hf.prodMk hg)

@[fun_prop] lemma mul (hf : QMorphAt f x) (hg : QMorphAt g x) :
    QMorphAt (fun x => f x * g x) x :=
  ((qmorph_fst.mul qmorph_snd).qmorphAt _).comp (hf.prodMk hg)

@[fun_prop] lemma sub (hf : QMorphAt f x) (hg : QMorphAt g x) :
    QMorphAt (fun x => f x - g x) x :=
  ((qmorph_fst.sub qmorph_snd).qmorphAt _).comp (hf.prodMk hg)

@[fun_prop] lemma neg (h : QMorphAt f x) : QMorphAt (fun x => -f x) x :=
  (QMorph.id.neg.qmorphAt _).comp h

@[fun_prop] lemma pow (h : QMorphAt f x) (n : ℕ) : QMorphAt (fun x => f x ^ n) x :=
  ((QMorph.id.pow n).qmorphAt _).comp h

@[fun_prop] lemma inv (hf : QMorphAt f x) (h : f x ≠ 0) : QMorphAt (fun x => (f x)⁻¹) x := by
  have d := (defined_singleton.mpr (show QPt (0 : ℂ) by intro σ; rw [qconj_complex,map_zero])).compl
  let s := ({0} : Set ℂ)ᶜ
  have ho : ZO s := zc_singleton.compl
  have : Fact (Defined s) := ⟨d⟩
  have : Fact (ZLC s) := ⟨ho.zlc⟩
  have hi : QMorphAt (fun y => y⁻¹) (f x) :=
    .mk ho h (qmorph_val.inv (fun y => y.2))
  exact hi.comp hf

@[fun_prop] lemma div (hf : QMorphAt f x) (hg : QMorphAt g x) (h : g x ≠ 0) :
    QMorphAt (fun x => f x / g x) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

@[fun_prop] lemma finset_sum {α : Type*} {f : α → X → ℂ} (s : Finset α)
    (h : ∀ i ∈ s, QMorphAt (f i) x) : QMorphAt (fun x => ∑ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact QMorph.zero.qmorphAt _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self ..)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

@[fun_prop] lemma finset_prod {α : Type*} {f : α → X → ℂ} (s : Finset α)
    (h : ∀ i ∈ s, QMorphAt (f i) x) : QMorphAt (fun x => ∏ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact QMorph.one.qmorphAt _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact .mul (h i (Finset.mem_insert_self ..)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end QMorphAt

lemma QMorphAt.eval₂Hom {ι R : Type*} [CommSemiring R] {f : X → ι → ℂ}
    (h : ∀ i, QMorphAt (fun x => f x i) x)
    (a : R →+* ℂ) (ha : ∀ r, a r ∈ qbar) (p : MvPolynomial ι R) :
    QMorphAt (fun x => MvPolynomial.eval₂Hom a (f x) p) x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval₂Hom_C]
    exact (QMorph.const_qbar ⟨_,ha c⟩).qmorphAt _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval₂Hom_X']; exact hp.mul (h i)

@[fun_prop] lemma QMorphAt.aeval {ι : Type*} {f : X → ι → ℂ}
    (h : ∀ i, QMorphAt (fun x => f x i) x)
    (p : MvPolynomial ι qbar) : QMorphAt (fun x => MvPolynomial.aeval (f x) p) x :=
  QMorphAt.eval₂Hom h (algebraMap qbar ℂ) (fun r => r.2) p

end OAI.AlgebraicGeometry.ZilberPink.AG
