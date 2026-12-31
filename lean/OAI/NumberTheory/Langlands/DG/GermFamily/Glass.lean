module

public import OAI.NumberTheory.Langlands.DG.GermReflect
import OAI.NumberTheory.Langlands.DG.Chain.GrSplit

/-! # Diagrams through the mist

Strengthen `GermReflect` for the coherence claim in Encore: get
transformation surjectivity also in the diagram category.
-/

namespace OAI.NumberTheory.Langlands.DG.GermFamily
open CategoryTheory Filter

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
set_option backward.isDefEq.lazyProjDelta false
variable (s : GermFamily) {K : Shape}
local notation "P" => (K ⤇ s.P)
local notation "π" i:max => Strict.post (s.p i) K
local notation "q" => s.q.post K
variable {x y : Diag K s.P}

private lemma pi_ext (a b : (P).hom x y) (h : ∀ i, (π i).map a = (π i).map b) :
    a = b :=
  Diag.hom_ext fun z => DGCat.pi_ext fun i =>
    congrArg (fun f => Diag.eval f z) (h i)

private lemma gather (a : ∀ i, (K ⤇ s.C i).hom ((π i).obj x) ((π i).obj y))
    {n} (d : ∀ i, Deg n (a i)) :
    ∃ b : (P).hom x y, Deg n b ∧ ∀ i, (π i).map b = a i := by
  let f := fun v t =>
    Gr.family (fun i => Diag.eval (i := v) (j := t) (a i)) n (fun i => Diag.deg_eval (d i))
  have h v t : OfDeg n (f v t) :=
    fun {_ _} g => Gr.deg_pi_iff.mpr fun i => Diag.deg_eval (d i) g
  refine ⟨Diag.co.symm (Shape.mkCo _ n h), Diag.deg_co_iff.mp (Shape.deg_co.mpr
    (fun {v t} => h v t)), fun i => Diag.hom_ext (fun _ => rfl)⟩

private lemma pi_cycle (a : ∀ i, (K ⤇ s.C i).Z ((π i).obj x) ((π i).obj y)) :
    ∃ b : (P).Z x y, ∀ i, (π i).map b.val = (a i).val := by
  obtain ⟨b,d,e⟩ := gather s _ (fun i => (a i).2.1)
  refine ⟨⟨b,d,pi_ext s _ _ (fun i => ?_)⟩,e⟩
  rw [← Chain.d,e,map_zero]
  exact (a i).2.2

-- As Reflect.post_lift.
private lemma lift_post (a : (K ⤇ s.cat).hom ((q).obj x) ((q).obj y)) {n} (d : Deg n a) :
    ∃ b : (P).hom x y, Deg n b ∧ (q).map b = a := by
  choose g h e using fun v t => s.q.map.split_surj (s.q_surj_map (x.ob v) (y.ob t))
  let f := fun v t => g v t ∘ₗ Diag.eval (i := v) (j := t) a
  have k v t : OfDeg n (f v t) := fun {_ _} z => h v t (Diag.deg_eval d z)
  refine ⟨Diag.co.symm (Shape.mkCo _ n k), Diag.deg_co_iff.mp (Shape.deg_co.mpr
    (fun {v t} => k v t)), Diag.hom_ext (fun {v t} z => e v t (Diag.eval a z))⟩

variable [CountableInterFilter s.l] (l : K.Little)
include l

private lemma eq_post (a b : (P).hom x y) :
    (q).map a = (q).map b ↔ ∀ᶠ i in s.l, (π i).map a = (π i).map b := by
  let := l.obj
  let := l.edge
  refine ⟨fun h => ?_,fun h => Diag.hom_ext fun z =>
    (s.q_eq ..).mpr (h.mono fun i k => congrArg (fun f => Diag.eval f z) k)⟩
  have e : ∀ᶠ i in s.l, ∀ v t (z : K.edge v t),
      (s.p i).map (Diag.eval a z) = (s.p i).map (Diag.eval b z) := by
    simp only [eventually_countable_forall]
    exact fun _ _ z => (s.q_eq ..).mp (congrArg (fun f => Diag.eval f z) h)
  exact e.mono fun i k => Diag.hom_ext (fun z => k _ _ z)

private lemma z_surj (a : (K ⤇ s.cat).Z ((q).obj x) ((q).obj y)) :
    ∃ b : (P).Z x y, (q).zmap b = a := by
  classical
  obtain ⟨c,d,e⟩ := lift_post s a.val a.2.1
  let Z i := (K ⤇ s.C i).Z ((π i).obj x) ((π i).obj y)
  let pick i : Z i := if h : (π i).map c ∈ Z i then ⟨_,h⟩ else 0
  obtain ⟨b,h⟩ := pi_cycle s pick
  refine ⟨b,Subtype.ext (Eq.trans ((eq_post s l ..).mpr ?_) e)⟩
  refine ((eq_post s l (((P).hom ..).d c) 0).mp ?_).mono ?_
  · rw [← Chain.d,e,map_zero]; exact a.2.2
  intro i k
  rw [← Chain.d,map_zero] at k
  have w : (π i).map c ∈ Z i := ⟨(π i).map.deg d,k⟩
  rw [h, show pick i = ⟨_,w⟩ from dite_eq_left w]

public lemma post_h_surjective :
    Function.Surjective (@(q).h.map x y) := by
  intro a
  obtain ⟨a,rfl⟩ := (K ⤇ s.cat).π_surjective a
  obtain ⟨b,rfl⟩ := z_surj s l a
  exact ⟨(P).π b,rfl⟩

end OAI.NumberTheory.Langlands.DG.GermFamily
