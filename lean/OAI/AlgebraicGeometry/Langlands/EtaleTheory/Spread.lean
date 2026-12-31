module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Exact
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.ShHom
import Mathlib.Algebra.Module.ZMod
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.ShPi

/-!
# Spreading a diagonal decomposition
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory

/-- Exterior products into one degree n. -/
abbrev Wings (n : ℕ) (A : ℕ → Ab) (D : Ab) :=
  ∀ ⦃a b⦄, a+b=n → A a →+ A b →+ D

namespace Wings
variable {n : ℕ} {A B : ℕ → Ab} {D E : Ab} {z : D}

/-- A diagonal given exterior products. Any decomposition spans, and some exists. -/
structure Wide (w : Wings n A D) (z : D) : Prop where
  decomp (P : AddSubgroup D)
    (h : ∀ ⦃a b⦄ (e : a+b=n) x y, w e x y ∈ P) :
    z ∈ P
  span (i : ℕ) (M : AddSubgroup (A i))
    (s : ∀ P : AddSubgroup D,
      (∀ ⦃b⦄ (e : i+b=n) x y, x ∈ M → w e x y ∈ P) →
      (∀ ⦃a b⦄ (e : a+b=n) x y, a ≠ i → w e x y ∈ P) →
      z ∈ P) (v) : v ∈ M

variable {w : Wings n A D} {w' : Wings n B E}

lemma Wide.subsingleton (h : w.Wide z) {i} (hi : n < i) :
    Subsingleton (A i) := by
  have : ∀ v : A i, v = 0 :=
    h.span i ⊥ fun P _ k => h.decomp P fun _ _ e x y => k e x y (by omega)
  exact ⟨fun x y => (this x).trans (this y).symm⟩

lemma Wide.of_iso (f : ∀ i, A i →+ B i) (g : D →+ E)
    (hf : ∀ i, Function.Bijective (f i)) (hg : Function.Injective g)
    (c : ∀ ⦃a b⦄ (e : a+b=n) x y, g (w e x y) = w' e (f _ x) (f _ y))
    (h : w'.Wide (g z)) : w.Wide z where
  decomp P k := by
    obtain ⟨t,m,e⟩ := h.decomp (P.map g) (by
      intro a b e x y
      obtain ⟨x,rfl⟩ := (hf a).2 x
      obtain ⟨y,rfl⟩ := (hf b).2 y
      exact ⟨_,k e x y,c e x y⟩)
    exact hg e ▸ m
  span i M s v := by
    obtain ⟨t,m,e⟩ := h.span i (M.map (f i)) (fun P k l =>
      s (P.comap g)
        (fun _ e x y hx => show g (w e x y) ∈ P from (c e x y).symm ▸ (k e _ _ ⟨_,hx,rfl⟩))
        (fun _ _ e x y h => show g (w e x y) ∈ P from (c e x y).symm ▸ (l e _ _ h))) (f i v)
    exact (hf i).1 e ▸ m

private def SumForm (w : Wings n A D) (z : D) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a b : J → ℕ) (e : ∀ j, a j + b j = n)
    (x : ∀ j, A (a j)) (y : ∀ j, A (b j)),
    z = ∑ j, w (e j) (x j) (y j)

private lemma sum_form (h : w.Wide z) : SumForm w z := by
  let P : AddSubgroup D := {
    carrier := {x | SumForm w x}
    zero_mem' := ⟨Empty, inferInstance, Empty.elim, Empty.elim,
      Empty.rec, Empty.rec, Empty.rec, by simp⟩
    add_mem' := by
      rintro _ _ ⟨J,_,a,b,e,x,y,rfl⟩ ⟨K,_,c,d,f,u,v,rfl⟩
      exact ⟨J ⊕ K, inferInstance, Sum.elim a c, Sum.elim b d,
        Sum.rec e f, Sum.rec x u, Sum.rec y v, by rw [Fintype.sum_sum_type]; rfl⟩
    neg_mem' := by
      rintro _ ⟨J,i,a,b,e,x,y,rfl⟩
      exact ⟨J,i,a,b,e,x,fun j => -y j, by simp⟩ }
  exact h.decomp P fun a b e x y =>
    ⟨Unit,inferInstance,fun _ => a,fun _ => b,fun _ => e,fun _ => x,fun _ => y,by simp⟩

end Wings

namespace Sh

private lemma bound {m : ℕ} [NeZero m] {G : Type*} [AddCommGroup G]
    (hk : ∀ x : G, m • x = 0) {J : Type} [Finite J] (x : J → G) :
    ∃ M : AddSubgroup G, Finite M ∧ ∀ j, x j ∈ M := by
  classical
  let := AddCommGroup.zmodModule hk
  let := Fintype.ofFinite J
  let t : (J → ZMod m) →+ G :=
    .mk' (fun c => ∑ j, c j • x j) (by simp [add_smul,Finset.sum_add_distrib])
  exact ⟨t.range,Set.finite_range t,fun j =>
    ⟨fun i => if i = j then 1 else 0, by simp [t,ite_smul]⟩⟩

variable {S : Site} {X : Spc} {n m : ℕ} [NeZero m] {F : ℕ → Sh S X} {D : Sh S X}

abbrev WingPairs (n : ℕ) (F : ℕ → Sh S X) (D : Sh S X) :=
  ∀ ⦃a b⦄, a+b=n → (F a).Pair (F b) D

def WingPairs.atPoint (w : WingPairs n F D) (p) :
    Wings n (fun i => (F i).pt p) (D.pt p) :=
  fun _ _ e => (w e).pt p

variable {z : ∀ p, D.pt p}
    (w : WingPairs n F D) (h : ∀ p, (w.atPoint p).Wide (z p))
    (i : ℕ) (hk : ∀ p (x : (F i).pt p), m • x = 0)

include h hk

private lemma bounded {U : Spc} (u : U ⟶ X)
    {J : Type} [Fintype J] {a b : J → ℕ} (e : ∀ j, a j + b j = n)
    (x : ∀ j, (F (a j)).sec u) (y : ∀ j q, (F (b j)).pt (Site.Pt.map q u))
    (hz : ∀ q, z (Site.Pt.map q u) = ∑ j, (w (e j)).pt _ ((x j).val q) (y j q)) :
    (F i).CoveredBy u := by
  let t : {j // a j = i} → (F i).sec u := fun j => j.property ▸ x j
  obtain ⟨M,fin,s⟩ := bound (m := m) (fun _ => Subtype.ext (funext fun _ => hk _ _)) t
  refine ⟨M,fin,_,fun v => v.val.property,fun q => ?_⟩
  let g : M →+ (F i).pt (q.map u) := .mk' (fun v => v.val.val q) fun _ _ => rfl
  refine (h (q.map u)).span i g.range (fun P k l => ?_)
  rw [hz q]
  refine P.sum_mem (fun j _ => ?_)
  by_cases r : a j = i
  · subst i
    exact k _ _ _ ⟨⟨_,s ⟨j,rfl⟩⟩,rfl⟩
  · exact l _ _ _ r

/-- If a diagonal exists on stalks via a section, the factors of its
exterior product are locally finitely generated (for torsion coefficients). -/
lemma WingPairs.bounded (hz : D.Global z) : (F i).LocBounded := by
  intro p
  obtain ⟨J,_,a,b,e,x,y,s⟩ := Wings.sum_form (h p)
  suffices ∀ p (t : ∀ j, ((F (a j)).prod (F (b j))).pt p),
      z p = ∑ j, (w (e j)).pt p (t j).1 (t j).2 →
      p.Near (fun u => (F i).CoveredBy u)
    from this p (fun j => (x j,y j)) s
  apply induction_many
  intro U u hu t ht q sq
  let g (j) (r : S.Pt U) := (w (e j)).pt (r.map u) (t j r).1 (t j r).2
  have mem : D.Mem u (∑ j, g j) :=
    (D.sec u).sum_mem fun j _ => (w (e j)).mem (ht j).1 (ht j).2
  obtain ⟨_,v,hv,l,r,rfl⟩ := D.eq_local (D.mem_pull hz u) mem q
    (by rw [Finset.sum_apply]; exact sq)
  exact ⟨_,_, S.comp hv hu, Sh.bounded w h i hk _ e
    (fun j => ⟨_, (F _).mem_pull (ht j).1 v⟩)
    (fun j p => (t j (p.map v)).2)
    (fun p => (l p).trans (Finset.sum_apply ..)), r, rfl⟩

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
