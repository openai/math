module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Derived
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Fiber

/-! # Čech descent implies a local-to-global quasi-isomorphism criterion -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function

variable {X P : Spc}

namespace Psh
variable (S : Site) {A B C : Psh X} (f : A.Hom B) (g : B.Hom C) (x : P ⟶ X)

lemma Hom.stalk_injective
    (h : ∀ M : S.Nhd x, Injective (f.app M.u)) :
    Injective (f.stalk S x) :=
  (A.colim S x).injective (B.colim S x) _ _ (fun _ _ e => f.res e.map e.over) f.stalk_germ h

lemma Hom.stalk_surjective
    (h : ∀ M : S.Nhd x, Surjective (f.app M.u)) :
    Surjective (f.stalk S x) :=
  (B.colim S x).surjective _ _ f.stalk_germ h

lemma stalk_exact
    (h : ∀ M : S.Nhd x, Exact (f.app M.u) (g.app M.u)) :
    Exact (f.stalk S x) (g.stalk S x) :=
  (A.colim S x).exact (B.colim S x) (C.colim S x) _ _ _ _
    (fun _ _ e => g.res e.map e.over) f.stalk_germ g.stalk_germ h

end Psh

namespace Coeff

variable (S : Site) (A : Coeff X) (x : P ⟶ X)

lemma colim_H (i) :
    Colim ((A.H i).germTransitions S x) (fun M => (A.germ M).H i) := by
  have e : @Eq (Ab.Transitions (fun M : S.Nhd x => (A.val M.u).H i))
      ((A.H i).germTransitions S x) (fun f => (A.res f.map f.over).H i) :=
    funext fun _ => funext fun _ => funext fun _ => A.H_res ..
  rw [e]
  exact (A.colim S x).H i

/-- Interchange stalk and cohomology. -/
def stalkH (i) : (A.H i).stalk S x →+ (A.stalk S x).H i :=
  ((A.H i).colim S x).lift (fun M => (A.germ M).H i) (fun _ _ => (A.colim_H S x i).w)

variable {S x} in
lemma stalkH_germ (M : S.Nhd x) (i a) :
    A.stalkH S x i ((A.H i).germ M a) = (A.germ M).H i a :=
  by rw [stalkH, Colim.lift_apply]

lemma stalkH_bijective (i) : Bijective (A.stalkH S x i) :=
  ((A.H i).colim S x).unique (A.colim_H S x i) _ (fun M => A.stalkH_germ M i)

variable {A} {B : Coeff X}

lemma Hom.stalkH (f : A.Hom B) (i a) :
    B.stalkH S x i ((f.H i).stalk S x a) = (f.stalk S x).H i (A.stalkH S x i a) := by
  obtain ⟨M,y,rfl⟩ := ((A.H i).colim S x).rep a
  rw [Psh.Hom.stalk_germ, stalkH_germ, stalkH_germ]
  exact (Cx.comm_H (f.stalk_germ M) i y).symm

lemma Hom.local_iff (f : A.Hom B) :
    f.Local S ↔ ∀ q : S.Pt X, ∀ i, Bijective ((f.H i).stalk S q.x) := by
  apply forall_congr'
  intro q
  apply forall_congr'
  intro i
  have e : B.stalkH S q.x i ∘ (f.H i).stalk S q.x =
      (f.stalk S q.x).H i ∘ A.stalkH S q.x i := funext (f.stalkH S q.x i)
  rw [← (A.stalkH_bijective S q.x i).of_comp_iff, ← e]
  exact (B.stalkH_bijective S q.x i).of_comp_iff' _

variable {S}

lemma Hom.Local.fiber {f : A.Hom B} (h : f.Local S) (q : S.Pt X) (i) :
    Subsingleton ((f.fiber.H i).stalk S q.x) := by
  have hf := (f.local_iff S).mp h q
  refine ⟨fun a b => sub_eq_zero.mp ?_⟩
  generalize a-b = c
  have e : (f.outFiber.H i).stalk S q.x c = 0 := (hf i).1 (by
    rw [map_zero]
    exact (Psh.stalk_exact S _ _ q.x (fun M => (f.app M.u).exact_out i)).apply_apply_eq_zero c)
  cases i with
  | zero =>
    exact (f.outFiber.H 0).stalk_injective S q.x
      (fun M => (f.app M.u).out_injective) (by rw [e, map_zero])
  | succ i =>
    have h1 := Psh.stalk_exact S (f.loop i) (f.outFiber.H _) q.x
      (fun M => (f.app M.u).exact_fiber i)
    obtain ⟨b,rfl⟩ := (h1 c).mp e
    exact (Psh.stalk_exact S (f.H i) (f.loop i) q.x
      (fun M => (f.app M.u).exact_loop i) b).mpr ((hf i).2 b)

/--
Local to global comparison.

Take a class of good charts, with the following basis property. Any
predicate on spaces over a good chart which holds near every point also
holds on the members of some family; its intersections are good and both
sides satisfy descent for that family.

Then a local quasi-isomorphism is a quasi-isomorphism evaluated at all
good charts.
-/
lemma Hom.Local.on_basis {f : A.Hom B} (h : f.Local S)
    (G : ∀ {U}, (U ⟶ X) → Prop)
    (chart : ∀ ⦃U⦄ {u : U ⟶ X}, G u → S.Chart u)
    (basis : ∀ ⦃U⦄ (u : U ⟶ X), G u →
      ∀ P : ∀ {V}, (V ⟶ U) → Prop,
        (∀ ⦃V W⦄ {v : V ⟶ U}, P v → ∀ g : W ⟶ V, P (g ≫ v)) →
        (∀ q : S.Pt U, ∃ M : S.Nhd q.x, P M.u) →
        ∃ Q : Family U, (A.pull u).Desc Q ∧ (B.pull u).Desc Q ∧
          (∀ n (w : Q.Word (n+1)), G (Q.base w ≫ u)) ∧ ∀ i, P (Q.u i))
    {U} {u : U ⟶ X} (hu : G u) :
    (f.app u).QI := by
  rw [Cx.Hom.qi_fiber]
  intro n
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    let g := f.pull u
    let K := g.fiber
    let F := K.H n
    have hg : g.Local S := h.pull (chart hu)
    change Subsingleton F.Ob
    refine ⟨fun a b => sub_eq_zero.mp ?_⟩
    generalize a-b = x
    obtain ⟨Q,ha,hb,hQ,hx⟩ := basis u hu (fun v => F.ρ v x = 0)
      (fun _ _ v e t => by rw [← F.r_r (𝟙 U) v t x, e, map_zero])
      (fun q => (F.η_eq_zero S _ x).mp ((hg.fiber q n).allEq ..))
    exact (desc_fiber g ha hb).injects (fun i j e w =>
      ih j (by omega) (hQ _ w)) hx

/-- Basis criterion to compute hypercohomology without resolving. -/
lemma unit_on_basis (A : Coeff X)
    (G : ∀ {U}, (U ⟶ X) → Prop)
    (chart : ∀ ⦃U⦄ {u : U ⟶ X}, G u → S.Chart u)
    (basis : ∀ ⦃U⦄ (u : U ⟶ X), G u →
      ∀ P : ∀ {V}, (V ⟶ U) → Prop,
        (∀ ⦃V W⦄ {v : V ⟶ U}, P v → ∀ g : W ⟶ V, P (g ≫ v)) →
        (∀ q : S.Pt U, ∃ M : S.Nhd q.x, P M.u) →
        ∃ Q : Family U, Q.Cover S ∧ (A.pull u).Desc Q ∧
          (∀ n (w : Q.Word (n+1)), G (Q.base w ≫ u)) ∧ ∀ i, P (Q.u i))
    {U} {u : U ⟶ X} (hu : G u) :
    ((A.unit S).app u).QI := by
  refine (A.local_unit S).on_basis G chart ?_ hu
  intro V v hv P s l
  obtain ⟨Q,c,d,w⟩ := basis v hv P s l
  exact ⟨Q,d,A.descent_derived S v c,w⟩

lemma Hom.Local.global {f : A.Hom B} (h : f.Local S)
    (a : A.Descent S) (b : B.Descent S) :
    f.atX.QI := by
  refine h.on_basis (fun u => S.Chart u) (fun _ _ h => h) ?_ (S.id X)
  intro U u hu P _ l
  choose M hM using l
  let Q : Family U := ⟨S.Pt U, fun q => (M q).U, fun q => (M q).u⟩
  have c : Q.Cover S :=
    ⟨fun q => (M q).chart, fun p x => ⟨⟨p,x⟩, _, (M ⟨p,x⟩).w⟩⟩
  exact ⟨Q, a u c, b u c, fun _ _ => S.comp (c.base _) hu, hM⟩

lemma Descent.qi (a : A.Descent S) : (A.unit S).atX.QI :=
  (A.local_unit S).global a (A.descent_derived S)

lemma Descent.enter (a : A.Descent S) (i) : Bijective (A.enter S i) :=
  a.qi i

end Coeff
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
