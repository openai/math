module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Pre

/-! # Finite tuples -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site

namespace Sh

variable {S : Site} {X : Spc}

set_option backward.isDefEq.respectTransparency.types false in
/-- Simultaneously represent finitely many germs by sections on one chart. -/
lemma induction_many {ι : Type*} [Finite ι] (F : ι → Sh S X)
    (P : ∀ p, (∀ i, (F i).pt p) → Prop)
    (h : ∀ {U} (u : U ⟶ X), S.Chart u → ∀ s : ∀ i q, (F i).pt (Pt.map q u),
      (∀ i, (F i).Mem u (s i)) → ∀ q, P (q.map u) (fun i => s i q)) :
    ∀ p x, P p x := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ a : Finset ι,
    (∀ {U} (u : U ⟶ X), S.Chart u → ∀ s : ∀ i q, (F i).pt (Pt.map q u),
      (∀ i, (F i).Mem u (s i)) → ∀ q x, (∀ i ∈ a, x i = s i q) → P (q.map u) x) →
    ∀ p x, P p x by
      refine this Finset.univ ?_
      intro U u hu s hs q x e
      rw [funext fun i => e i (Finset.mem_univ i)]
      exact h _ hu _ hs _
  intro a
  induction a using Finset.induction_on with
  | empty =>
    intro h p x
    exact h _ (S.id X) _ (fun i => (F i).zero_mem _) p x (by simp)
  | @insert i a hi ih =>
    intro h
    apply ih
    intro U u hu s hs q x e
    suffices ∀ q y, ∀ x, (∀ j ∈ a, x j = s j q) → x i = y → P (q.map u) x from
      this _ _ _ e rfl
    apply (F i).repr_pull u
    intro V f hf r hr q x k l
    let t : ∀ j q, (F j).pt (Pt.map q (f ≫ u)) :=
      Function.update (fun j q => s j (q.map f)) i r
    refine h _ (S.comp hf hu) t ?_ q x ?_
    · intro j
      unfold t
      by_cases e : j = i
      · subst j; simpa using hr
      rw [Function.update_of_ne e]
      exact (F j).mem_pull (hs j) f
    · intro j hj
      unfold t
      rcases Finset.mem_insert.mp hj with rfl|m
      · rw [Function.update_self]; exact l
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem m hi)]
        exact k j m

variable {ι : Type} [Finite ι] (F : ι → Sh S X)

@[instance_reducible]
def pi : Sh S X where
  pt p := Ab.of (∀ i, (F i).pt p)
  Mem u s := ∀ i, (F i).Mem u (fun p => s p i)
  laws.zero_mem u i := (F i).zero_mem u
  laws.sub_mem h k i := (F i).sub_mem (h i) (k i)
  laws.mem_pull h f i := (F i).mem_pull (h i) f
  laws.mem_local _ h i := (F i).mem_local _ fun p => (h p).mono fun _ k => k i
  laws.zero_local {_ _ s} h p e := by
    have k : ∀ i, p.Near (fun f => ∀ q, s (Pt.map q f) i = 0) :=
      fun i => (F i).zero_local (h i) p (congrFun e i)
    exact (Pt.Near.all k (fun _ _ _ _ h g q => h (q.map g))).mono fun _ h q => funext (fun i => h i q)
  laws.repr_pull u P h := by
    apply induction_many (fun i => (F i).pull u) P
    intro V f hf s hs q
    exact h f hf (fun q i => s i q) hs q

def piProj (i : ι) : (pi F).Hom (F i) where
  pt _ := ⟨⟨fun x => x i, rfl⟩, fun _ _ => rfl⟩
  mem h := h i

def piLift {G : Sh S X} (f : ∀ i, G.Hom (F i)) : G.Hom (pi F) where
  pt p := AddMonoidHom.pi (fun i => (f i).pt p)
  mem h i := (f i).mem h

variable (A B : Sh S X)

lemma induction_two (P : ∀ p, A.pt p → B.pt p → Prop)
    (h : ∀ {U} (u : U ⟶ X), S.Chart u → ∀ s t, A.Mem u s → B.Mem u t →
      ∀ q, P (Pt.map q u) (s q) (t q)) :
    ∀ p x y, P p x y := by
  apply A.induction_pt
  intro U u hu s hs
  apply B.repr_pull u
  intro V v hv t ht q
  exact h _ (S.comp hv hu) _ _ (A.mem_pull hs v) ht q

@[instance_reducible]
def prod : Sh S X where
  pt p := Ab.of (A.pt p × B.pt p)
  Mem u s := A.Mem u (fun p => (s p).1) ∧ B.Mem u (fun p => (s p).2)
  laws.zero_mem _ := ⟨A.zero_mem _, B.zero_mem _⟩
  laws.sub_mem h k := ⟨A.sub_mem h.1 k.1, B.sub_mem h.2 k.2⟩
  laws.mem_pull h f := ⟨A.mem_pull h.1 f, B.mem_pull h.2 f⟩
  laws.mem_local _ h :=
    ⟨A.mem_local _ fun p => (h p).mono fun _ k => k.1,
      B.mem_local _ fun p => (h p).mono fun _ k => k.2⟩
  laws.zero_local h p e := by
    refine ((A.zero_local h.1 p (congrArg Prod.fst e)).and
      (B.zero_local h.2 p (congrArg Prod.snd e)) ?_ ?_).mono fun _ k q =>
        Prod.ext (k.1 q) (k.2 q)
    all_goals exact fun _ h g q => h (q.map g)
  laws.repr_pull u P h p z := induction_two (A.pull u) (B.pull u) (fun p x y => P p (x,y))
    (fun _ hv _ _ hs ht q => h _ hv (fun _ => (_, _)) ⟨hs,ht⟩ q) p z.1 z.2

def fst : (A.prod B).Hom A where
  pt _ := AddMonoidHom.fst _ _
  mem h := h.1

def snd : (A.prod B).Hom B where
  pt _ := AddMonoidHom.snd _ _
  mem h := h.2

variable {A B} {C : Sh S X}

def Hom.pair (f : C.Hom A) (g : C.Hom B) : C.Hom (A.prod B) where
  pt p := (f.pt p).prod (g.pt p)
  mem h := ⟨f.mem h, g.mem h⟩

/-- Check pairings on charts only. -/
def mkPair (f : ∀ p, A.pt p →+ B.pt p →+ C.pt p)
    (h : ∀ {U} (u : U ⟶ X), S.Chart u → ∀ s t, A.Mem u s → B.Mem u t →
      C.Mem u (fun p => f _ (s p) (t p))) : A.Pair B C where
  pt := f
  mem {U u s t} hs ht := by
    let P : Rule (fun p => (A.prod B).pt p) :=
      fun _ v s => C.Mem v (fun p => f _ (s p).1 (s p).2)
    have hp : P.Stable := fun _ _ hm g => C.mem_pull hm g
    apply C.mem_local
    exact (A.prod B).near_of_chart P hp
      (fun v hv _ m => h v hv _ _ m.1 m.2)
      (s := fun p => (s p,t p)) ⟨hs,ht⟩

end Sh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
