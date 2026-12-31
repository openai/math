module

public import OAI.NumberTheory.Langlands.AG.BComplex.TensorTriangle
public import OAI.NumberTheory.Langlands.AG.BComplex.TensorCoherence
public import OAI.NumberTheory.Langlands.AG.BComplex.Resolve
public import Mathlib.RingTheory.Flat.Basic

/-!
# Generation by singles; tensor exactness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {A B C D P P' : BComplex R} {Q Q' : BComplex S} {Z : BComplex T}
variable {n : ℤ}

open Function

/-- Piece of a complex -/
def piece (P : BComplex R) (n : ℤ) : Submodule R P.M where
  carrier := {x | P.Deg n x}
  zero_mem' := deg_zero
  add_mem' := Deg.add
  smul_mem' s x h := by simp [Deg,h.eq]

/-- Term -/
abbrev term (P : BComplex R) (n : ℤ) := ModuleCat.of R (P.piece n)

def proj (P : BComplex R) (n : ℤ) : P.M →ₗ[R] P.term n :=
  (P.p n).codRestrict _ fun _ => deg_p ..

lemma proj_incl (x : P.term n) : P.proj n x.1 = x := Subtype.ext x.2

lemma term_perf (h : P.IsPerf) (n : ℤ) : FiniteProjective R (P.term n) :=
  h.retract (P.piece n).subtype (P.proj n) (LinearMap.ext proj_incl)

def high (P : BComplex R) (n : ℤ) : Submodule R P.M where
  carrier := {x | ∀ i < n, P.p i x = 0}
  zero_mem' := by simp
  add_mem' a b i h := by simp [a i h,b i h]
  smul_mem' _ _ a i h := by simp [a i h]

lemma Deg.high {x : P.M} {i} (h : P.Deg i x) (l : n ≤ i) : x ∈ P.high n :=
  fun j g => by rw [h.p j, ite_eq_right (by omega)]

@[instance_reducible] def tail (P : BComplex R) (n : ℤ) : BComplex R where
  M := ModuleCat.of R (P.high n)
  p i := (P.p i).restrict fun _ h j g => by
    rw [p_p]; split
    · subst i; exact h j g
    · rfl
  d := P.d.restrict fun _ h i g => by rw [p_d,h _ (by omega),map_zero]
  p_p i j x := Subtype.ext (by change P.p i (P.p j x.1) = _; rw [p_p]; split <;> rfl)
  bound := by
    obtain ⟨l,u,h⟩ := P.bound
    exact ⟨l,u,fun _ e _ => Subtype.ext (h _ e _)⟩
  sep _ _ h := Subtype.ext (P.sep _ _ fun i => congrArg Subtype.val (h i))
  p_d _ _ := Subtype.ext (P.p_d ..)
  d_d _ := Subtype.ext (P.d_d ..)

lemma single_p (M : ModuleCat.{0} R) (n i x) :
    (single M n).p i x = if i = n then x else 0 := by simp [single]; split <;> simp

lemma single_d (M : ModuleCat.{0} R) (n x) : (single M n).d x = 0 := rfl

def attach (P : BComplex R) (n : ℤ) : Hom (single (P.term n) (n+1)) (P.tail (n+1)) where
  m := (P.d.comp (P.piece n).subtype).codRestrict _ (fun x => (show P.Deg n x from x.2).d.high le_rfl)
  p_m i x := by
    rw [single_p]
    have u : P.p i (P.d x.1) = if i=n+1 then P.d x.1 else 0 := (Deg.d x.2).p i
    split
    · rename_i h; rw [ite_eq_left h] at u; exact Subtype.ext u
    · rename_i h; rw [ite_eq_right h] at u; rw [map_zero]; exact Subtype.ext u
  d_m x := by rw [single_d,map_zero]; exact Subtype.ext (P.d_d _)

def attachMap (P : BComplex R) (n : ℤ) : Hom (cone (P.attach n)) (P.tail n) where
  m := ((P.high (n+1)).subtype.coprod (P.piece n).subtype).codRestrict _
    (fun v => (P.high n).add_mem (fun i h => v.1.2 i (by omega)) (Deg.high v.2.2 le_rfl))
  p_m i := by
    rintro ⟨x,y⟩
    rw [cone_p,single_p]
    refine Subtype.ext ?_
    change P.p i (x.1+y.1) = P.p i x.1 + _
    rw [map_add,Deg.p y.2]
    split_ifs <;> first | rfl | omega
  d_m := by
    rintro ⟨x,y⟩
    rw [cone_d,single_d,neg_zero]
    refine Subtype.ext ?_
    change P.d (x.1+y.1) = P.d x.1 + P.d y.1 + 0
    simp

lemma attach_bij (P : BComplex R) (n : ℤ) : Bijective (P.attachMap n).m := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ h
    have e : x.1+y.1 = 0 := congrArg Subtype.val h
    have z := congrArg (P.p n) e
    rw [map_add,x.2 n (by omega),Deg.eq y.2,zero_add,map_zero] at z
    rw [z,add_zero] at e
    exact Prod.ext (Subtype.ext e) (Subtype.ext z)
  · rintro ⟨x,h⟩
    refine ⟨(⟨x-P.p n x,?_⟩,P.proj n x),Subtype.ext (sub_add_cancel ..)⟩
    intro i g
    rw [map_sub,p_p]; split
    · subst i; simp
    · rw [h i (by omega),sub_self]

lemma generate (p : BComplex R → Prop)
    (iso : ∀ {A B} (f : Hom A B), Bijective f.m → p A → p B)
    (cone : ∀ {A B} (f : Hom A B), p A → p B → p (cone f))
    (P : BComplex R) (term : ∀ n, p (single (P.term n) (n+1))) : p P := by
  obtain ⟨l,u,b⟩ := P.bound
  have step (k : ℕ) (n : ℤ) (h : u < n+k) : p (P.tail n) := by
    induction k generalizing n with
    | succ k ih =>
      exact iso _ (attach_bij P n) (cone _ (term n) (ih _ (by omega)))
    | zero =>
      refine iso 0 ⟨?_,?_⟩ (term n)
      · have z (x : P.term n) : x = 0 :=
          Subtype.ext ((Deg.eq x.2).symm.trans (b _ (by omega) x.1))
        exact fun x y _ => (z x).trans (z y).symm
      · intro y
        refine ⟨0,?_⟩
        rw [map_zero]
        refine Subtype.ext (P.sep _ _ fun i => ?_)
        change P.p i 0 = P.p i y.1
        rw [map_zero]
        by_cases g : i < n
        · rw [y.2 i g]
        · rw [b _ (by omega)]
  let f : Hom (P.tail l) P := ⟨(P.high l).subtype,fun _ _ => rfl,fun _ => rfl⟩
  exact iso f ⟨fun _ _ => Subtype.ext,fun x => ⟨⟨x,fun i g => b i (.inl g) _⟩,rfl⟩⟩
    (step (u+1-l).toNat l (by omega))

lemma Map.QI.vanish {f : Map σ P Q} (h : f.QI) (n : ℤ) : P.Vanish n ↔ Q.Vanish n := by
  constructor
  · intro e x
    obtain ⟨x,rfl⟩ := (h n).2 x
    rw [e x,map_zero]
  · exact fun e x => (h n).1 ((e _).trans (map_zero _).symm)

lemma Map.QI.acyclic {f : Map σ P Q} (h : f.QI) : P.Acyclic ↔ Q.Acyclic :=
  forall_congr' h.vanish

lemma acyclic_cone (f : Hom A B) (a : A.Acyclic) (b : B.Acyclic) : (cone f).Acyclic :=
  qi_iff.mp (fun n => h_bij_zero _ (a n) (b n))

lemma acyclic_comm (A B : BComplex R) :
    (A.tensor B).Acyclic ↔ (B.tensor A).Acyclic := (isEqv_comm A B).qi.acyclic

lemma d_tensor_single (P : BComplex R) (M : ModuleCat.{0} R) (n : ℤ) :
    (P.tensor (single M n)).d = P.d.rTensor M := by
  apply LinearMap.ext
  intro x
  induction x using tensorInd P (single M n) with
  | mem => rw [d_tmul,single_d,TensorProduct.tmul_zero,add_zero]; rfl
  | add _ _ i j => rw [map_add,map_add,i,j]

lemma Acyclic.tensor_single (a : A.Acyclic) (M : ModuleCat.{0} R)
    [Module.Flat R M] (n : ℤ) : (A.tensor (single M n)).Acyclic := by
  apply acyclic_of_exact
  rw [d_tensor_single]
  exact Module.Flat.rTensor_exact M fun x => ⟨a.exact x,by rintro ⟨y,rfl⟩; simp⟩

lemma Acyclic.tensor (a : A.Acyclic) (p : P.IsPerf) : (A.tensor P).Acyclic := by
  rw [acyclic_comm]
  apply generate (fun X => (X.tensor A).Acyclic) _ _ P
  · intro n
    have := (term_perf p n).projective
    exact (acyclic_comm _ _).mpr (a.tensor_single _ _)
  · intro X Y f h
    exact ((isEqv_of_bijective h).tensor (isEqv_id A)).qi.acyclic.mp
  · intro X Y f i j
    exact (tc_eqv f A).qi.acyclic.mpr (acyclic_cone _ i j)

lemma Map.QI.tensor {f : Hom A B} (i : f.QI) (p : P.IsPerf) :
    (f.tensor P.id).QI :=
  qi_iff.mpr ((tc_eqv f P).qi.acyclic.mp ((qi_iff.mp i).tensor p))

end OAI.NumberTheory.Langlands.AG.BComplex
