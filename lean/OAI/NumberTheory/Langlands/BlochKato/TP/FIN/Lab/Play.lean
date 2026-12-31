module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Group.Submonoid.BigOperators

/-!
# Actions on columns

Scalar rings acting on additive groups. Columns, matrices, and ranges.
No typeclass action to allow two different actions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab

variable {R S V W V' : Type*} [CommRing R] [CommRing S] [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup V'] {i j k : Type*}

/-- Ring action; applying it returns `V →+ V` rather than the type synonym `AddMonoid.End V`. -/
structure Act (R V : Type*) [CommRing R] [AddCommGroup V] where
  action : R →+* AddMonoid.End V

def Act.op (a : Act R V) (r : R) : V →+ V := a.action r

instance : CoeFun (Act R V) (fun _ => R → V →+ V) := ⟨Act.op⟩

def col (f : V →+ W) : (i → V) →+ (i → W) where
  toFun x t := f (x t)
  map_zero' := funext fun _ => f.map_zero
  map_add' _ _ := funext fun _ => f.map_add _ _

lemma col_apply (f : V →+ W) (x : i → V) (t : i) : col f x t = f (x t) := rfl

def cols (i : Type*) : AddMonoid.End V →+* AddMonoid.End (i → V) where
  toFun := col
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable (a : Act R V)

lemma act_zero : a 0 = 0 := map_zero a.action
lemma act_one : a 1 = AddMonoidHom.id _ := map_one a.action

lemma act_mul (x y) (v) : a (x * y) v = a x (a y v) := by rw [Act.op,map_mul]; rfl
lemma act_comm (x y) (v) : a x (a y v) = a y (a x v) := by rw [← act_mul,mul_comm,act_mul]
lemma act_sum (s : Finset i) (f : i → R) (v : V) :
    a (∑ t ∈ s, f t) v = ∑ t ∈ s, a (f t) v := by
  rw [Act.op,map_sum]
  exact AddMonoidHom.finsetSum_apply (fun t => a (f t)) s v

lemma act_add (x y) (v) : a (x + y) v = a x v + a y v := by rw [Act.op,map_add]; rfl

def mv [Fintype i] (M : Matrix j i R) : (i → V) →+ (j → V) where
  toFun x h := ∑ t, a (M h t) (x t)
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun _ => by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]

section
variable [Fintype i]

lemma mv_apply (M : Matrix j i R) (x) (h) : mv a M x h = ∑ t, a (M h t) (x t) := rfl

lemma mv_mul [Fintype j] (M : Matrix k j R) (N : Matrix j i R) (x) :
    mv a (M * N) x = mv a M (mv a N x) := by
  funext h
  simp only [mv_apply,Matrix.mul_apply,map_sum,act_sum,act_mul]
  exact Finset.sum_comm

lemma mv_diag [DecidableEq i] (d : i → R) (x) (h) :
    mv a (Matrix.diagonal d) x h = a (d h) (x h) := by
  rw [mv_apply,Finset.sum_eq_single_of_mem h (Finset.mem_univ _),Matrix.diagonal_apply_eq]
  intro t _ n
  rw [Matrix.diagonal_apply_ne _ (Ne.symm n),act_zero]
  rfl

lemma mv_one [DecidableEq i] (x : i → V) : mv a 1 x = x := by
  funext h
  rw [← Matrix.diagonal_one,mv_diag,act_one]
  rfl

lemma mv_add (M N : Matrix j i R) (x) : mv a (M + N) x = mv a M x + mv a N x := by
  funext h
  simp only [Pi.add_apply,mv_apply,Matrix.add_apply,act_add,Finset.sum_add_distrib]

lemma mv_sub (M N : Matrix j i R) (x) : mv a (M - N) x = mv a M x - mv a N x :=
  eq_sub_of_add_eq (by rw [← mv_add,sub_add_cancel])

lemma mv_smul (M : Matrix j i R) (r : R) (x) :
    mv a (r • M) x = col (a r) (mv a M x) := by
  funext h
  simp only [col_apply,mv_apply,Matrix.smul_apply,smul_eq_mul,act_mul,map_sum]

lemma col_mv (f : V →+ W) (b : Act S W) (M : Matrix j i R) (N : Matrix j i S)
    (h : ∀ r t v, f (a (M r t) v) = b (N r t) (f v)) (x) :
    col f (mv a M x) = mv b N (col f x) := by
  funext k
  simp only [col_apply,mv_apply,map_sum,h]

lemma map_mv (b : Act R W) (f : V →+ W) (h : ∀ r v, f (a r v) = b r (f v))
    (M : Matrix j i R) (x) :
    col f (mv a M x) = mv b M (col f x) :=
  col_mv a f b M M (fun _ _ => h _) x

lemma mv_col (M : Matrix j i R) (r : R) (x) :
    mv a M (col (a r) x) = col (a r) (mv a M x) :=
  (map_mv a a (a r) (act_comm a r) M x).symm

lemma mv_eq (b : Act S V) (M : Matrix j i R) (N : Matrix j i S)
    (h : ∀ r t, a (M r t) = b (N r t)) : mv a M = mv b N :=
  AddMonoidHom.ext fun _ => funext fun _ => by simp only [mv_apply,h]
end

lemma col_range {f : V →+ W} {x : i → W} :
    x ∈ (col f).range ↔ ∀ t, x t ∈ f.range := by
  refine ⟨?_,fun h => ?_⟩
  · rintro ⟨y,rfl⟩ t
    exact ⟨y t,rfl⟩
  · choose y e using fun t => AddMonoidHom.mem_range.mp (h t)
    exact ⟨y,funext e⟩

abbrev ran (f : V →+ W) : AddSubgroup W := f.range

lemma mem_ran (f : V →+ W) (v) : f v ∈ ran f := AddMonoidHom.mem_range.mpr ⟨_,rfl⟩

lemma ran_act_left {y v} (x) (h : v ∈ ran (a y)) : a x v ∈ ran (a (x*y)) := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨w,act_mul ..⟩

lemma ran_le {x y} (d : x ∣ y) : ran (a y) ≤ ran (a x) := by
  rintro _ ⟨v,rfl⟩
  obtain ⟨t,rfl⟩ := d
  exact ⟨a t v,(act_mul ..).symm⟩

lemma act_mem {x v} (y) (h : v ∈ ran (a x)) : a y v ∈ ran (a x) :=
  ran_le a (dvd_mul_left _ y) (ran_act_left a y h)

lemma ran_inf {x y} (cop : IsCoprime x y) :
    ran (a (x*y)) = ran (a x) ⊓ ran (a y) := by
  obtain ⟨c,d,h⟩ := cop
  apply le_antisymm (le_inf (ran_le a (dvd_mul_right ..)) (ran_le a (dvd_mul_left ..)))
  rintro v ⟨hx,hy⟩
  suffices a (c*x+d*y) v ∈ ran (a (x*y)) from by rwa [h,act_one] at this
  rw [act_add,act_mul,act_mul]
  refine add_mem (act_mem a c (ran_act_left a x hy)) (act_mem a d ?_)
  rw [mul_comm]
  exact ran_act_left a y hx

lemma reflect_act {x y} (cop : IsCoprime x y) {G : AddSubgroup V}
    (h : ran (a x) ≤ G) (s : ∀ c v, v ∈ G → a c v ∈ G)
    {v} (m : a y v ∈ G) : v ∈ G := by
  obtain ⟨c,d,e⟩ := cop
  suffices a (c*x+d*y) v ∈ G from by rwa [e,act_one] at this
  rw [act_add,act_mul,act_mul]
  exact add_mem (s c _ (h (mem_ran _ _))) (s d _ m)

lemma ran_cancel {x y} (cop : IsCoprime x y) {v}
    (h : a y v ∈ ran (a x)) : v ∈ ran (a x) :=
  reflect_act a cop le_rfl (fun c _ => act_mem a c) h

lemma ran_pair {f : V →+ W} {g : V' →+ W} {w} :
    w ∈ ran f ⊔ ran g ↔ ∃ u v, f u + g v = w := by
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩; exact ⟨_,_,rfl⟩
  · rintro ⟨_,_,rfl⟩; exact ⟨_,mem_ran _ _,_,mem_ran _ _,rfl⟩

lemma ran_pair_col {f : V →+ W} {g : V' →+ W} {w : i → W} :
    w ∈ ran (col f) ⊔ ran (col g) ↔ ∀ t, w t ∈ ran f ⊔ ran g := by
  simp only [ran_pair]
  constructor
  · rintro ⟨_,_,rfl⟩; exact fun _ => ⟨_,_,rfl⟩
  intro h; choose u v e using h; exact ⟨u,v,funext e⟩

section
variable [Fintype i] (M : Matrix j i R) {x y : R} {v : i → V}

lemma mv_mem (h : v ∈ ran (col (a x))) :
    mv a M v ∈ ran (col (a x)) := by
  rcases h with ⟨_,rfl⟩; rw [mv_col]; exact mem_ran _ _

lemma mv_mem_pair (h : v ∈ ran (col (a x)) ⊔ ran (col (a y))) :
    mv a M v ∈ ran (col (a x)) ⊔ ran (col (a y)) := by
  rcases AddSubgroup.mem_sup.mp h with ⟨_,hx,_,hy,rfl⟩
  rw [map_add]
  exact AddSubgroup.add_mem_sup (mv_mem a _ hx) (mv_mem a _ hy)

lemma row_mem (v : i → V) (r) (h : ∀ t, x ∣ M r t) :
    mv a M v r ∈ ran (a x) := by
  rw [mv_apply]
  exact sum_mem fun t _ => ran_le a (h t) (mem_ran _ _)

lemma row_mem_pair (v : i → V) (r) (h : ∀ t, ∃ c d, M r t = x*c + y*d) :
    mv a M v r ∈ ran (a x) ⊔ ran (a y) := by
  rw [mv_apply]
  apply sum_mem
  intro t _
  obtain ⟨c,d,e⟩ := h t
  rw [e,act_add,act_mul,act_mul]
  exact AddSubgroup.add_mem_sup (mem_ran _ _) (mem_ran _ _)

end

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
