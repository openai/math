module
public import OAI.NumberTheory.BSD.C10.Sec.Exit
public import OAI.NumberTheory.BSD.C10.Sec.Composite
public import OAI.NumberTheory.BSD.C10.DSL.ConfigOps

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open Function

namespace Partition
variable {α β γ : Type} {i : α ↪ γ} {j : β ↪ γ}

theorem prod_eq [Fintype α] [Fintype β] [Fintype γ] {M : Type*} [CommMonoid M]
    (s : Partition i j) (f : γ → M) :
    ∏ c, f c = (∏ a, f (i a)) * ∏ b, f (j b) := by
  rw [← s.equiv.prod_comp f, Fintype.prod_sum_type]
  rfl

def joinFun (s : Partition i j) {X : Type*} (f : α → X) (g : β → X) : γ → X :=
  Sum.elim f g ∘ s.equiv.symm

@[simp] theorem joinFun_left (s : Partition i j) {X : Type*} (f : α → X) (g : β → X)
    (a : α) : s.joinFun f g (i a) = f a := by
  rw [joinFun, comp_apply, ← s.equiv_inl, Equiv.symm_apply_apply]
  rfl

@[simp] theorem joinFun_right (s : Partition i j) {X : Type*} (f : α → X) (g : β → X)
    (b : β) : s.joinFun f g (j b) = g b := by
  rw [joinFun, comp_apply, ← s.equiv_inr, Equiv.symm_apply_apply]
  rfl

theorem sumMap {a b c : Type} {k : a ↪ c} {l : b ↪ c}
    (s : Partition i j) (t : Partition k l) :
    Partition (i.sumMap k) (j.sumMap l) where
  disjoint := by
    rintro (x | x) (y | y)
    · exact fun e => s.disjoint x y (Sum.inl.inj e)
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · exact fun e => t.disjoint x y (Sum.inr.inj e)
  cover := by
    rintro (z | z)
    · rcases s.cover z with ⟨x,rfl⟩ | ⟨y,rfl⟩
      · exact .inl ⟨.inl x,rfl⟩
      · exact .inr ⟨.inl y,rfl⟩
    · rcases t.cover z with ⟨x,rfl⟩ | ⟨y,rfl⟩
      · exact .inl ⟨.inr x,rfl⟩
      · exact .inr ⟨.inr y,rfl⟩

end Partition

variable {p q r : Pack palette} {i : p.Hom r} {j : q.Hom r}

namespace Pack

namespace Partitioned

theorem vert (s : Partitioned i j) : Partition i.vert j.vert where
  disjoint x y h := s.ord.disjoint x.1 y.1 (congrArg Sigma.fst h)
  cover z := (s.ord.cover z.1).imp (i.range_vert z).mpr (j.range_vert z).mpr

theorem row (s : Partitioned i j) : Partition i.row j.row :=
  s.vert.sumMap s.aux

theorem weight (s : Partitioned i j) (z : Exit r) (a : ℕ) :
    z.weight a = (z.res i).weight a * (z.res j).weight a := by
  unfold Exit.weight
  rw [s.vert.prod_eq, s.aux.prod_eq, mul_mul_mul_comm]
  rfl

theorem fits (s : Partitioned i j) {z : Exit r} {a : ℕ} :
    z.Fits a ↔ (z.res i).Fits a ∧ (z.res j).Fits a := by
  refine ⟨fun h => ⟨h.res _, h.res _⟩, ?_⟩
  rintro ⟨h,g⟩ v
  rcases s.vert.cover v with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · simpa using h x
  · simpa using g x

theorem le_exit (s : Partitioned i j) {z w : Exit r} :
    z ≤ w ↔ z.res i ≤ w.res i ∧ z.res j ≤ w.res j := by
  refine ⟨fun h => ⟨Exit.res_le h _, Exit.res_le h _⟩, ?_⟩
  rintro ⟨h,g⟩
  constructor
  · intro v
    rcases s.vert.cover v with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact h.1 x
    · exact g.1 x
  · intro v
    rcases s.aux.cover v with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact h.2 x
    · exact g.2 x

theorem exit_ext (s : Partitioned i j) {z w : Exit r}
    (h : z.res i = w.res i) (g : z.res j = w.res j) : z = w :=
  le_antisymm (s.le_exit.mpr ⟨h.le,g.le⟩) (s.le_exit.mpr ⟨h.ge,g.ge⟩)

end Partitioned

namespace Hom.Bij

theorem vert (s : i.Bij) : Surjective i.vert :=
  fun z => (i.range_vert z).mpr (s.ord z.1)

theorem row (s : i.Bij) : Surjective i.row := by
  rintro (v | j)
  · obtain ⟨x,rfl⟩ := s.vert v
    exact ⟨.inl x,rfl⟩
  · obtain ⟨x,rfl⟩ := s.aux j
    exact ⟨.inr x,rfl⟩

end Hom.Bij

end Pack

namespace Exit

def join (s : Pack.Partitioned i j) (x : Exit p) (y : Exit q) : Exit r where
  ord := s.vert.joinFun x.ord y.ord
  aux := s.aux.joinFun x.aux y.aux
  mem k := by
    rcases s.aux.cover k with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · simpa using x.mem a
    · simpa using y.mem a

section
variable (s : Pack.Partitioned i j) (x : Exit p) (y : Exit q)

@[simp] theorem join_res_left : (join s x y).res i = x :=
  Exit.ext (funext fun _ => s.vert.joinFun_left ..)
    (funext fun _ => s.aux.joinFun_left ..)

@[simp] theorem join_res_right : (join s x y).res j = y :=
  Exit.ext (funext fun _ => s.vert.joinFun_right ..)
    (funext fun _ => s.aux.joinFun_right ..)

@[simp] theorem join_ord_left (v : p.Vert) :
    (join s x y).ord (i.vert v) = x.ord v :=
  s.vert.joinFun_left ..

@[simp] theorem join_ord_right (v : q.Vert) :
    (join s x y).ord (j.vert v) = y.ord v :=
  s.vert.joinFun_right ..

@[simp] theorem join_aux_left (k : p.aux.ix) :
    (join s x y).aux (i.aux.emb k) = x.aux k :=
  s.aux.joinFun_left ..

@[simp] theorem join_aux_right (k : q.aux.ix) :
    (join s x y).aux (j.aux.emb k) = y.aux k :=
  s.aux.joinFun_right ..

@[simp] theorem res_join (z : Exit r) :
    join s (z.res i) (z.res j) = z :=
  s.exit_ext (join_res_left ..) (join_res_right ..)

@[simp] theorem join_weight (a : ℕ) :
    (join s x y).weight a = x.weight a * y.weight a := by
  rw [s.weight, join_res_left, join_res_right]

@[simp] theorem join_fits (a : ℕ) :
    (join s x y).Fits a ↔ x.Fits a ∧ y.Fits a := by
  rw [s.fits, join_res_left, join_res_right]

@[simp] theorem join_full (a : ℕ) :
    join s (full a p) (full a q) = full a r :=
  s.exit_ext (by rw [join_res_left, full_res]) (by rw [join_res_right, full_res])

end

section
variable (x : Exit p) (y : Exit q)

def add : Exit (p.add q) :=
  join (i := p.inl q) (j := p.inr q) ⟨.inl_inr, .inl_inr⟩ x y

@[simp] theorem add_res_inl : (x.add y).res (p.inl q) = x := join_res_left ..
@[simp] theorem add_res_inr : (x.add y).res (p.inr q) = y := join_res_right ..

@[simp] theorem add_weight (a : ℕ) :
    (x.add y).weight a = x.weight a * y.weight a := join_weight ..

@[simp] theorem add_fits (a : ℕ) :
    (x.add y).Fits a ↔ x.Fits a ∧ y.Fits a := join_fits ..

@[simp] theorem add_full (p q : Pack palette) (a : ℕ) :
    (full a p).add (full a q) = full a (p.add q) := join_full ..

end

end Exit

end OAI.NumberTheory.BSD.C10
