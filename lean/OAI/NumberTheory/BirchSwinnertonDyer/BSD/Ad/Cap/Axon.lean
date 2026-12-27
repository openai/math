module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cap.Floor

/-! Warm atom points in Wide. Products and gates. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open scoped _root_.Matrix
open Long
namespace Cap

open Fan Mat CAT
variable {a : Ambient} {e : Env}
variable {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]

def Axon (e : Env) (A : Slot) [Live A] :=
  {x : (e.wide A).X // ∃ p : Program e A, p.Warm ∧ p.Atom ∧ p.point = x}

namespace Axon

instance : MetricSpace (Axon e A) := by unfold Axon; infer_instance

@[ext] theorem ext {x y : Axon e A} (h : x.val = y.val) : x = y := Subtype.ext h

@[simp] theorem dist_val (x y : Axon e A) : dist x.val y.val = dist x y := rfl

structure Rep (x : Axon e A) (p : Program e A) : Prop where
  warm : p.Warm
  atom : p.Atom
  eq : p.point = x.val

theorem exists_rep (x : Axon e A) : ∃ p, x.Rep p := by
  obtain ⟨_,w,k,r⟩ := x.prop
  exact ⟨_,w,k,r⟩

variable {x x' : Axon e A} {y y' : Axon e B} {p q : Program e A} {r : Program e B}

theorem Rep.dist (h : x.Rep p) (g : x'.Rep q) :
    dist p.point q.point = dist x x' := by rw [h.eq,g.eq,dist_val]

theorem Rep.unique (h : x.Rep p) (g : x'.Rep p) : x = x' :=
  ext (h.eq.symm.trans g.eq)

theorem Rep.same (h : x.Rep p) (g : x.Rep q) : Program.Same A.own p q :=
  (Program.point_eq h.warm g.warm).mp (h.eq.trans g.eq.symm)

def of (w : p.Warm) (k : p.Atom) : Axon e A :=
  ⟨p.point,p,w,k,rfl⟩

theorem exists_ten (x : Axon e A) (y : Axon e B) :
    ∃ z : Axon e (A*B), ∀ {p r}, x.Rep p → y.Rep r → z.Rep (p.ten r) := by
  obtain ⟨_,i⟩ := x.exists_rep
  obtain ⟨_,j⟩ := y.exists_rep
  refine ⟨of (i.warm.ten j.warm) (i.atom.ten j.atom),
    fun {_ _} a b => ⟨a.warm.ten b.warm,a.atom.ten b.atom,
      (Program.point_eq (a.warm.ten b.warm) (i.warm.ten j.warm)).mpr ?_⟩⟩
  rw [Shape.own_mul]
  exact (a.same i).ten (b.same j)

def ten (x : Axon e A) (y : Axon e B) := (exists_ten x y).choose

theorem Rep.ten (i : x.Rep p) (j : y.Rep r) :
    (x ⊗ₛ y).Rep (p.ten r) := (exists_ten x y).choose_spec i j

theorem exists_act (x : Axon e A) (g : Gate e A B) :
    ∃ y : Axon e B, ∀ {p}, x.Rep p → y.Rep (p.push g.mat) := by
  obtain ⟨q,i⟩ := x.exists_rep
  refine ⟨of (i.warm.change g.ready) (i.atom.push g.change.surj),
    fun {p} j => ⟨j.warm.change g.ready,j.atom.push g.change.surj,?_⟩⟩
  change (p.push g.change.mat).point = (q.push g.change.mat).point
  rw [← dist_eq_zero, Program.dist_point_change g.ready j.warm i.warm, j.dist i,dist_self]

def act (x : Axon e A) (g : Gate e A B) := (exists_act x g).choose

def perm (x : Axon e A) (s : Reindex A B) := x.act (.perm s)

theorem Rep.act (i : x.Rep p) (g : Gate e A B) :
    (x.act g).Rep (p.push g.mat) := (exists_act x g).choose_spec i

section

variable (x x' y y') (g : Gate e A C)

@[simp] theorem dist_ten_right : dist (x ⊗ₛ y) (x' ⊗ₛ y) = dist x x' := by
  obtain ⟨_,i⟩ := x.exists_rep
  obtain ⟨_,j⟩ := x'.exists_rep
  obtain ⟨_,k⟩ := y.exists_rep
  rw [← (i.ten k).dist (j.ten k),← i.dist j]
  exact Program.dist_point_ten i.warm j.warm k.warm k.atom

@[simp] theorem dist_ten_left : dist (x ⊗ₛ y) (x ⊗ₛ y') = dist y y' := by
  obtain ⟨_,i⟩ := y.exists_rep
  obtain ⟨_,j⟩ := y'.exists_rep
  obtain ⟨_,k⟩ := x.exists_rep
  rw [← (k.ten i).dist (k.ten j),← i.dist j]
  exact Program.dist_point_ten' i.warm j.warm k.warm k.atom

@[simp] theorem dist_act : dist (x.act g) (x'.act g) = dist x x' := by
  obtain ⟨_,i⟩ := x.exists_rep
  obtain ⟨_,j⟩ := x'.exists_rep
  rw [← (i.act g).dist (j.act g),← i.dist j]
  exact Program.dist_point_change g.ready i.warm j.warm

@[simp] theorem act_refl : x.act (.refl A) = x := by
  obtain ⟨_,i⟩ := x.exists_rep
  exact (i.act _).unique (by simpa)

theorem act_trans (h : Gate e C D) :
    x.act (g.trans h) = (x.act g).act h := by
  obtain ⟨_,i⟩ := x.exists_rep
  exact (i.act _).unique (by simpa using (i.act g).act h)

@[simp] theorem act_symm : (x.act g).act g.symm = x := by rw [← act_trans]; simp
@[simp] theorem act_symm' (z : Axon e C) : (z.act g.symm).act g = z := act_symm _ g.symm

theorem act_kron (h : Gate e B D) :
    (x ⊗ₛ y).act (g.kron h) = x.act g ⊗ₛ y.act h := by
  obtain ⟨_,i⟩ := x.exists_rep
  obtain ⟨_,j⟩ := y.exists_rep
  apply ((i.ten j).act _).unique
  erw [← Program.ten_change i.warm.pp.rep j.warm.pp.rep g.change h.change]
  exact (i.act g).ten (j.act h)

theorem swap : .swap A B ◂ₛ (x ⊗ₛ y) = y ⊗ₛ x := by
  obtain ⟨_,i⟩ := x.exists_rep
  obtain ⟨_,j⟩ := y.exists_rep
  apply ((i.ten j).act _).unique
  rw [Gate.mat_perm,Program.ten_swap i.warm.pp.rep j.warm.pp.rep]
  exact j.ten i

end

def Thin (x : Axon e A) := ∃ p, x.Rep p ∧ p.Thin A.own

theorem Thin.of_rep (h : x.Thin) (i : x.Rep p) : p.Thin A.own := by
  obtain ⟨_,j,h⟩ := h
  exact Program.thin_closure i.warm
    (subset_closure ⟨_,⟨j.warm,h⟩,j.eq.trans i.eq.symm⟩)

theorem Thin.act (h : x.Thin) (g : Gate e A B) : (x.act g).Thin := by
  obtain ⟨_,i,h⟩ := h
  refine ⟨_,i.act _,?_⟩
  rw [g.change.own]
  exact h.push g.change.surj

theorem Thin.ten (h : x.Thin) (k : y.Thin) : (x ⊗ₛ y).Thin := by
  obtain ⟨_,i,h⟩ := h
  obtain ⟨_,j,k⟩ := k
  refine ⟨_,i.ten j,?_⟩
  rw [Shape.own_mul]
  exact h.ten k

theorem Thin.mid (h : x.Thin) (k : x'.Thin) {z : Axon e A}
    (e : z.val = mid x.val x'.val) : z.Thin := by
  obtain ⟨_,i,h⟩ := h
  obtain ⟨_,j,k⟩ := k
  obtain ⟨_,l⟩ := z.exists_rep
  refine ⟨_,l,Program.thin_mix i.warm j.warm l.warm h k (t:=1/2) ?_⟩
  rw [i.eq,j.eq,l.eq,e]
  rfl

end Axon

variable (ha : a.Rated A)

def cap (ha : a.Rated A) (F : Fan) : Axon a.env A :=
  Axon.of (warm ha F) (.gen _)

theorem rep_cap (F) : (cap ha F).Rep (play a A F) :=
  ⟨warm ha F, .gen _, rfl⟩

theorem dist_cap (F G) :
    dist (cap ha F) (cap ha G) ^ 2 = F.sep G (a.rate A) :=
  dist_play ha F G

theorem cap_eq {F G : Fan} (l : F.lo = G.lo) (h : F.hi = G.hi) :
    cap ha F = cap ha G := by
  rw [← dist_eq_zero,← sq_eq_zero_iff,dist_cap]
  simp [sep,l,h]

theorem wire_thin (x) : (cap ha (wire x)).Thin := by
  refine ⟨_,rep_cap ..,?_⟩
  rw [play_wire]
  exact (Program.Small.portal (a.env.fits_own A) (a.portal_qGen A x)).thin

end Cap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
