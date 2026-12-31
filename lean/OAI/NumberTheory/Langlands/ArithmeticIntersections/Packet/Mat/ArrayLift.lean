module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat.Array

/-!
# Natural transformations between array functors

Any map between their evaluations at `one` lifts uniquely.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat

open scoped Ac

variable {C : Ac} {a b : Mat} (F G : AF Mat C)

theorem total (a : Mat) :
    ∑ i : Idx a, F.map (pr i) ≫ₐ F.map (iota i) = aid (F a) := by
  simp only [← F.map_seq, ← F.map_sum, sum_pr_iota, AF.map_aid]

theorem ext_pr {X} {f g : Mor X (F a)}
    (h : ∀ i, f ≫ₐ F.map (pr i) = g ≫ₐ F.map (pr i)) : f = g := by
  rw [← Mor.seq_aid f, ← Mor.seq_aid g, ← total, Mor.seq_sum, Mor.seq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Mor.seq_assoc, h, Mor.seq_assoc]

theorem ext_iota {X} {f g : Mor (F a) X}
    (h : ∀ i, F.map (iota i) ≫ₐ f = F.map (iota i) ≫ₐ g) : f = g := by
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← total, Mor.sum_seq, Mor.sum_seq]
  exact Finset.sum_congr rfl fun i _ => by rw [Mor.seq_assoc, h, Mor.seq_assoc]

def lift (f : Mor (F one) (G one)) (a : Mat) : Mor (F a) (G a) :=
  ∑ i, F.map (pr i) ≫ₐ f ≫ₐ G.map (iota i)

variable (f : Mor (F one) (G one))

@[simp] theorem lift_pr (i : Idx a) :
    lift F G f a ≫ₐ G.map (pr i) = F.map (pr i) ≫ₐ f := by
  simp [lift, Mor.sum_seq, ← G.map_seq, apply_ite]

@[simp] theorem iota_lift (i : Idx a) :
    F.map (iota i) ≫ₐ lift F G f a = f ≫ₐ G.map (iota i) := by
  apply ext_pr
  intro j
  rw [Mor.seq_assoc, lift_pr, ← Mor.seq_assoc, Mor.seq_assoc f, ← F.map_seq, ← G.map_seq, iota_pr]
  split <;> simp

@[simp] theorem lift_one : lift F G f one = f := by
  apply ext_pr
  intro i
  have hi : pr i = aid one := ext fun j k => by rw [Subsingleton.elim i j, get_pr, get_aid]
  rw [lift_pr, hi]; simp

@[simp] theorem lift_aid (a : Mat) : lift F F (aid _) a = aid _ := by
  apply ext_pr; simp

@[simp] theorem lift_seq (H : AF Mat C) (g : Mor (G one) (H one)) (a : Mat) :
    lift F G f a ≫ₐ lift G H g a = lift F H (f ≫ₐ g) a := by
  apply ext_pr; intro i
  rw [Mor.seq_assoc, lift_pr, ← Mor.seq_assoc, lift_pr, Mor.seq_assoc, lift_pr]

def liftIso (e : IsoA (F one) (G one)) (a : Mat) : IsoA (F a) (G a) where
  hom := lift F G e.hom a
  inv := lift G F e.inv a
  hom_inv := by simp
  inv_hom := by simp

@[simp] theorem liftIso_one (e : IsoA (F one) (G one)) : liftIso F G e one = e :=
  IsoA.ext (lift_one ..)


variable [QLinear C]

theorem map_end_one (r : Mor one one) :
    F.map r = get r default default • aid (F one) := by
  let c : ℚ →+ Mor (F one) (F one) :=
    AddMonoidHom.mk' (fun q => F.map (of (fun _ _ => q))) (fun _ _ => F.map_add ..)
  have r' : of (fun _ _ => get r default default) = r := ext fun i j => by
    rw [Subsingleton.elim i default, Subsingleton.elim j default, get_of]
  have r1 : of (fun _ _ => 1) = aid one := ext fun i j => by
    rw [get_of, get_aid, ite_eq_left (Subsingleton.elim ..)]
  have := map_rat_smul c (get r default default) 1
  rw [smul_eq_mul, mul_one] at this
  change F.map _ = _ • F.map _ at this
  rwa [r', r1, F.map_aid] at this

theorem lift_nat (r : Mor a b) :
    F.map r ≫ₐ lift F G f b = lift F G f a ≫ₐ G.map r := by
  apply ext_pr; intro i
  apply ext_iota; intro j
  rw [Mor.seq_assoc, lift_pr, Mor.seq_assoc (lift ..),
    ← Mor.seq_assoc _ (lift ..), iota_lift, Mor.seq_assoc f]
  simp only [← Mor.seq_assoc _ _ f, ← F.map_seq, ← G.map_seq]
  rw [map_end_one, map_end_one]; simp

def liftAI (e : IsoA (F one) (G one)) : AI F G where
  app := liftIso F G e
  natural := lift_nat F G e.hom

