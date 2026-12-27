module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Algebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits BSD.P3.Paired
open Category Preadditive

namespace BSD.Depth.Lv

variable {C : Type*} [Category* C] [Preadditive C]
    {I : Type*} [AddCommGroup I] [One I]

/-- Triangular chain map. -/
@[ext] structure Glide (A B : Pair C I) where
  x : ∀ i, A.R i ⟶ B.R i
  y : ∀ i, A.R i ⟶ B.R (i+1)
  p : ∀ i, x i ≫ B.blocks.p i = A.blocks.p i ≫ x i
  a : ∀ i, x i ≫ B.blocks.a i + y i ≫ B.blocks.p (i+1) = A.blocks.a i ≫ x (i+1)
  b : ∀ i, x i ≫ B.blocks.b i + y i ≫ B.blocks.c (i+1) =
    A.blocks.a i ≫ y (i+1) + A.blocks.b i ≫ x (i+1+1)
  c : ∀ i, x i ≫ B.blocks.c i = A.blocks.p i ≫ y i + A.blocks.c i ≫ x (i+1)

variable {A B D E : Pair C I}

namespace Glide

variable (g : Glide A B)

def mat {i j : I} (h : i+1 = j) (s : BinSum (A.R i) (A.R j)) (t : BinSum (B.R i) (B.R j)) :
    s.pt ⟶ t.pt :=
  s.mat t (g.x i) 0 (g.y i ≫ eqToHom (congrArg B.R h)) (g.x j)

private lemma comm {i j j' k : I} (h : i+1 = j) (e : j = j') (h' : j+1 = k)
    (s : BinSum (A.R i) (A.R j)) (s' : BinSum (A.R j') (A.R k))
    (t : BinSum (B.R i) (B.R j)) (t' : BinSum (B.R j') (B.R k)) :
    g.mat h s t ≫ B.blocks.block' h e h' t t' =
      A.blocks.block' h e h' s s' ≫ g.mat (by rw [← e,h']) s' t' := by
  subst j' k j
  simp [mat, Blocks.block, BinSum.mat_mat, g.a, g.b, g.c, g.p]

def map (s : Sums A.R) (t : Sums B.R) : A.complex' s ⟶ B.complex' t where
  f i := g.mat (sub_add_cancel i 1) (s i) (t i)
  comm' i j h := by
    rw [Pair.d_rel _ h, Pair.d_rel _ h]
    exact g.comm ..

@[simps] def pre (f : D ⟶ A) : Glide D B where
  x i := f.f i ≫ g.x i
  y i := f.f i ≫ g.y i
  p i := by rw [assoc, g.p, f.comm.p_assoc]
  a i := by rw [assoc, assoc, ← comp_add, g.a, f.comm.a_assoc]
  b i := by rw [assoc, assoc, ← comp_add, g.b, comp_add, f.comm.a_assoc, f.comm.b_assoc]
  c i := by rw [assoc, g.c, comp_add, f.comm.p_assoc, f.comm.c_assoc]

@[simps] def post (f : B ⟶ D) : Glide A D where
  x i := g.x i ≫ f.f i
  y i := g.y i ≫ f.f (i+1)
  p i := by rw [assoc, f.comm.p, ← assoc, g.p, assoc]
  a i := by simpa only [add_comp, assoc, f.comm.a, f.comm.p] using g.a i =≫ f.f _
  b i := by simpa only [add_comp, assoc, f.comm.b, f.comm.c] using g.b i =≫ f.f _
  c i := by simpa only [add_comp, assoc, f.comm.c] using g.c i =≫ f.f _

lemma pre_pre (f : D ⟶ A) (k : E ⟶ D) : (g.pre f).pre k = g.pre (k ≫ f) := by ext <;> simp
lemma post_post (f : B ⟶ D) (k : D ⟶ E) : (g.post f).post k = g.post (f ≫ k) := by ext <;> simp
lemma pre_post (f : D ⟶ A) (k : B ⟶ E) : (g.pre f).post k = (g.post k).pre f := by ext <;> simp

lemma map_pre (f : D ⟶ A) (r : Sums D.R) (s : Sums A.R) (t : Sums B.R) :
    Pair.complexMap' r s f ≫ g.map s t = (g.pre f).map r t := by
  ext i
  simp [map, mat, BinSum.map, BinSum.mat_mat]

lemma map_post (f : B ⟶ D) (r : Sums A.R) (s : Sums B.R) (t : Sums D.R) :
    g.map r s ≫ Pair.complexMap' s t f = (g.post f).map r t := by
  ext i
  simp [map, mat, BinSum.map, BinSum.mat_mat]

end Glide

/-- Homotopy input. -/
structure Tool (A : Pair C I) where
  j : ∀ i, A.R i ⟶ A.R i
  comm : ∀ i, A.blocks.p i ≫ j i = j i ≫ A.blocks.p i

namespace Tool

variable (h : Tool A)

/-- Path through the paired terms. -/
def path : Glide A A where
  x i := 𝟙 _ - A.blocks.p i ≫ h.j i
  y i := -off A.blocks A.blocks h.j i
  p i := by rw [sub_comp, comp_sub, id_comp, comp_id, assoc, h.comm]
  a i := by
    rw [h.comm, h.comm (i+1)]
    have ha := eq_neg_of_add_eq_zero_left (A.isDiff.pa i)
    simp only [off, sub_comp, neg_comp, add_comp, comp_sub, id_comp, comp_id,
      assoc, ha, comp_neg]
    abel
  b i := by
    rw [h.comm i]
    have hb := eq_neg_of_add_eq_zero_left (A.isDiff.pb i)
    have ha := eq_neg_of_add_eq_zero_left (A.isDiff.aa i)
    simp only [off, sub_comp, neg_comp, add_comp, comp_sub, id_comp, comp_id, assoc, hb,
      comp_neg, comp_add, reassoc_of% ha]
    abel
  c i := by
    have ha := eq_neg_of_add_eq_zero_left (A.isDiff.pa i)
    simp only [off, sub_comp, id_comp, assoc, comp_neg, comp_add, reassoc_of% ha,
      neg_comp, comp_sub, comp_id]
    abel

lemma path_x (i : I) : h.path.x i = 𝟙 _ - A.blocks.p i ≫ h.j i := rfl

lemma path_y (i : I) : h.path.y i =
    -(A.blocks.a i ≫ h.j (i+1) + h.j i ≫ A.blocks.c i) := rfl

def homotopy (s : Sums A.R) : Homotopy (h.path.map s s) (𝟙 _) := by
  refine (Homotopy.ofEq ?_).trans (Runup.pathHomotopy A s h.j)
  ext i
  rw [Runup.path_f]
  simp only [Glide.map, Glide.mat, path, neg_comp, Runup.cross, comm]

end Tool

/-- Map of homotopy tools. -/
def Sync (f : A ⟶ B) (h : Tool A) (k : Tool B) : Prop :=
  ∀ i, f.f i ≫ k.j i = h.j i ≫ f.f i

variable {f : A ⟶ B} {h : Tool A} {k : Tool B}

lemma Sync.path (r : Sync f h k) : k.path.pre f = h.path.post f := by
  ext i
  · rw [Glide.pre_x, Glide.post_x, Tool.path_x, Tool.path_x, comp_sub, comp_id,
      sub_comp, id_comp, f.comm.p_assoc, r i, assoc]
  · rw [Glide.pre_y, Glide.post_y, Tool.path_y, Tool.path_y, comp_neg, comp_add,
      neg_comp, add_comp, f.comm.a_assoc, r (i+1), assoc, reassoc_of% (r i), f.comm.c, assoc]

/-- Comparison witness. -/
structure Ride (f : A ⟶ B) (h : Tool A) (k : Tool B) where
  sync : Sync f h k
  back : Glide B A
  left : back.pre f = h.path
  right : back.post f = k.path

namespace Ride
variable (r : Ride f h k)

/-- The homotopy equivalence. -/
def equiv (s : Sums A.R) (t : Sums B.R) : HomotopyEquiv (A.complex' s) (B.complex' t) where
  hom := Pair.complexMap' s t f
  inv := r.back.map t s
  homotopyHomInvId := by
    rw [Glide.map_pre, r.left]
    exact h.homotopy s
  homotopyInvHomId := by
    rw [Glide.map_post, r.right]
    exact k.homotopy t

/-- Witness at an individual pivot. -/
def runup (i : I) : Runup (A.blocks.p i) (B.blocks.p i) (f.f i) where
  comm := (f.comm.p i).symm
  j := h.j i
  k := k.j i
  slide := (r.sync i).symm
  head := r.back.x i
  echo := r.back.x i
  head_left := congrArg (fun g => g.x i) r.left
  head_right := congrArg (fun g => g.x i) r.right
  echo_left := by rw [← h.comm]; exact congrArg (fun g => g.x i) r.left
  echo_right := by rw [← k.comm]; exact congrArg (fun g => g.x i) r.right

end Ride

/-! ## Finite geometric sums -/

section
variable {X : C}

def kick (p : X ⟶ X) : End X := 𝟙 _ - p

def hop (p : X ⟶ X) (n : ℕ) : X ⟶ X := (kick p ^ n : End X)

lemma hop_zero (p : X ⟶ X) : hop p 0 = 𝟙 _ := pow_zero (kick p)

lemma hop_succ (p : X ⟶ X) (n : ℕ) :
    hop p (n+1) = hop p n ≫ (𝟙 _ - p) := pow_succ' (kick p) n

def wheel (p : X ⟶ X) (n : ℕ) : X ⟶ X :=
  (∑ k ∈ Finset.range n, kick p ^ k : End X)

lemma wheel_zero (p : X ⟶ X) : wheel p 0 = 0 := Finset.sum_range_zero _

lemma wheel_next (p : X ⟶ X) (n : ℕ) :
    wheel p (n+1) = wheel p n + hop p n :=
  Finset.sum_range_succ _ _

lemma wheel_pos (p : X ⟶ X) (n : ℕ) (hn : 0 < n) :
    wheel p n = (∑ k : Fin (n-1), hop p (k.val+1)) + 𝟙 _ := by
  cases n with
  | zero => omega
  | succ n =>
    change (∑ k ∈ Finset.range (n+1), hop p k) = _
    rw [Finset.sum_range_succ', hop_zero, Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range]

lemma wheel_comm (p : X ⟶ X) (n : ℕ) :
    p ≫ wheel p n = wheel p n ≫ p := by
  let v := kick p
  have e : p = (1 - v : End _) := (sub_sub_cancel ..).symm
  conv_lhs => lhs; rw [e]
  conv_rhs => rhs; rw [e]
  change (∑ k ∈ Finset.range n, v ^ k) * (1 - v) = (1 - v) * (∑ k ∈ Finset.range n, v ^ k)
  rw [geom_sum_mul_neg, mul_neg_geom_sum]

end

variable (A)

/-- Tool for a finite number of rounds. -/
def rounds (n : ℕ) : Tool A where
  j i := wheel (A.blocks.p i) n
  comm _ := wheel_comm _ n

lemma rounds_x (i : I) (n : ℕ) :
    (rounds A n).path.x i = hop (A.blocks.p i) n := by
  let v := kick (A.blocks.p i)
  have e : A.blocks.p i = (1 - v : End _) := (sub_sub_cancel ..).symm
  rw [Tool.path_x]
  conv_lhs => rhs; lhs; rw [e]
  change 1 - (∑ k ∈ Finset.range n, v ^ k) * (1 - v) = v ^ n
  rw [geom_sum_mul_neg, sub_sub_cancel]

private lemma y_succ (i : I) (n : ℕ) :
    (rounds A (n+1)).path.y i =
      (rounds A n).path.y i ≫ (𝟙 _ - A.blocks.p (i+1)) +
      hop (A.blocks.p i) n ≫ (-(A.blocks.a i + A.blocks.c i)) := by
  have e (j : I) : (rounds A (n+1)).j j = (rounds A n).j j + (rounds A n).path.x j := by
    rw [rounds_x]
    exact wheel_next ..
  rw [Tool.path_y, e, e, ← rounds_x, comp_add, add_comp, comp_neg, comp_add, comp_sub,
    comp_id, ← (rounds A n).path.a, Tool.path_y]
  abel

/-- Cross-lane term of a power of the triangular one-step path. -/
lemma rounds_y (i : I) (n : ℕ) :
    (rounds A n).path.y i =
      ∑ k : Fin n, hop (A.blocks.p i) k ≫
        (-(A.blocks.a i + A.blocks.c i)) ≫ hop (A.blocks.p (i+1)) (n-1-k) := by
  induction n with
  | zero =>
    have e (j : I) : (rounds A 0).j j = 0 := wheel_zero (A.blocks.p j)
    simp [Tool.path_y, e]
  | succ n ih =>
    rw [y_succ, ih, sum_comp]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc, Nat.add_sub_cancel, Nat.sub_self, hop_zero, comp_id]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [show n-k = n-1-k+1 by omega, hop_succ, assoc, assoc]

end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer
