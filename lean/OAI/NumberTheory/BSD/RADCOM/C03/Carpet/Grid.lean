module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Cylinder

/-!
# Strips and tensor degrees on a grid

A strip inserts a column cut into a row interval. Under orthogonality
the resulting rank is exact, also after intersecting with a row.
With grid degrees, degrees too are exact.

The grid degree hypothesis is enough for a similar exact rule for L
unions of rectangles (`elbow`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR
variable {S : Studio} (P : Carpet S) {A B C D : S.Obj}

def strip (x x' : P.Cut A) (y : P.Cut B) :=
  P.right x B ⊔ P.box x' y

lemma strip_mono {u v u' v' : P.Cut A} {y y' : P.Cut B}
    (hu : u ≤ u') (hv : v ≤ v') (hy : y ≤ y') :
    P.strip u v y ≤ P.strip u' v' y' :=
  sup_le_sup (P.monotone_right A B hu) (P.box_mono hv hy)

@[simp] lemma bot_strip (x : P.Cut A) (y : P.Cut B) : P.strip ⊥ x y = P.box x y := by
  simp [strip]

lemma top_strip (x : P.Cut A) (y : P.Cut B) :
    P.strip x ⊤ y = P.right x B ⊔ P.left A y := by rw [strip, top_box]

@[simp] lemma strip_bot (x x' : P.Cut A) (B) :
    P.strip x x' (⊥ : P.Cut B) = P.right x B := by simp [strip]

lemma strip_top {x x' : P.Cut A} (h : x ≤ x') (B) :
    P.strip x x' (⊤ : P.Cut B) = P.right x' B := by
  rw [strip, box_top, sup_of_le_right (P.monotone_right A B h)]

lemma strip_eq_inf {x x' : P.Cut A} (h : x ≤ x') (y : P.Cut B) :
    P.strip x x' y = (P.right x B ⊔ P.left A y) ⊓ P.right x' B := by
  rw [strip, box, inf_comm, sup_inf_assoc_of_le _ (P.monotone_right A B h)]

lemma strip_bounds {x x' : P.Cut A} (h : x ≤ x') (y : P.Cut B) :
    P.right x B ≤ P.strip x x' y ∧ P.strip x x' y ≤ P.right x' B :=
  ⟨le_sup_left, sup_le (P.monotone_right A B h) inf_le_left⟩

@[simp] lemma strip_self (x : P.Cut A) (y : P.Cut B) : P.strip x x y = P.right x B :=
  let h := P.strip_bounds (le_refl x) y
  h.2.antisymm h.1

lemma len_strip_raw {x x' : P.Cut A} (h : x ≤ x') (y : P.Cut B) :
    len (P.strip x x' y) = len x * P.rk B + len (P.box x' y) - len (P.box x y) := by
  have t := len_val (P.right x B) (P.box x' y)
  rw [inf_comm, box_inf_right, inf_of_le_right h, len_right] at t
  rw [strip, rk, ← t]
  abel

lemma len_strip {x x' : P.Cut A} (h : x ≤ x') {y : P.Cut B} (ho : P.Orth x y)
    (ho' : P.Orth x' y) :
    len (P.strip x x' y) = len x * P.rk B + (len x' - len x) * len y := by
  rw [P.len_strip_raw h, ho, ho', sub_mul, add_sub_assoc]

lemma len_strip_inf_right {x x' : P.Cut A} (h : x ≤ x') {y : P.Cut B}
    (ho : ∀ z : P.Cut A, P.Orth z y) (z : P.Cut A) :
    len (P.strip x x' y ⊓ P.right z B) =
      len (x ⊓ z) * P.rk B + (len (x' ⊓ z) - len (x ⊓ z)) * len y := by
  have sc : Scales (fun z : P.Cut A => P.box z y) (len y) :=
    .of_inf ho (fun _ _ => P.inf_box ..)
  have e : P.strip x x' y ⊔ P.right z B = P.strip (x ⊔ z) (x' ⊔ z) y := by
    rw [strip, strip, right_sup, sc.sup, sup_sup_sup_comm (P.right x B),
      sup_of_le_left (show P.box z y ≤ P.right z B from inf_le_left)]
  have t := len_val (P.strip x x' y) (P.right z B)
  rw [e, P.len_strip (sup_le_sup_right h z) (ho _) (ho _),
    P.len_strip h (ho _) (ho _), len_right] at t
  have inter (w : P.Cut A) : len (w ⊓ z) = len w + len z - len (w ⊔ z) := by
    rw [← len_val, add_sub_cancel_right]
  rw [inter, inter]
  linear_combination t

lemma map_whisker_strip {g : S.Hom B D} (h : S.IsIso g) (x x' : P.Cut A) (y) :
    P.map (S.whisker A g) (P.strip x x' y) = P.strip x x' (P.map g y) := by
  rw [strip, strip, P.map_sup, P.map_whisker_right h, P.map_whisker_box h]

lemma elbow_le {x x' : P.Cut A} {y y' : P.Cut B} (h : x ≤ x') (k : y ≤ y') :
    P.elbow x x' y y' ≤ P.box x' y' :=
  sup_le (P.box_mono h le_rfl) (P.box_mono le_rfl k)

lemma elbow_sup (x x' : P.Cut A) (y y' : P.Cut B) :
    P.right x B ⊔ P.elbow x x' y y' = P.strip x x' y := by
  rw [elbow, ← sup_assoc, sup_of_le_left (show P.box x y' ≤ P.right x B from inf_le_left)]
  rfl

lemma elbow_inf {x x' : P.Cut A} {y y' : P.Cut B} (h : x ≤ x') (k : y ≤ y') :
    P.right x B ⊓ P.elbow x x' y y' = P.box x y' := by
  apply le_antisymm
  · refine (inf_le_inf le_rfl (P.elbow_le h k)).trans ?_
    rw [inf_comm, box_inf_right, inf_of_le_right h]
  · exact le_inf inf_le_left le_sup_left

variable {P} in
lemma Pure.len_elbow (hp : P.Pure)
    {x x' : P.Cut A} {y y' : P.Cut B} (h : x ≤ x') (k : y ≤ y') :
    len (P.elbow x x' y y') = len x * len y' + len x' * len y - len x * len y := by
  have t := len_val (P.box x y') (P.box x' y)
  rw [box_inf_box, inf_of_le_left h, inf_of_le_right k, hp.len_box,
    hp.len_box, hp.len_box] at t
  rw [elbow, ← t]
  abel

lemma deg_sup_smaller {x y z : P.Cut A} (hx : P.Reg x) (hy : P.Reg y)
    (e : P.deg (x ⊔ y) = P.deg x + P.deg y - P.deg (x ⊓ y))
    (hz : P.Reg z) (hlt : z ≤ y) (hi : x ⊓ y ≤ z) :
    P.deg (x ⊔ z) = P.deg x + P.deg z - P.deg (x ⊓ y) := by
  have h₁ := P.supermod hx hz
  have meet : x ⊓ z = x ⊓ y :=
    le_antisymm (inf_le_inf le_rfl hlt) (le_inf inf_le_left hi)
  rw [meet] at h₁
  have h₂ := P.supermod (P.reg_sup hx hz) hy
  have modular : (x ⊔ z) ⊓ y = z := by
    rw [sup_comm, sup_inf_assoc_of_le _ hlt, sup_of_le_left hi]
  rw [modular, sup_assoc, sup_of_le_right hlt, e] at h₂
  linarith only [h₁, h₂]

namespace Grid
variable {P} (g : P.Grid)
include g

lemma reg_right {x : P.Cut A} (hx : P.Reg x) (B) : P.Reg (P.right x B) := by
  rw [← box_top]
  exact g.reg_box hx (P.reg_top _)

lemma reg_left {y : P.Cut B} (hy : P.Reg y) (A) : P.Reg (P.left A y) := by
  rw [← top_box]
  exact g.reg_box (P.reg_top _) hy

lemma deg_right {x : P.Cut A} (hx : P.Reg x) (B) :
    P.deg (P.right x B) = P.deg x * P.rk B + len x * P.total B := by
  rw [← box_top]
  exact g.deg_box hx (P.reg_top _)

lemma deg_left {y : P.Cut B} (hy : P.Reg y) (A) :
    P.deg (P.left A y) = P.total A * len y + P.rk A * P.deg y := by
  rw [← top_box]
  exact g.deg_box (P.reg_top _) hy

lemma total_mul (A B) :
    P.total (A * B) = P.total A * P.rk B + P.rk A * P.total B := by
  rw [total, ← P.right_top, g.deg_right (P.reg_top _)]

lemma total_one : P.total 1 = 0 := by
  have h := g.total_mul 1 1
  rw [mul_one, show P.rk 1 = 1 from P.rk_one, one_mul, mul_one, left_eq_add] at h
  exact h

lemma reg_strip {x x' : P.Cut A} {y : P.Cut B} (hx : P.Reg x) (hx' : P.Reg x')
    (hy : P.Reg y) : P.Reg (P.strip x x' y) :=
  P.reg_sup (g.reg_right hx _) (g.reg_box hx' hy)

lemma deg_strip_raw {x x' : P.Cut A} {y : P.Cut B} (hx : P.Reg x) (hx' : P.Reg x')
    (h : x ≤ x') (hy : P.Reg y) :
    P.deg (P.strip x x' y) =
      P.deg (P.right x B) + P.deg (P.box x' y) - P.deg (P.box x y) :=
  P.deg_sup_smaller (g.reg_right hx _) (g.reg_left hy _) (g.deg_cylinders hx hy)
    (g.reg_box hx' hy) inf_le_right (P.box_mono h le_rfl)

lemma deg_strip {x x' : P.Cut A} {y : P.Cut B} (hx : P.Reg x) (hx' : P.Reg x')
    (h : x ≤ x') (hy : P.Reg y) :
    P.deg (P.strip x x' y) = P.deg x * P.rk B + len x * P.total B +
      (P.deg x' - P.deg x) * len y + (len x' - len x) * P.deg y := by
  rw [g.deg_strip_raw hx hx' h hy, g.deg_right hx, g.deg_box hx hy, g.deg_box hx' hy]
  unfold prediction
  ring

lemma reg_elbow {x x' : P.Cut A} {y y' : P.Cut B} (hx : P.Reg x) (hx' : P.Reg x')
    (hy : P.Reg y) (hy' : P.Reg y') :
    P.Reg (P.elbow x x' y y') :=
  P.reg_sup (g.reg_box hx hy') (g.reg_box hx' hy)

lemma deg_elbow {x x' : P.Cut A} {y y' : P.Cut B} (hx : P.Reg x) (hx' : P.Reg x')
    (h : x ≤ x') (hy : P.Reg y) (hy' : P.Reg y') (k : y ≤ y') :
    P.deg (P.elbow x x' y y') =
      P.prediction x y' + P.prediction x' y - P.prediction x y := by
  have t := P.deg_sup_smaller (g.reg_box hx' hy) (g.reg_right hx B) (z := P.box x y')
  rw [sup_comm, ← strip, g.deg_strip_raw hx hx' h hy, box_inf_right, inf_of_le_right h] at t
  rw [elbow, sup_comm, t (by rw [add_comm]) (g.reg_box hx hy') inf_le_left (P.box_mono le_rfl k),
    g.deg_box hx hy', g.deg_box hx' hy, g.deg_box hx hy, add_comm]

end Grid

namespace Ready
variable {P} (h : P.Ready)
include h

lemma total_plus (A B) : P.total (S.plus A B) = P.total A + P.total B :=
  P.total_block (S.double A B) (h.split A B)

lemma deg_graph {f : S.Hom A B} (hf : P.Integral f) :
    P.deg (P.graph f) = P.total A :=
  le_antisymm (P.deg_graph_le (h.split A B) hf.reg) hf.le

lemma move_flip (A B) : P.Move (S.flip A B) 0 :=
  (h.flip A B).move (h.split ..) (S.flip_iso ..) (by rw [h.total_plus, h.total_plus, add_comm])

lemma move_plusAssoc (A B C) : P.Move (S.plusAssoc A B C) 0 :=
  (h.plusAssoc A B C).move (h.split ..) (S.plusAssoc_iso ..)
    (by simp only [h.total_plus, add_assoc])

lemma move_tailFlip (A B C) : P.Move (S.tailFlip A B C) 0 :=
  (h.tailFlip A B C).move (h.split ..) (S.tailFlip_iso ..)
    (by simp only [h.total_plus, add_comm (P.total B) (P.total C)])

lemma move_disLeft (A B C) : P.Move (S.disLeft A B C) 0 :=
  (h.disLeft A B C).move (h.split ..) (S.disLeft_iso ..)
    (by simp only [h.toGrid.total_mul, h.total_plus, P.rk_plus]; ring)

lemma move_disRight (A B C) : P.Move (S.disRight A B C) 0 :=
  (h.disRight A B C).move (h.split ..) (S.disRight_iso ..)
    (by simp only [h.toGrid.total_mul, h.total_plus, P.rk_plus]; ring)

end Ready

variable {P} in
lemma Move.inv {f : S.Hom A B} {k} (m : P.Move f k) (h : S.IsIso f) :
    P.Move h.inv k := by
  have reg (y) : P.Reg (P.map h.inv y) ↔ P.Reg y := by
    rw [← m.reg, P.map_map_inv]
  refine ⟨reg, ?_⟩
  intro x y hx hy
  have hl := m.lip ((reg x).mpr hx) ((reg y).mpr hy)
  rw [P.map_map_inv, P.map_map_inv, P.dist_map_iso h.inv_iso] at hl
  rw [← abs_neg, neg_sub', neg_sub, neg_sub]
  exact hl

lemma Input.ready {P : Carpet S} {N} (h : P.Input N) (hs : P.Standard) : P.Ready :=
  ⟨h.toPure, h.toGrid, hs, h.toSym.split, h.dense⟩

end OAI.NumberTheory.BSD.RADCOM.Carpet
