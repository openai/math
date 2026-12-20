module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Block

/-!
# Cylinders

Without any rectangle law, the axioms suffice to give the expected
tensor calculus involving a single cut (cylinder).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

section

variable {L M : Type*} [RankLat L] [RankLat M]

/-- Scaling directed gaps characterizes lattice-preserving length similarities
into a subinterval. -/
def Scales (f : L → M) (k : ℝ) := ∀ x y, gap (f x) (f y) = gap x y * k

namespace Scales

variable {f : L → M} {k : ℝ}

lemma of_sup (len_eq : ∀ x, len (f x) = len x * k)
    (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y) : Scales f k := by
  intro x y
  rw [gap_eq_sup, ← sup, len_eq, len_eq, ← sub_mul, ← gap_eq_sup]

lemma of_inf (len_eq : ∀ x, len (f x) = len x * k)
    (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) : Scales f k := by
  intro x y
  rw [gap_eq, ← inf, len_eq, len_eq, ← sub_mul, ← gap_eq]

variable (h : Scales f k)
include h

lemma dist_eq (x y) : dist (f x) (f y) = dist x y * k := by
  rw [dist_eq_d1, dist_eq_d1]
  simp only [d1, h x y, h y x, add_mul]

lemma mono : Monotone f := fun _ _ he => by
  rw [← gap_eq_zero, h, gap_of_le he, zero_mul]

lemma le_iff (hk : k ≠ 0) (x y) : f x ≤ f y ↔ x ≤ y := by
  rw [← gap_eq_zero, h, mul_eq_zero, or_iff_left hk, gap_eq_zero]

lemma lipschitz : LipschitzWith k.toNNReal f :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [h.dist_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal k) dist_nonneg

lemma inf (x y) : f (x ⊓ y) = f x ⊓ f y := by
  refine eq_of_len_eq (le_inf (h.mono inf_le_left) (h.mono inf_le_right)) ?_
  have g : gap (f x) (f (x ⊓ y)) = gap (f x) (f y) := by rw [h, gap_inf, h]
  rwa [gap_of_ge (h.mono inf_le_left), gap_eq, sub_right_inj] at g

lemma sup (x y) : f (x ⊔ y) = f x ⊔ f y := by
  symm
  refine eq_of_len_eq (sup_le (h.mono le_sup_left) (h.mono le_sup_right)) ?_
  have g : gap (f (x ⊔ y)) (f y) = gap (f x) (f y) := by rw [h, gap_sup, h]
  rw [gap_of_ge (h.mono le_sup_right), gap_eq_sup, sub_left_inj] at g
  exact g.symm

end Scales
end

variable {S : Studio} (P : Carpet S) {A B C D : S.Obj}

lemma Scales.comap {Q : Carpet S}
    {u : P.Cut A → Q.Cut C} {v : P.Cut B → Q.Cut D} {k}
    (hu : Scales u k) (hv : Scales v k)
    (utop : u ⊤ = ⊤) (f : S.Hom A B) (g : S.Hom C D)
    (comm : ∀ x, v (P.map f x) = Q.map g (u x)) (y) :
    u (P.comap f y) = Q.comap g (v y) := by
  apply eq_of_len_eq
  · rw [← Q.gc, ← comm]
    exact hv.mono (P.map_comap_le ..)
  · have h : gap ⊤ (u (P.comap f y)) = gap ⊤ (Q.comap g (v y)) := by
      rw [← utop, hu, ← P.gap_map, ← hv, comm, Q.gap_map]
    rwa [gap_of_ge le_top, gap_of_ge le_top, sub_right_inj] at h

lemma rk_mul (A B) : P.rk (A * B) = P.rk A * P.rk B := by
  rw [rk, ← P.right_top A B, len_right]

lemma scales_right (A B) : Scales (fun x : P.Cut A => P.right x B) (P.rk B) :=
  .of_sup (fun _ => P.len_right ..) (fun _ _ => P.right_sup ..)

lemma monotone_right (A B) : Monotone (fun x : P.Cut A => P.right x B) :=
  (P.scales_right A B).mono

@[simp] lemma right_bot (A B) : P.right (⊥ : P.Cut A) B = ⊥ := by
  rw [← len_eq_zero, P.len_right, len_bot_eq, zero_mul]

lemma right_inf (x y : P.Cut A) (B) : P.right (x ⊓ y) B = P.right x B ⊓ P.right y B :=
  (P.scales_right A B).inf x y

lemma dist_right (x y : P.Cut A) (B) :
    dist (P.right x B) (P.right y B) = dist x y * P.rk B :=
  (P.scales_right A B).dist_eq x y

lemma right_comap (f : S.Hom A B) (y) (C) :
    P.right (P.comap f y) C = P.comap (S.tensor f (S.id C)) (P.right y C) :=
  (P.scales_right A C).comap P (P.scales_right B C) (P.right_top A C)
    f _ (fun x => P.right_map f x C) y

lemma map_whisker_right {f : S.Hom B C} (h : S.IsIso f) (x : P.Cut A) :
    P.map (S.whisker A f) (P.right x B) = P.right x C := by
  refine eq_of_len_eq (P.map_whisker_right_le ..) ?_
  rw [P.len_map_iso (h.whisker A), P.len_right, P.len_right]
  exact congrArg (len x * ·) (P.rk_iso h)

lemma braid_braid (x : P.Cut (A * B)) :
    P.map (S.braid B A) (P.map (S.braid A B) x) = x :=
  P.map_cancel (S.braid_braid A B) x

lemma braid_right (x : P.Cut A) (B) :
    P.map (S.braid A B) (P.right x B) = P.left B x :=
  rfl

lemma braid_left (A) (y : P.Cut B) :
    P.map (S.braid A B) (P.left A y) = P.right y A :=
  P.braid_braid _

lemma left_top (A B) : P.left A (⊤ : P.Cut B) = ⊤ := by
  rw [left, right_top, P.map_top (S.braid_iso ..)]

@[simp] lemma left_bot (A B) : P.left A (⊥ : P.Cut B) = ⊥ := by simp [left]

lemma len_left (A) (y : P.Cut B) : len (P.left A y) = P.rk A * len y := by
  rw [left, P.len_map_iso (S.braid_iso ..), len_right, mul_comm]

lemma left_sup (A) (y z : P.Cut B) :
    P.left A (y ⊔ z) = P.left A y ⊔ P.left A z := by
  rw [left, right_sup, P.map_sup]
  rfl

lemma scales_left (A B) : Scales (fun y : P.Cut B => P.left A y) (P.rk A) :=
  .of_sup (fun _ => (P.len_left ..).trans (mul_comm ..)) (P.left_sup A)

lemma monotone_left (A B) : Monotone (fun y : P.Cut B => P.left A y) :=
  (P.scales_left A B).mono

lemma left_inf (A) (y z : P.Cut B) : P.left A (y ⊓ z) = P.left A y ⊓ P.left A z :=
  (P.scales_left A B).inf y z

lemma dist_left (A) (y z : P.Cut B) :
    dist (P.left A y) (P.left A z) = P.rk A * dist y z :=
  ((P.scales_left A B).dist_eq y z).trans (mul_comm ..)

lemma one_left (y : P.Cut B) : P.map (S.transport (one_mul B)) (P.left 1 y) = y := by
  rw [left, S.braid_one_right, P.map_transport_map_transport]
  exact P.right_one y

lemma braid_nat (f : S.Hom A C) (g : S.Hom B D) (x) :
    P.map (S.braid C D) (P.map (S.tensor f g) x) =
      P.map (S.tensor g f) (P.map (S.braid A B) x) := by
  rw [← P.map_comp, S.braid_nat, P.map_comp]

lemma left_map (A) (g : S.Hom B C) (y) :
    P.left A (P.map g y) = P.map (S.whisker A g) (P.left A y) := by
  rw [left, right_map, P.braid_nat]
  rfl

lemma left_comap (A) (g : S.Hom B C) (z) :
    P.left A (P.comap g z) = P.comap (S.whisker A g) (P.left A z) :=
  (P.scales_left A B).comap P (P.scales_left A C) (P.left_top A B)
    g _ (P.left_map A g) z

lemma map_tensor_left_le (f : S.Hom A C) (y : P.Cut B) :
    P.map (S.tensor f (S.id B)) (P.left A y) ≤ P.left C y := by
  rw [left, ← P.braid_nat]
  exact P.monotone_map _ (P.map_whisker_right_le ..)

lemma map_tensor_left {f : S.Hom A C} (h : S.IsIso f) (y : P.Cut B) :
    P.map (S.tensor f (S.id B)) (P.left A y) = P.left C y := by
  rw [left, ← P.braid_nat]
  exact congrArg _ (P.map_whisker_right h y)

/-- cylinder in middle factor. -/
lemma right_left (A) (y : P.Cut B) (C) :
    P.map (S.transport (mul_assoc A B C)) (P.right (P.left A y) C)
      = P.left A (P.right y C) := by
  symm
  rw [left, S.braid_mul]
  simp only [P.map_comp, right_mul]
  rw [← Studio.whisker, P.map_whisker_right (S.braid_iso C A) y,
    ← P.right_mul y A C, P.map_transport_map_transport, Studio.transport_refl, P.map_id,
    ← right_map]
  rfl

lemma map_transport_eq (e : A = B) (x y) :
    P.map (S.transport e) x = y ↔ P.map (S.transport e.symm) y = x := by
  subst e; simp [eq_comm]

lemma braid_eq (x : P.Cut (A * B)) (y) :
    P.map (S.braid A B) x = y ↔ P.map (S.braid B A) y = x :=
  ⟨by rintro rfl; exact P.braid_braid _, by rintro rfl; exact P.braid_braid _⟩

lemma mul_left (A B) (z : P.Cut C) :
    P.map (S.transport (mul_assoc A B C)) (P.left (A * B) z)
      = P.left A (P.left B z) := by
  rw [P.map_transport_eq]
  symm
  rw [left, P.braid_eq, S.braid_mul]
  simp only [P.map_comp, P.map_transport_map_transport, Studio.transport_refl, P.map_id]
  rw [← Studio.whisker, ← P.left_map, P.braid_left,
    (P.map_transport_eq ..).mpr (P.right_left A z B), ← right_map,
    P.braid_left, P.right_mul]

lemma right_block (i : S.Hom A C) (j : S.Hom B C) (x y) (D) :
    P.right (P.block i j x y) D =
      P.block (S.tensor i (S.id D)) (S.tensor j (S.id D)) (P.right x D) (P.right y D) := by
  rw [block, block, right_sup, right_map, right_map]

lemma left_block (D) (i : S.Hom A C) (j : S.Hom B C) (x y) :
    P.left D (P.block i j x y) =
      P.block (S.whisker D i) (S.whisker D j) (P.left D x) (P.left D y) := by
  rw [block, block, left_sup, left_map, left_map]

section
variable {i : S.Hom A C} {j : S.Hom B C} {p : S.Hom C A} {q : S.Hom C B}
variable (d : S.Double i j p q)
include d

lemma block_right (w : P.Cut D) :
    P.block (S.whisker D i) (S.whisker D j) (P.right w A) (P.right w B) =
      P.right w C :=
  le_antisymm (sup_le (P.map_whisker_right_le ..) (P.map_whisker_right_le ..))
    ((P.le_block (d.whisker D) ..).mpr ⟨P.map_whisker_right_le .., P.map_whisker_right_le ..⟩)

lemma block_left (w : P.Cut D) :
    P.block (S.tensor i (S.id D)) (S.tensor j (S.id D)) (P.left A w) (P.left B w) =
      P.left C w :=
  le_antisymm (sup_le (P.map_tensor_left_le ..) (P.map_tensor_left_le ..))
    ((P.le_block (d.tensor D) ..).mpr ⟨P.map_tensor_left_le .., P.map_tensor_left_le ..⟩)

end

lemma braid_box (x : P.Cut A) (y : P.Cut B) :
    P.map (S.braid A B) (P.box x y) = P.box y x := by
  rw [box, P.map_inf (S.braid_iso ..), braid_right, braid_left, inf_comm]
  rfl

lemma len_box_comm (x : P.Cut A) (y : P.Cut B) :
    len (P.box x y) = len (P.box y x) := by
  rw [← P.braid_box x y, P.len_map_iso (S.braid_iso ..)]

lemma box_top (x : P.Cut A) (B) : P.box x (⊤ : P.Cut B) = P.right x B := by
  rw [box, left_top, inf_top_eq]

lemma top_box (A) (y : P.Cut B) : P.box (⊤ : P.Cut A) y = P.left A y := by
  rw [box, right_top, top_inf_eq]

@[simp] lemma box_bot (x : P.Cut A) (B) : P.box x (⊥ : P.Cut B) = ⊥ := by simp [box]
@[simp] lemma bot_box (A) (y : P.Cut B) : P.box (⊥ : P.Cut A) y = ⊥ := by simp [box]

lemma box_mono {x x' : P.Cut A} {y y' : P.Cut B} (hx : x ≤ x') (hy : y ≤ y') :
    P.box x y ≤ P.box x' y' :=
  inf_le_inf (P.monotone_right A B hx) (P.monotone_left A B hy)

lemma box_inf_box (x x' : P.Cut A) (y y' : P.Cut B) :
    P.box x y ⊓ P.box x' y' = P.box (x ⊓ x') (y ⊓ y') := by
  simp only [box, right_inf, left_inf]
  exact inf_inf_inf_comm ..

lemma box_inf_right (x : P.Cut A) (y : P.Cut B) (x') :
    P.box x y ⊓ P.right x' B = P.box (x ⊓ x') y := by
  rw [← box_top, box_inf_box, inf_top_eq]

lemma box_inf_left (x : P.Cut A) (y y' : P.Cut B) :
    P.box x y ⊓ P.left A y' = P.box x (y ⊓ y') := by
  rw [← top_box, box_inf_box, inf_top_eq]

lemma box_inf (x : P.Cut A) (y y' : P.Cut B) :
    P.box x (y ⊓ y') = P.box x y ⊓ P.box x y' := by rw [box_inf_box, inf_idem]

lemma inf_box (x x' : P.Cut A) (y : P.Cut B) :
    P.box (x ⊓ x') y = P.box x y ⊓ P.box x' y := by rw [box_inf_box, inf_idem]

lemma box_assoc (x : P.Cut A) (y : P.Cut B) (z : P.Cut C) :
    P.map (S.transport (mul_assoc A B C)) (P.box (P.box x y) z) =
      P.box x (P.box y z) := by
  simp only [box, right_inf, left_inf, map_transport_inf, right_mul, right_left, mul_left,
    inf_assoc]

lemma map_whisker_box_le (g : S.Hom B D) (x : P.Cut A) (y) :
    P.map (S.whisker A g) (P.box x y) ≤ P.box x (P.map g y) :=
  le_inf ((P.monotone_map _ inf_le_left).trans (P.map_whisker_right_le ..))
    ((P.monotone_map _ inf_le_right).trans_eq (P.left_map ..).symm)

lemma map_whisker_box {g : S.Hom B D} (h : S.IsIso g) (x : P.Cut A) (y) :
    P.map (S.whisker A g) (P.box x y) = P.box x (P.map g y) := by
  rw [box, box, P.map_inf (h.whisker A), P.map_whisker_right h, left_map]

lemma len_map_whisker_box (g : S.Hom B D) (x : P.Cut A) (y) :
    len (P.map (S.whisker A g) (P.box x y)) =
      len (P.box x y) - len (P.box x (y ⊓ P.comap g ⊥)) := by
  rw [len_map, ← box_inf_left, left_comap, left_bot]

def Orth (x : P.Cut A) (y : P.Cut B) : Prop := len (P.box x y) = len x * len y

lemma orth_comm (x : P.Cut A) (y : P.Cut B) : P.Orth x y ↔ P.Orth y x := by
  rw [Orth, Orth, len_box_comm, mul_comm]

lemma orth_top (x : P.Cut A) (B) : P.Orth x (⊤ : P.Cut B) := by
  rw [Orth, box_top, len_right]

lemma map_whisker_box_of_orth (g : S.Hom B D) {x : P.Cut A} {y}
    (ho : P.Orth x y) (hk : P.Orth x (y ⊓ P.comap g ⊥)) (hi : P.Orth x (P.map g y)) :
    P.map (S.whisker A g) (P.box x y) = P.box x (P.map g y) := by
  refine eq_of_len_eq (P.map_whisker_box_le ..) ?_
  rw [len_map_whisker_box, ho, hk, hi, len_map, mul_sub]

namespace Pure
variable {P} (h : P.Pure)
include h

lemma orth (x : P.Cut A) (y : P.Cut B) : P.Orth x y := h.len_box ..

lemma map_whisker_box (g : S.Hom B D) (x : P.Cut A) (y) :
    P.map (S.whisker A g) (P.box x y) = P.box x (P.map g y) :=
  P.map_whisker_box_of_orth _ (h.orth ..) (h.orth ..) (h.orth ..)

lemma map_tensor_left_box (f : S.Hom A C) (x) (y : P.Cut B) :
    P.map (S.tensor f (S.id B)) (P.box x y) = P.box (P.map f x) y := by
  rw [← P.braid_box y x, ← P.braid_nat, ← Studio.whisker, h.map_whisker_box, braid_box]

lemma map_tensor_box (f : S.Hom A C) (g : S.Hom B D) (x y) :
    P.map (S.tensor f g) (P.box x y) = P.box (P.map f x) (P.map g y) := by
  rw [← S.id_comp_tensor, P.map_comp, h.map_tensor_left_box, ← Studio.whisker, h.map_whisker_box]

lemma scales_box_left (A) (y : P.Cut B) : Scales (fun x : P.Cut A => P.box x y) (len y) :=
  .of_inf (fun _ => h.orth ..) (fun _ _ => P.inf_box ..)

lemma scales_box_right (x : P.Cut A) (B) : Scales (fun y : P.Cut B => P.box x y) (len x) :=
  .of_inf (fun _ => (h.len_box ..).trans (mul_comm ..)) (P.box_inf x)

lemma box_sup (x : P.Cut A) (y y' : P.Cut B) :
    P.box x (y ⊔ y') = P.box x y ⊔ P.box x y' :=
  (h.scales_box_right x B).sup y y'

lemma sup_box (x x' : P.Cut A) (y : P.Cut B) :
    P.box (x ⊔ x') y = P.box x y ⊔ P.box x' y :=
  (h.scales_box_left A y).sup x x'

end Pure

end OAI.NumberTheory.BSD.RADCOM.Carpet
