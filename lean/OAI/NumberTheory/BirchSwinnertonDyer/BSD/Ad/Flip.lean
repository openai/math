module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Congr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

/-! # Column-flip and replica-swap identities (towards D5)

Flips at column k on X only:
connect via transposition of k with twin bit to swapping X registers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CAT H.Row

namespace Block

open Function

variable {l : ℝ}

variable (l) in
/-- Toggle column k. -/
def toggle (k : ℕ) : Equiv.Perm (Copy l) :=
  if h : k < columns l then
    let j := (⟨k, h⟩ : Fin (columns l))
    let f : Copy l → Copy l := fun p => (update p.1 j (!(p.1 j)), p.2)
    (show Involutive f from fun p => by simp [f]).toPerm
  else .refl _

theorem twin_toggle {k : ℕ} (h : k < columns l) (p : Pos l) :
    transpose l k (p.1, toggle l k p.2) = (!(transpose l k p).1, (transpose l k p).2) := by
  simp [toggle, transpose, h]

theorem twin_toggle_ne {k n : ℕ} (h : k ≠ n) (p : Pos l) :
    transpose l k (p.1, toggle l n p.2) = ((transpose l k p).1, toggle l n (transpose l k p).2) := by
  unfold transpose toggle
  split <;> split <;> try rfl
  rename_i hk hn
  have e : (⟨k,hk⟩ : Fin (columns l)) ≠ ⟨n,hn⟩ := by simp [h]
  simp [update_of_ne e, update_of_ne e.symm, update_comm e]

end Block

namespace World

open Block _root_.Filter Filter

variable (S : World) (X Y : Type) [Finite X] [Finite Y]

/-- Flip column k. -/
def flipBit (k : ℕ) : Reindex (S.fullReg X) (S.fullReg X) :=
  move S.a.lam X (fun i => (toggle (S.a.lam i) k).symm)

/-- Flip on X only. -/
def flipLeft (k : ℕ) : Reindex (S.fullReg (X × Y)) (S.fullReg (X × Y)) :=
  let j := join S.a.lam X Y
  (j.symm.trans ((S.flipBit X k).mul (.refl _))).trans j

variable {X Y}

@[simp] theorem flipBit_apply (k i : ℕ) (x : S.fullReg X i) (j) :
    S.flipBit X k i x j = x (toggle _ k j) := rfl

@[simp] theorem flipLeft_apply (k i : ℕ) (x : S.fullReg (X × Y) i) (j) :
    S.flipLeft X Y k i x j = ((x (toggle _ k j)).1, (x j).2) := rfl

private theorem weft_flipBit (k i : ℕ) (x) (p) :
    weft S.a.lam X i ((S.flipBit X k).mul (S.flipBit X k) i x) p =
      weft S.a.lam X i x (p.1, toggle _ k p.2) := by
  rcases p with ⟨(_|_),_⟩ <;> rfl

private theorem weft_swap (i : ℕ) (x) (p) :
    weft S.a.lam X i (Reindex.swap (S.fullReg X) (S.fullReg X) i x) p =
      weft S.a.lam X i x (!p.1, p.2) := by
  rcases p with ⟨(_|_),_⟩ <;> rfl

private theorem weft_flipLeft (k i : ℕ) (x) (p) :
    weft S.a.lam (X × Y) i ((S.flipLeft X Y k).mul (S.flipLeft X Y k) i x) p =
      ((weft S.a.lam (X × Y) i x (p.1, toggle _ k p.2)).1,
       (weft S.a.lam (X × Y) i x p).2) := by
  rcases p with ⟨(_|_),_⟩ <;> rfl

private theorem weft_hop (i : ℕ) (x) (p) :
    weft S.a.lam (X × Y) i (S.hop X Y i x) p =
      ((weft S.a.lam (X × Y) i x (!p.1,p.2)).1,
       (weft S.a.lam (X × Y) i x p).2) := by
  rcases p with ⟨(_|_),_⟩ <;> rfl

namespace Neb

variable {S}

theorem spin_congr {A B : Slot} [Live A] [Live B] {r s : Reindex A B}
    (h : ∀ᶠ i in S.e.u, r i = s i) (x : S.Port A) : x.spin r = x.spin s := by
  apply Neb.ext
  rw [val_spin, val_spin]
  exact Space.perm_congr h _

variable [Nonempty X] [Nonempty Y]

theorem twin_flipBit (k : ℕ) (u : S.Port (S.fullReg X * S.fullReg X)) :
    (u.spin (twinSwap S.a.lam X k)).spin ((S.flipBit X k).mul (S.flipBit X k)) =
      (u.spin (.swap (S.fullReg X) (S.fullReg X))).spin (twinSwap S.a.lam X k) := by
  rw [← spin_trans, ← spin_trans]
  apply spin_congr
  filter_upwards [S.a.tendsto_columns.eventually (eventually_gt_atTop k)] with i hi
  apply Equiv.ext; intro x
  apply (weft S.a.lam X i).injective
  funext p
  rw [Reindex.trans_apply, Reindex.trans_apply, Equiv.trans_apply, Equiv.trans_apply]
  rw [weft_flipBit, weft_twinSwap, weft_twinSwap, weft_swap, twin_toggle hi]

theorem twin_flipLeft (k : ℕ)
    (u : S.Port (S.fullReg (X × Y) * S.fullReg (X × Y))) :
    (u.spin (twinSwap S.a.lam (X × Y) k)).spin ((S.flipLeft X Y k).mul (S.flipLeft X Y k)) =
      (u.spin (S.hop X Y)).spin (twinSwap S.a.lam (X × Y) k) := by
  rw [← spin_trans, ← spin_trans]
  apply spin_congr
  filter_upwards [S.a.tendsto_columns.eventually (eventually_gt_atTop k)] with i hi
  apply Equiv.ext; intro x
  apply (weft S.a.lam (X × Y) i).injective
  funext p
  simp only [Reindex.trans_apply, Equiv.trans_apply, weft_flipLeft, weft_twinSwap, weft_hop,
    twin_toggle hi]

theorem twin_flipLeft_ne {k n : ℕ} (h : k ≠ n)
    (u : S.Port (S.fullReg (X × Y) * S.fullReg (X × Y))) :
    (u.spin (twinSwap S.a.lam (X × Y) k)).spin ((S.flipLeft X Y n).mul (S.flipLeft X Y n)) =
      (u.spin ((S.flipLeft X Y n).mul (S.flipLeft X Y n))).spin (twinSwap S.a.lam (X × Y) k) := by
  rw [← spin_trans, ← spin_trans]
  apply spin_congr
  filter_upwards with i
  apply Equiv.ext; intro x
  apply (weft S.a.lam (X × Y) i).injective
  funext p
  simp only [Reindex.trans_apply, Equiv.trans_apply, weft_flipLeft, weft_twinSwap,
    twin_toggle_ne h]

theorem flipLeft_pairUp (k : ℕ) (x : S.Basin X) (y : S.Basin Y) :
    (x.pairUp y).spin (S.flipLeft X Y k) = (x.spin (S.flipBit X k)).pairUp y := by
  apply Neb.ext
  simp only [val_spin, val_pairUp]
  dance
  intros; rfl

theorem flipBit_pairUp (k : ℕ) (x : S.Basin X) (y : S.Basin Y) :
    (x.pairUp y).spin (S.flipBit (X × Y) k) =
      (x.spin (S.flipBit X k)).pairUp (y.spin (S.flipBit Y k)) := by
  apply Neb.ext
  simp only [val_spin, val_pairUp]
  dance
  intros; rfl

theorem mirror_spin (x : S.Basin X) (r : Reindex (S.fullReg X) (S.fullReg Y)) :
    (x.spin r).mirror = x.mirror.spin (r.mul r) := by
  apply Neb.ext
  simp only [val_mirror, val_spin, Space.perm_mul]

theorem mirror_injective : Function.Injective (mirror (S := S) (X := X)) := by
  intro x y h
  have := congrArg Neb.val h
  rw [val_mirror, val_mirror, Space.ten_eq_ten] at this
  exact Neb.ext this.1

theorem swap_mirror (x : S.Basin X) :
    x.mirror.spin (.swap (S.fullReg X) (S.fullReg X)) = x.mirror := by
  apply Neb.ext
  rw [val_spin, val_mirror, Space.ten_swap]

/-! One-column replica condition and consequences. -/

/-- Fixed square at column k. -/
def TwinAt (k : ℕ) (x : S.Basin X) : Prop :=
  x.mirror.spin (twinSwap S.a.lam X k) = x.mirror

theorem closed_twinAt (k : ℕ) : IsClosed {x : S.Basin X | x.TwinAt k} :=
  isClosed_eq ((isometry_spin _).continuous.comp lipschitz_mirror.continuous)
    lipschitz_mirror.continuous

theorem TwinAt.mix {k : ℕ} {x x' : S.Basin X} (h : x.TwinAt k) (h' : x'.TwinAt k) (t : ℝ) :
    (mix t x x').TwinAt k := by
  unfold TwinAt at *
  rw [mirror_mix, (isometry_spin _).catMix, h, h']

theorem TwinAt.flipLeft_ne {k n : ℕ} (h : k ≠ n) {z : S.Basin (X × Y)} (hz : z.TwinAt k) :
    (z.spin (S.flipLeft X Y n)).TwinAt k := by
  unfold TwinAt at *
  rw [mirror_spin, ← twin_flipLeft_ne h, hz]

theorem TwinAt.flip {k : ℕ} {x : S.Basin X} (hx : x.TwinAt k) :
    x.spin (S.flipBit X k) = x := by
  have h := x.mirror.twin_flipBit k
  unfold TwinAt at hx
  rw [swap_mirror, hx, ← mirror_spin] at h
  exact mirror_injective h

private theorem displacement {A : Type*} [MetricSpace A] {f : A → A} (hf : Isometry f)
    {a : A} (ha : f a = a) (b : A) : dist (f b) b ≤ 2 * dist b a := by
  apply (dist_triangle _ a _).trans
  rw [dist_comm a b, two_mul]
  exact le_of_eq (congrArg (· + dist b a) (by simpa only [ha] using hf.dist_eq b a))

theorem dist_hop_le {k : ℕ} {z w : S.Basin (X × Y)}
    (hf : z.spin (S.flipLeft X Y k) = z) (ht : w.TwinAt k) :
    dist (z.mirror.spin (S.hop X Y)) z.mirror ≤ 4 * dist z.mirror w.mirror := by
  have h := congrArg mirror hf
  rw [mirror_spin] at h
  rw [← dist_spin (twinSwap S.a.lam (X × Y) k), ← twin_flipLeft]
  apply (displacement (isometry_spin _) h _).trans
  rw [show (4:ℝ) = 2*2 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left (displacement (isometry_spin _) ht _) (by norm_num)

end Neb

theorem Sky.twinAt [Nonempty X] {S : World} (x : S.Sky X) (k : ℕ) : x.neb.TwinAt k :=
  x.neb.iid_iff.mp x.iid k

end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
