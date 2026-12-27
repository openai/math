module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Env

/-!
# Raw generator dials and ignition property of an environment

A **dial** combines two generators on possibly distinct row registers,
then projects to its row register by a surjection. A real score raises the
second branch. The joint dial of two dials scores only the second-second
corner. For later presentation lifting we realize this as two outer branches
(each using a dial inside). We verify here the equivalent raw expression on
a product column layer with the corner score.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv
open H.Row Mat

variable {A B C D E : Slot}

def rot (A B C : Slot) : Reindex ((A + B) * C) (A * C + B * C) :=
  fun _ => Equiv.sumProdDistrib ..

lemma cols_kron (f : Op C A) (g : Op C B) (z : Op D E) :
    ((f ⍟ z).cols (g ⍟ z)) ◆ (rot A B E).mat ℂ = (f.cols g) ⍟ z := by
  ext i a ⟨(b|b), c⟩ <;> simp <;> rfl

lemma rows_kron (f : Op A C) (g : Op B C) (z : Op D E) :
    (rot A B D).mat ℂ ◆ ((f.rows g) ⍟ z) = (f ⍟ z).rows (g ⍟ z) := by
  ext i (a|a) b <;> simp <;> rfl

lemma cols_kron' (f : Op C A) (g : Op C B) (z : Op D E) :
    (f ⍟ z).cols (g ⍟ z) = ((f.cols g) ⍟ z) ◆ (rot A B E).symm.mat ℂ := by
  rw [← cols_kron, mm_assoc, Reindex.xs, mm_one]

lemma cols_kron_surj {f : Op C A} {g : Op C B} {z : Op D E} (h : (f.cols g).Surj)
    (k : z.Surj) : ((f ⍟ z).cols (g ⍟ z)).Surj := by
  rw [cols_kron']
  exact (h.kron k).mm (BasisChange.perm _).surj

lemma tie_rot (e : Env) (X : e.Layer A) (Y : e.Layer B) (Z : e.Layer C) :
    e.Tie (e.prod (e.sum X Y) Z) (e.sum (e.prod X Z) (e.prod Y Z)) (rot A B C) := by
  let h := e.law.layers
  constructor
  · have p := h.cols (h.kron (h.inl X Y) (h.one Z)) (h.kron (h.inr X Y) (h.one Z))
    rwa [cols_kron', cols_inl_inr, kron_one, one_mm] at p
  · have p := h.rows (h.kron (h.fst X Y) (h.one Z)) (h.kron (h.snd X Y) (h.one Z))
    rwa [← rows_kron, rows_fst_snd, kron_one, mm_one] at p

structure Dial (e : Env) (A : Slot) where
  L : Slot
  R : Slot
  f : Op A L
  g : Op A R
  full : (f.cols g).Surj
  left : e.Gen L
  right : e.Gen R

variable {e : Env}

namespace Dial

variable (x : Dial e A) (y : Dial e B)

/-- Turn up the right branch by score t. -/
def turn (t : ℝ) : e.Gen A :=
  (x.left.plus (x.right.push (e.lift _ t).surj)).push x.full

/-- Turn up the right-right corner by score t. -/
def joint (t : ℝ) : e.Gen (A * B) :=
  ((x.left.ten (y.turn 0)).plus (x.right.ten (y.turn t))).push
    (cols_kron_surj x.full Surj.one)

abbrev col := x.left.col + x.right.col
def lay : e.Layer x.col := e.sum x.left.lay x.right.lay

def turnRow (t : ℝ) : Op A x.col := (x.turn t).row

lemma turnRow_eq (t : ℝ) :
    x.turnRow t =
      (x.f ◆ x.left.row).cols (e.coin t • (x.g ◆ x.right.row)) := by
  simp [turnRow, turn, Layers.Gen.push, Layers.Gen.plus]

def side {i} : x.col i → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)

lemma turnRow_entry (t : ℝ) (i) (a : A i) (b : x.col i) :
    x.turnRow t i a b = e.coin (t * x.side b) i * x.turnRow 0 i a b := by
  cases b <;> simp [side, turnRow_eq]

def jointRow (t : ℝ) : Op (A * B) (x.col * y.col) :=
  (x.joint y t).row ◆ (rot _ _ _).mat ℂ

lemma jointRow_eq (t : ℝ) :
    x.jointRow y t =
      (((x.f ◆ x.left.row) ⍟ y.turnRow 0).cols
        ((x.g ◆ x.right.row) ⍟ y.turnRow t)) ◆ (rot _ _ _).mat ℂ := by
  unfold turnRow
  simp [jointRow, joint, Layers.Gen.push, Layers.Gen.plus, Layers.Gen.ten, kron_mm]
  rfl

lemma jointRow_entry (t : ℝ) (i) (a : (A * B) i) (b : (x.col * y.col) i) :
    x.jointRow y t i a b =
      e.coin (t * (x.side b.1 * y.side b.2)) i *
        (x.turnRow 0 i a.1 b.1 * y.turnRow 0 i a.2 b.2) := by
  rw [jointRow_eq, x.turnRow_eq]
  rcases b with ⟨b|b, c⟩
  · simp [side]
    rfl
  · simp
    change (x.g i * x.right.row i) a.1 b * y.turnRow t i a.2 c =
      e.coin (t * (1 * y.side c)) i * _
    rw [turnRow_entry, one_mul]
    ring
def localJoint (t : ℝ) : e.Gen (A * B) :=
  ⟨_, e.prod x.lay y.lay, x.jointRow y t,
    (x.joint y t).full.mm (BasisChange.perm (rot _ _ _)).surj⟩

lemma value_local {a} (ha : e.Fits a (A * B)) (t : ℝ) :
    e.value a (x.localJoint y t) = e.value a (x.joint y t) := by
  obtain ⟨l, r⟩ := tie_rot e x.left.lay x.right.lay y.lay
  refine le_antisymm (e.law.mono ha ((Layers.Gen.below_iff ..).mpr ⟨_, r, rfl⟩))
    (e.law.mono ha ((Layers.Gen.below_iff ..).mpr ⟨_, l, ?_⟩))
  have aux {C D} (s : Reindex C D) (z : Op (A * B) D) :
      z = (z ◆ s.mat ℂ) ◆ s.symm.mat ℂ := by simp
  exact aux (rot _ _ y.col) (x.joint y t).row

end Dial

/-- Environment satisfies ignition on raw dial volumes. Note these are
one-index raw total volumes, not ultralimits. -/
def Ignites (e : Env) : Prop :=
  ∀ {A B : Slot} (x : Dial e A) (y : Dial e B) (i : ℕ),
    Ignition ((A.dim i * B.dim i) * 2)
      (fun t => e.total (x.turn t) i - e.total (x.turn 0) i)
      (fun t => e.total (y.turn t) i - e.total (y.turn 0) i)
      (fun t => e.total (x.localJoint y t) i - e.total (x.localJoint y 0) i)

open Filter Topology

private lemma scaled_limit {a} (x : ℝ → e.Gen A) {F : ℝ → ℝ}
    (hx : ∀ t, e.value a (x t) - e.value a (x 0) = e.cash (F t)) (t : ℝ) :
    Tendsto (fun i => (a i)⁻¹ * (e.total (x t) i - e.total (x 0) i)) e.u (𝓝 (F t)) := by
  have h := hx t
  rw [RowData.value, RowData.value, ← map_sub, Place.tally_cash] at h
  simpa only [Pi.sub_apply, inv_mul_eq_div] using h

lemma Ignites.response (he : Ignites e) (x : Dial e A) (y : Dial e B)
    {a b} (ha : e.Fits a A) (hb : e.Fits b B)
    {F G H : ℝ → ℝ}
    (hx : ∀ t, e.value a (x.turn t) - e.value a (x.turn 0) = e.cash (F t))
    (hy : ∀ t, e.value b (y.turn t) - e.value b (y.turn 0) = e.cash (G t))
    (hxy : ∀ t, e.value (a*b) (x.joint y t) - e.value (a*b) (x.joint y 0) =
      e.cash (H t)) :
    Response F G H := by
  refine Ignition.response (C := (e.mass a A * e.mass b B) * 2) ?_
  apply Ignition.limit
    (Eventually.of_forall fun i => (he x y i).scale
      (inv_nonneg.mpr (a.nonneg i)) (inv_nonneg.mpr (b.nonneg i)))
    ?_ (scaled_limit _ hx) (scaled_limit _ hy)
  · simp only [← mul_inv]
    apply scaled_limit (a := a*b)
    simpa only [Dial.value_local _ _ (ha.mul hb)] using hxy
  · apply ((ha.tendsto.mul hb.tendsto).mul_const 2).congr
    intro i
    ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv
