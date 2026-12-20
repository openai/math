module

public import Mathlib.Algebra.Order.Monoid.Prod
public import OAI.NumberTheory.BSD.C04.Assembly.Index
public import OAI.NumberTheory.BSD.C04.Herm.PadI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04

variable {ι κ : Type*} {pr : Set Nat.Primes}

namespace TIndex

theorem deg_nonneg [Finite ι] {x : TIndex ι pr} (hx : 0 ≤ x) :
    0 ≤ deg x :=
  ⟨WallExp.weight_nonneg hx.1, Finset.sum_nonneg fun p _ => hx.2 p⟩

theorem deg_mono [Finite ι] : Monotone (deg (ι := ι) (pr := pr)) := by
  intro x y h
  rw [← sub_nonneg, ← map_sub]
  exact deg_nonneg (sub_nonneg.mpr h)

/-- Zero pad the index to more axes. -/
def pad (e : ι ↪ κ) : TIndex ι pr →+ TIndex κ pr :=
  AddMonoidHom.prodMap (WallExp.pad e) (.id _)

theorem pad_fst (e : ι ↪ κ) (x : TIndex ι pr) :
    (pad e x).1 = WallExp.pad e x.1 := rfl

theorem pad_snd (e : ι ↪ κ) (x : TIndex ι pr) : (pad e x).2 = x.2 := rfl

@[simp] theorem pad_le_pad (e : ι ↪ κ) (x y : TIndex ι pr) :
    pad e x ≤ pad e y ↔ x ≤ y :=
  and_congr (WallExp.pad_le_pad ..) Iff.rfl

@[simp] theorem pad_nonneg (e : ι ↪ κ) (x : TIndex ι pr) :
    0 ≤ pad e x ↔ 0 ≤ x := by
  simpa only [map_zero] using pad_le_pad e 0 x

theorem pad_sup (e : ι ↪ κ) (x y : TIndex ι pr) :
    pad e (x ⊔ y) = pad e x ⊔ pad e y :=
  Prod.ext (WallExp.pad_sup ..) rfl

@[simp] theorem pad_wall (e : ι ↪ κ) (w : Wall ι) (s : ℚ) :
    pad (pr := pr) e (wall w s) = wall (w.pad e) s :=
  Prod.ext (WallExp.pad_single ..) rfl

@[simp] theorem pad_prime (e : ι ↪ κ) (p : pr) (s : ℝ) :
    pad e (prime p s) = prime p s :=
  Prod.ext (map_zero (WallExp.pad e)) rfl

end TIndex

namespace State

theorem Ok.mono {x y : State ι} (hx : x.Ok) (h : x ≤ y) : y.Ok := by
  refine ⟨?_, hx.2.trans_le h.2⟩
  rw [← add_sub_cancel x.1 y.1]
  rw [Herm.pd_iff, Herm.mat_add]
  exact (Herm.pd_iff.mp hx.1).add_posSemidef h.1

theorem rank_of_not [Finite ι] {x : State ι} (hx : ¬ x.Ok) : x.rank = 0 := by
  unfold rank
  by_cases hm : x.1.PD
  · have : x.2 ≤ 0 := not_lt.mp fun h => hx ⟨hm, h⟩
    rw [max_eq_right this, mul_zero]
  · rw [Herm.delta_of_not hm, Rat.cast_zero, zero_mul]

/-- Extend a state by identity. -/
def padI (x : State ι) (e : ι ↪ κ) : State κ :=
  (x.1.padI e, x.2)

@[simp] theorem padI_fst (x : State ι) (e : ι ↪ κ) :
    (x.padI e).1 = x.1.padI e := rfl

@[simp] theorem padI_snd (x : State ι) (e : ι ↪ κ) :
    (x.padI e).2 = x.2 := rfl

theorem padI_sub_deg (x : State ι) (i : TIndex ι pr) (e : ι ↪ κ) :
    padI (x - i.deg) e = padI x e - (i.pad e).deg := by
  refine Prod.ext ?_ rfl
  simp only [padI_fst, Prod.fst_sub, TIndex.deg_fst, TIndex.pad_fst,
    WallExp.weight_pad, Herm.padI_sub]

variable [Finite ι] [Finite κ]

@[simp] theorem ok_padI (x : State ι) (e : ι ↪ κ) :
    (x.padI e).Ok ↔ x.Ok :=
  and_congr Herm.pd_padI_iff Iff.rfl

@[simp] theorem rank_padI (x : State ι) (e : ι ↪ κ) :
    (x.padI e).rank = x.rank := by simp [rank, Herm.delta_padI]

end State

/-- An increment, viewed as an edge between states, **primal** orientation. -/
@[ext]
structure Edge (pr : Set Nat.Primes) (x y : State ι) where
  inc : TIndex ι pr
  nn : 0 ≤ inc
  eqn : y - inc.deg = x

namespace Edge

variable {x y z : State ι}

theorem le [Finite ι] (e : Edge pr x y) : x ≤ y := by
  rw [← e.eqn]
  exact sub_le_self y (TIndex.deg_nonneg e.nn)

def id (x : State ι) : Edge pr x x :=
  ⟨0, le_rfl, by simp⟩

@[simp] theorem id_inc (x : State ι) : (id (pr := pr) x).inc = 0 := rfl

def trans (e : Edge pr x y) (d : Edge pr y z) : Edge pr x z :=
  ⟨e.inc + d.inc, add_nonneg e.nn d.nn, by
    rw [map_add, add_comm, ← sub_sub, d.eqn, e.eqn]⟩

@[simp] theorem trans_inc (e : Edge pr x y) (d : Edge pr y z) :
    (e.trans d).inc = e.inc + d.inc := rfl

end Edge

/-- Finite requests, specifying any targets and increments. -/
abbrev Request (ι : Type*) (pr : Set Nat.Primes) := Finset (State ι × TIndex ι pr)

namespace Averaging

section Folner

variable {G : Type*} [AddCommGroup G]
open Finset

def exits (F : Finset G) (d : G) : Finset G := by
  classical
  exact {f ∈ F | f + d ∉ F}

@[simp] theorem mem_exits (F : Finset G) (d f : G) :
    f ∈ exits F d ↔ f ∈ F ∧ f + d ∉ F :=
  by classical exact Finset.mem_filter

theorem exits_card_le (F : Finset G) (d : G) (N : ℕ)
    (hb : ∀ f ∈ exits F d, ∀ i : ℕ, i < N → f - i • d ∈ F) :
    (exits F d).card * N ≤ F.card := by
  have aux {f g : G} {i j : ℕ} (hf : f ∈ exits F d) (hg : g ∈ exits F d)
      (hj : j < N) (he : f - i • d = g - j • d) : j ≤ i := by
    by_contra! h
    apply ((mem_exits ..).mp hf).2
    rw [show f + d = g - (j - (i + 1)) • d from by
      rw [← sub_add_cancel f (i • d), he, add_assoc, sub_nsmul d h, succ_nsmul]
      rw [← sub_sub, sub_neg_eq_add]]
    exact hb g hg _ (lt_of_le_of_lt (Nat.sub_le ..) hj)
  suffices (exits F d ×ˢ range N).card ≤ F.card by rwa [card_product, card_range] at this
  apply card_le_card_of_injOn (fun p => p.1 - p.2 • d)
  · intro p hp
    exact hb p.1 (mem_product.mp hp).1 p.2 (mem_range.mp (mem_product.mp hp).2)
  · rintro ⟨f, i⟩ hfi ⟨g, j⟩ hgj he
    obtain ⟨hf, hi⟩ := mem_product.mp hfi
    obtain ⟨hg, hj⟩ := mem_product.mp hgj
    obtain rfl : i = j := le_antisymm (aux hg hf (mem_range.mp hi) he.symm)
      (aux hf hg (mem_range.mp hj) he)
    exact Prod.ext (sub_left_inj.mp he) rfl

theorem exists_set {I : Type*} [Fintype I] (K : AddSubgroup G)
    (d : I → G) (hd : ∀ i, d i ∈ K) (n : ℕ) :
    ∃ F : Finset G, F.Nonempty ∧ (∀ f ∈ F, f ∈ K) ∧
      ∀ i, (exits F (d i)).card * (n + 1) ≤ F.card := by
  classical
  let s (a : I → Fin (n + 1)) := ∑ i, (a i).val • d i
  let F := univ.image s
  refine ⟨F, univ_nonempty.image _, ?_, fun i => exits_card_le _ _ _ ?_⟩
  · intro g hg
    obtain ⟨a, -, rfl⟩ := mem_image.mp hg
    exact K.sum_mem fun i _ => K.nsmul_mem (hd i) _
  intro f hf j hj
  obtain ⟨hf, hmiss⟩ := (mem_exits ..).mp hf
  obtain ⟨a, -, rfl⟩ := mem_image.mp hf
  let b := ∑ l ∈ univ.erase i, (a l).val • d l
  have hs : s a = b + (a i).val • d i := (sum_erase_add univ _ (mem_univ i)).symm
  rw [hs] at hmiss ⊢
  have inside (k : ℕ) (hk : k ≤ n) : b + k • d i ∈ F := by
    refine mem_image.mpr ⟨Function.update a i ⟨k, Nat.lt_succ_of_le hk⟩, mem_univ _, ?_⟩
    unfold s
    rw [← sum_erase_add _ _ (mem_univ i), Function.update_self]
    exact congrArg (· + k • d i) (sum_congr rfl fun l hl => by
      rw [Function.update_of_ne (mem_erase.mp hl).1])
  have top : (a i).val = n := by
    apply (Nat.le_of_lt_succ (a i).isLt).antisymm
    by_contra! h
    apply hmiss
    rw [add_assoc, ← succ_nsmul]
    exact inside _ h
  rw [top, sub_eq_add_neg, add_assoc, ← sub_nsmul _ (Nat.le_of_lt_succ hj)]
  exact inside _ (Nat.sub_le ..)

end Folner

end Averaging

/-- A finite averaging schedule. -/
structure Schedule (b : State ι) (R : Request ι pr) (n : ℕ) where
  F : Finset (TIndex ι pr)
  pos : F.Nonempty
  idx : State ι → TIndex ι pr → TIndex ι pr
  idx_state : ∀ y, ∀ f ∈ F, b - (idx y f).deg = y
  idx_nn : ∀ y i, (y, i) ∈ R → ∀ f ∈ F, 0 ≤ idx y f
  delta : ∀ {x y : State ι}, Edge pr x y → TIndex ι pr
  delta_id : ∀ y, delta (.id y) = 0
  delta_trans : ∀ {x y z} (e : Edge pr x y) (d : Edge pr y z),
    delta (e.trans d) = delta d + delta e
  source : ∀ {x y} (e : Edge pr x y) f,
    idx x (f + delta e) = idx y f + e.inc
  loss : ∀ {x y} (e : Edge pr x y), (y, e.inc) ∈ R →
    (Averaging.exits F (delta e)).card * (n + 1) ≤ F.card

namespace Schedule

theorem exists_large
    (surj : Function.Surjective (TIndex.deg (ι := ι) (pr := pr)))
    (R : Request ι pr) (n : ℕ) :
    ∃ i₀ : TIndex ι pr, ∀ ξ ≥ i₀, Nonempty (Schedule ξ.deg R n) := by
  choose S hS using surj
  let D (y : State ι) (i : TIndex ι pr) := i + (S (y - i.deg) - S y)
  have zero (y : State ι) (i : TIndex ι pr) : D y i ∈ TIndex.deg.ker := by
    unfold D
    rw [AddMonoidHom.mem_ker, map_add, map_sub, hS, hS]
    rw [sub_right_comm, sub_self, zero_sub, add_neg_cancel]
  obtain ⟨F, hF, hf, loss⟩ := Averaging.exists_set TIndex.deg.ker
    (fun p : ↥R => D p.val.1 p.val.2) (fun _ => zero _ _) n
  obtain ⟨i₀, hi₀⟩ := (Set.finite_range
    (fun p : ↥R × ↥F => S p.1.val.1 - p.2.val)).bddAbove
  refine ⟨i₀, fun ξ hξ => ⟨{
    F := F
    pos := hF
    idx := fun y f => ξ + f - S y
    delta := fun {x y} e => e.inc + (S x - S y)
    idx_state := ?_
    idx_nn := ?_
    delta_id := by simp
    delta_trans := ?_
    source := ?_
    loss := ?_
  }⟩⟩
  · intro y f h
    rw [map_sub, map_add, AddMonoidHom.mem_ker.mp (hf f h), add_zero, sub_sub_cancel, hS]
  · intro y i h f hf'
    rw [sub_nonneg, ← sub_le_iff_le_add]
    exact le_trans (hi₀ ⟨(⟨(y, i), h⟩, ⟨f, hf'⟩), rfl⟩) hξ
  · intro x y z e d
    rw [Edge.trans_inc, add_comm (d.inc + _), add_add_add_comm e.inc (_ - _) d.inc,
      sub_add_sub_cancel]
  · intro x y e f
    rw [← add_assoc, ← add_assoc, add_sub_assoc, sub_right_comm, sub_self, zero_sub,
      ← sub_eq_add_neg, add_sub_right_comm]
  · intro x y e h
    have := loss ⟨(y, e.inc), h⟩
    simpa only [D, e.eqn] using this

variable {b : State ι} {R : Request ι pr} {n : ℕ} (s : Schedule b R n)
  {x y z : State ι}

/-- The column f at x matches row g at y. -/
def Hit (e : Edge pr x y) (f g : ↥s.F) : Prop :=
  f.val = g.val + s.delta e

theorem hit_id (f : ↥s.F) (x : State ι) : s.Hit (.id x) f f := by
  rw [Hit, s.delta_id, add_zero]

variable {s} {e : Edge pr x y} {d : Edge pr y z} {f g h : ↥s.F}

theorem Hit.col_unique (a : s.Hit e f g) (b : s.Hit e h g) : f = h :=
  Subtype.ext (a.trans b.symm)

theorem Hit.row_unique (a : s.Hit e f g) (b : s.Hit e f h) : g = h :=
  Subtype.ext (add_right_cancel (a.symm.trans b))

theorem Hit.chain_iff (a : s.Hit d g h) :
    s.Hit (e.trans d) f h ↔ s.Hit e f g := by
  rw [Hit, s.delta_trans, ← add_assoc, Hit, show g.val = _ from a]

theorem Hit.idx (a : s.Hit e f g) :
    s.idx x f = s.idx y g + e.inc := by
  rw [show f.val = _ from a, s.source]

theorem Hit.le (a : s.Hit e f g) : s.idx y g ≤ s.idx x f := by
  rw [a.idx]
  exact le_add_of_nonneg_right e.nn

open Finset Averaging in
theorem sum_error (s : Schedule b R n) (e : Edge pr x y) (he : (y, e.inc) ∈ R)
    (v : ↥s.F → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ g, v g ≤ B)
    (hit : ∀ f g, s.Hit e f g → v g ≤ 0) :
    ((n : ℝ) + 1) * ∑ g, v g ≤ (Fintype.card ↥s.F : ℝ) * B := by
  classical
  let p (g : ↥s.F) := g.val + s.delta e ∉ s.F
  let E := univ.filter p
  have c : E.card ≤ (exits s.F (s.delta e)).card :=
    card_le_card_of_injOn Subtype.val
      (fun g hg => (mem_exits ..).mpr ⟨g.property, (mem_filter.mp hg).2⟩)
      Subtype.val_injective.injOn
  have bound : ∑ g, v g ≤ (E.card : ℝ) * B := by
    rw [← nsmul_eq_mul, ← sum_const]
    unfold E
    rw [sum_filter]
    refine sum_le_sum fun g _ => ?_
    split
    · exact hv g
    · rename_i h
      exact hit ⟨_, not_not.mp h⟩ g rfl
  refine (mul_le_mul_of_nonneg_left bound (add_nonneg (Nat.cast_nonneg _) zero_le_one)).trans ?_
  rw [← mul_assoc, mul_comm (_ + 1), Fintype.card_coe]
  apply mul_le_mul_of_nonneg_right _ hB
  exact_mod_cast (Nat.mul_le_mul_right (n + 1) c).trans (s.loss e he)

end Schedule

end OAI.NumberTheory.BSD.C04
