module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Rate
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Bounded row matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat Filter Topology Mat
open scoped Classical ENNReal

variable {J K : Type} [Field K] {A B C D : Shape J} {m : Hub J K}

open Plane

namespace Plane

variable (p q : Plane m A) (v w : ℝ)

theorem shift_le_iff : shift v p ≤ q ↔ p ≤ shift (-v) q :=
  ⟨fun h => by simpa using shift_mono (-v) h, fun h => by simpa using shift_mono v h⟩

@[simp] theorem shift_le_shift_iff : shift v p ≤ shift v q ↔ p ≤ q := by
  rw [shift_le_iff]; simp

@[simp] theorem act_cash (a : Mat B A K) :
    act (m.cash v • a) p = shift v (act a p) :=
  act_smul ..

end Plane

namespace Hub

/-- Matrices whose cost is bounded. -/
def Limited (m : Hub J K) (a : Mat A B K) : Prop :=
  ∃ v, act a (base m B) ≤ shift v (base m A)

variable {a a' : Mat A B K}

theorem OK.limited (h : m.OK a) : m.Limited a :=
  ⟨0,by rw [shift_zero,act_base_le]; exact h⟩

theorem bound_iff (v) :
    act a (base m B) ≤ shift v (base m A) ↔ m.OK (m.cash (-v) • a) := by
  rw [← act_base_le,act_cash,shift_le_iff,neg_neg]

theorem Limited.tr (h : m.Limited a) : m.Limited a.tr := by
  obtain ⟨v,h⟩ := h
  rw [bound_iff] at h
  exact ⟨v,(bound_iff _).mpr h.tr⟩

theorem Limited.neg (h : m.Limited a) : m.Limited (-a) := by simpa [Limited]


theorem Limited.add (h : m.Limited a) (g : m.Limited a') : m.Limited (a+a') := by
  obtain ⟨v,h⟩ := h
  obtain ⟨w,g⟩ := g
  exact ⟨max v w,(act_add _ _ _).trans <| sup_le
    (h.trans (shift_le _ (le_max_left ..))) (g.trans (shift_le _ (le_max_right ..)))⟩

theorem Limited.sub (h : m.Limited a) (g : m.Limited a') : m.Limited (a-a') := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem Limited.mm (h : m.Limited a) {b : Mat B C K} (g : m.Limited b) :
    m.Limited (a ◆ b) := by
  obtain ⟨v,h⟩ := h
  obtain ⟨w,g⟩ := g
  refine ⟨w+v,?_⟩
  rw [← act_act, ← shift_shift]
  refine (act_mono _ g).trans ?_
  rw [act_shift]; exact shift_mono _ h

theorem Limited.kron (h : m.Limited a) {b : Mat C D K} (g : m.Limited b) :
    m.Limited (a ⍟ b) := by
  obtain ⟨v,h⟩ := h
  obtain ⟨w,g⟩ := g
  refine ⟨v+w,?_⟩
  rw [← ten_base,kron_ten]
  exact (ten_le h g).trans_eq (by rw [shift_ten,ten_shift,shift_shift,ten_base])

theorem Limited.smul (h : m.Limited a) {r c} (hr : m.Pays r (fun _ => c)) :
    m.Limited (r • a) := by
  obtain ⟨v,h⟩ := h
  exact ⟨c+v,by rw [act_smul,scale_eq_shift _ hr,← shift_shift]; exact shift_mono _ h⟩


theorem Limited.cash (h : m.Limited a) (v) :
    m.Limited (m.cash v • a) := h.smul (m.pays_cash _)

variable (m)

theorem limited_zero (A B : Shape J) : m.Limited (0 : Mat A B K) := (m.ok_zero ..).limited
theorem limited_one (A : Shape J) : m.Limited (1 : Mat A A K) := (m.ok_one ..).limited
theorem limited_mat (e : Reindex B A) : m.Limited (e.mat K) := (m.ok_mat e).limited

theorem limited_inl (A B : Shape J) : m.Limited (inl A B K) := (m.ok_inl ..).limited
theorem limited_inr (A B : Shape J) : m.Limited (inr A B K) := (m.ok_inr ..).limited
theorem limited_fst (A B : Shape J) : m.Limited (fst A B K) := (m.ok_fst ..).limited
theorem limited_snd (A B : Shape J) : m.Limited (snd A B K) := (m.ok_snd ..).limited

variable {m}

theorem Limited.rows (h : m.Limited a) {b : Mat C B K} (g : m.Limited b) :
    m.Limited (rows a b) := by
  rw [rows_eq]; exact ((m.limited_inl ..).mm h).add ((m.limited_inr ..).mm g)

theorem Limited.cols (h : m.Limited a) {b : Mat A D K} (g : m.Limited b) :
    m.Limited (cols a b) := (h.tr.rows g.tr).tr

theorem Limited.block (h : m.Limited a) {b : Mat A D K} {c : Mat C B K} {d : Mat C D K}
    (g : m.Limited b) (i : m.Limited c) (j : m.Limited d) :
    m.Limited (Mat.block a b c d) :=
  (h.cols g).rows (i.cols j)

theorem Limited.bidi (h : m.Limited a) {b : Mat C D K} (g : m.Limited b) :
    m.Limited (bidi a b) := h.block (m.limited_zero ..) (m.limited_zero ..) g

end Hub


structure Inverts (a : Mat A B K) (b : Mat B A K) : Prop where
  ab : a ◆ b = 1
  ba : b ◆ a = 1

variable {a : Mat A B K} {b : Mat B A K}

namespace Inverts

theorem symm (h : Inverts a b) : Inverts b a := ⟨h.ba,h.ab⟩

theorem ab_assoc (h : Inverts a b) (x : Mat A C K) :
    a ◆ b ◆ x = x := by rw [← mm_assoc,h.ab,one_mm]

theorem ba_assoc (h : Inverts a b) (x : Mat B C K) :
    b ◆ a ◆ x = x := h.symm.ab_assoc x

theorem card_le (h : a ◆ b = 1) (j) : A.card j ≤ B.card j := by
  rw [Shape.card, ← Matrix.rank_one (R:=K), ← one_apply, ← h, mm_apply]
  exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_le_card_width _)

theorem card (h : Inverts a b) : A.card = B.card :=
  funext fun j => (card_le h.ab j).antisymm (card_le h.ba j)

theorem size (h : Inverts a b) (g : Lot J) : g.size m A = g.size m B := by
  unfold Lot.size; rw [h.card]

theorem fits (h : Inverts a b) {g} (hb : Lot.Fits g B) : g.Fits A := hb.of_le h.card.le

theorem mm {x : Mat B C K} {y} (h : Inverts a b) (g : Inverts x y) :
    Inverts (a ◆ x) (y ◆ b) :=
  ⟨by rw [mm_assoc,g.ab_assoc,h.ab],by rw [mm_assoc,h.ba_assoc,g.ba]⟩


theorem kron {x : Mat C D K} {y} (h : Inverts a b) (g : Inverts x y) :
    Inverts (a ⍟ x) (b ⍟ y) :=
  ⟨by rw [kron_mm,h.ab,g.ab,kron_one],by rw [kron_mm,h.ba,g.ba,kron_one]⟩

theorem bidi {x : Mat C D K} {y} (h : Inverts a b) (g : Inverts x y) :
    Inverts (bidi a x) (bidi b y) :=
  ⟨by rw [bidi_mm,h.ab,g.ab,bidi_one],by rw [bidi_mm,h.ba,g.ba,bidi_one]⟩

theorem tr (h : Inverts a b) : Inverts a.tr b.tr :=
  ⟨by rw [← tr_mm,h.ba,tr_one],by rw [← tr_mm,h.ab,tr_one]⟩

theorem neg (h : Inverts a b) : Inverts (-a) (-b) :=
  ⟨by simpa using h.ab,by simpa using h.ba⟩

theorem act_ab (h : Inverts a b) (p : Plane m A) :
    act a (act b p) = p := by rw [act_act,h.ab,act_one]

theorem act_ba (h : Inverts a b) (p : Plane m B) :
    act b (act a p) = p := h.symm.act_ab p

theorem act_le (h : Inverts a b) (p : Plane m B) (q : Plane m A) :
    act a p ≤ q ↔ p ≤ act b q :=
  ⟨fun g => (h.act_ba p).ge.trans (act_mono b g),
    fun g => (act_mono a g).trans (h.act_ab q).le⟩

end Inverts

namespace Hub


structure Basis (m : Hub J K) (a : Mat A B K) (b : Mat B A K) : Prop extends Inverts a b where
  ha : m.Limited a
  hb : m.Limited b

namespace Basis

theorem symm (h : m.Basis a b) : m.Basis b a := ⟨h.toInverts.symm,h.hb,h.ha⟩

theorem mm (h : m.Basis a b) {x : Mat B C K} {y} (g : m.Basis x y) :
    m.Basis (a ◆ x) (y ◆ b) :=
  ⟨h.toInverts.mm g.toInverts,h.ha.mm g.ha,g.hb.mm h.hb⟩

theorem kron (h : m.Basis a b) {x : Mat C D K} {y} (g : m.Basis x y) :
    m.Basis (a ⍟ x) (b ⍟ y) :=
  ⟨h.toInverts.kron g.toInverts,h.ha.kron g.ha,h.hb.kron g.hb⟩

theorem bidi (h : m.Basis a b) {x : Mat C D K} {y} (g : m.Basis x y) :
    m.Basis (bidi a x) (bidi b y) :=
  ⟨h.toInverts.bidi g.toInverts,h.ha.bidi g.ha,h.hb.bidi g.hb⟩

theorem tr (h : m.Basis a b) : m.Basis a.tr b.tr :=
  ⟨h.toInverts.tr,h.ha.tr,h.hb.tr⟩

theorem neg (h : m.Basis a b) : m.Basis (-a) (-b) :=
  ⟨h.toInverts.neg,h.ha.neg,h.hb.neg⟩

end Basis

structure Frame (m : Hub J K) (a : Mat A B K) (b : Mat B A K) : Prop extends Inverts a b where
  ha : m.OK a
  hb : m.OK b

namespace Frame

theorem symm (h : m.Frame a b) : m.Frame b a := ⟨h.toInverts.symm,h.hb,h.ha⟩

theorem mm (h : m.Frame a b) {x : Mat B C K} {y} (g : m.Frame x y) :
    m.Frame (a ◆ x) (y ◆ b) :=
  ⟨h.toInverts.mm g.toInverts,h.ha.mm g.ha,g.hb.mm h.hb⟩

theorem kron (h : m.Frame a b) {x : Mat C D K} {y} (g : m.Frame x y) :
    m.Frame (a ⍟ x) (b ⍟ y) :=
  ⟨h.toInverts.kron g.toInverts,h.ha.kron g.ha,h.hb.kron g.hb⟩

theorem bidi (h : m.Frame a b) {x : Mat C D K} {y} (g : m.Frame x y) :
    m.Frame (bidi a x) (bidi b y) :=
  ⟨h.toInverts.bidi g.toInverts,h.ha.bidi g.ha,h.hb.bidi g.hb⟩

theorem tr (h : m.Frame a b) : m.Frame a.tr b.tr :=
  ⟨h.toInverts.tr,h.ha.tr,h.hb.tr⟩

theorem neg (h : m.Frame a b) : m.Frame (-a) (-b) :=
  ⟨h.toInverts.neg,h.ha.neg,h.hb.neg⟩

end Frame

theorem Frame.basis (h : m.Frame a b) : m.Basis a b :=
  ⟨h.toInverts,h.ha.limited,h.hb.limited⟩

theorem Frame.act_base (h : m.Frame a b) : act a (base m B) = base m A :=
  le_antisymm ((act_base_le _).mpr h.ha)
    ((h.symm.act_le ..).mp ((act_base_le _).mpr h.hb))

variable (m)

theorem frame_one (A : Shape J) : m.Frame (1 : Mat A A K) 1 :=
  ⟨⟨one_mm _,one_mm _⟩,m.ok_one _,m.ok_one _⟩

theorem frame_mat (e : Reindex B A) : m.Frame (e.mat K) (e.symm.mat K) :=
  ⟨⟨e.xs,e.sx⟩,m.ok_mat e,m.ok_mat _⟩


variable {m}

theorem basis_scalar (A : Shape J) {r v} (h : m.Pays r (fun _ => v)) :
    m.Basis (r • (1 : Mat A A K)) (r⁻¹ • 1) :=
  ⟨⟨by rw [smul_mm,one_mm,← mul_smul,h.mul_inv,one_smul],
    by rw [smul_mm,one_mm,← mul_smul,h.inv_mul,one_smul]⟩,
    (m.limited_one A).smul h,(m.limited_one A).smul (c:= -v) h.inv⟩

/-- Perturb a square-zero matrix. -/
theorem Limited.perturb {a : Mat A A K} (h : m.Limited a) (ha : a ◆ a = 0) (t : ℝ) :
    ∃ b, m.Basis (a + m.cash t • 1) b := by
  let p := m.pays_cash t
  let x := (m.cash t)⁻¹ • a
  have hx : m.Limited x := h.smul (c := -t) p.inv
  have hx0 : x ◆ x = 0 := by simp [x, ha]
  have k : m.Basis (x+1) (-x+1) :=
    ⟨⟨by simp [hx0], by simp [hx0]⟩, hx.add (m.limited_one A), hx.neg.add (m.limited_one A)⟩
  have := (basis_scalar A p).mm k
  rw [mm_add, mm_one, smul_mm, one_mm,
      show m.cash t • x = a by rw [← mul_smul, p.mul_inv, one_smul]] at this
  exact ⟨_, this⟩

private theorem invol :
    block 1 a 0 (-1) ◆ block 1 a 0 (-1) =
      (1 : Mat (A+B) (A+B) K) := by
  simp [block_mm]
  exact bidi_one

theorem Limited.shear (h : m.Limited a) :
    m.Basis (Mat.block (1 : Mat A A K) a 0 (-1 : Mat B B K)) (Mat.block 1 a 0 (-1)) := by
  have k := (m.limited_one A).block h (m.limited_zero B A) (m.limited_one B).neg
  exact ⟨⟨invol,invol⟩,k,k⟩

theorem OK.shear (h : m.OK a) :
    m.Frame (Mat.block (1 : Mat A A K) a 0 (-1 : Mat B B K)) (Mat.block 1 a 0 (-1)) := by
  have k := (m.ok_one A).block h (m.ok_zero B A) (m.ok_one B).neg
  exact ⟨⟨invol,invol⟩,k,k⟩

end Hub
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
