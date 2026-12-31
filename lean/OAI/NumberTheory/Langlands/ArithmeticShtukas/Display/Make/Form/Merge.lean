module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Calc
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.AFProdSb

/-!
# Merging formulas

For a link `u : X[d] → Y[e]` by polynomial (the sandwich down-link-up is
given at a common higher width), take `f ∧ u⁻¹g`. Bills add. Thus formulas
have intersection and pullbacks with controlled bills.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires
namespace Form

variable {B : Cloud} {D : DiskChart}
variable [B.Central] {P : Pod B D} {H : Cloud} [H.Central]
variable {F : AF B.N H.N}

variable {d e s : ℝ} {X Y : B.N}

section

variable (f : Form P X d) (h : f.w ≤ s) (r : Reading P H F)

/-- Equation at a new higher width. -/
def high (s : ℝ) := f.M.seq (.sc (s - f.w) f.V)

lemma high_zero (x) :
    r.co s (f.high s) x = 0 ↔ H.W.down h (F f.U) x ∈ f.joint r := by
  rw [high, Reading.co_seq, Reading.co_sc, ← H.W.down_up h, ← Mor.seq_assoc,
    Reading.down, Mor.seq_apply, Mor.seq_apply, ← (H.W.up h (F f.V)).map_zero,
    Function.Injective.eq_iff (H.W.up_monic h (F f.V))]
  exact Iff.rfl

lemma high_out :
    r.co s f.R ≫ₐ H.W.down (f.width.trans h) (F X) =
    H.W.down h (F f.U) ≫ₐ f.out r := by
  rw [out, ← H.W.down_seq h f.width, ← Mor.seq_assoc, Reading.down, Mor.seq_assoc]

lemma high_price :
    (len H.C).sb ((H.W.down h (F f.U)).pull (f.fiber r)) + f.bill r =
      len H.C (H.W.eval s (F f.U)) := by
  rw [Length.sb_pull, (H.W.down_epic h _).range, inf_top_eq,
    add_comm ((len H.C).sb (f.fiber r)), add_assoc, len_fiber]
  simpa only [Length.rk_epic _ (H.W.down_epic h _)] using
    (len H.C).ker_add_rk (H.W.down h (F f.U))

end

section

variable (f : Form P X d) (g : Form P Y e) (l : Ink P X Y)
variable (r : Reading P H F)

local notation "W" => max f.w g.w
local notation "L" => F.seq (H.W.eval W)
local notation "a" => H.W.down (le_max_left f.w g.w) (F f.U)
local notation "b" => H.W.down (le_max_right f.w g.w) (F g.U)

/-- Merge along a link at the common width. -/
@[instance_reducible]
def merge : Form P X d :=
  let i : Ink P (bip f.U g.U) f.U := .neu bip.fst
  let j : Ink P (bip f.U g.U) g.U := .neu bip.snd
  ⟨W, f.pos.trans_le (le_max_left ..), f.width.trans (le_max_left ..),
    bip f.U g.U, bip f.V (bip g.V Y),
    (i.seq (f.high W)).pair <|
      (j.seq (g.high W)).pair <|
        (i.seq (f.R.seq l)).sub (j.seq (g.R.seq (.sc (W - e) Y))),
    i.seq f.R⟩

lemma merge_out (x : El ((L) f.U)) (y : El ((L) g.U)) :
    (f.merge g l).out r ((L).pair x y) = f.out r (a x) := by
  dsimp only [out, merge]
  erw [Reading.co_seq, Reading.co_neu, Mor.seq_assoc, Mor.seq_apply, AF.fst_pair,
    f.high_out, Mor.seq_apply]
  rfl

-- 's' is the common width.
def Link (s : ℝ) (u : Mor (H.W.eval d (F X)) (H.W.eval e (F Y))) : Prop :=
  ∀ (hd : d ≤ s) (he : e ≤ s), r.co s l =
    H.W.down hd (F X) ≫ₐ u ≫ₐ H.W.up he (F Y)

variable (u : Mor (H.W.eval d (F X)) (H.W.eval e (F Y)))
-- avoid notation in binder
variable (hl : Link l r (max f.w g.w) u)

include hl

lemma merge_joint (x : El ((L) f.U)) (y : El ((L) g.U)) :
    (L).pair x y ∈ (f.merge g l).joint r ↔
      a x ∈ f.joint r ∧ b y ∈ g.joint r ∧
        u (f.out r (a x)) = g.out r (b y) := by
  have hd : d ≤ W := f.width.trans (le_max_left ..)
  have he : e ≤ W := g.width.trans (le_max_right ..)
  rw [joint, Mor.mem_ker]
  dsimp only [eqn, merge]
  rw [Reading.pair_zero, Reading.pair_zero]
  conv_lhs =>
    lhs
    erw [Reading.co_seq, Reading.co_neu, Mor.seq_apply, AF.fst_pair,
      f.high_zero (le_max_left ..)]
  conv_lhs =>
    rhs; lhs
    erw [Reading.co_seq, Reading.co_neu, Mor.seq_apply, AF.snd_pair,
      g.high_zero (le_max_right ..)]
  rw [Reading.co_sub, Mor.sub_apply, sub_eq_zero]
  conv_lhs =>
    rhs; rhs
    lhs
    erw [Reading.co_seq, Reading.co_neu, Mor.seq_apply, AF.fst_pair,
      Reading.co_seq, hl hd he, ← Mor.seq_assoc, f.high_out (le_max_left ..),
      Mor.seq_apply, Mor.seq_apply, Mor.seq_apply]
  conv_lhs =>
    rhs; rhs
    rhs
    erw [Reading.co_seq, Reading.co_neu, Mor.seq_apply, AF.snd_pair,
      Reading.co_seq, Reading.co_sc, ← H.W.down_up he,
      ← Mor.seq_assoc, g.high_out (le_max_right ..),
      Mor.seq_apply, Mor.seq_apply]
  rw [Function.Injective.eq_iff (H.W.up_monic he (F Y))]

lemma val_merge :
    (f.merge g l).val r = f.val r ⊓ u.pull (g.val r) := by
  ext z
  erw [val, Mor.mem_push, (L).exists_pair (X := f.U) (Y := g.U)]
  constructor
  · rintro ⟨x, y, hj, rfl⟩
    obtain ⟨hx, hy, h⟩ := (f.merge_joint g l r u hl x y).mp hj
    rw [merge_out]
    exact ⟨⟨_, hx, rfl⟩, _, hy, h.symm⟩
  · rintro ⟨⟨x', hx, rfl⟩, y', hy, h⟩
    obtain ⟨x,rfl⟩ := H.W.down_epic (le_max_left f.w g.w) _ x'
    obtain ⟨y,rfl⟩ := H.W.down_epic (le_max_right f.w g.w) _ y'
    exact ⟨x, y, (f.merge_joint g l r u hl _ _).mpr ⟨hx,hy,h.symm⟩, f.merge_out ..⟩

lemma fiber_merge :
    (f.merge g l).fiber r =
      (L).prodSb (X := f.U) (Y := g.U)
        ((a).pull (f.fiber r)) ((b).pull (g.fiber r)) := by
  apply Sb.ext
  refine ((L).forall_pair (X := f.U) (Y := g.U) _).mpr ?_
  intro x y
  erw [AF.pair_mem_prodSb, fiber, Sb.mem_inf, f.merge_joint g l r u hl,
    Mor.mem_ker (f := (f.merge g l).out r), merge_out]
  change (_ ↔
    (a x ∈ f.joint r ∧ f.out r (a x) = 0) ∧ (b y ∈ g.joint r ∧ g.out r (b y) = 0))
  constructor
  · rintro ⟨⟨hx, hy, h⟩, hx0⟩
    rw [hx0, Mor.map_zero] at h
    exact ⟨⟨hx, hx0⟩, hy, h.symm⟩
  · rintro ⟨⟨hx,hx0⟩,hy,hy0⟩
    exact ⟨⟨hx,hy,by rw [hx0, hy0, Mor.map_zero]⟩, hx0⟩

lemma bill_merge :
    (f.merge g l).bill r = f.bill r + g.bill r := by
  apply add_left_cancel («a» := (len H.C).sb ((f.merge g l).fiber r))
  rw [len_fiber]
  erw [f.fiber_merge g l r u hl, AF.len_prodSb]
  rw [add_add_add_comm, f.high_price, g.high_price]
  exact ((len H.C).iso ((L).bipIso f.U g.U)).trans (Length.bip ..)

end

section

variable (f : Form P X d) (g : Form P Y d) (m : Ink P X Y)
variable (r : Reading P H F)

/-- Add a constraint, at the same width. -/
def constrain : Form P X d :=
  f.merge g (m.seq (.sc (max f.w g.w - d) Y))

lemma link_co (s : ℝ) :
    Link (m.seq (.sc (s - d) Y)) r s (r.co d m) := by
  intro hd _
  rw [Reading.co_seq, Reading.co_sc, ← H.W.down_up hd, ← Mor.seq_assoc,
    Reading.down, Mor.seq_assoc]

lemma val_constrain :
    (f.constrain g m).val r = f.val r ⊓ (r.co d m).pull (g.val r) :=
  f.val_merge g _ r _ (link_co m r _)

lemma bill_constrain :
    (f.constrain g m).bill r = f.bill r + g.bill r :=
  f.bill_merge g _ r _ (link_co m r _)

/-- Preimage at same width. -/
def pull : Form P X d :=
  (full P X d).constrain g m

lemma val_pull :
    (g.pull m).val r = (r.co d m).pull (g.val r) := by
  rw [pull, val_constrain, val_full, top_inf_eq]

lemma bill_pull :
    (g.pull m).bill r = len H.C (H.W.eval d (F X)) + g.bill r := by
  rw [pull, bill_constrain, bill_full]

end

section

variable (f g : Form P X d) (r : Reading P H F)

def meet := f.constrain g (.one X)

lemma val_meet : (f.meet g).val r = f.val r ⊓ g.val r := by
  rw [meet, val_constrain, Reading.co_one, Mor.aid_pull]

lemma bill_meet : (f.meet g).bill r = f.bill r + g.bill r :=
  f.bill_constrain ..

end

section

variable (g : Form P X e) (h : e ≤ d) (r : Reading P H F)

/-- Preimage along down. -/
def lift (_ : e ≤ d) : Form P X d :=
  (full P X d).merge g (.sc (max (full P X d).w g.w - e) X)

lemma link_down (s : ℝ) :
    Link (.sc (s - e) X) r s (H.W.down h (F X)) := by
  intro hd he
  rw [Reading.co_sc, ← Mor.seq_assoc, down_seq, down_up]

lemma val_lift :
    (g.lift h).val r = (H.W.down h (F X)).pull (g.val r) := by
  rw [lift, val_merge _ _ _ _ _ (link_down h r _), val_full, top_inf_eq]

lemma bill_lift :
    (g.lift h).bill r = len H.C (H.W.eval d (F X)) + g.bill r := by
  rw [lift, bill_merge _ _ _ _ _ (link_down h r _), bill_full]

end

section

variable (g : Form P X e) (h : d ≤ e) (r : Reading P H F)

/-- Preimage along up. -/
def strip (_ : d ≤ e) : Form P X d :=
  (full P X d).merge g (.sc (max (full P X d).w g.w - d) X)

lemma link_up (s : ℝ) :
    Link (.sc (s - d) X) r s (H.W.up h (F X)) := by
  intro hd he
  rw [Reading.co_sc, up_comp, down_up]

lemma val_strip :
    (g.strip h).val r = (H.W.up h (F X)).pull (g.val r) := by
  rw [strip, val_merge _ _ _ _ _ (link_up h r _), val_full, top_inf_eq]

lemma bill_strip :
    (g.strip h).bill r = len H.C (H.W.eval d (F X)) + g.bill r := by
  rw [strip, bill_merge _ _ _ _ _ (link_up h r _), bill_full]

end

end Form
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
