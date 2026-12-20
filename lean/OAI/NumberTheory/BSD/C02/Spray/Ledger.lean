module
public import OAI.NumberTheory.BSD.C02.Spray.Judging
public import OAI.NumberTheory.BSD.C02.Mark.Soft
public import OAI.NumberTheory.BSD.C02.Transpose
public import OAI.NumberTheory.BSD.C02.MatMore

/-!
Row-weighted pairings. Grade and direct sum laws from the receipt of an
upper-triangular pairing of joins.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

namespace SprayRoom

open Filter Format
open scoped Classical SprayWeather

universe u
variable {I : Type u} {K : Type} [Field K] {c : Canvas I K}
variable {D : Catalog Arena2} {p : Ink c D} {A B : Row I}

def split {S : Slot} (x : Pool c S A) (x' : Pool c S B) : Pool c S (A+B) :=
  push (Mat.inl c.toAtmos A B) x ⊔ push (Mat.inr c.toAtmos A B) x'

lemma push_zero {S : Slot} (x : Pool c S B) :
    push (0 : Mat c.toAtmos A B) x = ⊥ := by
  obtain ⟨x,rfl⟩ := put_surj x
  rw [push_put]
  exact put_each (y := 0) fun i => (x i).post_zero _

def receipt (p : Ink c D) (r : Rack D) (j : ℝ) (x : Pool c 1 A) (y : Pool c r.slot A) :
    WithBot (Cost c.U) :=
  loot p r j x y + ↑(tip c.U j A)

def pay (p : Ink c D) (r : Rack D) (j : ℝ) (x : Pool c 1 A) (y : Pool c r.slot A) : ENNReal :=
  ENNReal.ofReal (Row.wt c.U A) * swell j (loot p r j x y)

lemma pay_receipt {j : ℝ} (hj : 0 < j) (r : Rack D) (x : Pool c 1 A) (y : Pool c r.slot A) :
    pay p r j x y = swell j (receipt p r j x y) :=
  (swell_tip hj ..).symm

variable (hp : Judge p) {j : ℝ} (hs : p.Sharp j)
include hp

lemma receipt_put (j : ℝ) (r : Rack D) (x : Mist c.U K 1 A) (y : Mist c.U K r.slot A) :
    receipt p r j (put c x) (put c y) =
      p.val (Stream.pairTile r j x y) + ↑(-p.fee r - A.subtract c.U j + tip c.U j A) := by
  rw [receipt, loot_put hp, Ink.prize, add_assoc, ← WithBot.coe_add]

lemma receipt_put_bot (j : ℝ) (r : Rack D) (x : Mist c.U K 1 A) (y : Mist c.U K r.slot A) :
    receipt p r j (put c x) (put c y) = ⊥ ↔
      ∀ᶠ i in c.U, Spray.contract j (x i) (y i) = 0 := by
  simp [receipt, loot_put hp, prize_bot hp]

lemma receipt_post (j : ℝ) (r : Rack D) (h : Row.Match c.U A B)
    (m : Mat c.toAtmos A B) (x : Pool c 1 A) (y : Pool c r.slot B) :
    receipt p r j x (push m y) = receipt p r j (push m.transpose x) y := by
  obtain ⟨x,rfl⟩ := put_surj x
  obtain ⟨y,rfl⟩ := put_surj y
  rw [push_put, push_put, receipt_put hp, receipt_put hp, tip_eq j h]
  congr 2
  exact congrArg (Tile.mk _) (funext fun i => contract_post j (m i) (x i) (y i))

lemma pay_post (hj : 0 < j) (r : Rack D) (h : Row.Match c.U A B)
    (m : Mat c.toAtmos A B) (x : Pool c 1 A) (y : Pool c r.slot B) :
    pay p r j x (push m y) = pay p r j (push m.transpose x) y := by
  rw [pay_receipt hj, pay_receipt hj, receipt_post hp j r h]

lemma pay_pre (hj : 0 < j) (r : Rack D) (h : Row.Match c.U A B)
    (m : Mat c.toAtmos A B) (x : Pool c 1 B) (y : Pool c r.slot A) :
    pay p r j (push m x) y = pay p r j x (push m.transpose y) :=
  (pay_post hp hj r h.symm m.transpose x y).symm

include hs in
lemma receipt_corner (r : Rack D) (x x' : Pool c 1 A) (y y' : Pool c r.slot A)
    (h : receipt p r j x' y = ⊥) :
    let d := Cost.soft2 (fun _ => j) (receipt p r j x y) (receipt p r j x' y')
    d ≤ receipt p r j (x ⊔ x') (y ⊔ y') ∧
      (receipt p r j x y' = ⊥ → d = receipt p r j (x ⊔ x') (y ⊔ y')) := by
  obtain ⟨x,rfl⟩ := put_surj x
  obtain ⟨x',rfl⟩ := put_surj x'
  obtain ⟨y,rfl⟩ := put_surj y
  obtain ⟨y',rfl⟩ := put_surj y'
  obtain ⟨t,a,b,ma,mb,f,price,e⟩ := corner hs r x x' y y'
    ((receipt_put_bot hp ..).mp h)
  let T := Stream.pairTile r j (x.merge t x') (y.merge t y')
  have ha : p.val (Stream.pairTile r j x y) = p.val (R := r) ⟨T.fmt,a⟩ :=
    hp.read_eq (.of_forall ma)
  have hb : p.val (Stream.pairTile r j x' y') = p.val (R := r) ⟨T.fmt,b⟩ :=
    hp.read_eq (.of_forall mb)
  have hw : ∀ᶠ i in c.U, 0 ≤ HeckeWeil.T.width (t.strip j i) :=
    .of_forall fun i => HeckeWeil.T.width_nonneg _
  have hj : ∀ᶠ _ in (c.U : Filter I), 0 ≤ j := .of_forall fun _ => hs.pos.le
  dsimp only
  rw [receipt_put_bot hp _ _ x y',← put_merge _ _ _ t,← put_merge _ _ _ t,
    receipt_put hp, receipt_put hp, receipt_put hp, Cost.soft2_add_const hj,
    ha,hb, ← Cost.soft2_congr_width hw hj (Cost.mk_eq_real.mpr (t.strip_limit hs.pos.le))]
  erw [← price]
  refine ⟨add_le_add (hp.face T.fmt T.data (a+b) f) le_rfl, fun h' => ?_⟩
  refine congrArg (· + _) (hp.read_eq ?_)
  filter_upwards [e,h'] with i hi hi'
  change (T.fmt i).Match _ ((a+b) i) _
  rw [hi hi']
  exact Match.refl ..

include hs in
lemma pay_corner (r : Rack D) (x x' : Pool c 1 A) (y y' : Pool c r.slot A)
    (h : receipt p r j x' y = ⊥) :
    pay p r j x y + pay p r j x' y' ≤ pay p r j (x ⊔ x') (y ⊔ y') ∧
    (receipt p r j x y' = ⊥ →
      pay p r j x y + pay p r j x' y' = pay p r j (x ⊔ x') (y ⊔ y')) := by
  have e (u v : WithBot (Cost c.U)) : swell j (Cost.soft2 (fun _ => j) u v) =
      swell j u + swell j v :=
    Cost.exp_stB_soft2 hs.pos ..
  rw [pay_receipt hs.pos,pay_receipt hs.pos,pay_receipt hs.pos,← e]
  have g := receipt_corner hp hs r x x' y y' h
  exact ⟨swell_mono hs.pos g.1,fun h => congrArg _ (g.2 h)⟩

open Mat

local notation "outL" => push (inl c.toAtmos A B)
local notation "outR" => push (inr c.toAtmos A B)

lemma pay_outL (hj : 0 < j) (r : Rack D) (h : Row.Match c.U A B)
    (x : Pool c 1 A) (y : Pool c r.slot A) :
    pay p r j (outL x) (outL y) = pay p r j x y := by
  rw [pay_post hp hj r h.left.symm,transpose_inl, ← push_mul,fst_mul_inl,push_one]

lemma receipt_RL (j : ℝ) (r : Rack D) (h : Row.Match c.U A B)
    (x : Pool c 1 B) (y : Pool c r.slot A) :
    receipt p r j (outR x) (outL y) = ⊥ := by
  rw [receipt_post hp _ r h.left.symm,transpose_inl, ← push_mul,fst_mul_inr,push_zero,
    receipt, loot_bot_left hp, WithBot.bot_add]

lemma receipt_LR (j : ℝ) (r : Rack D) (h : Row.Match c.U A B)
    (x : Pool c 1 A) (y : Pool c r.slot B) :
    receipt p r j (outL x) (outR y) = ⊥ := by
  rw [receipt_post hp _ r h.right.symm,transpose_inr, ← push_mul,snd_mul_inl,push_zero,
    receipt, loot_bot_left hp, WithBot.bot_add]

include hs

theorem pay_sum (r : Rack D) (h : Row.Match c.U A B)
    (x : Pool c 1 A) (x' : Pool c 1 B)
    (y : Pool c r.slot A) (y' : Pool c r.slot B) :
    pay p r j (split x x') (split y y') = pay p r j x y + pay p r j x' y' := by
  have e := (pay_corner hp hs r (outL x) (outR x') (outL y) (outR y')
    (receipt_RL hp j r h _ _)).2 (receipt_LR hp j r h _ _)
  rw [split,split, ← e,pay_outL hp hs.pos r h,pay_post hp hs.pos r h.right.symm,
    transpose_inr,← push_mul,snd_mul_inr,push_one]

theorem pay_grade (r : Rack D) (h : Row.Match c.U A B)
    (x : Pool c 1 A) (x' : Pool c 1 B)
    {y : Pool c r.slot A} {z : Pool c r.slot (A+B)} (hz : outL y ≤ z) :
    pay p r j x y + pay p r j x' (push (snd c.toAtmos A B) z) ≤
      pay p r j (split x x') z := by
  have e := (pay_corner hp hs r (outL x) (outR x') (outL y) z
    (receipt_RL hp j r h _ _)).1
  rw [sup_eq_right.mpr hz, pay_outL hp hs.pos r h,pay_pre hp hs.pos r h.right.symm,
    transpose_inr] at e
  exact e

theorem pay_grade' (r : Rack D) (h : Row.Match c.U A B)
    (y : Pool c r.slot A) (y' : Pool c r.slot B)
    {x : Pool c 1 A} {z : Pool c 1 (A+B)} (hz : outL x ≤ z) :
    pay p r j x y + pay p r j (push (snd c.toAtmos A B) z) y' ≤
      pay p r j z (split y y') := by
  have e := (pay_corner hp hs r z (outL x) (outR y') (outL y)
    (receipt_LR hp j r h _ _)).1
  rw [sup_eq_left.mpr hz,sup_comm,add_comm, pay_outL hp hs.pos r h,
    pay_post hp hs.pos r h.right.symm,transpose_inr] at e
  exact e

end SprayRoom
end OAI.NumberTheory.BSD.C02
