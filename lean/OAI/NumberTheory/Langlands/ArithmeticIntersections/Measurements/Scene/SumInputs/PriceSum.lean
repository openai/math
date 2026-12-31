module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SceneFilm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Capped
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.MultiplicativePrice.Amplify
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.TileSemiring

/-!
# The direct-sum rule for scene block prices

Assuming monotonicity under strands and compatibility with products. The
restriction semiring turns high tensor power manipulations into an application
of scalar price amplification. This addresses even probes/states without
any a priori bound on the layouts of their generating trials.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

open scoped Ac
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Patchwork

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {N : Type}
variable (p : Scene D (RayStar N) good) (w : Finset (Book N))

open scoped ENNReal
open Tile

variable {p w} {H : ℝ}
variable {v : (p.canvas w).Valid}

structure SumInputs (H : ℝ) (v : (p.canvas w).Valid) : Prop where
  tariff : p.ForTariff w
  pos : 0 < H
  unit : p.through H (aid (tUnit D)) = 0
  mono (u) : Monotone (fun x : Tile v => p.capped u (p.bill H x.toBlock))
  cmul (u) (x y : Tile v) :
    p.capped u (p.bill H x.toBlock) + p.capped u (p.bill H y.toBlock) ≤
      p.capped u (p.bill H (x*y).toBlock)
  mul (x y : Tile v) :
    (p.bill H (x*y).toBlock).price =
      (p.bill H x.toBlock).price + (p.bill H y.toBlock).price

namespace SumInputs

variable (h : SumInputs H v)

include h

lemma width : 0 < (p.tariff w).w H := h.tariff.width_pos h.pos

lemma price_mono : Monotone (fun x : Tile v => (p.bill H x.toBlock).price) :=
  fun _ _ e => p.price_le_capped ∅ fun u _ => (h.mono u e).trans (p.capped_le u _)

def value (x : Class v) : ℝ≥0∞ :=
  expAt ((p.tariff w).w H) (Class.lift _ h.price_mono x)

def cap (u : Finset (Book N)) (x : Class v) : ℝ≥0∞ :=
  expAt (p.width u) (Class.lift _ (h.mono u) x)

lemma value_q (x : Tile v) :
    h.value (q x) = expAt ((p.tariff w).w H) (p.bill H x.toBlock).price := rfl

lemma cap_q (u) (x : Tile v) :
    h.cap u (q x) = expAt (p.width u) (p.capped u (p.bill H x.toBlock)) := rfl

lemma value_count (a : Abc) : h.value (Fintype.card a) = Fintype.card a := by
  classical
  let c : Count v a :=
    { state := p.records w id
      mosaic := p.mosaic_records (by rfl) _
      bit := fun f => by
        change (p.records w id).pull f ≤ p.records w id
        rw [pull_records]
        exact Finset.sup_mono_fun fun x _ => p.record_le x fun _ _ => congrArg f }
  rw [← c.q_tile, value_q]
  cases isEmpty_or_nonempty a
  · have : IsEmpty (c.tile.lower.space.abc × c.tile.upper.space.abc) :=
      inferInstanceAs (IsEmpty (a × a))
    rw [Probe.price_empty, expAt.bot h.width]
    simp
  have hs : p.record (0,0) id ≤ c.state := p.record_mem h.tariff.center id
  have f : p.window c.panel = c.state.val := by
    rw [window, Count.state_panel]
    exact (State.val_sup _ _).symm.trans (congrArg State.val (sup_eq_left.mpr hs))
  have g : p.window' c.panel = c.state.val := by
    rw [window', Count.state_panel, show -c.panel.score = 0 from neg_zero]
    exact (State.val_sup _ _).symm.trans (congrArg State.val (sup_eq_left.mpr hs))
  have cost := p.price_jump (X := c.panel) (Y := c.panel) H h.pos.le
    c.good.port c.good.port id (aid (tUnit D))
  rw [f, g, Probe.pull_id] at cost
  erw [h.unit, zero_add] at cost
  change (p.bill H c.tile.toBlock).price =
    ((p.records (L := a) w id).val * p.vert H (p.records w id).val).price at cost
  rw [cost, vert_records, ← State.val_sup, ← records_union,
    price_records_id _ _ ⟨_, Finset.mem_union_left _ h.tariff.center⟩,
    Nat.card_eq_fintype_card, expAt.coe]
  change ENNReal.ofReal (Real.exp (((p.tariff w).w H * Real.log _) / _)) = _
  rw [mul_div_cancel_left₀ _ h.width.ne', Real.exp_log (by positivity), ENNReal.ofReal_natCast]

lemma multiplicative : MultiplicativePrice h.value where
  natCast n := by simpa [Fintype.card_congr (Abc.equiv (Fin n))] using h.value_count (.of (Fin n))
  mul x y := by
    induction x using Class.ind
    induction y using Class.ind
    rw [← q_mul, value_q, h.mul, expAt.add h.width, value_q, value_q]
  mono x y := by
    induction x using Class.ind
    induction y using Class.ind
    rw [← q_add, value_q, value_q]
    exact expAt.mono h.width (h.price_mono (left_le_add ..))

variable {u : Finset (Book N)} (hu : 0 < p.width u)

include hu

lemma cap_split (x : Tile v) (m : x.Mark) :
    h.cap u (q x) ≤ h.cap u (q (m.cut true)) + h.cap u (q (m.cut false)) := by
  let t (z : x.lower.space.abc × x.upper.space.abc) := m.lower.tag z.1
  let P := p.bill H x.toBlock
  have cost (b : Bool) :
      h.cap u (q (m.cut b)) =
      expAt (p.width u) (p.capped u (P.pull (Subtype.val : {z // t z = b} → _))) := by
    let f := (Subtype.val : {z // t z = b} → _)
    have e : (P.pull f).push f = p.bill H (m.cut b).toBlock := by
      rw [show P = p.bill H x.toBlock from rfl, p.pull_bill H h.pos.le _ x.good.lower.port x.good.upper.port]
      refine p.push_invoice H h.pos.le (l := Prod.fst ∘ f) (r := Prod.snd ∘ f)
        x.good.lower.port x.good.upper.port (m := (m.cut b).matrix) ?_
      intro i j
      rw [Mark.cut_apply]
      split
      next hi =>
        exact gather_single (⟨(i,j), hi⟩ : {z // t z = b}) rfl
          (fun z hz ne => (ne (Subtype.ext hz)).elim)
      next hi =>
        refine gather_zero fun z hz => ?_
        have : t (i,j) = b := (congrArg t hz).symm.trans z.property
        exact (hi this).elim
    rw [cap_q, ← e, capped_push _ _ _ Subtype.val_injective]
  rw [cost, cost]
  exact p.capped_split u hu P t

omit hu in
lemma change_width (u) (r : EReal) :
    expAt ((p.tariff w).w H) r ^ ((p.tariff w).w H / p.width u) = expAt (p.width u) r := by
  rw [expAt.rpow, div_right_comm, div_self h.width.ne', one_div]
  rfl

lemma approx (x y : Class v) :
    h.cap u (x+y) ≤ (h.value x + h.value y) ^ ((p.tariff w).w H / p.width u) := by
  refine h.multiplicative.approx_le _ _ (div_pos h.width hu) ?_ ?_ ?_ x y
  · refine fun a => Class.ind a fun z => ?_
    rw [value_q, h.change_width u, cap_q]
    exact expAt.mono hu (p.capped_le ..)
  · intro a b
    induction a using Class.ind
    induction b using Class.ind
    rw [← q_mul, cap_q, cap_q, cap_q, ← expAt.add hu]
    exact expAt.mono hu (h.cmul ..)
  · refine fun a b => Class.ind a fun x => Class.ind b fun y => ?_
    have := h.cap_split hu _ (Mark.halves x y)
    rwa [Mark.halves_left, Mark.halves_right] at this

omit hu

lemma value_add (x y : Tile v) :
    h.value (q (x+y)) = h.value (q x) + h.value (q y) := by
  refine le_antisymm ?_ (h.multiplicative.add_le _ _)
  rw [value_q, expAt_le h.width]
  refine p.price_le_capped (guards w H) fun u hu => ?_
  have hu' : 0 < p.width u := h.width.trans_le (p.width_mono hu)
  rw [← expAt_le h.width, ← ENNReal.rpow_le_rpow_iff (div_pos h.width hu'),
    h.change_width u]
  exact h.approx hu' (q x) (q y)

theorem sum {x y : Block (p.canvas w)} (hx : x.Good) (hy : y.Good) :
    expAt ((p.tariff w).w H) ((p.tariff w).p H (x+y)) =
      expAt ((p.tariff w).w H) ((p.tariff w).p H x) +
      expAt ((p.tariff w).w H) ((p.tariff w).p H y) :=
  h.value_add ⟨x,hx⟩ ⟨y,hy⟩

end SumInputs
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene
