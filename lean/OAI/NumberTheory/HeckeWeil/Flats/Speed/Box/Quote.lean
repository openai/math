module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Orders

/-!
# The two quotes

Adding the two market quotes cancels the diagonal premium.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Price)

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)

def rate₁ : ℝ := g.h * (2 * g.F.credit) - c.k * (g.F.L : ℝ) + margin c.M

def rate₂ : ℝ :=
  g.F.h * (g.F.m * (2 * g.F.credit)) + c.k * (g.F.L : ℝ) + margin c.M

variable (p : Price ℚ g.Vertex)

private def line (t : Bool) (j : g.Rung) (x : g.F.Site) : g.Vertex := (g.level j t, x)

private def pairBill (j : g.Rung) :=
  g.F.catalyst p (line g false j) + g.F.catalyst p (line g true j)

private lemma bill_eq (j : g.Rung) :
    (∑ a, distOn p (g.rail j a)) = pairBill g p j := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

private lemma bill_nn (j : g.Rung) : 0 ≤ pairBill g p j :=
  add_nonneg
    (Finset.sum_nonneg (fun _ _ => p.nonneg _))
    (Finset.sum_nonneg (fun _ _ => p.nonneg _))

section Chain

variable (hp : ∀ a, 0 < g.cost a → distOn p (g.ends a) ≤ g.cost a)
include hp

private lemma hmove (i : g.Row) (x y : g.F.Site) :
    p.d (i, x) (i, y) ≤ g.fare x y :=
  hp (g.move (i, x, y)) (g.cost_pos _)

private lemma fits (t : Bool) (j : g.Rung) : g.F.Fits p (line g t j) :=
  fun x y => (hmove g p hp ..).trans (by exact_mod_cast g.fare_le x y)

private lemma bill_le (j : g.Rung) : pairBill g p j ≤ 2 * g.F.credit := by
  have row (t) : g.F.catalyst p (line g t j) ≤ g.F.credit := by
    calc
      _ ≤ ∑ _ : Fin c.k, 2 * (g.F.M : ℝ) := Finset.sum_le_sum fun i _ => by
        apply (fits g p hp t j ..).trans
        simp [g.F.cap_cost]
      _ = _ := by simp [Euc.Frame.credit]
  rw [two_mul]
  exact add_le_add (row _) (row _)

private lemma chain : g.F.Chain p (line g false) (line g true) where
  pair j := ⟨fits g p hp _ _, fits g p hp _ _, fun x => by
    rw [← Rat.cast_one]
    exact hp (g.link false (j, x)) (g.cost_pos _)⟩
  step i j eq x := by
    unfold line
    rw [show g.level i true = g.level j false from Fin.ext eq]
    apply (hmove g p hp ..).trans
    simp [Base.fare]
  closing i j hi hj x := by
    unfold line
    rw [show g.level i false = 0 from Fin.ext hi,
        show g.level j true = Fin.last _ from Fin.ext hj, ← Rat.cast_one]
    exact hp (g.link true (i, x)) (g.cost_pos _)

end Chain

/-- Frame edge inequality plus credit `y` for each bit of mark allowance. -/
lemma quote₁ : Quote g.market (g.order₁ f) (f.v * g.rate₁) := by
  constructor
  · refine mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr ?_) margin_pos.le)
    unfold Euc.Frame.credit
    norm_cast
    oom
  intro p y _ hp hy
  let r := line g false g.first
  let s := line g true g.first
  let payload := p.d (r g.F.center) (s g.F.center)
  let bill := pairBill g p g.first
  have edge : payload + g.h * bill ≤ g.rate₁ + c.k * y := by
    obtain ⟨a, h⟩ := g.valid.edge p r s ((chain g p hp).pair g.first)
    change payload + g.F.h * bill ≤ _ at h
    have probe : g.F.probe p r s a ≤ y := hy (g.bridge a) rfl
    have diff : 0 ≤ (g.h : ℝ) - g.F.h := sub_nonneg.mpr (by exact_mod_cast g.h_le)
    have pad : bill ≤ _ := bill_le g p hp g.first
    unfold rate₁
    linear_combination h + ((g.h : ℝ) - g.F.h) * pad + (c.k : ℝ) * probe
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  change f.v * payload + (∑ a, g.cap₁ f * distOn p (g.rail g.first a)) ≤
    f.v * g.rate₁ + ↑(c.k * f.v) * y
  rw [← Finset.mul_sum, bill_eq, cap₁]
  rw [← show bill = pairBill g p g.first from rfl]
  rw [Nat.cast_mul, Nat.cast_mul]
  linear_combination (f.v : ℝ) * edge

/-- Chain inequality, testing the direction maximizing summed diagonal lengths.
Rounding loss included in the excess term. -/
lemma quote₂ (C : g.Color) (safe : g.Safe f C) :
    Quote g.market (g.order₂ f C) ((f.v + (g.excess f : ℝ)) * g.rate₂) := by
  constructor
  · have := margin_pos (M := c.M)
    unfold rate₂ Euc.Frame.credit
    positivity
  intro p y _ hp _
  let test (a : Dir c.k) := ∑ j, distOn p (g.diag j a)
  let bill := ∑ j, pairBill g p j
  have bn : 0 ≤ bill := Finset.sum_nonneg fun _ _ => bill_nn ..
  have : Nonempty (Dir c.k) := ⟨false, 0, c.k_lower⟩
  obtain ⟨a, amax⟩ := Finite.exists_max test
  have cn : 0 ≤ test a := Finset.sum_nonneg fun _ _ => p.nonneg _
  have fair : c.k / (g.F.m : ℝ) * test a + g.F.h * bill ≤ g.rate₂ :=
    g.valid.chain p _ _ (chain g p hp) a
  let v := f.v + (g.excess f : ℝ)
  have vn : (f.v : ℝ) ≤ v := by simp [v]
  have sw : ∑ b, (g.stock f C b : ℝ) ≤ c.k / (g.F.m : ℝ) * v := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀' (by exact_mod_cast g.F.m_pos)).mpr
    rw [Finset.mul_sum]
    unfold v
    exact_mod_cast safe
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type
    (α₁ := g.Rung)]
  change (∑ b, ∑ j, g.stock f C b * distOn p (g.diag j b))
      + (∑ j, ∑ b, g.cap₂ f * distOn p (g.rail j b)) ≤
    v * g.rate₂ + (↑(0 : ℕ)) * y
  simp only [← Finset.mul_sum, bill_eq, cap₂, Nat.cast_mul, Nat.cast_zero, zero_mul, add_zero]
  calc
    (∑ b, g.stock f C b * test b) + (f.v * (g.F.h : ℝ)) * bill
      ≤ (∑ b, g.stock f C b * test a) + (v * g.F.h) * bill := by
        gcongr with b
        exact amax b
    _ ≤ (c.k / (g.F.m : ℝ) * v) * test a + (v * g.F.h) * bill := by
      rw [← Finset.sum_mul]
      gcongr
    _ ≤ _ := by linear_combination v * fair

@[wire_rule] def meter (K : g.K₁ f) (H : g.K₂ f) : Meter :=
  fun i j => if i then (if j then H.hi.val else H.lo.val)
    else (if j then K.hi.val else K.lo.val)

@[oom_hint] lemma meter_le (K : g.K₁ f) (H : g.K₂ f) (i j) :
    g.meter f K H i j ≤ book₂ f := by
  unfold meter
  split_ifs <;> exact le_trans (Nat.le_of_lt_succ (Fin.isLt _)) (by oom)

def credit :=
  g.F.credit * (2 * g.cap₁ f + g.F.m * (2 * (g.cap₂ f : ℝ)))

lemma system_credit :
    f.b * g.credit f = 2 * (g.layout.M : ℝ) * c.k * g.layout.capacity f := by
  rw [g.capacity]
  simp only [credit, Euc.Frame.credit, layout]
  push_cast
  ring

private lemma rounding : g.excess f * g.rate₂ ≤ f.w := by
  have margin : margin c.M ≤ 1 := by
    unfold Box.margin
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (by norm_cast; oom) |>.trans (by norm_num)
  unfold rate₂
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right margin _) (by positivity))
  unfold Euc.Frame.credit
  norm_cast
  oom [g.P_k]

private lemma cancel :
    f.v * g.rate₁ + (f.v + (g.excess f : ℝ)) * g.rate₂ ≤
    g.credit f + 3 * (f.w : ℝ) := by
  have prod : f.v * margin c.M = f.w := by
    have hr : 0 < radixD c.M := by oom
    rw [margin, f.v_eq]
    push_cast
    field_simp
  have round := rounding g f
  unfold rate₂ at *
  unfold credit cap₁ cap₂ rate₁
  push_cast
  linear_combination round + 2 * prod

private lemma shrink (m : ℕ) (le : m ≤ g.cap * f.w) :
    (g.market.ε : ℝ) * m ≤ f.w := by
  have pos : 0 < g.cap := by oom
  change (↑((g.cap : ℚ)⁻¹) : ℝ) * m ≤ _
  push_cast
  apply (inv_mul_le_iff₀ (by positivity)).mpr
  exact_mod_cast le

/-- Joint bill for each anchor. -/
lemma charge_pair (K : g.K₁ f) (H : g.K₂ f)
    (v₁ : (g.stamp₁ f).valid K) (v₂ : (g.stamp₂ f (g.color f K)).valid H) :
    charges g.market K + charges g.market H ≤ g.credit f +
      7 * (f.w : ℝ) + toll c * (ticks (g.meter f K H) : ℝ) := by
  apply le_trans (add_le_add
    ((g.sound₁ f).price K v₁ _ (g.quote₁ f))
    ((g.sound₂ f _).price H v₂ _ (g.quote₂ f _ (g.safe f K v₁))))
  suffices h : _ ≤ g.credit f +
      7 * (f.w : ℝ) + g.N * (ticks (g.meter f K H) : ℝ) from
    h.trans (by gcongr; exact g.N_small)
  have b₁ : (g.B₁ : ℝ) ≤ f.w := by norm_cast; oom
  have b₂ : (g.B₂ : ℝ) ≤ f.w := by norm_cast; oom
  have s₁ := shrink g f (g.order₁ f).mass (by oom)
  have s₂ := shrink g f (g.order₂ f (g.color f K)).mass (by oom)
  simp [ticks, meter]
  linear_combination cancel g f + s₁ + s₂ + b₁ + b₂

variable {w b : ℕ}

@[wire_rule, oom_hint] def traffic (K : Key g.Edge w b) (t : Bool) :=
  ∑ a : g.Track, (K.width (g.link t a)).val

def movement (K : Key g.Edge w b) : ℝ :=
  ∑ a : g.Move, (K.width (g.move a)).val * (g.fare a.2.1 a.2.2 : ℝ)

/-- Within-row cost plus link traffic (link unit cost 1);
bridges free as far as ordinary cost is concerned. -/
lemma split_charge (K : Key g.Edge w b) :
    charges g.market K = g.movement K + ↑(∑ t, g.traffic K t) := by
  change (∑ a, (K.width a).val * (g.cost a : ℝ)) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type (α₁ := Bool)]
  simp [Base.cost, traffic]
  rfl

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
