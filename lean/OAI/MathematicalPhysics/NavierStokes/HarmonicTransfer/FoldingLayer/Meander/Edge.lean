module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Meander.Patch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Meander.Strip


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FoldingLayer.Meander

open Analysis.AsymptoticField Meridian Meridian.Disk
open scoped FastNormed FastCol FastAv

variable [Scale]

open ScalarLine

/-! ## Rounded absolute value -/

def signD (δ x : 𝓡) := cramp 0 δ x - cramp 0 δ (-x)
def crease (δ : 𝓡) := prim (signD δ)

variable {τ δ ν x : 𝓡}

lemma signD_pos (p : 0 < δ) (h : δ ≤ x) : signD δ x = 1 := by
  rw [signD, cramp.right p (by simpa), cramp.left p (neg_nonpos.mpr (p.le.trans h)), sub_zero]

lemma signD_neg (p : 0 < δ) (h : δ ≤ -x) : signD δ x = -1 := by
  have := signD_pos p h
  simpa [signD] using congr(-$this)

lemma signD_bound (δ x) : |signD δ x| ≤ 1 :=
  abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (cstep_nonneg _)).trans (cstep_le_one _),
      (sub_le_self _ (cstep_nonneg _)).trans (cstep_le_one _)⟩

lemma crease_line (δ) : Line (crease δ) (signD δ) :=
  prim_line ((cramp.reg _ _).sub ((cramp.reg _ _).after RegularOn.id.neg))

@[simp] lemma crease_zero (δ) : crease δ 0 = 0 := prim_zero _

lemma crease_bound (δ x) : |crease δ x| ≤ |x| := by
  obtain ⟨z, -, e⟩ := (crease_line δ).mvt' 0 x
  rw [crease_zero, sub_zero, sub_zero] at e
  rw [e, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (signD_bound ..)

lemma crease_jet (q : ‖δ‖ = 1) (x) : CJetOffset unitSteps (crease δ) x 1 :=
  have n : PositiveOrderJetBound unitSteps (fun y => -y) x unitSteps :=
    (PositiveOrderJetBound.id (by simp [unitSteps]) subset_rfl).neg (by simp [unitSteps])
  have j : JetBound unitSteps (signD δ) x 1 :=
    ((cramp.jetNorm q.ge).sub ((cramp.jetNorm q.ge).comp n)).mono (by simp)
  ((crease_line δ).jetNorm_map j (one_mul _).le zero_le_one).toOffset zero_le_one

lemma Stripe.creased {f} (h : Stripe f) (q : ‖δ‖ = 1) : Stripe (fun x => crease δ (f x)) := by
  obtain ⟨C, c, t⟩ := h.cost
  refine ⟨(crease_line _).reg.after h.reg, fun x => (crease_jet q _).comp_ball (h.jet x),
    C, c, fun x => ⟨(crease_bound ..).trans (t x).1, ?_, fun r => by rw [(t x).2.2 r, crease_zero]⟩⟩
  change |deriv (crease δ ∘ f) x| ≤ C
  rw [((crease_line δ).hd _ |>.comp x (h.diff x).hasDerivAt).deriv, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (signD_bound ..)).trans (t x).2.1

namespace Cusp

/-! ## Setting up the commutator -/

/-- Horizontal shift: ±10 in the edge bands. -/
def shelf (x : 𝓡) :=
  pulse (1/4) 10 0 x + pulse (1/4) (-10) (1/2) x

-- Pre-placement of the three vertical shear profiles at those shifts.
def mark (j : Node) := j.pin.1 + 10*inward j.side

def window (τ : 𝓡) (j : Node) (x : 𝓡) :=
  inward j.side * (cgate (-j.width) j.width τ (x-mark j) * (x-mark j))

def gouge (τ δ : 𝓡) (j : Node) (x : 𝓡) :=
  inward j.side * crease δ (window τ j x)

def dips (τ δ x : 𝓡) :=
  gouge τ δ .bot x + gouge τ δ .top x + gouge τ δ .far x

lemma quarter : Fat (1/4 : 𝓡) :=
  fat_one.div (fat_num 4)

lemma shelf_stripe : Stripe shelf :=
  (pulse_stripe quarter (limited_ofNat 10) limited_zero).add
    (pulse_stripe quarter (limited_ofNat 10).neg (by actrop))

lemma shelf_bound (x) : |shelf x| ≤ 10 := by
  unfold shelf pulse
  exact abs_le.mpr
    ⟨by linear_combination 10*ccut_nonneg (1/4) (x-0) + 10*ccut_le_one (1/4) (x-1/2),
      by linear_combination 10*ccut_le_one (1/4) (x-0) + 10*ccut_nonneg (1/4) (x-1/2)⟩

lemma shelf_at {b} (hx : |x-height b| ≤ (1/4)/2) : shelf x = 10*inward b := by
  have m c (n : b ≠ c) : 1/4 ≤ |x-height c| := by
    linear_combination abs_cross x (height b) (height c) + hx - height_sep n
  change pulse _ 10 (height false) x + pulse _ (-10) (height true) x = _
  cases b
  · rw [pulse_on quarter hx, pulse_off quarter (m true (by decide))]
    simp [inward]
  · rw [pulse_off quarter (m false (by decide)), pulse_on quarter hx]
    simp [inward]

lemma mark_far (j : Node) : 9 ≤ |mark j| := by
  cases j <;> norm_num [mark, Node.pin, Node.side, Node.lane, column, inward]

lemma mark_sep {i j : Node} (n : i ≠ j) :
    i.width + j.width ≤ |mark i - mark j| := by
  by_cases e : i.side = j.side
  · rw [mark, mark, e, add_sub_add_right_eq_sub, Node.apart n e]
  refine (add_le_add i.width_le j.width_le).trans ?_
  cases i <;> cases j <;> first
  | exact (e rfl).elim
  | norm_num [mark, Node.pin, Node.side, Node.lane, column, inward]

variable {j : Node}

lemma window_off (h : Width τ) (hx : j.width ≤ |x-mark j|) : window τ j x = 0 := by
  have e : cgate (-j.width) j.width τ (x-mark j) = 0 :=
    of_not_not fun n => (cgate.abs_lt h.pos n).not_ge hx
  rw [window, e, zero_mul, mul_zero]

lemma window_stripe (h : Width τ) (j : Node) : Stripe (window τ j) := by
  have l : Limited (inward j.side) := by actrop [abs_inward j.side]
  have m : Limited (mark j) := j.pin_lim.fst.add ((limited_ofNat 10).mul l)
  have b : 0 ≤ j.width := by linear_combination j.width_low
  have w : Limited j.width := by actrop [b, j.width_le]
  refine Stripe.of_av ?_ ?_ (w.add m.abs) fun x hx =>
    window_off h (by linear_combination hx + abs_sub_abs_le_abs_sub x (mark j))
  · have := cgate.reg (-j.width) j.width τ
    unfold window; fun_prop
  · have u := h.fat.inv.limited
    unfold window cgate cramp
    simp only [div_eq_mul_inv, inv_neg]
    fun_prop (disch := first | assumption | exact w.neg | exact u.neg)

lemma dips_stripe (h : Width τ) (q : ‖δ‖ = 1) : Stripe (dips τ δ) :=
  have g j : Stripe (gouge τ δ j) := ((window_stripe h j).creased q).scale (abs_inward _).le
  ((g _).add (g _)).add (g _)

lemma gouge_off (h : Width τ) (hx : j.width ≤ |x-mark j|) : gouge τ δ j x = 0 := by
  simp [gouge, window_off h hx]

lemma dips_off (h : Width τ) (hx : |x| ≤ 2) : dips τ δ x = 0 := by
  have e j : gouge τ δ j x = 0 := gouge_off h (by
    rw [abs_sub_comm]
    linear_combination hx + abs_sub_abs_le_abs_sub (mark j) x + j.width_le + mark_far j)
  simp [dips, e]

lemma dips_in (h : Width τ) (hx : |x-mark j| ≤ j.width - τ) :
    dips τ δ x = inward j.side * crease δ (inward j.side * (x-mark j)) := by
  have e i (n : i ≠ j) : gouge τ δ i x = 0 := gouge_off h (by
    linear_combination hx + mark_sep n + abs_cross x (mark i) (mark j) + h.pos)
  trans gouge τ δ j x
  · cases j <;> simp (disch := decide) [dips, e]
  rw [gouge, window, cgate.one_of_abs_le h.pos hx, one_mul]

/-! ## Tuning the aspect ratio -/

def dropper (τ δ ν x : 𝓡) := ν * dips τ δ x

/-- Commutator. In order: vertical back (inactive on the layout),
shuttle right or left in edge bands, vertical cusp shear, reverse the
horizontal shuttle (throughout a turn, it precisely cancels). -/
def op (τ δ ν : 𝓡) := comm shelf (dropper τ δ ν)

/-- `ν` is used both in the turn map and in the cusp.
First-order smallness in `slope` will keep axial transversality
on the middle zone of the layout. -/
structure Tune (τ δ ν : 𝓡) : Prop extends Aspect τ ν where
  round : 0 < δ
  stripe : Stripe (dropper τ δ ν)
  amp (x : 𝓡) : |dropper τ δ ν x| ≤ τ/2
  slope (x z b : 𝓡) : |b| ≤ 1 → |(b + deriv shelf z) * deriv (dropper τ δ ν) x| ≤ 1/2

lemma tune (h : Width τ) (p : 0 < δ) (q : ‖δ‖ = 1) : ∃ ν, Tune τ δ ν := by
  have j := dips_stripe h q
  obtain ⟨D, d, g⟩ := j.cost
  obtain ⟨C, c, s⟩ := shelf_stripe.cost
  let ν := min τ (min (τ/2 / D) (1/2 / (1+C) / D))
  have n : Fat ν := h.fat.min (((h.fat.div fat_two).div d).min
    (((fat_one.div fat_two).div (fat_one.add c)).div d))
  obtain ⟨r, a, e⟩ : ν ≤ τ ∧ ν ≤ τ/2 / D ∧ ν ≤ 1/2 / (1+C) / D := by
    simp_rw [← le_min_iff]; exact le_rfl
  have l : |ν| ≤ 1 := (abs_of_pos n.pos).trans_le (r.trans (h.small.trans (by norm_num)))
  refine ⟨ν, ⟨h, n, r⟩, p, j.scale l, fun x => ?_, fun x z b hb => ?_⟩
  · rw [dropper, abs_mul, abs_of_pos n.pos]
    exact (mul_le_mul_of_nonneg_left (g x).1 n.pos.le).trans ((le_div_iff₀ d.pos).mp a)
  · rw [le_div_iff₀ d.pos, le_div_iff₀ (fat_one.add c).pos] at e
    unfold dropper
    rw [deriv_const_mul _ (j.diff x), mul_comm, abs_mul, abs_mul, abs_of_pos n.pos]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (g x).2.1 n.pos.le)
      ((abs_add_le ..).trans (add_le_add hb (s z).2.1))
      (abs_nonneg _) (mul_nonneg n.pos.le d.pos.le)).trans e

namespace Tune

variable (h : Tune τ δ ν) {z : Plane}

include h

lemma act : Act (op τ δ ν) := comm_act shelf_stripe h.stripe
lemma compact : Small (op τ δ ν) := comm_small shelf_stripe h.stripe

lemma formula (hz : |z.1| ≤ 2) :
    let y := z.1 + shelf z.2
    let t := z.2 + dropper τ δ ν y
    op τ δ ν z = (y + -shelf t, t) := by
  have e : dropper τ δ ν z.1 = 0 := by rw [dropper, dips_off h.toWidth hz, mul_zero]
  simp [op, comm, hor, ver, e]

lemma movement (hz : |z.1| ≤ 2) :
    |(op τ δ ν z).1| ≤ 22 ∧ |(op τ δ ν z).2-z.2| ≤ τ/2 := by
  rw [h.formula hz]
  constructor
  · refine (abs_add_le ..).trans ?_
    rw [abs_neg]
    exact (add_le_add ((abs_add_le ..).trans (add_le_add hz (shelf_bound _)))
      (shelf_bound _)).trans (by norm_num)
  · simpa using h.amp (z.1 + shelf z.2)

lemma edge (hz : j.Box τ z) :
    op τ δ ν z =
      (z.1, z.2 + ν * (inward j.side * crease δ (inward j.side * (z.1-j.pin.1)))) := by
  have f : |z.2-height j.side| ≤ 3*τ := hz.band.lt.le
  have g x : |z.2 + dropper τ δ ν x - height j.side| ≤ (1/4)/2 := by
    rw [add_sub_right_comm]
    exact (abs_add_le ..).trans ((add_le_add f (h.amp x)).trans (by
      linear_combination 7*h.small/2))
  rw [h.formula (hz.strip h.toWidth).horizontal,
    shelf_at (g _), shelf_at (f.trans (by linear_combination 3*h.small)),
    add_neg_cancel_right, dropper, dips_in (j := j) h.toWidth]
  · rw [mark, add_sub_add_right_eq_sub]
  · rw [mark, add_sub_add_right_eq_sub]
    linear_combination hz.narrow.lt + 3*h.fat.pos

end Tune
end Cusp

/-!
## Tangent geometry of the turns

Work in output coordinates (x,t) centered at a turn pin, t measured
**inward** (from the edge level). Velocity (u,w). The input point has
to clear the pin by at least order i. We check:

* Passing through the strip x = o(i), vertical clearance from t=0,
  and (when on the outward side) transversality to the column, with
  the desired slope sign off the rounding region |x| ≤ δ.
* Vertical transversality unless on that outward side, very close
  to the column (exception that will fit inside a panel).
-/

open Cusp
open Long (Above)
open Arc

def Across (i δ x t u w : 𝓡) : Prop :=
  x ≺ₐ i →
    i ≼ₐ t ∧ (t ≤ 0 → 1 ≼ₐ u ∧ (δ ≤ |x| → 1 ≼ₐ w ∧ 0 < x * (w/u)))

structure Pass (i δ : 𝓡) (y v : Plane) : Prop where
  limit : Limited v
  across : Across i δ y.1 y.2 v.1 v.2
  vertical : 1 ≼ₐ v.2 ∨ (|y.1| ≤ δ ∧ y.2 ≤ 0)

variable {i b : 𝓡}

lemma arch_neg (a b : 𝓡) : a ≼ₐ -b ↔ a ≼ₐ b := by simp only [Arch, abs_neg]

lemma Pass.neg {y v} (h : Pass i δ y v) : Pass i δ y (-v) := by
  refine ⟨h.limit.neg, ?_, ?_⟩
  · simpa only [Across, Prod.fst_neg, Prod.snd_neg, arch_neg, neg_div_neg_eq] using h.across
  · simpa only [Prod.snd_neg, arch_neg] using h.vertical

lemma Across.orient {t u w} (h : Across i δ x t u w) (side) :
    Across i δ (inward side * x) t (inward side * u) w := by
  cases side
  · simpa [inward]
  · rw [show inward true = -1 from rfl, neg_one_mul, neg_one_mul]
    simpa only [Across, ArchLT, arch_neg, abs_neg, div_neg_eq_neg_div, neg_mul_neg] using h

lemma stable {m e} (hm : 0 < m) (he : e ≺ₐ m) : 0 < m + e ∧ m ≼ₐ m + e :=
  ⟨by rw [← neg_lt_iff_pos_add]; ctrop [hm, he], by ctrop [he]⟩

lemma Cusp.Tune.error (h : Tune τ δ ν) (hb : |b| ≤ 1) (hx : |x| ≤ 1) :
    |ν*b*x| ≤ 1/8 := by
  rw [mul_assoc, abs_mul, abs_of_pos h.aspect.pos, abs_mul]
  exact (mul_le_of_le_one_right h.aspect.pos.le (ProductBound.le_one hb (abs_nonneg _) hx)).trans
    ((h.fits.trans h.small).trans (by norm_num))

lemma Pass.leg {q} (h : Tune τ δ ν) (hb : |b| ≤ 1) (hq : 0 < q) (k : i ≼ₐ q) :
    Pass i δ (x, q + ν * crease δ x) (b, 1 + ν*(b * signD δ x)) := by
  have g : |ν*(b * signD δ x)| ≤ 1/8 := by rw [← mul_assoc]; exact h.error hb (signD_bound ..)
  have t : 1/2 ≤ 1 + ν*(b * signD δ x) := by linear_combination (abs_le.mp g).1
  refine ⟨by actrop [hb, g], fun (n : x ≺ₐ i) => ?_, .inl (by dsimp; ctrop [t])⟩
  obtain ⟨p, f⟩ := stable (e := ν * crease δ x) hq (by
    actrop [n, k, h.aspect.limited, crease_bound δ x])
  exact ⟨by dsimp; ctrop [k, f], fun u => (p.not_ge u).elim⟩

/-! ## The cap

With cap coordinates r, v and input tangent (b,1), one has the
key speed formulas (see `Corner.right_d` and `Pass.cap`):

* ν u = ν b X + c X'
* w = ν b Y + c Y' + ν u D
* c = 1 − ν b v (order one), D the derivative of the crease

In the central column (x = o(i)), -Y and X' are positive of order
one; this gives outward clearance and positive horizontal velocity.
Off the rounding strip D is the sign of X, and then D w is positive of
order one. This combination suffices (`Pass.of_cap`).
-/

lemma Pass.of_cap {t u w} (s : δ ≺ₐ i)
    (l : Limited (u, w)) (central : x ≺ₐ i → t ≤ 0 ∧ i ≼ₐ t ∧ Above u)
    (steep : δ ≤ |x| → 1 ≼ₐ w ∧ 0 < x*w) :
    Pass i δ (x, t) (u, w) := by
  refine ⟨l, fun n => ?_, ?_⟩
  · obtain ⟨-, k, a⟩ := central n
    refine ⟨k, fun _ => ⟨a.fat, fun h => ⟨(steep h).1, ?_⟩⟩⟩
    rw [← mul_div_assoc]
    exact div_pos (steep h).2 a.pos
  · rcases le_total δ |x| with h|h
    · exact .inl (steep h).1
    · exact .inr ⟨h, (central (by ctrop [h, s])).1⟩

/-- In the central column: cap outward; x motion significant. -/
lemma arc_central {v} (hv : Limited v) (n : X v ≺ₐ 1) :
    Above (-Y v) ∧ Above (X' v) := by
  have l : Limited (Y v) := (Y_av hv).limited
  have p : X v * Y' v ≤ 1/2 := by actrop [n, Y'_lim hv]
  have h : 1/2 ≤ -Y v * X' v := by linear_combination p - wronskian v
  have t := one_half_pos.trans_le h
  have y := pos_of_mul_pos_left t (X'_nonneg v)
  exact ⟨⟨y, by actrop [h, X'_lim hv]⟩, pos_of_mul_pos_right t y.le, by actrop [h, l]⟩

/-- Off the rounding strip, D = sign of X; apply the Wronskian to
bound axial speed. -/
lemma arc_steep {r v} (p : 0 < δ) (hr : 0 < r) (hv : |v| ≤ 1)
    (a : δ ≤ |r*X v|) :
    let D := signD δ (r*X v)
    D*D = 1 ∧ 0 < (r*X v)*D ∧ 1 ≤ X' v + D * Y' v := by
  intro D
  suffices D*D = 1 ∧ 0 < (r*X v)*D ∧ X v * Y' v ≤ D * Y' v from
    ⟨this.1, this.2.1, by
      have nn := X'_nonneg v
      linear_combination X' v * (abs_le.mp (Y_bound hv)).1 + this.2.2 - wronskian v⟩
  rcases le_abs.mp a with a|a
  · have g := p.trans_le a
    have l := Y'_pos.mpr (X_pos.mp (pos_of_mul_pos_right g hr.le))
    rw [show D = 1 from signD_pos p a]
    exact ⟨one_mul _, by rwa [mul_one], mul_le_mul_of_nonneg_right (abs_le.mp (X_bound v)).2 l.le⟩
  · have g := p.trans_le a
    have l : Y' v ≤ 0 := le_of_not_gt fun h =>
      (neg_pos.mp g).not_ge (mul_pos hr (X_pos.mpr (Y'_pos.mp h))).le
    rw [show D = -1 from signD_neg p a]
    exact ⟨by simp, by rwa [mul_neg_one],
      mul_le_mul_of_nonpos_right (abs_le.mp (X_bound v)).1 l⟩

lemma cap_steep {r v c} (h : Tune τ δ ν) (hb : |b| ≤ 1)
    (hr : 0 < r) (hv : |v| ≤ 1) (hc : 7/8 ≤ c) (a : δ ≤ |r*X v|) :
    let D := signD δ (r*X v)
    let u := b * X v + c/ν * X' v
    let w := ν*b * Y v + c * Y' v + ν*(u * D)
    1 ≼ₐ w ∧ 0 < r*X v*w := by
  intro D u w
  have hd : |D| ≤ 1 := signD_bound ..
  obtain ⟨sq, p, k⟩ : D*D = 1 ∧ 0 < r*X v*D ∧ 1 ≤ X' v + D * Y' v :=
    arc_steep h.round hr hv a
  have e₁ := (abs_le.mp (h.error hb (X_bound v))).1
  have g : |D * Y v| ≤ 1 := by
    rw [abs_mul]; exact ProductBound.le_one hd (abs_nonneg _) (Y_bound hv)
  have e₂ := (abs_le.mp (h.error hb g)).1
  have low : 1/2 ≤ D*w := calc
    _ ≤ ν*b*X v + ν*b*(D*Y v) + c*(X' v + D*Y' v) := by
      have t : 0 ≤ c := by linear_combination hc
      linear_combination c*k + hc + e₁ + e₂
    _ = D*w := by
      unfold w u
      linear_combination -ν * (b * X v + c/ν * X' v) * sq -
        X' v * mul_div_cancel₀ c h.aspect.ne
  exact ⟨by ctrop [low, hd],
    calc
      _ < _ := mul_pos p (one_half_pos.trans_le low)
      _ = _ := by rw [mul_assoc, ← mul_assoc D, sq, one_mul]⟩

lemma Pass.cap {r v} (h : Tune τ δ ν) (hb : |b| ≤ 1) (s : δ ≺ₐ i)
    (hr : 0 < r) (hv : |v| ≤ 1) (k : i ≼ₐ r) :
    let x := r*X v
    let c := 1 - ν*b*v
    let u := b * X v + c/ν * X' v
    Pass i δ (x, ν*r * Y v + ν * crease δ x)
      (u, ν*b * Y v + c * Y' v + ν*(u * signD δ x)) := by
  intro x c u
  have hc : 7/8 ≤ c := by linear_combination (abs_le.mp (h.error hb hv)).2
  have np := h.aspect.pos
  have nl := h.aspect.limited
  have nf := h.aspect.unit
  have l : Limited v := by actrop [hv]
  refine .of_cap s ?_ ?_ (cap_steep h hb hr hv hc)
  · have cl : Limited c := by unfold c; actrop [h.error hb hv]
    have ul : Limited u := by unfold u; actrop [hb, X_bound v, cl, nf, X'_lim l]
    actrop [ul, h.error hb (Y_bound hv), cl, Y'_lim l, nl, signD_bound δ x]
  · intro n
    have e : X v ≺ₐ 1 := by unfold x at n; ctrop [n, k]
    obtain ⟨g, j⟩ := arc_central l e
    obtain ⟨p, t⟩ := stable (e := -(ν * crease δ x)) (mul_pos (mul_pos np hr) g.pos) (by
      ctrop [g.fat, n, k, np, crease_bound δ x])
    rw [mul_neg, ← neg_add] at p t
    refine ⟨(neg_pos.mp p).le, by ctrop [t, k, nf, g.fat], ?_⟩
    have d : Above (c/ν) := ⟨div_pos (by linear_combination hc) np, by actrop [hc, np, nl]⟩
    have m := d.mul j
    obtain ⟨a, b'⟩ := stable (e := b * X v) m.pos (by ctrop [hb, e, m.fat])
    unfold u
    rw [add_comm]
    exact ⟨a, by ctrop [m.fat, b']⟩

/-! ## The complete signed corner -/

def shear (δ ν : 𝓡) (y : Plane) := (y.1, y.2 + ν * crease δ y.1)

lemma shear_d (δ ν) (y v : Plane) :
    HasRegularDerivAlongAt y v (shear δ ν) (v.1, v.2 + ν*(v.1 * signD δ y.1)) :=
  HasRegularDerivAlongAt.id.fst.prod (HasRegularDerivAlongAt.id.snd.add
    ((cd_of_line (crease_line δ) HasRegularDerivAlongAt.id.fst).const_mul ν))

variable {z : Plane}

/-- The tangent geometry of a single cusped turn in its own centered
coordinates. -/
lemma pass_corner (h : Tune τ δ ν) (hb : |b| ≤ 1)
    (s : δ ≺ₐ i) (k : i ≼ₐ cmag z) :
    ∃ v, HasRegularDerivAlongAt z (b, 1) (fun y => shear δ ν (corner ν y)) v ∧
      Pass i δ (shear δ ν (corner ν z)) v := by
  have p := h.aspect.pos
  induction z using Corner.split p with
  | zero => exact False.elim (by actrop [s, k])
  | leg z hz =>
    have t := (shear_d δ ν _ _).comp (Corner.leg_d p hz (b, 1))
    rw [Corner.leg p hz.le] at t ⊢
    have q : 0 < z.2 := (mul_nonneg p.le (abs_nonneg _)).trans_lt hz
    exact ⟨_, t, .leg h hb q (by rw [cmag_prod] at k; actrop [k, hz, p, h.aspect.unit])⟩
  | cap r v hr hv =>
    have t := (shear_d δ ν _ _).comp (Corner.right_d p hr v b 1)
    rw [Corner.formula p hr] at t ⊢
    exact ⟨_, t, .cap h hb s hr hv (by actrop [k, h.aspect.limited, hv])⟩
  | flip z ih =>
    obtain ⟨v, d, g⟩ := ih (by simpa)
    rw [Corner.neg] at g
    have l := cd_smul_dir d (-1)
    rw [neg_one_smul, neg_one_smul] at l
    exact ⟨_, by simpa using l.comp HasRegularDerivAlongAt.id.neg, g.neg⟩

/-! ## All panels -/

/-- Inward distance from a given edge level. -/
def level (a : Bool) (t : 𝓡) := inward a * (t - height a)

/-- Grading of a position and velocity. Still in layout coordinates;
`Pass` adapted to account for all column-edge pairs (including the
dummy column-edge pair), plus position bounds. -/
structure Grade (i δ : 𝓡) (y v : Plane) : Prop where
  horizontal : |y.1| ≤ 22
  level_lb (a : Bool) : -0.004 ≤ level a y.2
  limit : Limited v
  lanes (a k : Bool) : Across i δ (y.1-column k) (level a y.2) v.1 (inward a * v.2)
  vertical : 1 ≼ₐ v.2 ∨ ∃ a k, |y.1-column k| ≤ δ ∧ level a y.2 ≤ 0

lemma Across.skip (hi : Limited i) {t u w} (ht : Above t) : Across i δ x t u w :=
  fun _ => ⟨by actrop [hi, ht.fat], fun p => (ht.pos.not_ge p).elim⟩

namespace Grade

lemma cross {a b : Bool} {t} (n : a ≠ b) (ht : |t-height b| ≤ 0.004) :
    Above (level a t) := by
  refine Above.mono (a := 1/4) ⟨by norm_num, by ctrop⟩ ?_
  obtain ⟨l, r⟩ := abs_le.mp ht
  cases a <;> cases b <;> try contradiction
  · change _ ≤ 1 * (t-0)
    change _ ≤ t-1/2 at l
    linear_combination l
  · change _ ≤ -1 * (t-1/2)
    change t-0 ≤ _ at r
    linear_combination r

variable {j : Node}

lemma edge {u v y : Plane} (hi : Limited i) (h : Width τ)
    (row : |y.1| ≤ 22) (narrow : |y.1-column j.lane| ≤ 1/2-τ)
    (band : |y.2-height j.side| ≤ 0.004) (e : y = j.pin + inward j.side • u)
    (g : Pass i δ u v) : Grade i δ y (inward j.side • v) := by
  have r : y.1-column j.lane = inward j.side * u.1 := by simp [e, Node.pin]
  have t : level j.side y.2 = u.2 := by
    simp [level, e, Node.pin, ← mul_assoc, inward_mul]
  refine ⟨row, fun a => ?_, Limited.smul (by actrop [abs_inward j.side]) g.limit,
    fun a k => ?_, ?_⟩
  · by_cases n : a = j.side
    · subst a
      apply (abs_le.mp _).1
      simpa [level, abs_mul] using band
    · exact (by norm_num : (-0.004 : 𝓡) ≤ 0).trans (cross n band).pos.le
  · by_cases n : a = j.side
    · subst a
      by_cases p : k = j.lane
      · subst k
        rw [r, t, Prod.smul_snd, smul_eq_mul, ← mul_assoc, inward_mul, one_mul]
        exact g.across.orient _
      · have d : τ ≤ |y.1-column k| := by
          linear_combination abs_cross y.1 (column k) (column j.lane) + narrow - column_sep p
        exact fun l => False.elim (by actrop [d, h.pos, h.fat.unit, hi, l])
    · exact .skip hi (cross n band)
  · rw [Prod.smul_snd, smul_eq_mul]
    rcases g.vertical with a | ⟨a, b⟩
    · exact .inl (by ctrop [a, abs_inward j.side])
    · exact .inr ⟨j.side, j.lane, by simpa only [r, abs_mul, abs_inward, one_mul], by rwa [t]⟩

variable (h : Tune τ δ ν)

include h

lemma formula (hz : j.Box τ z) :
    op τ δ ν (j.turn ν z) =
      j.pin + inward j.side • shear δ ν (corner ν (z-j.pin)) := by
  rw [h.edge (hz.turnBox h.toAspect), Node.turn, edgeCore]
  ext <;> simp [shear, ← mul_assoc, inward_mul]
  ring

variable (hi : Limited i) (hb : |b| ≤ 1)

include hi hb

lemma turn (s : δ ≺ₐ i) (hz : j.Box τ z) (k : i ≼ₐ cmag (z-j.pin)) :
    ∃ v, HasRegularDerivAlongAt z (b, 1) (op τ δ ν ∘ j.turn ν) v ∧
      Grade i δ (op τ δ ν (j.turn ν z)) v := by
  obtain ⟨v, d, g⟩ := pass_corner h hb s k
  have l := hz.turnBox h.toAspect
  obtain ⟨r, t⟩ := h.movement (l.strip h.toWidth).horizontal
  refine ⟨_, ?_, edge hi h.toWidth r ?_ ?_ (formula h hz) g⟩
  · have e := d.comp (f := fun x => x-j.pin)
      ((HasRegularDerivAlongAt.id.sub (.const j.pin)).of_eq (sub_zero _))
    refine cd_congr
      (((HasRegularDerivAlongAt.const j.pin).add (e.const_smul _)).of_eq (zero_add _)) ?_
    exact nhds_le_aNhd z (hz.eventually.mono fun _ hy => formula h hy)
  · rw [h.edge l]
    exact l.narrow.lt.le.trans (by linear_combination j.width_le + 3*h.fat.pos)
  · exact (abs_sub_le _ (j.turn ν z).2 _).trans ((add_le_add t l.band.lt.le).trans (by
      linear_combination 7*h.small/2))

lemma middle (m : Middle τ z) :
    ∃ v, HasRegularDerivAlongAt z (b, 1) (op τ δ ν) v ∧ Grade i δ (op τ δ ν z) v := by
  obtain ⟨r, k⟩ := h.movement (m.strip h.toWidth).horizontal
  -- Fat margins on both sides.
  have p a : Above (level a (op τ δ ν z).2) := by
    obtain ⟨l, r⟩ := abs_lt.mp m.band.lt
    obtain ⟨d, e⟩ := abs_le.mp k
    have f : Above τ := ⟨h.fat.pos, h.fat.unit⟩
    apply f.div_two.mono
    cases a
    · change _ ≤ 1 * (_-0)
      linear_combination l+d
    · change _ ≤ -1 * (_-1/2)
      linear_combination r+e
  -- Tangent through three shears.
  let x := z.1 + shelf z.2
  let t := z.2 + dropper τ δ ν x
  let u := b + deriv shelf z.2
  let w := 1 + u * deriv (dropper τ δ ν) x
  have d : HasRegularDerivAlongAt z (b, 1) (hor shelf) (u, 1) :=
    (hor_d _ _ shelf_stripe.reg.atPoint).of_eq (by simp [u])
  have e := (ver_d _ _ h.stripe.reg.atPoint).comp d
  have g := (hor_d _ _ shelf_stripe.neg.reg.atPoint).comp e
  refine ⟨(u + w * deriv (-shelf) t, w), cd_congr g ?_, ?_⟩
  · exact nhds_le_aNhd z ((Zone.Box.eventually (U := .mid) m).mono fun y (my : Middle τ y) =>
      h.formula (my.strip h.toWidth).horizontal)
  have a : |u * deriv (dropper τ δ ν) x| ≤ 1/2 := h.slope _ _ _ hb
  have wlow : 1/2 ≤ w := by linear_combination (abs_le.mp a).1
  refine ⟨r, fun a => (by norm_num : (-0.004 : 𝓡) ≤ 0).trans (p a).pos.le, ?_,
    fun a _ => .skip hi (p a), .inl (show 1 ≼ₐ w by ctrop [wlow])⟩
  obtain ⟨C, c, bound⟩ := shelf_stripe.cost
  have l s : Limited (deriv shelf s) := by actrop [(bound s).2.1, c.limited]
  have lu : Limited u := Limited.add (by actrop [hb]) (l _)
  have lw : Limited w := by unfold w; actrop [a]
  rw [deriv.neg]
  exact (lu.add (lw.mul (l _).neg)).prod lw

/-- Main tangent check in any of the four zones, in layout coordinates.
Assume at least order i clearance of input from centers, and cusp
rounding width o(i). -/
lemma tangent (s : δ ≺ₐ i) {U : Zone} (hz : U.Box τ z)
    (k : ∀ c, Long.Center c → i ≼ₐ rad (z-c)) :
    ∃ v, HasRegularDerivAlongAt z (b, 1) (op τ δ ν ∘ U.map ν) v ∧
      Grade i δ (op τ δ ν (U.map ν z)) v := by
  cases U with
  | mid => exact middle h hi hb hz
  | turn j => exact turn h hi hb s hz (by ptrop [k _ j.center])

end Grade
end HarmonicTransfer.FoldingLayer.Meander

end

end OAI.MathematicalPhysics.NavierStokes
