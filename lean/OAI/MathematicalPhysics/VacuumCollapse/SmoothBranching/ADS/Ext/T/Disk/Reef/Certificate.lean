module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSupNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KBnd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Rays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenTaut

/-!
# A finite-window optical certificate, robust to changes by drift

See ADS `tprivate`. We give a criterion for warmth of normalized
belt metrics (metric part and optical correction; see Bow). We
want it to pass from one step to the next, even at late steps when
our small parameter need not be infinitesimal. We only ask that
the *drift* away from a fixed background be small through two
derivatives, not on the analytic price-scale of this argument. We
can bypass any loss tied to the analytic width of a changed metric,
by exactly contacting it with a quadratic modification. We then
only have to test against all such modifications, and for that
test we implement real certification, with two-way transfer.

* `Install`: zoom criterion with strict bounds; `install` from
  base estimates with Price margins.
* `Cache`: real test; `save` from installation.
* `Approval`: zoom criterion with weak bounds, with covering of
  the plane by periods; `approve` from cache.
* `Approval.bounds` and `strain_of_drift`: spend approval to get
  `WarmBounds` from `Drift`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Reef

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KBnd KArith
open Ultra ZoomCalc

/-!
## Contact of analytic 2-jets

For the slow-lane argument we contact an analytic metric with one
using a quadratic polynomial perturbation. We exploit exact contact:
instead of estimating derivative losses from the lane width (which
may be tiny) we substitute the polynomial model without cost at
all appearances of derivatives through order two, including of
expressions composed from the metric.
-/

section

open Filter

variable [Zoom] {A B C : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  {f g : A → B} {x : A}

/-- Analytic functions identical through second order. -/
structure Touch (f g : A → B) (x : A) : Prop where
  left : HolAt f x
  right : HolAt g x
  cube : ∃ c : ℝ, ∀ᶠ y in nhdsZ x, ∀ {q}, Price q (y-x) → Price (3*q-c) (f y-g y)

namespace Touch

omit [Module K A] [Cart A] [Module K B] [Cart B] in
theorem congr {f' g'} (t : Touch f g x) (e : f =ᶠ[nhdsZ x] f') (k : g =ᶠ[nhdsZ x] g') :
    Touch f' g' x := by
  refine ⟨t.left.congr e, t.right.congr k, ?_⟩
  obtain ⟨c, h⟩ := t.cube
  use c
  filter_upwards [e, k, h] with y e k h q hq
  rw [← e, ← k]
  exact h hq

omit [Module K A] [Cart A] in
theorem same (h : HolAt f x) : Touch f f x :=
  ⟨h, h, 0, .of_forall fun _ _ _ => by rw [sub_self]; exact .zero⟩

omit [Module K A] [Cart A] [Module K B] [Cart B] [Module K C] [Cart C] in
theorem pair {g₁ g₂ : A → C} (t : Touch f g x) (u : Touch g₁ g₂ x) :
    Touch (fun y => (f y, g₁ y)) (fun y => (g y, g₂ y)) x := by
  obtain ⟨a, h⟩ := t.cube
  obtain ⟨b, k⟩ := u.cube
  refine ⟨.pair t.left u.left, .pair t.right u.right, max a b, ?_⟩
  filter_upwards [h, k] with y h k q hq
  exact ((h hq).mono (sub_le_sub_left (le_max_left ..) _)).pair
    ((k hq).mono (sub_le_sub_left (le_max_right ..) _))

variable [ArcTheory]

theorem disc_price (h : HolAt f x) :
    ∃ r p, Hol f (disc r x) ∧ ∀ y ∈ disc r x, Price p (f y) := by
  obtain ⟨s, h⟩ := h
  obtain ⟨r, hr⟩ := exists_gt s
  obtain ⟨p, k⟩ := h.exists_price hr
  exact ⟨_, p, h.mono (disc_anti hr.le), fun y hy => k y (High.price hy)⟩

theorem iter {n} (t : Touch f g x) (hn : n ≤ 2) (v : Fin n → A) :
    iterZ n f x v = iterZ n g x v := by
  apply eq_of_price
  intro p
  obtain ⟨c, h⟩ := t.cube
  obtain ⟨r, hr⟩ := mem_nhdsZ.mp h
  obtain ⟨s, hs⟩ := exists_price v
  obtain ⟨q, hfg, hqr, hqp, hqs⟩ := (t.left.discs.and t.right.discs |>.and <|
    (eventually_ge_atTop r).and <| (eventually_ge_atTop (p+c-2*s)).and (eventually_ge_atTop s)).exists
  rw [← t.left.iterZ_sub t.right]
  refine ((hfg.1.sub hfg.2).price_iterZ_disc' (p := 3*q-c)
    (fun y hy => hr (disc_anti hqr hy) (High.price hy)) mem_disc_self n hs).mono ?_
  have := mul_le_mul_of_nonpos_right (show (n : ℝ) ≤ 2 by exact_mod_cast hn) (sub_nonpos.mpr hqs)
  linarith only [this, hqp]

theorem val (t : Touch f g x) : f x = g x := by
  simpa using t.iter (by decide : 0 ≤ 2) 0

theorem dif (t : Touch f g x) (v) : difZ f x v = difZ g x v := by
  simpa only [iterZ_one] using t.iter (by decide : 1 ≤ 2) (fun _ => v)

omit [Module K B] [Cart B] in
theorem pre {i : C → A} {z} (t : Touch f g (i z)) (h : HolAt i z) :
    Touch (fun y => f (i y)) (fun y => g (i y)) z := by
  obtain ⟨c, k⟩ := t.cube
  obtain ⟨r, p, hi, hp⟩ := disc_price h
  refine ⟨t.left.comp h, t.right.comp h, c + 3*(r-p), ?_⟩
  filter_upwards [h.contAtZ.tendsto.eventually k, mem_nhdsZ.mpr (.disc r z)] with y k hy q hq
  exact (k (hi.price_sub_disc hp hy mem_disc_self hq)).mono (by linarith)

theorem post {i : B → C} (t : Touch f g x) (h : HolAt i (g x)) :
    Touch (fun y => i (f y)) (fun y => i (g y)) x := by
  obtain ⟨c, k⟩ := t.cube
  obtain ⟨r, p, hi, hp⟩ := disc_price h
  refine ⟨(show HolAt i (f x) from t.val.symm ▸ h).comp t.left, h.comp t.right, c+r-p, ?_⟩
  have lf := t.left.contAtZ.tendsto
  rw [t.val] at lf
  have e := mem_nhdsZ.mpr (.disc r (g x))
  filter_upwards [k, lf e, t.right.contAtZ.tendsto e] with y k hf hg q hq
  exact (hi.price_sub_disc hp hf hg (k hq)).mono (by linarith)

theorem add {g₁ g₂ : A → B} (t : Touch f g x) (u : Touch g₁ g₂ x) :
    Touch (fun y => f y + g₁ y) (fun y => g y + g₂ y) x :=
  (t.pair u).post (.add (.fst .id) (.snd .id))

end Touch

end

/-!
## Quadratic substitute for the drift at one point

Using explicit coefficients for a symmetric derivative in each order
through two (symmetry not needed), in Taylor normalization. Input:
spectator offset and four space-time offsets.
-/

section

abbrev Sample (A : Type) := A × (Fin 4 → A)
abbrev CartMat (A : Type) := Matrix (Fin 4) (Fin 4) A

abbrev SetIdx := Sum Unit (Sigma fun _ : Fin 4 => Unit)

/-- Coefficients as derivative values. -/
abbrev Quad (A : Type) := (n : Fin 3) → (Fin n.val → SetIdx) → CartMat A

namespace Quad

def coord {A : Type} (x : Sample A) : SetIdx → A
  | .inl _ => x.1
  | .inr j => x.2 j.1

def eval {A : Type} [Field A] (P : Quad A) (x : Sample A) : CartMat A :=
  ∑ n : Fin 3, ((n.val.factorial : A)⁻¹ • ∑ j, (∏ i, coord x (j i)) • P n j)

variable [Zoom]

theorem coord_eq (x : Sample K) : coord x = Cart.coord x := by
  funext i
  cases i <;> rfl

theorem hol (P : Quad K) {s} : Hol P.eval s := by
  intro f hf _
  refine .sum fun n _ => .smul (.const _) (.sum fun j _ => .smul (.prod_finset ?_) (.const _))
  intro i _
  simp only [coord_eq]
  exact Cart.arc_iff.mp hf _

theorem price {P : Quad K} {x} {p} (hp : Price p P) (hx : Price 0 x) : Price p (P.eval x) := by
  refine .sum fun n _ => ?_
  have hn : Price 0 (n.val.factorial : K)⁻¹ := .of_le .one (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n.val))
  refine (hn.smul (.sum fun j _ => ?_)).mono (zero_add p).ge
  simp only [coord_eq]
  exact ((Price.prod (fun _ _ => Cart.price_iff.mp hx _)).smul
    ((hp.apply n).apply j)).mono (by simp)

open scoped Matrix.Norms.Elementwise

theorem draws {P : Quad K} {Q : Hy (Quad ℝ)} (h : Reads P Q) (x) :
    DrawsAt P.eval Q.eval x := by
  refine .sum fun n _ => .smul (.const ?_) (.sum fun j _ => .smul (.prod ?_) (.const ((h.apply n).apply j)))
  · exact (Reads.natCast _).inv (by exact_mod_cast (Nat.factorial_pos n.val).ne')
  · intro i _
    cases j i with
    | inl _ => exact .fst .id
    | inr k => exact .apply (.snd .id) k.1

variable {f : Sample K → CartMat K} {x : Sample K}

def fromJet (f : Sample K → CartMat K) (x : Sample K) : Quad K :=
  fun n j => iterZ n.val f x (fun i => Cart.unit (j i))

theorem series [ArcTheory] (hf : HolAt f x) (z) :
    (fromJet f x).eval z = ∑ i ∈ Finset.range 3,
      (i.factorial : K)⁻¹ • iterZ i f x (fun _ => z) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  let : Fintype (Cart.Index (Sample K)) := inferInstanceAs (Fintype SetIdx)
  simp only [coord_eq]
  rw [hf.iterZ_coord]
  rfl

theorem touch [ArcTheory] (hf : HolAt f x) :
    Touch f (fun y => (fromJet f x).eval (y-x)) x := by
  obtain ⟨r, p, h, hp⟩ := Touch.disc_price hf
  have hh : HolAt (fromJet f x).eval (x-x) := ⟨0, hol _⟩
  refine ⟨hf, hh.comp (f := fun y => y-x) (.sub .id (.const x)), 3*r-p, ?_⟩
  filter_upwards [mem_nhdsZ.mpr (.disc r x)] with y hy q hq
  rw [series hf]
  exact (h.price_taylor_disc hp hy hq 3).mono (by push_cast; linarith)

theorem size_fromJet [GenericAPI.SizeTheory] {ε : K} (hε : 0 ≤ ε)
    (h : ∀ n, n ≤ 2 → ∀ hs : Fin n → Sample K,
      (∀ j, |(hs j).1| ≤ 1) → (∀ j i, |(hs j).2 i| ≤ 1) →
        ∀ i k, |iterZ n f x hs i k| ≤ ε) :
    Cart.size (fromJet f x) ≤ ε := by
  classical
  have hu (i j : Cart.Index (Sample K)) : |Cart.coord (Cart.unit i) j| ≤ 1 := by
    rw [Cart.coord_unit, Pi.single_apply]
    split <;> simp
  refine Cart.size_le_iff.mpr ⟨hε, fun ⟨n, j, i, k, _⟩ => ?_⟩
  let hs : Fin n.val → Sample K := fun l => Cart.unit (j l)
  exact h n.val (by omega) hs
    (fun l => hu (j l) (.inl ())) (fun l i => hu (j l) (.inr ⟨i, ()⟩)) i k

end Quad

end

/-!
## Jet scores

Keeping values, derivatives and second derivatives together in our
optical tests; compatible prices, numeric bounds, transfer.
-/

section

open Bow ZoomCalc.Cart
open scoped Matrix.Norms.Elementwise
open scoped FastAdd

abbrev Pad (A : Type) := (A × Space A) × Space (Space A)

section
variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]

def jot (f : Space K → A) (x : Space K) (c : A := 0) : Pad A :=
  ((f x - c, fun i => Bow.pd i f x), fun i j => Bow.pd i (Bow.pd j f) x)

def jotR (g : Space ℝ → R) (x : Space ℝ) (c : R := 0) : Pad R :=
  ((g x - c, fun i => SmoothBranching.pd i g x), fun i j => SmoothBranching.pd i (SmoothBranching.pd j g) x)

variable {f g : Space K → A} {x : Space K} {c : A}

theorem reads_jot [TransferTheory] [Reps A R] [RepsCart A R] {F : Hy (Space ℝ → R)}
    {X : Hy (Space ℝ)} {C : Hy R} (hf : DrawsAt f F x) (hx : Reads x X) (hc : Reads c C) :
    Reads (jot f x c) (jotR F X C) :=
  .pair (.pair ((hf.reads hx).sub hc)
    (reads_pi_iff.mpr fun i => (hf.pd i).reads hx))
    (reads_pi_iff.mpr fun i => reads_pi_iff.mpr fun j => ((hf.pd j).pd i).reads hx)

omit [Arcs A] [Cart A] in
theorem dd_iter (f : Space K → A) x i j :
    Bow.pd i (Bow.pd j f) x = iterZ 2 f x ![Pi.single i 1, Pi.single j 1] := by
  rw [iterZ_succ]
  simp only [iterZ_one]
  rfl

theorem Touch.jot_eq [ArcTheory] (t : Touch f g x) (c) : jot f x c = jot g x c :=
  Prod.ext (Prod.ext (congrArg (· - c) t.val) (funext fun _ => t.dif _))
    (funext fun i => funext fun j => (dd_iter f x i j).trans ((t.iter le_rfl _).trans (dd_iter ..).symm))

theorem pd_translate {w} (e : ∀ y, f y = g (y+w)) i x :
    Bow.pd i f x = Bow.pd i g (x+w) :=
  difZ_congr_line (.of_forall fun _ => by rw [e, add_right_comm])

theorem jot_translate {w} (e : ∀ y, f y = g (y+w)) x c :
    jot f x c = jot g (x+w) c :=
  Prod.ext (Prod.ext (congrArg (· - c) (e x)) (funext fun _ => pd_translate e _ _))
    (funext fun i => funext fun j => pd_translate (pd_translate e j) i x)

theorem price_unit (i : Fin 4) : Price 0 (Pi.single i 1 : Space K) := by
  intro j
  rw [Pi.single_apply]; split
  · exact .one
  · exact .zero

theorem price_jot_sub [ArcTheory] {r p} (hr : 0 ≤ r)
    (hf : Hol f (disc r x)) (hg : Hol g (disc r x))
    (h : ∀ y ∈ disc r x, Price p (f y - g y)) (c) :
    Price (p-2*r) (jot f x c - jot g x c) := by
  have hf' := hf.at_disc mem_disc_self
  have hg' := hg.at_disc mem_disc_self
  refine ⟨⟨?_, fun i => ?_⟩, fun i j => ?_⟩
  · change Price _ (f x - c - (g x - c))
    rw [sub_sub_sub_cancel_right]
    exact (h x mem_disc_self).mono (by linarith)
  · change Price _ (difZ f x _ - difZ g x _)
    rw [← hf'.difZ_sub hg']
    exact ((hf.sub hg).price_difZ_disc h mem_disc_self (price_unit i)).mono (by linarith)
  · change Price _ (Bow.pd i (Bow.pd j f) x - Bow.pd i (Bow.pd j g) x)
    rw [dd_iter, dd_iter, ← hf'.iterZ_sub hg']
    refine ((hf.sub hg).price_iterZ_disc' h mem_disc_self 2 (q := 0) ?_).mono (by push_cast; linarith)
    intro k
    fin_cases k
    · exact price_unit i
    · exact price_unit j

/-! ### Two thresholds, with an option to insist on the fine threshold throughout -/

def topCost {B : Type} [Field B] (tight : Bool) (ε : B) :=
  if tight then ε ^ 5500 else (ε ^ 4000)⁻¹

/-- Numeric score, with strict or weak relation. -/
def Score (R : K → K → Prop) (tight : Bool) (ε : K) (j : Pad A) : Prop :=
  R (size j.1) (ε ^ 5500) ∧ R (size j.2) (topCost tight ε)

def RawScore (tight : Bool) (ε : ℝ) (j : Pad R) : Prop :=
  ‖j.1‖ ≤ ε ^ 5500 ∧ ‖j.2‖ ≤ topCost tight ε

namespace Score
variable {ε : K} {E : Hy ℝ} {tight : Bool}

private theorem reads_cost (hε : 0 < ε) (he : Reads ε E) (t) :
    Reads (topCost t ε) (topCost t E) := by
  cases t
  · exact (he.pow 4000).inv (pow_ne_zero _ hε.ne')
  · exact he.pow 5500

section
variable [Reps A R] [RepsCart A R] [HasSupNorm A R] {j : Pad A} {J : Hy (Pad R)}

theorem out (hε : 0 < ε) (he : Reads ε E) (hj : Reads j J) (h : Score (· < ·) tight ε j) :
    Ev (RawScore tight E J) := by
  filter_upwards [hj.fst.size.ev_lt (he.pow _) h.1,
    hj.snd.size.ev_lt (reads_cost hε he _) h.2] with _ h₁ h₂
  exact ⟨h₁.le, h₂.le⟩

theorem back (hε : 0 < ε) (he : Reads ε E) (hj : Reads j J) (h : Ev (RawScore tight E J)) :
    Score (· ≤ ·) tight ε j :=
  ⟨hj.fst.size.le (he.pow _) (h.mono fun h => h.1),
   hj.snd.size.le (reads_cost hε he _) (h.mono fun h => h.2)⟩

end

variable [GenericTheory]

theorem init (h : Score (· ≤ ·) tight ε (jot f x c)) :
    size (f x - c) ≤ ε ^ 5500 :=
  (BigZ.size_fst_le (jot f x c).1).trans h.1

theorem init₀ (h : Score (· ≤ ·) tight ε (jot f x)) :
    size (f x) ≤ ε ^ 5500 := by
  simpa only [sub_zero] using h.init

theorem fst (h : Score (· ≤ ·) tight ε (jot f x c)) (i) :
    size (Bow.pd i f x) ≤ ε ^ 5500 :=
  (BigZ.size_apply_le (jot f x c).1.2 i).trans ((BigZ.size_snd_le _).trans h.1)

theorem snd (h : Score (· ≤ ·) tight ε (jot f x c)) (i j) :
    size (Bow.pd i (Bow.pd j f) x) ≤ topCost tight ε :=
  (BigZ.size_apply_le ((jot f x c).2 i) j).trans ((BigZ.size_apply_le ..).trans h.2)

end Score

theorem small {p} {a b : K} (ha : High p a) (hb : Low p b) (h : 0 < b) : a < b := by
  simpa only [abs_of_pos h] using (le_abs_self a).trans_lt (ha.abs_lt hb)

def ddFee (tight : Bool) (p : ℝ) := if tight then 0.55*p else -0.4*p

/-- Strong form used when first installing the certificate. -/
def Strong (tight : Bool) (p : ℝ) (j : Pad A) : Prop :=
  High (0.55*p) j.1 ∧ High (ddFee tight p) j.2

variable {p : ℝ} {tight : Bool} {j j' : Pad A}

theorem Strong.score [GenericAPI.SizeTheory] (h : Strong tight p j) {ε : K} (hε : 0 < ε)
    (he : ExactPrice (p/10000) ε) : Score (· < ·) tight ε j := by
  have hlo : Low (0.55*p) (ε ^ 5500) :=
    (he.pow _).low.mono (by push_cast; linarith)
  refine ⟨small (high_size.mpr h.1) hlo (pow_pos hε _), ?_⟩
  cases tight
  · exact small (high_size.mpr h.2) ((he.pow 4000).inv.low.mono
      (by change _ ≤ -0.4*p; push_cast; linarith)) (inv_pos.mpr (pow_pos hε _))
  · exact small (high_size.mpr h.2) hlo (pow_pos hε _)

theorem Strong.change (hp : 0 < p) (h : Strong tight p j) (d : High (0.55*p) (j'-j)) :
    Strong tight p j' := by
  rw [← sub_add_cancel j' j]
  refine ⟨d.fst.add h.1, (d.snd.mono ?_).add h.2⟩
  cases tight <;> simp [ddFee]
  linarith

end

end

open Bow ZoomCalc.Cart
open scoped Matrix Matrix.Norms.Elementwise
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast FastAdd

/-!
## The numeric part of the optical test at a point

For each admissible point we make near-flat estimates. At outer
points we improve them. At inner points we check the eikonal
certificate too. Use *strict* bounds to enter through real estimates;
when returning to K we only need the non-strict bounds. On domains
this pattern reverses.
-/

section
open scoped ZoomCalc.ZRead

inductive Mark
  | base | outer | inner

def Mark.tight : Mark → Bool
  | .outer => true
  | _ => false

def rawGrad (f : Space ℝ → ℝ) (U : Space ℝ) : Space ℝ :=
  fun i => SmoothBranching.pd i f U

def rawPole (m : Mount ℝ) (U : Space ℝ) : Space ℝ :=
  let a := √(1-m.b^2)
  let r := √((1000 + U 2)^2 + U 3 ^ 2)
  ![1, -m.b, -a * (1000 + U 2) / r, -a * U 3 / r]

def rawResidual (m : Mount ℝ) (γ : Metric ℝ) (f : Space ℝ → ℝ) (U : Space ℝ) : ℝ :=
  let p := rawPole m U + rawGrad f U
  (-(p ⬝ᵥ ((γ U)⁻¹ *ᵥ p))) / 2

def mink : Square ℝ := Matrix.diagonal fun i => if i.val = 0 then -1 else 1

structure RawCheck (m : Mount ℝ) (ε : ℝ) (i : Mark) (U : Space ℝ) (γ : Metric ℝ)
    (f : Space ℝ → ℝ) : Prop where
  det : (γ U).det ≤ -0.5
  field : RawScore i.tight ε (jotR γ U mink)
  pole : i = .inner → RawScore false ε (jotR (rawGrad f) U)
  error : i = .inner → RawScore true ε (jotR (rawResidual m γ f) U)

variable [Zoom]

open OfScientific in
theorem readsDecimal (n : ℕ) (b : Bool) (d : ℕ) :
    Reads (ofScientific n b d : K) (ofScientific n b d) := by
  have e : K.real (ofScientific n b d) = ofScientific n b d := by
    erw [NNRatCast.toOfScientific_def, map_nnratCast]; rfl
  exact e ▸ Reads.real _

attribute [local zread] readsDecimal

structure Check (R : K → K → Prop) (m : Mount K) (ε : K) (i : Mark)
    (U : Space K) (γ : Metric K) (f : Space K → K) : Prop where
  det : R (γ U).det (-0.5)
  field : Score R i.tight ε (jot γ U (keta 4))
  pole : i = .inner → Score R false ε (jot (Bow.grad f) U)
  error : i = .inner → Score R true ε (jot (m.residual γ f) U)

namespace Check

variable {m : Mount K} {M : Hy (Mount ℝ)}
    {U : Space K} {X : Hy (Space ℝ)}
    {ε : K} {E : Hy ℝ} {i : Mark}
    {γ : Metric K} {G : Hy (Metric ℝ)}
    {f : Space K → K} {F : Hy (Space ℝ → ℝ)}

theorem drawsPole (hm : m.Renders M) (hx : |U 2| ≤ 4) :
    DrawsAt m.pole (rawPole M) U := by
  have hr : 0 < (1000 + U 2)^2 + U 3 ^ 2 := by kbnd [hx]
  have hx' : DrawsAt (fun y => 1000 + y 2) (fun y => 1000 + y 2) U :=
    .add (.const (by zread [])) (.apply .id 2)
  have hy : DrawsAt (fun y => y 3) (fun y => y 3) U := .apply .id 3
  have d := ((hx'.pow 2).add (hy.pow 2)).sqrt hr
  have a : Reads m.speed √(1-M.b^2) := (.sqrt (.sub .one (hm.b.pow 2)))
  refine .pi ?_
  intro i
  fin_cases i
  · exact DrawsAt.const Reads.one
  · exact .const hm.b.neg
  · exact ((DrawsAt.const a.neg).mul hx').div d (K.sqrt_pos.mpr hr).ne'
  · exact ((DrawsAt.const a.neg).mul hy).div d (K.sqrt_pos.mpr hr).ne'

theorem readsMink : Reads (keta 4) mink := by
  intro i j
  change Reads (keta 4 i j) (mink i j)
  simp only [keta, mink, Matrix.diagonal_apply]
  split_ifs <;> zread []

variable [TransferTheory]

theorem drawsGrad (hf : DrawsAt f F U) : DrawsAt (Bow.grad f) (rawGrad F) U :=
  .pi fun i => hf.pd i

theorem drawsResidual (hm : m.Renders M) (hx : |U 2| ≤ 4)
    (hg : DrawsAt γ G U) (hf : DrawsAt f F U) (hn : (γ U).det ≤ -0.5) :
    DrawsAt (m.residual γ f) (rawResidual M G F) U := by
  have p := (drawsPole hm hx).add (drawsGrad hf)
  have v := (hg.matrix_inv (by kbnd [hn])).mulVec p
  exact .div (.neg (.sum fun i _ => (p.apply i).mul (v.apply i))) (.const (by zread [])) (by kbnd [])

omit [TransferTheory] in
private theorem readsCost : Reads (-0.5 : K) (-0.5) := by zread []

theorem back (hm : m.Renders M) (he : Reads ε E) (hε : 0 < ε)
    (hx : Reads U X) (hu : |U 2| ≤ 4)
    (hg : DrawsAt γ G U) (hf : DrawsAt f F U)
    (h : Ev (RawCheck M E i X G F)) : Check (· ≤ ·) m ε i U γ f := by
  have hn := (hg.det.reads hx).le readsCost (h.mono fun h => h.det)
  exact {
    det := hn
    field := Score.back hε he (reads_jot hg hx readsMink) (h.mono fun h => h.field)
    pole := fun hi => Score.back hε he (reads_jot (drawsGrad hf) hx .zero)
      (h.mono fun h => h.pole hi)
    error := fun hi => Score.back hε he (reads_jot (drawsResidual hm hu hg hf hn) hx .zero)
      (h.mono fun h => h.error hi)
  }

theorem out (hm : m.Renders M) (he : Reads ε E) (hε : 0 < ε)
    (hx : Reads U X) (hu : |U 2| ≤ 4)
    (hg : DrawsAt γ G U) (hf : DrawsAt f F U)
    (h : Check (· < ·) m ε i U γ f) : Ev (RawCheck M E i X G F) := by
  have hn := (hg.det.reads hx).ev_lt readsCost h.det
  have hs := h.field.out hε he (reads_jot hg hx readsMink)
  by_cases hi : i = .inner
  · filter_upwards [hn, hs,
      (h.pole hi).out hε he (reads_jot (drawsGrad hf) hx .zero),
      (h.error hi).out hε he (reads_jot (drawsResidual hm hu hg hf h.det.le) hx .zero)]
      with _ hn hs hp he
    exact ⟨hn.le, hs, fun _ => hp, fun _ => he⟩
  · filter_upwards [hn, hs] with _ hn hs
    exact ⟨hn.le, hs, fun h => (hi h).elim, fun h => (hi h).elim⟩

end Check

end

/-!
## The quadratic stress test

At each point of interest, perturb the metric by pulling back a
quadratic, small in coefficients and centered at the point, and
test for validity of the certificate even under these perturbations
through the designated orders of the jet.

We impose the test on a finite box, with the long directions allowed
to range through many periods of the background.
-/

section

structure Plot (A : Type) where
  x : Space A → Space A
  frame : Space A → Square A
  base : Metric A

variable {A : Type}

section
variable [Field A]

def Plot.bump (p : Plot A) (u : Space A) (P : Quad A) (t : A) (v : Space A) : Square A :=
  (p.frame v)ᵀ * P.eval (t, p.x v - p.x u) * p.frame v

def Plot.load (p : Plot A) (u : Space A) (P : Quad A) (v : Space A) : Square A :=
  p.base v + p.bump u P 0 v

/-- Additional domain restriction according to the point test. -/
def Label [LinearOrder A] (R : A → A → Prop) (m : Mount A) (u : Space A) : Mark → Prop
  | .base => True
  | .outer => m.inner = false ∧ R (1.29*m.ℓ) |u 3|
  | .inner => m.inner = true ∧ R |u 2| 3.1 ∧ R |u 3| (0.6*m.ℓ)

end

def merR (x : Space ℝ) := √(x 2 ^ 2 + x 3 ^ 2)

def RawTest (p : Plot ℝ) (m : Mount ℝ) (ε box budget : ℝ) (f : Space ℝ → ℝ) :=
  ∀ i u P, ‖u‖ ≤ box → ‖P‖ ≤ budget → merR u ≤ 3.52 → Label (· ≤ ·) m u i →
    RawCheck m ε i u (p.load u P) f

variable [Zoom]

def Test (R S : K → K → Prop) (p : Plot K) (m : Mount K) (ε box budget : K)
    (f : Space K → K) :=
  ∀ i u P, R (size u) box → R (size P) budget → R (mer u) 3.52 → Label R m u i →
    Check S m ε i u (p.load u P) f

abbrev Install := Test (· ≤ ·) (· < ·)
abbrev Passed := Test (· < ·) (· ≤ ·)

structure Plot.Draws (p : Plot K) (P : Hy (Plot ℝ)) (u : Space K) : Prop where
  x : DrawsAt p.x P.x u
  frame : DrawsAt p.frame P.frame u
  base : DrawsAt p.base P.base u

variable {p : Plot K} {q : Hy (Plot ℝ)} {m : Mount K} {n : Hy (Mount ℝ)}
  {u : Space K} {v : Hy (Space ℝ)} {P : Quad K} {Q : Hy (Quad ℝ)}
  {f : Space K → K} {F : Hy (Space ℝ → ℝ)} {i : Mark}
  {ε r b : K} {e s c : Hy ℝ}

theorem readsMer (h : Reads u v) : Reads (mer u) (merR v) :=
  .sqrt (.add ((h.apply 2).pow _) ((h.apply 3).pow _))

theorem Plot.Draws.load (h : p.Draws q u) (hu : Reads u v) (hp : Reads P Q) :
    DrawsAt (p.load u P) (q.load v Q) u := by
  refine h.base.add ((h.frame.transpose.matrix_mul ?_).matrix_mul h.frame)
  exact (Quad.draws hp _).comp (.pair .zero (h.x.sub (.const (h.x.reads hu))))

theorem Label.out (hm : m.Renders n) (hu : Reads u v) (h : Label (· < ·) m u i) :
    Ev (Label (· ≤ ·) n v i) := by
  cases i with
  | base => exact .of_forall trivial
  | outer =>
    filter_upwards [hm.inner, ((readsDecimal ..).mul hm.ℓ).ev_lt (hu.apply 3).abs h.2]
      with _ e k
    exact ⟨e.trans h.1, k.le⟩
  | inner =>
    filter_upwards [hm.inner, (hu.apply 2).abs.ev_lt (readsDecimal ..) h.2.1,
      (hu.apply 3).abs.ev_lt ((readsDecimal ..).mul hm.ℓ) h.2.2] with _ e k l
    exact ⟨e.trans h.1, k.le, l.le⟩

theorem Label.back (hm : m.Renders n) (hu : Reads u v) (h : Ev (Label (· ≤ ·) n v i)) :
    Label (· ≤ ·) m u i := by
  cases i with
  | base => trivial
  | outer =>
    obtain ⟨_, e, k, -⟩ := (hm.inner.and h).exists
    exact ⟨e.symm.trans k, ((readsDecimal ..).mul hm.ℓ).le (hu.apply 3).abs (h.mono fun h => h.2)⟩
  | inner =>
    obtain ⟨_, e, k, -⟩ := (hm.inner.and h).exists
    exact ⟨e.symm.trans k, (hu.apply 2).abs.le (readsDecimal ..) (h.mono fun h => h.2.1),
      (hu.apply 3).abs.le ((readsDecimal ..).mul hm.ℓ) (h.mono fun h => h.2.2)⟩

theorem merSq (u) : mer u ^ 2 = u 2 ^ 2 + u 3 ^ 2 := K.sq_sqrt (by kbnd [])

theorem mer_nn (u) : 0 ≤ mer u := K.sqrt_nonneg _

theorem xMer (u) : |u 2| ≤ mer u := abs_le.mpr <| abs_le_of_sq_le_sq' (by
  rw [merSq]; karith [sq_nonneg (u 3)]) (mer_nn u)

theorem yMer (u) : |u 3| ≤ mer u := abs_le.mpr <| abs_le_of_sq_le_sq' (by
  rw [merSq]; karith [sq_nonneg (u 2)]) (mer_nn u)

theorem modBox {R : Type} [NormedAddCommGroup R] {y : Hy R}
    (hr : Reads r s) (hy : Ev (‖y‖ ≤ s)) : Moderate ‖y‖ := by
  unfold Moderate
  exact .trans (.of_le (.of_forall (norm_nonneg _)) hy) hr.moderate

/-- Data matching needed when testing with real samples. -/
structure Matches (p : Plot K) (q : Hy (Plot ℝ)) (m : Mount K) (n : Hy (Mount ℝ))
    (ε r b : K) (e s c : Hy ℝ) : Prop where
  plot {u : Space K} : mer u ≤ 3.52 → p.Draws q u
  mount : m.Renders n
  eps : Reads ε e
  pos : 0 < ε
  box : Reads r s
  budget : Reads b c

theorem Matches.pass [TransferTheory] (t : Matches p q m n ε r b e s c)
    (hf : ∀ u, DrawsAt f F u) (h : Ev (RawTest q n e s c F)) :
    Passed p m ε r b f := by
  intro i u P hu hP hg hl
  have hx := Reads.rep u
  have hp := Reads.rep P
  refine Check.back t.mount t.eps t.pos hx (by kbnd [xMer u, hg])
    ((t.plot hg.le).load hx hp) (hf u) ?_
  filter_upwards [h, hx.size.ev_lt t.box hu, hp.size.ev_lt t.budget hP,
    (readsMer hx).ev_lt (readsDecimal ..) hg, hl.out t.mount hx] with _ h hu hP hg hl
  exact h _ _ _ hu.le hP.le hg.le hl

omit [Zoom] in
private theorem allMark {L : Hy (Mark → Prop)} (h : ∀ i, Ev (L i)) : Ev (∀ i, L i) := by
  filter_upwards [h .base, h .outer, h .inner] with _ a b c i
  cases i <;> assumption

theorem Matches.submit [TransferTheory] (t : Matches p q m n ε r b e s c)
    (hf : ∀ u, DrawsAt f F u) (h : Install p m ε r b f) :
    Ev (RawTest q n e s c F) := by
  refine allMark fun i => ev_forall.mpr fun v => ev_forall.mpr fun Q =>
    ev_imp.mpr fun hv => ev_imp.mpr fun hQ => ev_imp.mpr fun hg => ev_imp.mpr fun hl => ?_
  obtain ⟨u, hu⟩ := (modBox t.box hv).exists_norm_value (A := Space K)
  obtain ⟨P, hp⟩ := (modBox t.budget hQ).exists_norm_value (A := Quad K)
  have hg : mer u ≤ 3.52 := (readsMer hu).le (readsDecimal ..) hg
  exact Check.out t.mount t.eps t.pos hu (by kbnd [xMer u, hg]) ((t.plot hg).load hu hp)
    (hf u) (h i u P (hu.size.le t.box hv) (hp.size.le t.budget hQ) hg (Label.back t.mount hu hl))

end

/-!
## Residual arithmetic for contact and perturbations

Nondegeneracy, prices and analyticity of the elementary formulas.
Hamiltonian composition is analytic on a width-zero disc around the
Minkowski metric with covector of Price 0. During installation we use
this by first shrinking discs if necessary to map into such a disc.
When merely substituting via contact, analyticity of the germ suffices.
-/

section

variable [Zoom]

def shell (z : Square K × Space K) : K := -(z.2 ⬝ᵥ (z.1⁻¹ *ᵥ z.2)) / 2

def staff (m : Mount K) (f : Space K → K) (u : Space K) :=
  m.pole u + Bow.grad f u

theorem minkPrice : Price 0 (keta 4) := by
  intro i j
  change Price 0 (keta 4 i j)
  simp only [keta, Matrix.diagonal_apply]
  split_ifs
  · exact .neg .one
  · exact .one
  · exact .zero

theorem minkDet : (keta 4).det = -1 := by
  rw [keta, Matrix.det_diagonal]
  simp

theorem minkUnit : Low 0 (keta 4).det := by
  rw [minkDet]
  exact ExactPrice.one.low.of_abs_le (by kbnd [])

variable [ArcTheory]

theorem fairShell {z} (hz : Price 0 z) (hn : Low 0 z.1.det) : FairZ 0 z shell := by
  have i := FairZ.id (p := 0) le_rfl (hz.mono (by simp))
  exact ((i.snd.dot ((i.fst.matrix_inv hn).mulVec i.snd)).neg.div
    (.const₀ (.ofNat _)) (ExactPrice.one.low.of_abs_le (by kbnd []))).mono (by simp)

theorem holShell {z} (hn : z.1.det ≠ 0) : HolAt shell z :=
  .div (.neg (.dotZ (.snd .id) (.mulVecZ (.matrix_invZ (.fst .id) hn) (.snd .id))))
    (.const _) (by kbnd [])

theorem detMargin {a} (ha : a ∈ disc 0 (keta 4)) : a.det < -0.5 := by
  have i := FairZ.id (p := 0) le_rfl (minkPrice.mono (by simp))
  have h := (i.det.mono (q := 0) (by simp)).high_sub ha (mem_disc.mp ha)
  rw [minkDet, mul_zero, sub_zero] at h
  have k := (Price.ofNat (A := K) 2).mul_high h
  have t := k.abs_lt (ExactPrice.one.low.mono (by simp))
  rw [abs_one] at t
  have e : 2 * (a.det - -1) < 1 := (abs_lt.mp t).2
  karith [e]

variable [ElemTheory]
variable {u : Space K} {m : Mount K}

omit [ElemTheory] [ArcTheory] in
private theorem fairRead {i} (h : Price 0 (u i)) : FairZ 0 u (fun y => y i) := by
  refine ⟨le_rfl, .apply .id i, ?_⟩
  intro y hy
  rw [neg_zero, ← sub_add_cancel (y i) (u i)]
  exact ((mem_disc.mp hy).price.apply i).add h

theorem fairPole (hu : mer u ≤ 4) (hb : |m.b| ≤ 1) : FairZ 0 u m.pole := by
  have hx := (xMer u).trans hu
  have hy := (yMer u).trans hu
  have x : FairZ 0 u (fun y => 1000 + y 2) :=
    .add (.const₀ (.ofNat _)) (fairRead ((Price.ofNat 4).of_abs_le
      (hx.trans (le_abs_self _))))
  have y := fairRead ((Price.ofNat 4).of_abs_le (hy.trans (le_abs_self _)))
  let a : Space K → K := fun y => (1000 + y 2)^2 + y 3^2
  have a₀ : FairZ 0 u a := ((x.pow 2).add (y.pow 2)).mono (by simp)
  have ha : Low 0 (a u) := ExactPrice.one.low.of_abs_le (by unfold a; kbnd [hx, hy])
  have hr : Low 0 (a u).sqrt := ExactPrice.one.low.of_abs_le (by unfold a; kbnd [hx, hy])
  have v : FairZ 0 u (fun _ => -m.speed) := .const₀
    ((Price.ofNat 2).of_abs_le (by change _ ≤ |(2 : K)|; unfold Mount.speed; kbnd [hb]))
  refine .pi le_rfl fun i => ?_
  fin_cases i
  · exact .one
  · change FairZ _ _ (fun _ => -m.b)
    exact .const₀ (.neg (.of_abs_le .one (by kbnd [hb])))
  · exact (((v.mul x).div (a₀.sqrt ha) hr).mono (by simp))
  · exact (((v.mul y).div (a₀.sqrt ha) hr).mono (by simp))

variable {f : Space K → K}

theorem holAtStaff (hu : mer u ≤ 4) (hb : |m.b| ≤ 1) (hf : HolAt f u) :
    HolAt (staff m f) u :=
  (fairPole hu hb).holAt.add (holAt_pi_iff.mpr fun _ => hf.holAt_difZ_const _)

theorem fairStaff (hu : mer u ≤ 4) (hb : |m.b| ≤ 1) {w} (hw : 0 ≤ w) (hf : FairZ w u f) :
    FairZ (2*w) u (staff m f) :=
  ((fairPole hu hb).mono (by karith [hw])).add
    (.pi (by karith [hw]) fun i => hf.dif (price_unit i))

theorem Check.substitute {ε i} {γ g : Metric K}
    (h : Check (· ≤ ·) m ε i u g f) (t : Touch γ g u)
    (hu : mer u ≤ 4) (hb : |m.b| ≤ 1) (hf : HolAt f u) :
    Check (· ≤ ·) m ε i u γ f := by
  have tr : Touch (m.residual γ f) (m.residual g f) u :=
    (t.pair (.same (holAtStaff hu hb hf))).post
      (holShell (show (g u).det ≠ 0 by kbnd [h.det]))
  exact {
    det := by rw [t.val]; exact h.det
    field := by rw [t.jot_eq]; exact h.field
    pole := h.pole
    error := by intro hi; rw [tr.jot_eq]; exact h.error hi
  }

end

/-!
## Verifying the quadratic stress test at installation

Margins are abundant in this direction: at the base zoom
the metric perturbation comes at a much smaller price-scale than
the losses in evaluating through order two, including in the
Hamiltonian residual evaluated on corridors. Thus for installation
we need only an analytic certificate in Price language at the base
metric.
-/

section

variable [Zoom] {p : Plot K} {u : Space K} {P : Quad K}

structure Plot.Stage (p : Plot K) (u : Space K) : Prop where
  x : FairZ 0 u (fun v => p.x v - p.x u)
  frame : FairZ 0 u p.frame

namespace Plot.Stage
variable (h : p.Stage u)
include h

theorem holBump {A : Type} [Arcs A] {S : Set A}
    {t : A → K} {v : A → Space K}
    (ht : Hol t S) (hv : Hol v S) (hv' : Set.MapsTo v S (disc 0 u)) :
    Hol (fun z => p.bump u P (t z) (v z)) S := by
  have hf := h.frame.hol.comp hv hv'
  exact (hf.transposeZ.matMulZ ((P.hol (s := Set.univ)).comp
    (ht.pair (h.x.hol.comp hv hv')) (fun _ _ => trivial))).matMulZ hf

theorem priceBump {a : ℝ} (hp : Price a P)
    {t v} (ht : Price 0 t) (hv : v ∈ disc 0 u) :
    Price a (p.bump u P t v) := by
  have hf := h.frame.bound v hv
  have hx := h.x.bound v hv
  rw [neg_zero] at hf hx
  exact ((hf.transposeZ.mul (Quad.price hp (ht.pair hx))).mul hf).mono (by simp)

end Plot.Stage

/-- Analytic snapshot before adding the quadratic perturbation. -/
structure Witness (w l : ℝ) (m : Mount K) (i : Mark) (u : Space K)
    (γ : Metric K) (f : Space K → K) : Prop where
  wide : FairZ w u γ
  field : Strong i.tight l (jot γ u (keta 4))
  wideGauge : i = .inner → FairZ w u f
  pole : i = .inner → Strong false l (jot (Bow.grad f) u)
  error : i = .inner → Strong true l (jot (m.residual γ f) u)

variable {w l : ℝ} {m : Mount K} {i : Mark}
  {f : Space K → K} {γ : Metric K} {ε : K}

private theorem near {γ} {tight} (hl : 0 < l)
    (h : Strong tight l (jot γ u (keta 4))) :
    γ u ∈ disc 0 (keta 4) :=
  mem_disc.mpr (h.1.fst.mono (by karith [hl]))

variable [ArcTheory]

theorem Witness.check [GenericAPI.SizeTheory] (hl : 0 < l) (hε : 0 < ε)
    (he : ExactPrice (l/10000) ε) (h : Witness w l m i u γ f) :
    Check (· < ·) m ε i u γ f where
  det := detMargin (near hl h.field)
  field := h.field.score hε he
  pole e := (h.pole e).score hε he
  error e := (h.error e).score hε he

variable [ElemTheory]

theorem Witness.change (hl : 0 < l) (hu : mer u ≤ 4) (hb : |m.b| ≤ 1)
    (h : Witness w l m i u γ f) {γ'} {a} (ha : 8*w + 0.55*l < a)
    (hg : FairZ w u γ') (hd : ∀ v ∈ disc w u, Price a (γ' v - γ v)) :
    Witness w l m i u γ' f := by
  have hw := h.wide.nonneg
  have he := h.field.change hl
    ((price_jot_sub hw hg.hol h.wide.hol hd (keta 4)).high (by karith [hw, ha]))
  refine ⟨hg, he, h.wideGauge, h.pole, fun hi => (h.error hi).change hl ?_⟩
  -- Compare the residuals by analytic composition with the same
  -- corrected pole. The staff too is Price 0 at the center.
  have hs := fairStaff hu hb hw (h.wideGauge hi)
  have hp : Price 0 (staff m f u) := by
    have hd₀ : High (0.55*l) (Bow.grad f u - 0) := (h.pole hi).1.fst
    rw [sub_zero] at hd₀
    exact ((fairPole hu hb).price.mono (by simp)).add (hd₀.price.mono (by karith [hl]))
  let input (g : Metric K) (v) := (g v, staff m f v)
  have so := fairShell (minkPrice.pair hp) minkUnit
  have maps {g : Metric K} (hwg : FairZ w u g) (hn : g u ∈ disc 0 (keta 4)) :
      Set.MapsTo (input g) (disc (4*w) u) (disc 0 (keta 4, staff m f u)) := by
    rw [show 4*w = 2*(2*w)+0 by karith]
    refine Set.MapsTo.mono_right ?_ (disc_subset (y := input g u) ?_)
    · exact ((hwg.mono (by karith [hw])).pair hs).mapsTo (by karith [hw])
    · exact mem_disc.mpr ((mem_disc.mp hn).pair (mem_disc.mp mem_disc_self))
  have hol {g : Metric K} (hwg : FairZ w u g) (hn : g u ∈ disc 0 (keta 4)) :
      Hol (m.residual g f) (disc (4*w) u) :=
    so.hol.comp (f := input g) (.pair (hwg.mono (by karith [hw])).hol (hs.mono (by karith [hw])).hol)
      (maps hwg hn)
  have hn := near hl h.field
  have hn' := near hl he
  refine (price_jot_sub (p := a) (by karith [hw]) (hol hg hn') (hol h.wide hn) ?_ _).high
    (by karith [ha])
  intro v hv
  have k : Price a (input γ' v - input γ v) :=
    (hd v (disc_anti (by karith [hw]) hv)).pair (by rw [sub_self]; exact .zero)
  change Price _ (shell (input γ' v) - shell (input γ v))
  exact (so.hol.price_sub_disc so.bound (maps hg hn' hv) (maps h.wide hn hv) k).mono (by karith)

theorem install [GenericAPI.SizeTheory] {a : ℝ} {box budget : K}
    (hl : 0 < l) (ha : 8*w + 0.55*l < a)
    (hε : 0 < ε) (he : ExactPrice (l/10000) ε)
    (hb : |m.b| ≤ 1) (hbgt : Price a budget)
    (stage : ∀ u, mer u ≤ 3.52 → p.Stage u)
    (h : ∀ i u, mer u ≤ 3.52 → Label (· ≤ ·) m u i → Witness w l m i u p.base f) :
    Install p m ε box budget f := by
  intro i u P _ hp hu hi
  have g := h i u hu hi
  have s := stage u hu
  have hp := price_size.mp (hbgt.of_le (size_nonneg _) hp)
  have hw := g.wide.nonneg
  have hd v (hv : v ∈ disc w u) := s.priceBump hp Price.zero (disc_anti hw hv)
  refine Witness.check hl hε he (g.change hl (by kbnd [hu]) hb ha ?_ ?_)
  · exact g.wide.add ⟨hw, s.holBump (.const _) .id (fun _ hv => disc_anti hw hv),
      fun v hv => (hd v hv).mono (by karith [hw, hl, ha])⟩
  · intro v hv
    rw [Plot.load, add_sub_cancel_left]
    exact hd v hv

end

/-!
## Period reduction and use of the certificate

In testing we use a long but finite raw window in time and azimuth.
For actual use we can ask for the estimates anywhere. Bring one
corridor at a time to that window. Holonomy for the gauge itself
is not needed; nor is holonomy for the new metric. It is the
background with *local stresses* that admits reduction to the
window. Then contact transfers all claims.
-/

section

variable [Zoom] {p : Plot K} {m : Mount K} {u : Space K}
    {ε box budget : K} {i : Mark} {P : Quad K} {f : Space K → K}

/-- Region enclosing one corridor. -/
def Box (t z : K) (u : Space K) : Prop :=
  |u 0 - t| ≤ 20 ∧ |u 1 - z| ≤ 20 ∧ mer u ≤ 3.5

/-- Period reduction. -/
def Covered (p : Plot K) (box : K) : Prop :=
  ∀ t z, ∃ d : Space K,
    d 2 = 0 ∧ d 3 = 0 ∧
    (∀ u, Box t z u → size (u+d) < box) ∧
    (∀ u, p.base (u+d) = p.base u) ∧
    (∀ u, p.frame (u+d) = p.frame u) ∧
    ∃ s, ∀ u, p.x (u+d) = p.x u + s

theorem Check.pull {γ g : Metric K} {d : Space K}
    (h : Check (· ≤ ·) m ε i (u+d) g f) (e : ∀ v, γ v = g (v+d))
    (h₂ : d 2 = 0) (h₃ : d 3 = 0) :
    Check (· ≤ ·) m ε i u γ (fun v => f (v+d)) := by
  have e' v : Bow.grad (fun v => f (v+d)) v = Bow.grad f (v+d) :=
    funext fun i => pd_translate (w := d) (fun _ => rfl) i v
  have e'' v : m.residual γ (fun v => f (v+d)) v = m.residual g f (v+d) := by
    have ep : m.pole (v+d) = m.pole v := by
      simp only [Mount.pole, Pi.add_apply, h₂, h₃, add_zero]
    unfold Mount.residual ham
    rw [e', e, ep]
  exact {
    det := by rw [e]; exact h.det
    field := by rw [jot_translate e]; exact h.field
    pole := by rw [jot_translate e']; exact h.pole
    error := by rw [jot_translate e'']; exact h.error
  }

/-- Contact condition. -/
def Stress (p : Plot K) (budget : K) (γ : Metric K) : Prop :=
  ∀ u, mer u ≤ 3.5 → ∃ P, size P < budget ∧ Touch γ (p.load u P) u

/-- Usable certificate for a plot, at target width w. -/
structure Approval (p : Plot K) (m : Mount K) (ε budget : K) (w : ℝ) : Prop where
  ready : m.Ready w ε
  cert : ∃ box, Covered p box ∧ ∃ f, UniformZ w f ∧ Passed p m ε box budget f

namespace Approval

variable [ArcTheory] [ElemTheory] {γ : Metric K} {w : ℝ}
variable (h : Approval p m ε budget w) (hs : Stress p budget γ)
include h hs

theorem overBox (t z) : ∃ f, UniformZ w f ∧
    ∀ u, Box t z u → ∀ i, Label (· < ·) m u i → Check (· ≤ ·) m ε i u γ f := by
  obtain ⟨box, hc, f, hf, hk⟩ := h.cert
  obtain ⟨d, h₂, h₃, hd, g, F, s, a⟩ := hc t z
  have W : UniformZ w (fun v => f (v+d)) := by
    refine ⟨hf.lifts.comp (.add .id (.const d)) (fun _ _ => trivial), fun v =>
      (hf.hol (v+d)).comp (.add .id (.const d)) ?_⟩
    intro y hy
    rw [mem_disc, add_sub_add_right_eq_sub]
    exact mem_disc.mp hy
  refine ⟨_, W, fun u hu i hi => ?_⟩
  have um := hu.2.2
  obtain ⟨P, hP, k⟩ := hs u um
  have dm : mer (u+d) = mer u := by simp only [mer, Pi.add_apply, h₂, h₃, add_zero]
  have hi' : Label (· < ·) m (u+d) i := by
    cases i <;> simp only [Label, Pi.add_apply, h₂, h₃, add_zero] <;> exact hi
  have e v : p.load u P v = p.load (u+d) P (v+d) := by
    unfold Plot.load Plot.bump
    rw [g, F, a, a, add_sub_add_right_eq_sub]
  exact ((hk i (u+d) P (hd u hu) hP (by kbnd [um, dm]) hi').pull e h₂ h₃).substitute
    k (by kbnd [um]) (by kbnd [h.ready.b]) ⟨w, W.hol u⟩

theorem field (hu : mer u ≤ 3.5) (i) (hi : Label (· < ·) m u i) :
    Score (· ≤ ·) i.tight ε (jot γ u (keta 4)) := by
  obtain ⟨_, _, k⟩ := h.overBox hs (u 0) (u 1)
  exact (k u ⟨by rw [sub_self]; kbnd [], by rw [sub_self]; kbnd [], hu⟩ i hi).field

variable [GenericTheory]

theorem gauge (hm : m.inner = true) (t z) :
    ∃ f, Gauge w ε m γ (m.corridor t z) f := by
  have lp := h.ready.pos.trans_le h.ready.small
  obtain ⟨f, hf, k⟩ := h.overBox hs t z
  have g (u) (hu : u ∈ m.corridor t z) := k u
    (show Box t z u from ⟨hu.1, hu.2.1, by unfold mer; kbnd [lp, h.ready.radius, hu.2.2]⟩) .inner
    ⟨hm, by kbnd [hu.2.2.1], by karith [hu.2.2.2, lp]⟩
  exact ⟨f, {
    lifts := hf.lifts.mono (Set.subset_univ _)
    hol := fun _ => hf.hol _
    shift := fun hu => ((g _ hu).pole rfl).init₀
    deriv := fun hu => ((g _ hu).pole rfl).fst
    second := fun hu => ((g _ hu).pole rfl).snd
    error := fun hu => by rw [← size_k]; exact ((g _ hu).error rfl).init₀
    error_deriv := fun hu i => by rw [← size_k]; exact ((g _ hu).error rfl).fst i
    error_second := fun hu i j => by rw [← size_k]; exact ((g _ hu).error rfl).snd i j
  }⟩

theorem slice : WarmSlice w ε m γ where
  metric hu := (h.field hs hu .base trivial).init
  deriv hu := (h.field hs hu .base trivial).fst
  second hu := (h.field hs hu .base trivial).snd
  outer ho hu hy := (h.field hs hu .outer ⟨ho, by karith [hy, h.ready.pos, h.ready.small]⟩).snd
  inner := h.gauge hs

end Approval

end

/-!
## From drift to contact

Taylor develop the perturbation in cartesian coordinates (and the
spectator), then pull to the belt. Contact is joint even though the
quadratic certificate only looks at spatial geometry. We use the joint
contact to control spectator rates and mixed derivatives.
-/

section

variable [Zoom]

abbrev Spect := Fin 3 → K
abbrev Joint := Spect × Space K

def static (f : Metric K) (z : Joint) := f z.2

def bump (p : Plot K) (z : Joint) (P : Quad K) (y : Joint) :=
  p.bump z.2 P (y.1 2 - z.1 2) y.2

variable {γ : Spect → Metric K} {p : Plot K} {budget : K}
    {v : Spect} {u : Space K} {P : Quad K}

private theorem fairBump (s : p.Stage u) (hp : Price 0 P) (v) :
    FairZ 0 (v, u) (bump p (v, u) P) :=
  ⟨le_rfl,
    s.holBump (.sub (.apply (.fst .id) 2) (.const _)) (.snd .id)
      (fun _ hy => mem_disc.mpr (mem_disc.mp hy).snd),
    fun _ hy => (s.priceBump hp ((mem_disc.mp hy).fst.price.apply 2)
      (mem_disc.mpr (mem_disc.mp hy).snd)).mono (by simp)⟩

private theorem partV (f : Joint → Square K) (v u h) :
    difZ (fun y => f (y, u)) v h = difZ f (v, u) (h, 0) :=
  difZ_congr_line (.of_forall fun t => by
    change _ = f (v + t • h, u + t • (0 : Space K))
    rw [smul_zero, add_zero])

private theorem mixed (f : Joint → Square K) (i v u h) :
    difZ (fun y => Bow.pd i (fun x => f (y, x)) u) v h =
      iterZ 2 f (v, u) ![(h, 0), (0, Pi.single i 1)] := by
  have e y : Bow.pd i (fun x => f (y, x)) u = difZ f (y, u) (0, Pi.single i 1) :=
    difZ_congr_line (.of_forall fun t => by
      change _ = f (y + t • (0 : Spect), u + t • Pi.single i 1)
      rw [smul_zero, add_zero])
  simp only [e, iterZ_succ, iterZ_zero]
  exact partV (fun z => difZ f z (0, Pi.single i 1)) _ _ _

/-- A joint stress with controlled coefficients. -/
structure Strain (γ : Spect → Metric K) (p : Plot K) (budget : K)
    (v : Spect) (u : Space K) (P : Quad K) : Prop where
  near : p.Stage u
  base : HolAt p.base u
  size : Cart.size P < budget
  price : Price 0 P
  touch : Touch (Function.uncurry γ) (fun y => static p.base y + bump p (v, u) P y) (v, u)

variable [ArcTheory]

namespace Strain
variable (s : Strain γ p budget v u P)
include s

private theorem static_base : HolAt (static p.base) (v, u) :=
  s.base.comp (f := Prod.snd) (x := (v, u)) (.snd .id)

theorem rate (h) (hh : Price 0 h) :
    Price 0 (difZ (fun y => γ y u) v h) := by
  change Price _ (difZ (fun y => Function.uncurry γ (y, u)) v h)
  have hf := fairBump s.near s.price v
  have z : difZ (static p.base) (v, u) (h, 0) = 0 :=
    (partV (static p.base) ..).symm.trans (difZ_const (p.base u) v h)
  rw [partV, s.touch.dif, s.static_base.difZ_add hf.holAt, z, zero_add]
  exact (hf.price_difZ (hh.pair .zero)).mono (by karith)

theorem mixed_rate (i h) (hh : Price 0 h) :
    Price 0 (difZ (fun y => Bow.pd i (γ y) u) v h) := by
  have hf := fairBump s.near s.price v
  change Price _ (difZ (fun y => Bow.pd i (fun x => Function.uncurry γ (y, x)) u) v h)
  rw [mixed, s.touch.iter le_rfl, s.static_base.iterZ_add hf.holAt, ← mixed (static p.base)]
  rw [show (fun y => Bow.pd i (fun x => static p.base (y, x)) u) =
    (fun _ => Bow.pd i p.base u) by rfl, difZ_const, zero_add]
  refine (hf.hol.price_iterZ_disc' hf.bound mem_disc_self 2 (q := 0) ?_).mono (by simp)
  intro j
  fin_cases j
  · exact hh.pair .zero
  · exact Price.zero.pair (price_unit i)

theorem slice : Touch (γ v) (p.load u P) u := by
  have t := s.touch.pre (i := fun x => (v, x)) (.pair (.const v) .id)
  simp only [bump, sub_self] at t
  exact t

end Strain

theorem Approval.bounds [GenericTheory] [ElemTheory] {m : Mount K} {ε w}
    (h : Approval p m ε budget w)
    (g : ∀ v u, mer u ≤ 3.5 → ∃ P, Strain γ p budget v u P) :
    WarmBounds w ε m γ where
  ready := h.ready
  slice v := h.slice fun u hu =>
    let ⟨P, s⟩ := g v u hu
    ⟨P, s.size, s.slice⟩
  rate hu v h := let ⟨_, s⟩ := g v _ hu; s.rate h
  rate_deriv hu i v h := let ⟨_, s⟩ := g v _ hu; s.mixed_rate i h

variable {g : K → Metric K} {venue : Metric K} {err : K}

open Filter

/-- State the pullback as a germ to allow use of chart formulas valid only locally. -/
theorem strain_of_drift [GenericAPI.SizeTheory]
    (hb : Price 0 budget) (hn : 0 ≤ err) (he : err < budget)
    (hd : Drift venue g err)
    (hx : HolAt (Function.uncurry g) (v 2, p.x u)) (hv : HolAt venue (p.x u))
    (s : p.Stage u)
    (hf : ∀ᶠ y in nhdsZ u, p.base y = (p.frame y)ᵀ * venue (p.x y) * p.frame y)
    (hg : ∀ᶠ y in nhdsZ u, ∀ v, γ v y = (p.frame y)ᵀ * g (v 2) (p.x y) * p.frame y) :
    ∃ P, Strain γ p budget v u P := by
  let d (z : Sample K) := g z.1 z.2 - venue z.2
  let read (z : Joint) := (z.1 2, p.x z.2)
  let P := Quad.fromJet d (read (v, u))
  have hs : size P < budget :=
    lt_of_le_of_lt (Quad.size_fromJet hn (fun n h => hd n (by omega) _)) he
  have x : HolAt p.x u := by
    simpa only [sub_add_cancel] using s.x.holAt.add (.const (p.x u))
  have k := s.frame.holAt
  have b : HolAt p.base u :=
    ((k.transposeZ.matMulZ (hv.comp x)).matMulZ k).congr (hf.mono fun _ h => h.symm)
  refine ⟨P, s, b, hs, price_size.mp (hb.of_le (size_nonneg _) hs.le), ?_⟩
  have ij : HolAt (fun z => z) (v, u) := .id
  have i := ij.snd
  have hr : HolAt read (v, u) := ((ij.fst.apply 2).pair (x.comp (f := Prod.snd) (x := (v, u)) i) :)
  have td : HolAt d (read (v, u)) := (hx.sub (hv.comp (f := Prod.snd) (x := (v 2, p.x u)) (.snd .id)) :)
  have t := (Touch.same (k.comp (f := Prod.snd) (x := (v, u)) i)).pair ((Quad.touch td).pre (i := read) hr)
  have hk (z : Square K × Square K) : HolAt (fun y => y.1ᵀ * y.2 * y.1) z := by
    have hz : HolAt (fun y => y) z := .id
    exact (hz.fst.transposeZ.matMulZ hz.snd).matMulZ hz.fst
  have t' := t.post (hk _)
  have t'' := (Touch.same (b.comp (f := Prod.snd) (x := (v, u)) i)).add t'
  refine t''.congr ?_ (.of_forall fun _ => rfl)
  have hz := i.contAtZ.tendsto
  filter_upwards [hz.eventually hf, hz.eventually hg] with y e h
  dsimp only [d, read, Function.uncurry]
  rw [e, h, Matrix.mul_sub, Matrix.sub_mul, add_sub_cancel]

end

/-!
## Caching the optical certificate

We cache through a short condition on the world: existence of an
optical correction (filtered, with bounded source) passing the real
stress test. In the late regime the price of the filter scale may
be zero. No claim of further faithful reconstruction by filtering
is needed then. The already filtered output has uniform rate and
this suffices.
-/

section

abbrev Seed := Space ℝ → ℝ

def store (s : ℝ) (f : Seed) : Seed := filterRaw s⁻¹ (fun _ => s) f

def Clear (f : Seed) : Prop := Continuous f ∧ ∀ x, |f x| ≤ 1

def Cache (q : Plot ℝ) (n : Mount ℝ) (e r b s : ℝ) : Prop :=
  ∃ f, Clear f ∧ RawTest q n e r b (store s f)

variable [Zoom]

variable [TransferTheory] [FilterTheory] {s : Hy ℝ} {scale : K} {w l : ℝ}

private theorem saved {F : Hy Seed}
    (hs : Reads scale s) (hp : 0 < scale) (hl : Low w scale)
    (hc : Ev (Clear F)) :
    RateZ (store s F) (Set.univ : Set (Space K)) 0 w := by
  refine BoxRateZ.rate (r := fun _ => w) (filterRaw_boxRate
    (hs.inv hp.ne').moderate ((hs.ev_pos hp).mono fun h _ => h)
    (hc.mono fun h => h.1) (fun _ => hs.low_iff.mp hl) ?_) (fun _ => le_rfl)
  intro _ _ _ _ _ _
  exact .of_le (.of_forall (norm_nonneg _)) (hc.mono fun h => by rw [stepR_zero]; exact h.2 _)

variable {p : Plot K} {q : Hy (Plot ℝ)} {m : Mount K} {n : Hy (Mount ℝ)}
  {f : Space K → K} {ε r b : K} {e t c : Hy ℝ}

theorem approve (hs : Reads scale s) (hp : 0 < scale) (hl : Low w scale)
    (mt : Matches p q m n ε r b e t c)
    (hr : m.Ready w ε) (hk : Covered p r) (h : Ev (Cache q n e t c s)) :
    Approval p m ε b w := by
  obtain ⟨F, hF⟩ := ev_exists.mp h
  have d := saved hs hp hl (hF.mono fun h => h.1)
  refine ⟨hr, r, hk, shadowZ _ _ (store s F), ⟨d.tame.lifts_shadowZ,
    fun _ => (d.mono (Set.subset_univ _)).hol_shadowZ⟩, ?_⟩
  exact mt.pass (fun _ => ⟨_, .univ, d.tame.models_shadowZ, d.tame⟩) (hF.mono fun h => h.2)

omit [TransferTheory] in
private theorem clear (hf : UniformZ w f) (hb : ∀ x, |f x| ≤ 1) :
    ∃ F : Hy Seed, Ev (Clear F) ∧ Models f F := by
  obtain ⟨F, hF, hc⟩ := hf.lifts.exists_continuous
  refine ⟨(fun x => min (max (F x) (-1)) 1), hc.mono fun h => ?_, ?_⟩
  · exact ⟨(h.1.max continuous_const).min continuous_const, fun _ =>
      abs_le.mpr ⟨le_min (le_max_right ..) (by norm_num), min_le_right ..⟩⟩
  intro x h y hy
  have g := ((hF h hy).max Reads.one.neg).min Reads.one
  rwa [max_eq_left (abs_le.mp (hb x)).1, min_eq_left (abs_le.mp (hb x)).2] at g

theorem save (hs : Reads scale s) (hp : 0 < scale) (hscale : ExactPrice l scale)
    (hl : max w 0 < l) (mt : Matches p q m n ε r b e t c)
    (hf : UniformZ w f) (hb : ∀ x, |f x| ≤ 1)
    (hi : Install p m ε r b f) :
    Ev (Cache q n e t c s) := by
  obtain ⟨F, hc, hF⟩ := clear hf hb
  refine ev_exists.mpr ⟨F, hc.and (mt.submit ?_ hi)⟩
  have hu (x : ℝ) : Ev (x < s⁻¹) := by
    refine (Reads.real x).ev_lt (hs.inv hp.ne') ?_
    exact small ((Price.real x).high (neg_lt_zero.mpr (lt_of_le_of_lt (le_max_right ..) hl)))
      hscale.inv.low (inv_pos.mpr hp)
  intro u
  have d := saved hs hp hscale.low hc
  refine ⟨_, .disc w u, ?_, d.tame.mono (Set.subset_univ _)⟩
  rw [← box_const]
  exact (hF.mono (Set.subset_univ _)).filtered (by rw [box_const]; exact hf.hol u)
    (hc.mono fun h => h.1) hu (fun _ => hs.high_iff.mp (hscale.price.high ((le_max_left ..).trans_lt hl)))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Reef
