module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KSep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Separating with a small error

In the conormal averaging argument (ADS bchirp), we analyze a kernel or
oscillation at some input which is nicely separated **modulo small noise**.
Here are convenient ways to use separation and Taylor expansion for this.

* `Stable.taylor_gate`: version of `taylor_shift` with a gating factor.
* `Stable.small_phase`: a phase of positive price can be expanded.
* `Stable.separate_noise`: separate at `u` even though what's used as
  input is `v`, by paying powers of the error.
* `Stable.separate_signature`: split a shape of a signature, given
  linearization with error as in `price_signature_error`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull

set_option autoImplicit false

public section

open ZoomCalc

variable [Zoom]

section
variable {X : Type} [AddCommGroup X] [Module K X]

theorem scale_dif {f : X → KC} (c : KC) (x v : X) :
    difZ (fun y => c * f y) x v = c * difZ f x v := by
  by_cases hc : c = 0
  · simp [hc]
  have map {g : X → KC} {a : KC} (d : KC) (h : HasDifZ g x v a) :
      HasDifZ (fun y => d * g y) x v (d * a) := h.linear (LinearMap.mul K KC d)
  by_cases h : ∃ a, HasDifZ f x v a
  · exact (map c (hasDifZ_of_exists h)).difZ
  have hn : ¬∃ a, HasDifZ (fun y => c * f y) x v a := by
    rintro ⟨a, ha⟩
    exact h ⟨_, by simpa only [inv_mul_cancel_left₀ hc] using map c⁻¹ ha⟩
  rw [difZ, difZ, dite_eq_right h, dite_eq_right hn]

private theorem scale_iter {f : X → KC} (c : KC) (n : ℕ) (x : X) (v : Fin n → X) :
    iterZ n (fun y => c * f y) x v = c * iterZ n f x v := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => simp only [iterZ_succ, ih, scale_dif]

end

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

section

variable [SepTheory] {β X R Y S : Type}
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y S] [AddCommGroup S] [Module ℝ S] [RepsCart Y S]
  {P : (β → X → KC) → Prop}
  {f : β → X → KC}

include S in
/-- `taylor_shift` with a gating factor. -/
theorem Stable.taylor_gate (s : Stable P) {F : β → X → Y → KC}
    {u v : β → X → Y} {h : ℝ} (hh : h < 0)
    (localHol : ∀ b x, f b x ≠ 0 → HolAt (F b x) (u b x))
    (lift : ∀ b, Lifts (fun p : X × K => f b p.1 * F b p.1 (u b p.1 + p.2 • v b p.1)))
    (hol : ∀ b x, f b x ≠ 0 → Hol (fun t : K => F b x (u b x + t • v b x)) (disc h 0))
    (data : ∀ n (j : Fin n → Cart.Index Y), P (fun b x =>
      f b x * iterZ n (F b x) (u b x) (fun i => Cart.unit (j i)) *
        ∏ i, (Cart.coord (v b x) (j i) : KC))) :
    P (fun b x => f b x * F b x (u b x + v b x)) := by
  refine s.taylor_shift (F := fun b x y => f b x * F b x y) hh ?_ lift ?_ ?_
  · intro b x
    by_cases hf : f b x = 0
    · simpa only [hf, zero_mul] using HolAt.const (0 : KC)
    · exact (HolAt.const _).mul (localHol b x hf)
  · intro b x
    by_cases hf : f b x = 0
    · simp only [hf, zero_mul]
      exact Hol.const _
    · exact (Hol.const _).mul (hol b x hf)
  · intro n j
    simp only [scale_iter]
    exact data n j

variable [ElemTheory]

/-- A phase of positive price can be expanded. -/
theorem Stable.small_phase (s : Stable P) {v : β → X → K} {p : ℝ}
    (hp : 0 < p) (hv : ∀ b, Lifts (v b))
    (tiny : ∀ b x, f b x ≠ 0 → Price p (v b x))
    (data : ∀ n : ℕ, P (fun b x => f b x * (v b x : KC)^n)) :
    P (fun b x => f b x * KC.phase (v b x)) := by
  have hf : P f := by simpa only [pow_zero, mul_one] using data 0
  suffices P (fun b x => f b x * KC.phase (0 + v b x)) by simpa only [zero_add]
  refine s.taylor_gate (F := fun _ _ => KC.phase) (u := fun _ _ => 0) (neg_neg_of_pos hp)
    (fun _ _ _ => ⟨_, hol_phase 0⟩) ?_ ?_ ?_
  · intro b
    exact (LiftsOn.id.fst.post (s.good hf b)).mul (.phase ((LiftsOn.const 0).add
      (LiftsOn.id.snd.smul (LiftsOn.id.fst.post (hv b)))))
  · intro b x hx
    simp only [zero_add]
    refine (hol_phase 0).comp (Hol.id.smul (.const _)) ?_
    intro t ht
    rw [mem_disc, sub_zero] at ht ⊢
    simpa only [neg_add_cancel] using ht.smul_price (tiny b x hx)
  · intro n j
    convert s.smul (iterZ n KC.phase 0 (fun i => Cart.unit (j i))) (data n) using 1
    funext b x
    change _ * ∏ _i : Fin n, (v b x : KC) = _ * _
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring

/-- Separation with noise. Take as shape variable the *clean*
`u`; the actual input `v` has an error which needn't split
cheaply at full bandwidth. It's enough to be able to pay powers
of the error. -/
theorem Stable.separate_noise (s : Stable P) {u v : β → X → Y} {χ : Y → KC} {w q : ℝ}
    (gap : w < q) (hu : ∀ b, Lifts (u b)) (hv : ∀ b, Lifts (v b))
    (tiny : ∀ b x, f b x ≠ 0 → Price q (v b x - u b x))
    (shape : UniformZ w χ)
    (data : ∀ ξ, Price (-w) ξ → ∀ n : ℕ,
      P (fun b x => f b x * (pairZ ξ (v b x - u b x) : KC)^n * KC.phase (pairZ ξ (u b x)))) :
    P (fun b x => f b x * χ (v b x)) := by
  refine s.separate hv shape (fun ξ hξ => ?_)
  simp_rw [show ∀ b x, KC.phase (pairZ ξ (v b x)) =
    KC.phase (pairZ ξ (u b x)) * KC.phase (pairZ ξ (v b x - u b x)) from
    fun _ _ => by rw [← KC.phase_add, pairZ_sub_right, add_sub_cancel], ← mul_assoc]
  refine s.small_phase (show 0 < -w + q by linarith only [gap])
    (fun b => (LiftsOn.const ξ).pairZ ((hv b).sub (hu b))) ?_ ?_
  · exact fun b x hx => hξ.pairZ (tiny b x (left_ne_zero_of_mul hx))
  · intro n
    convert data ξ hξ n using 1
    funext b x
    exact mul_right_comm ..

/-- Signature kernel `χ(τ,σ)`, with `σ` nearly `c*τ`, `τ` built as
`a*d` from two factors — use `d=1` if not needed. Reduce to powers
of the error and modulations on the three factors, at no extra bandwidth. -/
theorem Stable.separate_signature [ArcTheory] (s : Stable P)
    {w q : ℝ} {a d c σ : β → X → K} {χ : K × K → KC}
    (hw : 0 ≤ w) (gap : w < q) (ha : ∀ b, Lifts (a b)) (hd : ∀ b, Lifts (d b))
    (hc : ∀ b, Lifts (c b)) (hσ : ∀ b, Lifts (σ b))
    (price : ∀ b x, f b x ≠ 0 →
      Price 0 (a b x) ∧ Price 0 (d b x) ∧ Price 0 (c b x) ∧
      Price q (σ b x - c b x * (a b x * d b x)))
    (shape : UniformZ w χ)
    (data : ∀ i j k : K, Price (-w) i → Price (-w) j → Price (-w) k → ∀ n : ℕ,
      P (fun b x => f b x * ((σ b x - c b x * (a b x * d b x) : K) : KC)^n *
        KC.phase (i * a b x) * KC.phase (j * d b x) * KC.phase (k * c b x))) :
    P (fun b x => f b x * χ (a b x * d b x, σ b x)) := by
  let pt (b : β) (x : X) := (a b x, d b x, c b x)
  let lin (z : K × K × K) := (z.1*z.2.1, z.2.2*(z.1*z.2.1))
  have hp b : Lifts (pt b) := (ha b).pair ((hd b).pair (hc b))
  have hl : Lifts lin := by
    exact .pair (.mul (.fst .id) (.fst (.snd .id))) (.mul (.snd (.snd .id))
      (.mul (.fst .id) (.fst (.snd .id))))
  refine s.separate_noise gap (fun b => (hp b).post hl)
    (fun b => ((ha b).mul (hd b)).pair (hσ b)) ?_ shape ?_
  · intro b x hx
    exact ⟨by simp [lin, pt], (price b x hx).2.2.2⟩
  intro ξ hξ n
  refine s.separate_unit (χ := fun z => KC.phase (pairZ ξ (lin z))) hp ?_ hw ?_ ?_ ?_
  · intro b x hx
    obtain ⟨i, j, k, _⟩ := price b x (left_ne_zero_of_mul hx)
    exact i.pair (j.pair k)
  · exact ((LiftsOn.const ξ).pairZ hl).phase
  · intro z hz
    have hh : Hol lin (disc 0 z) := by
      exact .pair (.mul (.fst .id) (.fst (.snd .id))) (.mul (.snd (.snd .id))
        (.mul (.fst .id) (.fst (.snd .id))))
    have he : Hol (fun y => pairZ ξ (lin y)) (disc 0 z) := hh.linear (pairZLinear ξ)
    refine (hol_phase (pairZ ξ (lin z))).comp (he.mono (disc_anti hw)) ?_
    intro y hy
    have hn u (hu : u ∈ disc 0 z) : Price (-w) (pairZ ξ (lin u)) := by
      have hu' := (mem_disc.mp hu).price.add hz
      rw [sub_add_cancel] at hu'
      have hτ : Price 0 (u.1 * u.2.1) := by simpa using hu'.fst.mul hu'.snd.fst
      have hl : Price 0 (lin u) := hτ.pair (by simpa using hu'.snd.snd.mul hτ)
      simpa using hξ.pairZ hl
    simpa only [mem_disc, neg_add_cancel, sub_zero] using
      he.high_sub_disc hn (disc_anti hw hy) mem_disc_self (mem_disc.mp hy)
  · rintro ⟨i,j,k⟩ h
    convert s.smul ((ξ.2 : KC)^n) (data i j k h.fst h.snd.fst h.snd.snd n) using 1
    funext b x
    simp only [Pi.smul_apply, smul_eq_mul, pairZ_prod, pairZ_k, lin, pt, Prod.fst_sub,
      Prod.snd_sub, sub_self, mul_zero, zero_add, KC.ofK_mul, mul_pow, KC.phase_add]
    ring

end

variable [ArcTheory] {r j : ℝ} {g : K → K} {x : K}

/-- Quadratic error, as used in `price_signature_error`. -/
theorem price_linear_error {p : ℝ} (h : r < j) (hg : Hol g (disc r x))
    (hp : ∀ y ∈ disc r x, Price p (g y - g x)) {a : K} (ha : Price j a) :
    Price (p + 2 * (j-r)) (g (x+a) - g x - a * difZ g x 1) := by
  have map : Set.MapsTo (fun t : K => x + t • mon r) delta (disc r x) := by
    intro t ht
    refine add_mem_disc ?_
    simpa only [zero_add] using (mem_delta.mp ht).smul_price (Price.mon r)
  have arc := hg (.line _ _) map
  have dif := (arc.hasDifZ zero_mem_delta 1).sub (HasDifZ.const (g x))
  have pt : Price (j-r) (a / mon r) := by
    rw [div_eq_mul_inv]
    exact ha.mul (ExactPrice.mon r).inv.price
  have hp := (arc.sub (.const (g x))).price_sub_sum_range
    (fun _ ht => hp _ (map ht)) (sub_pos.mpr h) pt 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, coeffZ_zero, coeffZ_one, dif.difZ,
    difZ_line, (show HolAt g x from ⟨_, hg⟩).difZ_eq_smul] at hp
  simpa [smul_eq_mul, ← mul_assoc, (mon_pos r).ne'] using hp

/-- For a signature-gap kernel at scale `d`, the noise may come from
replacing a normalized signature gap by its linearization. -/
theorem price_signature_error {τ d : K} (h : r < j) (hg : Hol g (disc r x))
    (sec : ∀ y, Price 0 ((g y - g x)/(y - x))) (hd : ExactPrice j d) (hτ : Price 0 τ) :
    Price (j-r) ((g (x + d*τ) - g x)/d - difZ g x 1 * τ) := by
  have hp : ∀ y ∈ disc r x, Price r (g y - g x) := by
    intro y hy
    by_cases e : y = x
    · rw [e, sub_self]
      exact Price.zero
    · simpa only [zero_add, div_mul_cancel₀ _ (sub_ne_zero.mpr e)] using
        (sec y).mul (mem_disc.mp hy).price
  have hdτ : Price j (d*τ) := by simpa only [add_zero] using hd.price.mul hτ
  convert (price_linear_error h hg hp hdτ).mul hd.inv.price using 1
  · ring
  · field_simp [hd.ne_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull
