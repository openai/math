module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Terminal.Spec

import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Terminal.Wing
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Join
import OAI.MathematicalPhysics.NewtonianGravity.UltraTaylor
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Terminal

open Ul
open scoped Gauge Pair Close UProd FastNormed

variable [World]

/-! ## Bracketing

Suppose we have a smooth function of a dial near the settings (a, 0)
with small residual and good sensitivity in the first direction.
Interpolate along the cusp

  r ↦ (r², r³)

and round on each side of a zero.
-/

abbrev Scalar := Ul Pair → Ul ℝ

def partialOne (f : Scalar) (x : Ul Pair) : Ul ℝ := ud f x (pair 1 0)

def cusp (r : Ul ℝ) : Ul Pair := pair (r ^ (2 : ℕ)) (r ^ (3 : ℕ))

variable {c : Clock} {q : ℚ} {f : Scalar} {a r : Ul ℝ}

section
variable {g : Gauge (Ul ℝ)} {x y : Ul Pair} {s : Ul ℝ}

lemma pair_gap : un (y - x) = max |y.fst - x.fst| |y.snd - x.snd| := by
  rw [un_prod, ufst_sub, usnd_sub, un_real, un_real]

/-- Read the leading value after a mainly horizontal change. -/
lemma horizontal (hf : Good g ⊤ f x 1) (hs : s ≺⟦g⟧ 1)
    (hx : f x ≺⟦g⟧ s)
    (h₁ : y.fst - x.fst ≼⟦g⟧ s)
    (h₂ : y.snd - x.snd ≺⟦g⟧ s) :
    f y - (y.fst - x.fst) * partialOne f x ≺⟦g⟧ s := by
  have h : un (y - x) ≼⟦g⟧ s := by rw [pair_gap]; trop [h₁, h₂]
  have d : ud f x (y - x) = (y.fst - x.fst) * partialOne f x +
      (y.snd - x.snd) * ud f x (pair 0 1) := by
    rw [show y - x = (y.fst - x.fst) • pair 1 0 + (y.snd - x.snd) • pair 0 1 by
      apply upair_ext <;> simp, ud_add_input, ud_smul_input, ud_smul_input]
    rfl
  have hd : ud f x (pair 0 1) ≼⟦g⟧ 1 := (hf.vbound (by trop)).nreal
  have t := hf.taylor_one_sub le_top (h.trans_lt hs)
  rw [d, add_left_comm, ← sub_sub] at t
  trop [h, hs, hx, h₂, t, hd]

lemma partial_shift (hf : Good g ⊤ f x 1) (hy : y ≈⟦g⟧ x)
    (hd : partialOne f x ≍⟦g⟧ 1) : partialOne f y ≍⟦g⟧ 1 := by
  have e : partialOne f y ≈⟦g⟧ partialOne f x := hf.vdiff (by trop) hy .nrefl
  trop [hd, e]

lemma cusp_ivt (hf : Internal f) (s : Ul ℝ) (hs : 0 ≤ s)
    (hc : ∀ r, 0 ≤ r → r ≤ s → Cts f (cusp r))
    (h : f (cusp 0) * f (cusp s) < 0) :
    ∃ r, 0 ≤ r ∧ r ≤ s ∧ f (cusp r) = 0 := by
  obtain ⟨f, rfl⟩ := hf
  have cont := fun r hr hr' => (hc r hr hr').cont
  unfold cusp at *
  transfer [hs, cont, h]
  generalize s.rep _ = t
  generalize f.rep _ = F
  intro ht hc h
  let p (x : ℝ) : Pair := (x ^ 2, x ^ 3)
  have H : ContinuousOn (F ∘ p) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht]
    intro x hx
    have cp : ContinuousAt p x := by unfold p; fun_prop
    have cf : ContinuousAt F (p x) := hc x hx.1 hx.2
    exact (cf.comp cp).continuousWithinAt
  have hz : (0 : ℝ) ∈ Set.uIcc (F (p 0)) (F (p t)) := by
    rw [Set.mem_uIcc]
    rcases mul_neg_iff.mp h with hh | hh
    · exact .inr ⟨hh.2.le, hh.1.le⟩
    · exact .inl ⟨hh.1.le, hh.2.le⟩
  obtain ⟨x, hx, hz⟩ := intermediate_value_uIcc H hz
  rw [Set.uIcc_of_le ht] at hx
  exact ⟨x, hx.1, hx.2, hz⟩

lemma cusp_root (ha : 0 < a) (hs : a ≺⟦g⟧ 1)
    (hf : Good g ⊤ f (pair a 0) 1)
    (hv : f (pair a 0) ≺⟦g⟧ a)
    (hd : partialOne f (pair a 0) ≍⟦g⟧ 1) :
    ∃ r, 0 < r ∧ r ^ (2 : ℕ) ≍⟦g⟧ a ∧
      un (cusp r - pair a 0) ≺⟦g⟧ a ∧ f (cusp r) = 0 := by
  let s := sqrt (a + a)
  have sq : s ^ (2 : ℕ) - a = a := by
    unfold s
    transfer [ha]
    intro h
    rw [Real.sq_sqrt (add_nonneg h.le h.le), add_sub_cancel_right]
  have sp : 0 ≤ s := by unfold s; trop
  have sb : s ^ (2 : ℕ) ≼⟦g⟧ a := by trop [sq]
  have cont (r : Ul ℝ) (hr : 0 ≤ r) (hr' : r ≤ s) : Cts f (cusp r) := by
    have near : cusp r ≈⟦g⟧ pair a 0 := by
      rw [pair_gap, cusp, fst_pair, snd_pair, fst_pair, snd_pair]
      trop [hs, sb, hr, hr']
    exact (hf.shift near).cts
  have slope (r : Ul ℝ) (hr : 0 ≤ r) (hr' : r ≤ s) :
      f (cusp r) - (r ^ (2 : ℕ) - a) * partialOne f (pair a 0) ≺⟦g⟧ a := by
    have h₁ : (cusp r).fst - (pair a (0 : Ul ℝ)).fst ≼⟦g⟧ a := by
      rw [cusp, fst_pair, fst_pair]
      trop [sb, hr, hr']
    have h₂ : (cusp r).snd - (pair a (0 : Ul ℝ)).snd ≺⟦g⟧ a := by
      rw [cusp, snd_pair, snd_pair]
      trop [sb, hr, hr', hs, ha]
    simpa only [cusp, fst_pair] using horizontal hf hs hv h₁ h₂
  have signs : f (cusp 0) * f (cusp s) < 0 := by
    trop [slope 0 le_rfl sp, slope s sp le_rfl, sq, ha, hd]
  obtain ⟨r, hr, hr', hz⟩ := cusp_ivt hf.internal _ sp cont signs
  have h : r ^ (2 : ℕ) - a ≺⟦g⟧ a := by trop [slope r hr hr', hz, hd]
  refine ⟨r, ?_, ?_, ?_, hz⟩
  · trop [ha, hr, h]
  · trop [h]
  · rw [pair_gap, cusp, fst_pair, fst_pair, snd_pair, snd_pair]
    trop [h, ha, hs]

/-- Round on the cusp slightly to one side.

Take a cusp parameter step of order r^4 multiplied by a large factor b
that costs nothing in the gauge. Then the roundoff is small relative to
the horizontal step, and we control which side of the original point
we land on.
-/
lemma round_side (hr : 0 < r) (hs : r ≺⟦g⟧ 1)
    {b : Ul ℝ} (hb : b ≍⟦g⟧ 1) (hi : 1 ≺⟦⊥⟧ b) :
    ∃ η, UMesh η ∧
      η.fst - r ^ (2 : ℕ) ≍⟦g⟧ r ^ (5 : ℕ) ∧
      η.snd - r ^ (3 : ℕ) ≺⟦g⟧ r ^ (5 : ℕ) ∧
      0 < (η.fst - r ^ (2 : ℕ)) * b := by
  let d := b * r ^ (4 : ℕ)
  let t := r + d
  have td : t - r = b * r ^ (4 : ℕ) := add_sub_cancel_left ..
  have close : t - r ≺⟦g⟧ r := by trop [td, hb, hr, hs]
  have tp : 0 < t := by trop [close, hr]
  have tr : t ≍⟦⊥⟧ r := by trop [close]
  obtain ⟨η, hm, h₁, h₂⟩ := round_mesh tp
  have e₁ : t ^ (2 : ℕ) - r ^ (2 : ℕ) = (t + r) * (t - r) := by ring
  have diff : t ^ (2 : ℕ) - r ^ (2 : ℕ) ≍⟦⊥⟧ b * r ^ (5 : ℕ) := by
    trop [e₁, td, tr, hr, tp]
  have sign : 0 < (t ^ (2 : ℕ) - r ^ (2 : ℕ)) * b := by
    trop [e₁, td, hr, tp, hb]
  have err : (η.fst - r ^ (2 : ℕ)) - (t ^ (2 : ℕ) - r ^ (2 : ℕ)) ≺⟦⊥⟧
      t ^ (2 : ℕ) - r ^ (2 : ℕ) := by
    rw [sub_sub_sub_cancel_right]
    trop [diff, h₁, tr, hi, hr]
  refine ⟨η, hm, ?_, ?_, ?_⟩
  · trop [err, diff, hb]
  · rw [← sub_add_sub_cancel η.snd (t ^ (3 : ℕ)),
      show t ^ (3 : ℕ) - r ^ (3 : ℕ) =
        (t - r) * (t ^ (2 : ℕ) + t * r + r ^ (2 : ℕ)) by ring]
    trop [h₂, td, tr, hb, hr, hs]
  · trop [err, sign]

end

structure Rounded (c : Clock) (q : ℚ) (a : Ul ℝ) (η : Ul Pair) : Prop where
  mesh : UMesh η
  near : un (η - pair a 0) ≺⟦c.g⟧ c.s q
  fst : η.fst ≍⟦c.g⟧ c.s q
  snd : η.snd ≍⟦c.g⟧ c.s (1.5 * q)

structure Hit (c : Clock) (q : ℚ) (f : Scalar) (a : Ul ℝ) (η : Ul Pair) : Prop
    extends Rounded c q a η where
  value : f η ≍⟦c.g⟧ c.s (2.5 * q)

lemma powers (hr : r ^ (2 : ℕ) ≍⟦c.g⟧ c.s q) :
    r ^ (3 : ℕ) ≍⟦c.g⟧ c.s (1.5 * q) ∧
    r ^ (5 : ℕ) ≍⟦c.g⟧ c.s (2.5 * q) := by
  have h : c.s (q/2) ^ (2 : ℕ) = c.s q := by rw [sq, ← c.s.add, add_halves]
  rw [show 1.5 * q = q + q/2 by ring, show 2.5 * q = q + (q + q/2) by ring]
  simp only [c.s.add]
  trop [hr, h]

/-- Two mesh hits on opposite sides at controlled scales. -/
lemma bracket (hq : 0 < q) (hap : 0 < a) (ha : a ≍⟦c.g⟧ c.s q)
    (hf : Good c.g ⊤ f (pair a 0) 1)
    (hv : f (pair a 0) ≺⟦c.g⟧ c.s q)
    (hd : partialOne f (pair a 0) ≍⟦c.g⟧ 1) :
    ∃ η θ, Hit c q f a η ∧ Hit c q f a θ ∧
      un (η - θ) ≼⟦c.g⟧ c.s (2.5 * q) ∧ f η < 0 ∧ 0 < f θ := by
  have small : a ≺⟦c.g⟧ 1 := ha.1.trans_lt (c.s_small.lt_one hq)
  obtain ⟨r, hr, h₂, close, hz⟩ := cusp_root hap small hf (hv.trans_le ha.2) hd
  have rs : r ≺⟦c.g⟧ 1 := by trop [small, h₂]
  have tiny : r ^ (5 : ℕ) ≺⟦c.g⟧ 1 := by trop [rs]
  obtain ⟨h₃, h₅⟩ := powers (h₂.trans ha)
  have slope := partial_shift hf (close.trans small) hd
  have side (b) (hb : b ≍⟦c.g⟧ 1) (hi : 1 ≺⟦⊥⟧ b) :
      ∃ η, Hit c q f a η ∧ un (η - cusp r) ≼⟦c.g⟧ c.s (2.5 * q) ∧
        0 < f η * partialOne f (cusp r) * b := by
    obtain ⟨η, mesh, d₁, d₂, sign⟩ := round_side hr rs hb hi
    have bound : un (η - cusp r) ≼⟦c.g⟧ r ^ (5 : ℕ) := by
      rw [pair_gap, cusp, fst_pair, snd_pair]
      trop [d₁, d₂]
    have lin : f η - (η.fst - r ^ (2 : ℕ)) * partialOne f (cusp r) ≺⟦c.g⟧
        r ^ (5 : ℕ) := by
      rw [← show (cusp r).fst = r ^ (2 : ℕ) from fst_pair ..]
      apply horizontal (hf.shift (close.trans small)) tiny
      · trop [hz, hr]
      · rw [cusp, fst_pair]
        exact d₁.1
      · rw [cusp, snd_pair]
        exact d₂
    refine ⟨η, ⟨⟨mesh, ?_, ?_, ?_⟩, ?_⟩, bound.trans h₅.1, ?_⟩
    · have h : r ^ (5 : ℕ) ≺⟦c.g⟧ a := by trop [hr, rs, h₂]
      exact ((bound.trans_lt h).ntrans close).trans_le ha.1
    · trop [d₁, hr, rs, h₂, ha]
    · trop [d₂, hr, rs, h₃]
    · trop [lin, slope, d₁, h₅]
    · trop [lin, slope, d₁, sign]
  obtain ⟨η, hη, bη, pη⟩ := side c.K c.K_g c.inf
  obtain ⟨θ, hθ, bθ, pθ⟩ := side (-c.K) (by trop [c.K_g]) (by trop [c.inf])
  have opp : f η * f θ < 0 := by trop [pη, pθ]
  rcases mul_neg_iff.mp opp with h | h
  · exact ⟨θ, η, hθ, hη, bθ.ntrans bη.nsymm, h.2, h.1⟩
  · exact ⟨η, θ, hη, hθ, bη.ntrans bθ.nsymm, h⟩

/-! ## Through the dial schedule -/

@[ultra] def single (i : Fin m) (η : Ul Pair) : Ul Dials :=
  uclm (std (ContinuousLinearMap.single ℝ _ i)) η

@[ultra] def replace (d : Ul Dials) (i : Fin m) (η : Ul Pair) : Ul Dials :=
  d + single i (η - dial i d)

/-- After filling n dials, the residual is small enough to go on to
the next exponent. -/
structure Stage (c : Clock) (H : Task) (n : ℕ) (d : Ul Dials) : Prop where
  wound (i : Fin m) : i.val < n → Rounded c (ell i) (c.s (ell i)) (dial i d)
  same (i : Fin m) : n ≤ i.val → dial i d = pair (c.s (ell i)) 0
  small : H (pair d (c.s 0.4)) ≺⟦c.g⟧ c.s (ell n)

variable {H B : Task} {n : ℕ} {d : Ul Dials}

lemma Stage.near (h : Stage c H n d) :
    un (d - nominal c) ≼⟦c.g⟧ c.s Focus.precision := by
  obtain ⟨i, e⟩ := dial_max (d - nominal c)
  have sub (v w : Ul Dials) : dial i (v - w) = dial i v - dial i w := by transfer; rfl
  rw [e, sub, dial_nominal]
  rcases lt_or_ge i.val n with k | k
  · exact (h.wound i k).near.le.trans (c.s_small.lt (ell_gt i)).le
  · rw [h.same i k]
    exact .nrefl

lemma Stage.close (h : Stage c H n d) : pair d (c.s 0.4) ≈⟦c.g⟧ seat c :=
  (h.near.trans_lt (c.s_small.lt_one (by decide +kernel))).npair .nrefl

lemma replace_here (i : Fin m) : replace d i (dial i d) = d := by
  rw [replace, sub_self, single, uclm_zero_input, add_zero]

lemma replace_eq (i : Fin m) (η) : dial i (replace d i η) = η := by
  transfer
  simp

lemma replace_ne {i j : Fin m} (ne : j ≠ i) (η) : dial j (replace d i η) = dial j d := by
  transfer
  simp [ne]

/-- Fill the next dial. -/
lemma Stage.step (i : Fin m) (h : Stage c H i.val d)
    (hf : Good c.g ⊤ H (seat c) 1)
    (hd : ud H (seat c) (pair (basis i) 0) ≍⟦c.g⟧ 1) :
    ∃ d', Stage c H (i.val + 1) d' := by
  let x := pair (c.s (ell i)) (0 : Ul ℝ)
  have xi : dial i d = x := h.same i le_rfl
  have bound := h.close.nbound (seat_small c).le
  let p (η) := pair (replace d i η) (c.s 0.4)
  have px : p x = pair d (c.s 0.4) := by rw [← xi]; unfold p; rw [replace_here]
  have xb : un x ≼⟦c.g⟧ 1 := (c.s_small.lt_one (ell_pos i)).le.vnorm.vpair (by trop)
  have hp : Good c.g ⊤ p x 1 := by
    unfold p replace single
    rw [xi]
    ujet! <;> trop [bound, xb]
  have dp : ud p x (pair 1 0) = pair (basis i) 0 := by
    unfold p replace single
    udiff
    unfold basis
    transfer
    simp [Pair.e₁]
  -- Apply the bracketing result to this one-dial restriction.
  let f (η) := H (p η)
  have close : p x ≈⟦c.g⟧ seat c := px.symm ▸ h.close
  have good : Good c.g ⊤ f x 1 := hp.post (hf.shift close) le_top
  have small : f x ≺⟦c.g⟧ c.s (ell i) := by unfold f; rw [px]; exact h.small
  have slope : partialOne f x ≍⟦c.g⟧ 1 := by
    unfold partialOne f
    udiff [hp, hf.shift close]
    rw [dp]
    have b : un (pair (basis i) (0 : Ul ℝ)) ≼⟦c.g⟧ 1 := by trop [norm_basis i]
    trop [hd, close.nmap (hf.vgood b)]
  obtain ⟨η, _, hit, -⟩ := bracket (ell_pos i) (c.s.pos _) (by trop) good small slope
  refine ⟨replace d i η, ?_, ?_, hit.value.1.trans_lt (c.s_small.lt (ell_next i))⟩
  · intro j hj
    by_cases e : j = i
    · subst j
      rw [replace_eq]
      exact hit.toRounded
    · rw [replace_ne e]
      exact h.wound j (by omega)
  · intro j hj
    rw [replace_ne (show j ≠ i by omega)]
    exact h.same j (by omega)

lemma reach (hf : Good c.g ⊤ H (seat c) 1)
    (hv : H (seat c) ≼⟦c.g⟧ c.s prec)
    (hd : ∀ i, ud H (seat c) (pair (basis i) 0) ≍⟦c.g⟧ 1)
    (hn : n ≤ m) : ∃ d, Stage c H n d := by
  induction n with
  | zero =>
    exact ⟨nominal c, by simp, fun i _ => dial_nominal i c, hv.trans_lt (c.s_small.lt ell_start)⟩
  | succ n ih =>
    obtain ⟨d, h⟩ := ih (Nat.le_of_succ_le hn)
    exact Stage.step ⟨n, hn⟩ h hf (hd _)

lemma Stage.filled (h : Stage c H m d) : Filled c d :=
  ⟨fun i => (h.wound i i.isLt).mesh,
    fun i => (h.wound i i.isLt).fst,
    fun i => (h.wound i i.isLt).snd⟩

lemma Stage.residual (h : Stage c H m d) :
    H (pair d (c.s 0.4)) ≺⟦c.g⟧ c.s 0.4 :=
  h.small.trans (c.s_small.lt ell_end)

/-! ## The entrance wind

Unlike the terminal dials, the last adjustable winding works directly
at the entrance binding. Its phase has to compensate for twice B.
We therefore solve for this binding as a function of a fresh dial —
then use the very same bracketing argument.
-/

structure EntranceDial (c : Clock) (p : Pair) (B : Task) (d : Ul Dials)
    (a : Ul ℝ) (i : Scalar) : Prop where
  pos : 0 < a
  size : a ≍⟦c.g⟧ c.s 0.4
  good : Good c.g ⊤ i (pair a 0) 1
  near : i (pair a 0) - c.s 0.4 ≺⟦c.g⟧ c.s 0.4
  slope : partialOne i (pair a 0) ≍⟦c.g⟧ 1
  wind {η} : η ≈⟦c.g⟧ pair a 0 → UMesh η →
    ∃ k : Ul ℤ, ∀ w : Cal, w.p = std p → 2 * B (pair d (i η)) + w.turn k (i η) = 0

variable {p : Pair} {i : Scalar}

lemma mesh_wind {η : Ul Pair} {x v : Ul ℝ} (hm : UMesh η)
    (hs : std (Wind.Safe p) η (-(2 * v)))
    (he : x = std (Wind.wb p) η (-(2 * v))) :
    ∃ k : Ul ℤ, ∀ w : Cal, w.p = std p → 2 * v + w.turn k x = 0 := by
  have h : ∃ k : Ul ℤ, 2 * v + (-(std (Wind.phase p) x) -
      std (2 * Real.pi) * (std (Int.cast : ℤ → ℝ) k)) = 0 := by
    transfer [hm, hs, he]
    intro mesh safe e
    rw [e]
    obtain ⟨n, hn⟩ := Wind.Safe.phase_wb_nat safe mesh
    refine ⟨-(n : ℤ), ?_⟩
    rw [Int.cast_neg, Int.cast_natCast, mul_neg, ← hn]
    ring
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun w hw => ?_⟩
  have e : w.wind x = -(std (Wind.phase p) x) := by
    unfold Cal.wind
    rw [hw]
    transfer
    rfl
  rwa [Cal.turn, e]

lemma entrance_small : c.s 0.4 ≺⟦c.g⟧ 1 := c.s_small.lt_one (by decide +kernel)

lemma entrance (hp : Wind.Pos p)
    (hd : pair d (c.s 0.4) ≈⟦c.g⟧ seat c)
    (hB : Good c.g ⊤ B (seat c) 1) :
    ∃ a i, EntranceDial c p B d a i := by
  have hdz : pair d (0 : Ul ℝ) ≈⟦c.g⟧ seat c := by
    have h : c.s 0.4 ≈⟦c.g⟧ 0 := by rw [sub_zero]; exact entrance_small.vnorm
    exact .ntrans (.npair .nrefl h.nsymm) hd
  have hb : un d ≼⟦c.g⟧ 1 := by
    trop [hd.nbound (seat_small c).le]
  let gap (y : Ul (Pair × ℝ)) := -(2 * B (pair d y.snd))
  have hg : Good c.g ⊤ gap (pair 0 0) 1 := by
    unfold gap
    ujet! [hB]
    · trop
    · exact hb
    · trop
    · rwa [snd_pair]
  have zero : un (0 : Ul Pair) ≺⟦c.g⟧ 1 := by trop
  obtain ⟨i, knot⟩ := tie c.small_g hp zero.le hg (Good.id zero.le) zero
  -- Pick the new dial center to give binding c.s 0.4 to first order.
  let μ := std (Wind.factor p 0 0)
  have pos : 0 < μ := by unfold μ; transfer; exact hp.regular_zero.factor_pos
  have unit : μ ≍⟦c.g⟧ 1 := by unfold μ at *; trop [pos]
  let a := c.s 0.4 / μ
  have ap : 0 < a := div_pos (c.s.pos _) pos
  have size : a ≍⟦c.g⟧ c.s 0.4 := by unfold a; trop [unit]
  have near : (pair a 0 : Ul Pair) ≈⟦c.g⟧ 0 := by
    rw [sub_zero]
    trop [size.1.trans_lt entrance_small]
  obtain ⟨iz, dz⟩ := knot.zero .nrefl rfl
  have slope : partialOne i 0 = μ := by
    rw [partialOne, dz]
    udiff
    rw [fst_pair, one_mul]
  refine ⟨a, i, ap, size, knot.good.shift near, ?_, ?_, ?_⟩
  · have h : (pair a (0 : Ul ℝ)).fst - (0 : Ul Pair).fst = a := by simp
    have drift : (pair a (0 : Ul ℝ)).snd - (0 : Ul Pair).snd ≺⟦c.g⟧ c.s 0.4 := by
      simp only [snd_pair, usnd_zero, sub_zero]
      trop
    have lin := horizontal knot.good entrance_small (by rw [iz]; trop) (h.symm ▸ size.1) drift
    rwa [h, slope, show a * μ = c.s 0.4 from div_mul_cancel₀ _ pos.ne'] at lin
  · exact partial_shift knot.good near (by rwa [slope])
  · intro η hη hm
    have safe := knot.safe (hη.ntrans near)
    have e := knot.eqn (hη.ntrans near)
    simp only [gap, snd_pair] at safe e
    exact mesh_wind hm safe e

omit [World] in
lemma end_exp : (2.5 : ℚ) * 0.4 = 1 := by decide +kernel

lemma EntranceDial.candidate (e : EntranceDial c p B d a i)
    {η} (h : Hit c 0.4 (fun y => H (pair d (i y))) a η) :
    Candidate c p H B d (i η) := by
  have close := h.near.trans entrance_small
  have err : un (i η - i (pair a 0)) ≺⟦c.g⟧ c.s 0.4 := by
    trop [e.good.lip le_top close, h.near]
  have near := (err.ntrans e.near.vnorm).nreal
  exact ⟨by trop [near], near, by rw [← end_exp]; exact h.value, e.wind close h.mesh⟩

/-- Final correction. -/
lemma Stage.finish (h : Stage c H m d)
    (e : EntranceDial c p B d a i)
    (hf : Good c.g ⊤ H (seat c) 1)
    (hd : ud H (seat c) (pair 0 1) ≍⟦c.g⟧ 1) :
    ∃ j k,
      Candidate c p H B d j ∧ Candidate c p H B d k ∧
      j - k ≼⟦c.g⟧ c.s 1 ∧ H (pair d j) < 0 ∧ 0 < H (pair d k) := by
  let f (η) := H (pair d (i η))
  have err : un (pair d (i (pair a 0)) - pair d (c.s 0.4)) ≺⟦c.g⟧ c.s 0.4 := by
    refine .npair ?_ e.near.vnorm
    rw [sub_self]
    trop
  have near := err.trans entrance_small
  have close := near.ntrans h.close
  have good : Good c.g ⊤ f (pair a 0) 1 := by
    unfold f
    ujet! [e.good, hf.shift close]
    trop [h.close.nbound (seat_small c).le]
  have small : f (pair a 0) ≺⟦c.g⟧ c.s 0.4 := by
    unfold f
    trop [err, (hf.shift h.close).lip le_top near, h.residual]
  have slope : partialOne f (pair a 0) ≍⟦c.g⟧ 1 := by
    have d₀ (u : Ul ℝ) : pair (0 : Ul Dials) u = u • pair 0 (1 : Ul ℝ) := by
      apply upair_ext <;> simp
    have hb : un (pair (0 : Ul Dials) (1 : Ul ℝ)) ≼⟦c.g⟧ 1 := by trop
    have s := e.slope
    unfold partialOne at s ⊢
    unfold f
    udiff [e.good, hf.shift close]
    rw [d₀, ud_smul_input, smul_eq_mul]
    trop [s, hd, close.nmap (hf.vgood hb)]
  obtain ⟨η, θ, hη, hθ, diff, signs⟩ :=
    bracket (by decide +kernel) e.pos e.size good small slope
  refine ⟨i η, i θ, e.candidate hη, e.candidate hθ, ?_, signs⟩
  rw [end_exp] at diff
  exact (diff.nmap (e.good.shift (hθ.near.trans entrance_small)) c.tiny).nreal

theorem tune (c : Clock) : Tune c := by
  intro p H B hp hf hB hv hd hi
  obtain ⟨d, h⟩ := reach hf hv hd (le_refl m)
  obtain ⟨a, i, e⟩ := entrance hp h.close hB
  obtain ⟨j, k, r⟩ := h.finish e hf hi
  exact ⟨d, j, k, h.near, h.filled, r⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Terminal

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Terminal

public theorem spec : Spec :=
  fun T good detect steer c => ⟨canAim T good detect steer c, tune c⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Terminal
