module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Screen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.PitchLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Expand

/-!
# Stretching the screen
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison Filter
open scoped PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R]

namespace Press
open Patchwork Conservatory

variable {d : Press B} {p : Nat.Primes} {n : ℕ} {A : Row (d.L n).cat}

variable (x y : d.Frame p A)

abbrev quotient (i) := (d.screen n i).price.Q (x i) (y i)

open Real

lemma qpos (i) {J : ℝ} (hJ : 0 < J) : 0 < quotient x y i J :=
  (exp_pos _).trans_le ((d.k n i).lower (x i) (y i) hJ)

variable [HaveSys]

lemma gross_lim (rd : d.Ready) (i) {J : ℝ} (hJ : 0 < J) :
    Tendsto (fun s => normalized (scale s) (Film.charge A J s) (gross x y i J s))
      haze.f (𝓝 ((J * (log (quotient x y i J) + log A.dim) : ℝ) : EReal)) := by
  have eq : ((J * (log (quotient x y i J) + log A.dim) : ℝ) : EReal) =
      (x i).strip.val (aid _) (y i).strip J := by
    apply expAt.injective hJ
    rw [expAt.coe, (rd.results n i).exp_price (Row.Same.refl _) _ _ _ hJ,
      mul_div_cancel_left₀ _ hJ.ne', exp_add, exp_log (qpos _ _ _ hJ), exp_log A.dim_pos,
      quotient, Charts.Price.Q, div_mul_cancel₀ _ A.dim_pos.ne']
  rw [eq]
  exact nlim.tendsto ..

variable {x y}

lemma Ticket.bound (rd : d.Ready) (t : Ticket x y) :
    ∃ C, ∀ i, quotient x y i 1 ≤ C := by
  obtain ⟨a,ha⟩ := t
  have obs : haze.ObsLim (fun s i =>
      (normalized (scale s) (Film.charge A 1 s) (a 1 s i)).toReal)
      (fun i => log (quotient x y i 1) + log A.dim) :=
    d.c.obs_rep fun i => by
      simpa only [Function.comp_def, ha, EReal.toReal_coe,one_mul] using
        (EReal.tendsto_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).comp
          (gross_lim x y rd i zero_lt_one)
  obtain ⟨C,hC⟩ := (d.c.bounded obs).1.abs_le
  exact ⟨_,fun i => (exp_log (qpos x y i zero_lt_one)).symm.le.trans
    (exp_le_exp.mpr (le_sub_iff_add_le.mpr (le_trans (le_abs_self _) (hC i)) :
      log (quotient x y i 1) ≤ C - log A.dim))⟩

lemma Screen.bound (rd : d.Ready) (h : Screen x y) :
    ∃ C : ℝ, ∀ J : ℝ, 2 ≤ J → ∀ i, |J^2 * log (quotient x y i J)| ≤ C := by
  obtain ⟨u,hu⟩ := h.ticket.bound rd
  obtain ⟨v,hv⟩ := h.back.bound rd
  refine ⟨100 * (1 + u + v), fun J hJ i => ?_⟩
  have g : 0 < J := by linarith
  have hi := (d.k n i).upper (x i) (y i) hJ
  have lo := (d.k n i).lower (x i) (y i) g
  rw [h.centered i, sub_self, zero_div] at hi lo
  rw [sub_zero] at hi
  rw [exp_zero] at lo
  erw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (log_nonneg lo))]
  exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (qpos x y i g))
    (sq_nonneg _)).trans (hi.trans (by gcongr; exact hu i; exact hv i))

abbrev cut (x y : d.Frame p A) (h J : ℝ) (i : d.c.Sky p) :=
  ((h*J)^2 * log (quotient x y i (h*J))) / h

omit [HaveSys] in
lemma Screen.flow (t : Screen x y) {h : ℝ} (hh : 0 < h) (i) :
    Tendsto (fun J => cut x y h J i) atTop (𝓝 (1/(2*h)* sq x y i)) := by
  have hi := (d.k n i).expansion (x i) (y i)
  rw [t.centered i, sub_self] at hi
  have g : Expand (quotient x y i) 0 (sq x y i) := hi
  rw [show 1/(2*h)* sq x y i = sq x y i / 2 / h by ring]
  exact (g.centered.comp (tendsto_id.const_mul_atTop hh)).div_const _

omit [HaveSys] in
private lemma n_diff {s J : ℝ} (hs : 0 < s) (r : ℝ) (a b : EReal) :
    ((J/s : ℝ) : EReal) * (a-b) =
      (J : EReal) * (normalized s r a - normalized s r b) := by
  rw [normalized, normalized]

  have hp : 0 ≤ ((s⁻¹ : ℝ) : EReal) := by exact_mod_cast (inv_pos.mpr hs).le
  rw [EReal.add_sub_add_comm (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)),
    ← EReal.coe_sub, sub_self, EReal.coe_zero, add_zero, div_eq_mul_inv, EReal.coe_mul,
    mul_assoc, EReal.mul_sub_of_nonneg_of_ne_top hp (EReal.coe_ne_top _)]

omit [HaveSys] in
private lemma diff_lim {f g : ℕ → EReal} {u v : ℝ}
    (hu : Tendsto f haze.f (𝓝 (u : EReal)))
    (hv : Tendsto g haze.f (𝓝 (v : EReal))) (J : ℝ) :
    Tendsto (fun s => (J:EReal) * (f s - g s)) haze.f (𝓝 ((J*(u-v) : ℝ) : EReal)) := by
  rw [EReal.coe_mul]
  apply EReal.Tendsto.mul tendsto_const_nhds _
    (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
    (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))
  rw [EReal.coe_sub]
  exact (EReal.continuousAt_add_coe_coe u (-v)).tendsto.comp (hu.prodMk_nhds hv.neg)

variable {x' y' : d.Frame p A}

/-- Stretch the temperature for a difference of raw charges. -/
lemma Screen.deposit (rd : d.Ready) (t : Screen x y) (t' : Screen x' y')
    {h : ℝ} (hh : 0 < h) {a : d.c.Fee p}
    (ha : ∀ J, 0 < J → ∀ i : d.c.Sky p, ∀ᶠ s in haze.f, a J s (i.rep s) =
      gross x y i (h*J) s - gross x' y' i (h*J) s) :
    d.c.Deposit p h a (fun i => sq x y i - sq x' y' i) := by
  refine ⟨fun J i => cut x y h J i - cut x' y' h J i, ?_,?_,?_⟩
  · intro J hJ i
    have pos := mul_pos hh hJ
    have H := diff_lim (gross_lim x y rd i pos) (gross_lim x' y' rd i pos) J
    convert H.congr' _ using 1
    · unfold cut
      congr 2
      field_simp
      ring
    · filter_upwards [ha J hJ i] with s eq
      rw [eq, n_diff (scale_pos s) (Film.charge A (h*J) s)]
  · intro i
    rw [mul_sub]
    exact (t.flow hh i).sub (t'.flow hh i)
  · obtain ⟨C,hC⟩ := t.bound rd
    obtain ⟨C',hC'⟩ := t'.bound rd
    refine ⟨C/h + C'/h, ?_⟩
    filter_upwards [(tendsto_id.const_mul_atTop hh).eventually (eventually_ge_atTop 2)]
      with J hJ i
    refine (abs_sub _ _).trans ?_
    unfold cut
    rw [abs_div, abs_div, abs_of_pos hh]
    gcongr
    exacts [hC _ hJ i, hC' _ hJ i]

end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
