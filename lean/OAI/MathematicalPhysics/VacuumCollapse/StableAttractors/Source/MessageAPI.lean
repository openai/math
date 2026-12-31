module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.MessageCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

-- internal

/-!
# Algebra of schedules [V] F2

Operations on messages; finite-sum descriptions including germ
descriptions off center and for past-only schedules. Also: regularity (MessageReg), estimates
(MessageBounds).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology Cyl Wedge

variable {c : Config} {v : Rates} {L s t : ℝ} {x : X 3} {w : Word}
  {B : Set (X 3)} {φ ψ : Schedule}

theorem message_sum {S : Finset ℤ}
    (h : ∀ n ∉ S, locate v (t - n * L) x ∉ tsupport (φ n)) :
    message c v L φ w t x = ∑ n ∈ S, pulse c v (φ n) w (t - n * L) x := /-impl-/
  tsum_eq_sum (fun n hn => pulse_eq_zero (h n hn))

theorem message_eq_zero (h : ∀ n : ℤ, locate v (t - n * L) x ∉ tsupport (φ n)) :
    message c v L φ w t x = 0 := /-impl-/ by
  rw [message_sum (S := ∅) (fun n _ => h n), Finset.sum_empty]

theorem message_zero : message c v L 0 w t x = 0 := /-impl-/
  message_eq_zero (by simp)

theorem audience_axis (hB : Tight B) (hx : X.tail (x - focus) = 0) :
    audience B v L t x = ∅ := /-impl-/ by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro n hn
  change locate _ _ _ ∈ B at hn
  apply hB.offAxis _ hn
  rw [locate, tail_dil, hx, adil_zero]

theorem message_shift (j : ℤ) :
    message c v L φ w (t + j * L) x = message c v L (fun n => φ (n + j)) w t x := /-impl-/ by
  unfold message
  rw [← (Equiv.addRight j).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.coe_addRight, Int.cast_add, add_mul, add_sub_add_right_eq_sub]

theorem message_period (φ : Profile) :
    message c v L (fun _ => φ) w (t + L) x =
      message c v L (fun _ => φ) w t x := /-impl-/ by
  simpa using message_shift (φ := fun _ => φ) 1

/-- Echo implements a time shift. -/
theorem message_echo
    (hf : ∀ n, COn (w.need c) (φ n) univ) :
    message c v L (fun n => echo c v s (φ n)) w t x =
      message c v L φ w (t + s) x := /-impl-/ by
  refine tsum_congr fun n => ?_
  rw [pulse_echo (hf n), add_sub_right_comm]

section

variable (hv : Good c v) (hL : 0 < L)
include hv hL

theorem Tight.audience_finite (hB : Tight B) : (audience B v L t x).Finite := /-impl-/ by
  by_cases hx : x = focus
  · rw [audience_axis hB (by simp [hx])]
    exact finite_empty
  have h : ∀ᶠ m in atTop, audience B v L t x ⊆ Icc (-m) m := by
    refine eventually_of_follows fun m hm => Ev.forall_iff.mpr fun n => Ev.imp_iff.mpr fun hn => ?_
    obtain bad | ⟨_, i, _, hi⟩ := Radio.active_limit hB hv hL cv_const cv_const cv_const cv_const hn
    · exact (hx bad.1).elim
    evt [hi, hm.ev (eventually_ge_atTop |i|)] with hi h
    exact hi ▸ abs_le.mp h
  obtain ⟨m, hm⟩ := h.exists
  exact (finite_Icc _ _).subset hm

/-- Off the focus, one only has to take the pulses at the current audience,
even to compute derivatives. -/
theorem Tight.audience_upper (hB : Tight B) (hx : x ≠ focus) :
    ∀ᶠ z in 𝓝 (v, L, t, x), audience B z.1 z.2.1 z.2.2.1 z.2.2.2 ⊆ audience B v L t x := /-impl-/ by
  simpa only [ite_eq_right hx] using Radio.upper (x₀ := x) hB hv hL 0

theorem Playlist.summable {k : ℕ∞} (hf : Playlist k φ) :
    Summable (fun i : ℤ => pulse c v (φ i) w (t - i * L) x) := /-impl-/ by
  obtain ⟨B, hB, h⟩ := hf.active
  apply summable_of_hasFiniteSupport
  apply (hB.audience_finite hv hL (t := t) (x := x)).subset
  intro i hi
  by_contra he
  exact hi (pulse_eq_zero fun h' => he (h i h'))

theorem message_add (hf : Playlist (w.need c) φ) (hg : Playlist (w.need c) ψ) :
    message c v L (φ + ψ) w t x = message c v L φ w t x + message c v L ψ w t x := /-impl-/ by
  unfold message
  rw [← (hf.summable hv hL).tsum_add (hg.summable hv hL)]
  exact tsum_congr fun i => pulse_add (fun x _ => hf.reg i x) (fun x _ => hg.reg i x)

theorem message_smul (hf : Playlist (w.need c) φ) (r : ℝ) :
    message c v L (r • φ) w t x = r • message c v L φ w t x := /-impl-/ by
  unfold message
  rw [← (hf.summable hv hL).tsum_const_smul]
  exact tsum_congr fun i => pulse_smul (fun x _ => hf.reg i x) r

/-- Period multiplication by grouping copies of the same profile. -/
theorem message_copies {n : ℕ} (hn : 0 < n) {φ : Profile} (hf : Valid φ) :
    message c v (n * L) (fun _ => copies c v L n φ) w t x =
      message c v L (fun _ => φ) w t x := /-impl-/ by
  have aux (n : ℕ) (u : ℝ) :
      pulse c v (copies c v L n φ) w u x =
        ∑ j ∈ Finset.range n, pulse c v φ w (u + -(j * L)) x := by
    have hlow {f : Profile} (h : Valid f) : COn (w.need c) f univ := h.smooth.lower le_top
    induction n with
    | zero => simp [copies, pulse_zero]
    | succ n ih =>
      rw [copies, Finset.sum_range_succ, ← copies, pulse_add (hlow (hf.copies ..))
        (hlow (hf.echo ..)), ih, pulse_echo (hlow hf), Finset.sum_range_succ]
  -- Reindex at original period to a block sum by div/mod.
  have : NeZero n := ⟨hn.ne'⟩
  let F (i : ℤ) := pulse c v φ w (t - i * L) x
  let e := (Int.divModEquiv n).symm
  have hs : Summable (fun p => F (e p)) := (e.summable_iff (f := F)).mpr (hf.playlist.summable hv hL)
  unfold message
  rw [← e.tsum_eq F, hs.tsum_prod]
  apply tsum_congr
  intro i
  rw [aux, ← Fin.sum_univ_eq_sum_range, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = F (i * n + (j.val : ℤ))
  unfold F
  congr 1
  push_cast
  ring

end

/-- At noncentral points use only the pulses at the base audience,
also in a whole neighborhood (in parameters). -/
theorem message_germ {P : Type} [TopologicalSpace P]
    {φ : P → Schedule} {p : P} {v : P → Rates}
    {L t : P → ℝ} {x : P → X 3}
    (hg : Good c (v p)) (hl : 0 < L p) (hx : x p ≠ focus)
    (hb : Tight B) (hf : ∀ᶠ q in 𝓝 p, ∀ n, tsupport (φ q n) ⊆ B)
    (hv : ContinuousAt v p) (hL : ContinuousAt L p)
    (ht : ContinuousAt t p) (hx' : ContinuousAt x p)
    {S : Finset ℤ} (hS : audience B (v p) (L p) (t p) (x p) ⊆ (S : Set ℤ)) :
    ∀ᶠ q in 𝓝 p, ∀ w,
      message c (v q) (L q) (φ q) w (t q) (x q) =
        ∑ n ∈ S, pulse c (v q) (φ q n) w (t q - n * L q) (x q) := /-impl-/ by
  filter_upwards [hf, (hv.prodMk (hL.prodMk (ht.prodMk hx'))).eventually
    (hb.audience_upper hg hl hx)] with q h hs
  exact fun w => message_sum (fun n hn he => hn (hS (hs (h n he))))

/-- For past-only schedules, silence on a neighborhood of a central point. -/
theorem message_past {P : Type} [TopologicalSpace P]
    {φ : P → Schedule} {p : P} {v : P → Rates}
    {L t : P → ℝ} {x : P → X 3}
    (hg : Good c (v p)) (hl : 0 < L p) (hx : x p = focus)
    (hb : Tight B) (hf : ∀ᶠ q in 𝓝 p, ∀ n, tsupport (φ q n) ⊆ B)
    (hs : ∃ m, ∀ᶠ q in 𝓝 p, ∀ n : ℤ, m ≤ n → φ q n = 0)
    (hv : ContinuousAt v p) (hL : ContinuousAt L p)
    (ht : ContinuousAt t p) (hx' : ContinuousAt x p) :
    ∀ᶠ q in 𝓝 p, ∀ w,
      message c (v q) (L q) (φ q) w (t q) (x q) = 0 := /-impl-/ by
  obtain ⟨m, hm⟩ := hs
  have hu := Radio.upper (x₀ := x p) (t₀ := t p) hb hg hl m
  simp only [ite_eq_left hx] at hu
  filter_upwards [hf, hm, (hv.prodMk (hL.prodMk (ht.prodMk hx'))).eventually hu] with q h hm hu
  intro w
  apply message_eq_zero
  intro n hn
  simp [hm n (hu (h n hn))] at hn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
