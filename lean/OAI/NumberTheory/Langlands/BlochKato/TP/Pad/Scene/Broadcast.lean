module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scene.Budget

/-!
# Streaming letters
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

namespace Scene
variable {A : Chart P} {w : Widths} {l : Script P} (S : Scene A w l)

def stream (t : ℕ → l.T) : S.R :=
  S.T.val (fun i => (S.X i).letter (t (S.n i)))

theorem rep_stream (t : ℕ → l.T) :
    ∀ᶠ ω in S.T.env, S.rep (S.stream t) ω = (S.src ω).letter (t (S.index ω)) :=
  S.T.rep_val (.of_forall fun i => (S.X i).singing.fixed (t (S.n i)))

private theorem int (n : ℤ) : ∀ᶠ ω in S.T.env, S.rep n ω = n := by
  induction n using Int.induction_on with
  | zero => simpa using S.zero
  | succ n ih =>
    filter_upwards [ih, S.add (n : ℤ) 1, S.one] with _ h e f
    rw [Int.cast_add, Int.cast_add, Int.cast_one, Int.cast_one, e, f, h]
  | pred n ih =>
    filter_upwards [ih, S.sub (-(n : ℤ) : ℤ) 1, S.one] with _ h e f
    rw [Int.cast_sub, Int.cast_sub, Int.cast_one, Int.cast_one, e, f, h]

private theorem word {D : Type} (t : D → ℕ → l.T) (p : Spec.Word D) :
    ∀ᶠ ω in S.T.env, S.rep (p.eval (fun a => S.stream (t a))) ω =
      p.eval (fun a => (S.src ω).letter (t a (S.index ω))) := by
  induction p with
  | atom => exact S.rep_stream _
  | int n => exact S.int n
  | add p q hp hq =>
    simp only [Spec.Word.eval]
    exact (((S.add (p.eval _) (q.eval _)).and hp).and hq).mono fun ω h =>
      h.1.1.trans (congrArg₂ _ h.1.2 h.2)
  | mul p q hp hq =>
    simp only [Spec.Word.eval]
    exact (((S.mul (p.eval _) (q.eval _)).and hp).and hq).mono fun ω h =>
      h.1.1.trans (congrArg₂ _ h.1.2 h.2)

variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]

private theorem stream_mem {t : ℕ → l.T} {d : Cost P}
    (h : ∀ᶠ n in atTop, l.charge (t n) ≤ d) :
    S.stream t ∈ S.B.box d := by
  refine S.mem_box.mpr fun ε hε => ?_
  filter_upwards [S.rep_stream t, S.eventually h] with ω e h
  rw [e]
  exact (S.src ω).letter_room S.K ((restrict_mono _ h).trans (S.K.le_pad _ hε.le))

private theorem converge (u : Cost P) {a : ℕ → ℝ} {r δ : ℝ}
    (ha : Tendsto a atTop (𝓝 r)) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, a n • u ≤ r • u + δ • |u| := by
  filter_upwards [ha.eventually (Metric.ball_mem_nhds r hδ)] with n h
  apply sub_le_iff_le_add'.mp
  refine (sub_smul (a n) r u).symm.trans_le ?_
  have h' : |a n - r| ≤ δ := by simpa [Real.dist_eq] using h.le
  refine le_trans ?_ (smul_le_smul_of_nonneg_right h' (abs_nonneg u))
  rcases le_total 0 (a n - r) with hn | hn
  · rw [abs_of_nonneg hn]
    exact smul_le_smul_of_nonneg_left (le_abs_self _) hn
  · have eq : (a n - r) • u = |a n - r| • (-u) := by
      rw [abs_of_nonpos hn]
      exact (neg_smul_neg (a n - r) u).symm
    exact eq.trans_le (smul_le_smul_of_nonneg_left (neg_le_abs u) (abs_nonneg _))

theorem broadcasting : Broadcasting S.B S.E S.stream l.charge l.eqnAt where
  static t a x := by
    change S.spectrum.cut a _ = S.stream t * S.spectrum.cut a x
    apply S.eq
    filter_upwards [S.cut a (S.stream t * x), S.cut a x, S.rep_stream t, S.mul (S.stream t) x,
      S.mul (S.stream t) (S.spectrum.cut a x)] with ω h1 h2 h3 h4 h5
    rw [h1, h4, h5, h2, h3]
    exact (S.src ω).singing.static _ a _
  fixed t := S.T.smul_val (.of_forall fun i => (S.X i).singing.fixed (t (S.n i)))
  mem {t u r a} ha ht := S.box_closed fun _ hδ => S.stream_mem
    ((ht.and (converge u ha hδ)).mono fun _ h => h.1.trans_le h.2)
  eval p hp := by
    apply S.eq
    filter_upwards [S.word (fun t => t) p, S.eventually hp, S.zero] with ω h hp e
    exact h.trans ((hp _ (S.src ω).singing.eval).trans e.symm)

theorem singing : Singing S.B S.E (fun t => S.stream (fun _ => t)) l.charge l.eqn where
  static t := S.broadcasting.static _
  fixed t := S.broadcasting.fixed _
  mem t := S.stream_mem (.of_forall fun _ => le_rfl)
  eval p hp := by
    classical
    have lev : ∀ᶠ n in atTop, ∀ t ∈ p.vars.toFinset, l.level t ≤ n :=
      (eventually_all_finset _).mpr fun _ _ => eventually_ge_atTop _
    apply S.eq
    filter_upwards [S.word (fun t _ => t) p, S.eventually lev, S.zero] with ω h hl e
    exact h.trans (((S.src ω).singing.eval p
      ⟨hp, fun _ ht => hl _ (List.mem_toFinset.mpr ht)⟩).trans e.symm)

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
