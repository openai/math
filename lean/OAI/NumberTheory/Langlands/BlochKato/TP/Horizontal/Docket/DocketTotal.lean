module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Docket.DocketStitch

/-!
# Adding up the horizontal defect docket
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Y Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {V : Type} [AddCommGroup V] {E : Point} {T X : Type}
    [AddCommGroup T] [Module E.R T] [AddCommGroup X] [Module E.R X] {s : Board K V E T X}

namespace Docket

variable {ι : Type} [Fintype ι] (B : Docket s ι)

/-- Geometric conditions to apply charged Y. -/
structure Crew : Prop where
  uses : s.uses B.x
  uses' : s.uses B.y
  ne : B.x ≠ B.y
  P_nn : 0 ≤ B.P
  Q_nn : 0 ≤ B.Q
  α_ge : 1 ≤ B.α
  β_ge : 1 ≤ B.β
  fair (i) : ∃ τ, s.fair (B.e i) τ ∧ τ < 1 + Pole.width B.P ∧ τ < 1 + Pole.width B.Q
  cover (i v) (hv : v ∈ B.S) : s.cover (B.e i) v B.α B.β

/-- Conditions on markers and trial weights to apply charged Y. -/
structure Tune (q d : ℝ) : Prop where
  root : s.wt B.p = 1
  leaf (j) : s.wt (B.leaf j) = 1
  q_ge : 2 ≤ q
  d_ge : 1 ≤ d
  a_pos : 0 < B.a
  good (i) : ∃ tag, (B.trial i).Good q d tag
  pair (i) (z) (hz : 0 < B.e i z) :
    s.pair (B.a • (B.trial i).b • B.p)
      (-(B.a • ∑ j, (B.trial i).c j • B.leaf j)) z ≤ 1 / q

/-- Part of the total obtained by summing charges. -/
def pressure [Fintype B.Tooth] (C : ℕ) : ℝ :=
  C * s.price * ∑ i, ((B.e i).mass + (B.e i).moment)

/-- Cut parameter we'll use. -/
def capH [Fintype B.Tooth] (C : ℕ) (rows : ℝ) : ℝ :=
  2 + |B.pressure C| * (1 + B.S.card * B.α) * rows

variable {B} {q d : ℝ} {C : ℕ}
  {H e : ℝ} {t : T}

private lemma force_heard (Y : s.Bridges ι C B.Z)
    (g : B.Crew) (tune : B.Tune q d)
    (he : 1 ≤ e) (ht : s.small (e*q) t)
    (hH : 2 ≤ H) (i : B.Tooth) :
    E.Force
      (C * s.price * ((B.e i).mass + (B.e i).moment) *
        (1/q + (B.S.card * B.α) / H))
      (fun m => B.Heard i (m • t) ((e*q)*(q^2*d)*H^C)) := by
  obtain ⟨τ, fair, fits, fits'⟩ := g.fair i
  obtain ⟨_,good⟩ := tune.good i
  have hr : 1 ≤ q^2*d := by growth [tune.q_ge,tune.d_ge]
  have hu : 0 ≤ 1/q := by growth [tune.q_ge]
  have ht' : 1 ≤ e*q := by growth [he,tune.q_ge]
  have y := Y g.uses g.uses' g.ne fair tune.root tune.leaf
    _ _ _ hr (Weight.Good.b_bound good) (Weight.Good.c_bound good)
    (Weight.Good.f_bound good) tune.a_pos hu (tune.pair i)
    g.P_nn g.Q_nn fits fits' B.S (fun _ => B.α) (fun _ => B.β)
    (fun v hv => ⟨g.α_ge, g.β_ge, g.cover i v hv⟩) ht' ht hH
  simp only [Finset.sum_const, nsmul_eq_mul] at y
  simp only [Heard, signal_apply]
  exact y

variable [Fintype B.Tooth]

lemma force_total (Y : s.Bridges ι C B.Z)
    (g : B.Crew) (tune : B.Tune q d)
    (he : 1 ≤ e) (ht : s.small (e*q) t) (hH : 2 ≤ H) :
    E.Force (B.pressure C * (1/q + (B.S.card * B.α) / H))
      (fun m => ∀ i, B.Heard i (m • t) ((e*q)*(q^2*d)*H^C)) := by
  unfold pressure
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Point.Force.pi (force_heard Y g tune he ht hH)

/-- If q is large enough compared to the computed budget, we can
force the horizontal defect with cost the reciprocal of batch size. -/
theorem force_solvent (Y : s.Bridges ι C B.Z)
    (order : B.Orderly) (g : B.Crew) (tune : B.Tune q d)
    {r : ℝ} (hr : 0 < r) (budget : (B.capH C r)^(C+1) ≤ q)
    (he : 1 ≤ e) (ht : s.small (e*q) t) (cap : e*q^4*d ≤ B.cap) :
    E.Force (1 / r) (fun m => B.Solvent (m • t)) := by
  have ha : 0 ≤ B.S.card * B.α := mul_nonneg (by positivity) (by linarith [g.α_ge])
  have hH : 2 ≤ B.capH C r := le_add_of_nonneg_right (by positivity)
  have pow1 := one_le_pow₀ (n := C) (show 1 ≤ B.capH C r by linarith)
  rw [pow_succ] at budget
  refine ((force_total Y g tune he ht hH).mono ?_).imp ?_
  · have fee : |B.pressure C| * (1 + B.S.card * B.α) * r ≤ B.capH C r :=
      le_add_of_nonneg_left (by norm_num)
    have hq := tune.q_ge
    calc
      _ ≤ |B.pressure C| * (1/(B.capH C r) + (B.S.card * B.α) / B.capH C r) := by
          refine mul_le_mul (le_abs_self _) (add_le_add_left ?_ _) (by positivity) (by positivity)
          growth [hH,pow1,budget]
      _ ≤ _ := by
          rw [← add_div, ← mul_div_assoc, div_le_div_iff₀ (by linarith) hr, one_mul]
          exact fee
  · intro m h
    refine solvent_of_heard order ?_ (le_trans ?_ cap) h
    · growth [he,tune.q_ge,tune.d_ge,pow1]
    · growth [he,tune.q_ge,tune.d_ge,hH,pow1,budget]

end Docket

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
