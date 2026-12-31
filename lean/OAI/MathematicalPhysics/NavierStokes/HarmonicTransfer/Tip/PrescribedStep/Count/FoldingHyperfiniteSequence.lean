module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Statement
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip.PrescribedStep

open Function Set Analysis.AsymptoticField Filter Metric
open scoped Topology FastCol

variable [Scale]

namespace Count

open StepCount

variable (n : Count) {i : 𝓡}

theorem pay {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {f : 𝓡 → E} (hf : NearlyInternalOn f n.idx)
    {A : ℝ} (hb : ∀ j ∈ n.idx, ‖f j‖ ≤ A * ‖(n : 𝓡)⁻¹‖) (hi : i ∈ n.times) :
    ‖total f i‖ ≤ A := by
  refine (n.norm_total hf hb hi).trans ?_
  rw [norm_inv, mul_left_comm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr n.pos.ne'), mul_one]

variable {n}

abbrev Steps := 𝓡 → AsymptoticVector3 → AsymptoticVector3

def kick (p : Steps) (y : 𝓡 → AsymptoticVector3) (i : 𝓡) := p i (y i) - y i

def iterate (p : Steps) (x : AsymptoticVector3) : ℕ → 𝓡 → AsymptoticVector3
  | 0 => fun _ => x
  | k + 1 => fun i => x + total (kick p (iterate p x k)) i

/-- The prefix composition candidate; see Small.start/step/unique. -/
@[no_expose] def fold (p : Steps) (i : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  limUnder atTop (fun k => iterate p x k i)

/-- Cost A < width 1/r. Steps on n.idx; fold on n.times. -/
structure Small (n : Count) (r A : ℝ) (p : Steps) : Prop where
  nonneg : 0 ≤ A
  tiny : A < r⁻¹
  ni : NearlyInternalOn (uncurry p) (n.idx ×ˢ univ)
  span i : i ∈ n.idx → Span r⁻¹ (p i)
  bound i : i ∈ n.idx → ∀ x, ‖p i x - x‖ ≤ A * ‖(n : 𝓡)⁻¹‖

variable {r A : ℝ} {p : Steps}

namespace Small

variable (h : n.Small r A p)

include h

theorem pos : 0 < r := inv_pos.mp (h.nonneg.trans_lt h.tiny)

theorem rate : A * r < 1 := (lt_inv_mul_iff₀' h.pos).mp (by simpa using h.tiny)

theorem limit : Tendsto (fun k : ℕ => (A * r) ^ k * A) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg h.nonneg h.pos.le) h.rate).mul_const A

variable {y z : 𝓡 → AsymptoticVector3} {d : ℝ}

theorem ni_kick (hy : NearlyInternalOn y n.times) : NearlyInternalOn (kick p y) n.idx :=
  let g := hy.mono (fun _ hj => n.sub hj)
  (h.ni.comp (NearlyInternalOn.id.prod g) (fun _ hj => ⟨hj, trivial⟩)).sub g

theorem cost (hy : NearlyInternalOn y n.times) (hi : i ∈ n.times) :
    ‖total (kick p y) i‖ ≤ A :=
  n.pay (h.ni_kick hy) (fun j hj => h.bound j hj _) hi

theorem contract (hy : NearlyInternalOn y n.times) (hz : NearlyInternalOn z n.times)
    (hd : ∀ j ∈ n.times, ‖y j - z j‖ ≤ d) (hi : i ∈ n.times) :
    ‖total (kick p y) i - total (kick p z) i‖ ≤ A * r * d := by
  have ny := h.ni_kick hy
  have nz := h.ni_kick hz
  rw [total, total, ← isum_sub (ny.mono (n.init' hi)) (nz.mono (n.init' hi))]
  refine n.pay (ny.sub nz) (fun j hj => ?_) hi
  apply (((h.span j hj).sub Span.id).lip h.pos (h.bound j hj) _ _).trans
  rw [mul_right_comm A, mul_right_comm _ ‖(n : 𝓡)⁻¹‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd j (n.sub hj))
    (mul_nonneg h.nonneg h.pos.le)) (norm_nonneg _)

theorem iter_series (k : ℕ) :
    NearlyInternalOn (fun q => iterate p q.2 k q.1) (n.times ×ˢ univ) := by
  induction k with
  | zero => exact NearlyInternalOn.id.snd
  | succ k ih =>
    simp only [iterate]
    refine NearlyInternalOn.id.snd.add (n.ni_total ?_ NearlyInternalOn.id.fst (fun _ h => h.1))
    have nf := ih.comp (S := (n.times ×ˢ univ) ×ˢ n.idx)
      (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.snd) fun _ h => ⟨n.sub h.2, trivial⟩
    exact (h.ni.comp (NearlyInternalOn.id.snd.prod nf) (fun _ h => ⟨h.2, trivial⟩)).sub nf

theorem ni_iterate (x : AsymptoticVector3) (k : ℕ) : NearlyInternalOn (iterate p x k) n.times :=
  (h.iter_series k).holdRight trivial

variable (x : AsymptoticVector3)

theorem iter_cost (k : ℕ) (hi : i ∈ n.times) :
    ‖iterate p x k i - x‖ ≤ A := by
  cases k with
  | zero => simpa [iterate] using h.nonneg
  | succ k =>
    rw [iterate, add_sub_cancel_left]
    exact h.cost (h.ni_iterate ..) hi

-- Compare with any other sequence following the recurrence
-- (instantiate as a tail of our sequence, or a fixed point).
theorem geometric {w : ℕ → 𝓡 → AsymptoticVector3} (nw : ∀ m, NearlyInternalOn (w m) n.times)
    (b : ∀ j ∈ n.times, ‖w 0 j - x‖ ≤ A)
    (s : ∀ m, ∀ j ∈ n.times, w (m + 1) j = x + total (kick p (w m)) j)
    (k : ℕ) (hi : i ∈ n.times) :
    ‖w k i - iterate p x k i‖ ≤ (A * r) ^ k * A := by
  induction k generalizing i with
  | zero => simpa [iterate] using b i hi
  | succ k ih =>
    rw [s k i hi, iterate, add_sub_add_left_eq_sub, pow_succ', mul_assoc]
    exact h.contract (nw k) (h.ni_iterate ..) (fun _ => ih) hi

theorem tends (hi : i ∈ n.times) :
    Tendsto (fun k => iterate p x k i) atTop (𝓝 (fold p i x)) ∧
      ∀ k, ‖fold p i x - iterate p x k i‖ ≤ (A * r) ^ k * A := by
  refine limit_of_le h.limit (fun k l le => ?_)
  rw [← Nat.sub_add_cancel le]
  exact h.geometric x (w := fun m => iterate p x (l - k + m)) (fun _ => h.ni_iterate ..)
    (fun _ => h.iter_cost x _) (fun m j _ => by rw [Nat.add_succ, iterate]) k hi

theorem displacement (hi : i ∈ n.times) :
    ‖fold p i x - x‖ ≤ A := by
  simpa [iterate] using (h.tends x hi).2 0

theorem ni_fold : NearlyInternalOn (uncurry (fold p)) (n.times ×ˢ univ) :=
  niOn_of_tendstoUniformlyOn h.iter_series
    (squeeze_uniformlyOn h.limit fun k _ hz => (h.tends _ hz.1).2 k)

theorem path : NearlyInternalOn (fun j => fold p j x) n.times :=
  h.ni_fold.holdRight trivial

theorem equation (hi : i ∈ n.times) :
    fold p i x = x + total (kick p (fun j => fold p j x)) i := by
  have shift := tendsto_add_atTop_nat 1
  refine tendsto_nhds_unique ((h.tends x hi).1.comp shift)
    (squeeze_norm_sub (h.limit.comp shift) fun k => ?_)
  rw [comp_apply, iterate, add_sub_add_left_eq_sub, comp_apply, pow_succ', mul_assoc]
  exact h.contract (h.path x) (h.ni_iterate x k) (fun _ hj => (h.tends x hj).2 k) hi

theorem start : fold p 0 x = x := by
  rw [h.equation x n.zero, total_zero, add_zero]

theorem step (hi : i ∈ n.idx) :
    fold p (i + 1) x = p i (fold p i x) := by
  rw [h.equation x (n.succ hi), n.total_step (h.ni_kick (h.path x)) hi, ← add_assoc,
    ← h.equation x (n.sub hi)]
  exact add_sub_cancel ..

theorem unique (hy : NearlyInternalOn y n.times) (hy0 : y 0 = x)
    (hs : ∀ j ∈ n.idx, y (j + 1) = p j (y j))
    (hi : i ∈ n.times) :
    fold p i x = y i := by
  have eq {i} (hi : i ∈ n.times) : y i = x + total (kick p y) i := by
    rw [n.total_diff (f := kick p y) hy (fun j hj => by rw [hs j hj]; rfl) hi,
      hy0, add_sub_cancel]
  refine tendsto_nhds_unique (h.tends x hi).1 (squeeze_norm_sub h.limit fun k => ?_)
  refine h.geometric x (w := fun _ => y) (fun _ => hy) ?_ (fun _ _ => eq) k hi
  intro j hj
  rw [eq hj, add_sub_cancel_left]
  exact h.cost hy hj

omit h in
/-- Plot dependence. The initial point can vary analytically in a
width ball. We have a uniform displacement estimate on each Picard
iterate; this keeps us in the same ball, so the induction goes through.
No NI in the plot parameter needed. -/
theorem disc {p : 𝓡 → Steps}
    (hs : ∀ z, ‖z‖ < 1 → n.Small r A (p z))
    (hd : ∀ j ∈ n.idx, ∀ y, Disc (fun z => p z j y))
    (hi : i ∈ n.times) {f : 𝓡 → AsymptoticVector3} (hf : Disc f)
    (hm : ∀ z, ‖z‖ < 1 → f z ∈ ball x r⁻¹) :
    Disc (fun z => fold (p z) i (f z)) := by
  have it (k : ℕ) : Disc (fun z => iterate (p z) (f z) k i) := by
    induction k generalizing i with
    | zero => exact hf
    | succ k ih =>
      simp only [iterate, total]
      refine hf.add (Disc.isum (fun j hj => ?_)
        (fun z hz => ((hs z hz).ni_kick ((hs z hz).ni_iterate ..)).mono (n.init' hi)))
      have hj' := n.init' hi hj
      refine disc_diag_of_rigOn (f := fun z y => p z j y - y)
        (fun z hz => (((hs z hz).span j hj').sub Span.id) x)
        (fun y _ => (hd j hj' y).sub (.const y))
        (fun z hz y _ => (hs z hz).bound j hj' y)
        (ih (n.sub hj')) ?_
      intro z hz
      have h := hs z hz
      exact mem_ball_iff_norm.mpr (um_trans_lt
        ((h.iter_cost _ _ (n.sub hj')).trans_lt h.tiny) (mem_ball_iff_norm.mp (hm z hz)))
  exact Disc.of_tendsto it fun z hz => ((hs z hz).tends _ hi).1

theorem span_fold (hi : i ∈ n.times) : Span r⁻¹ (fold p i) :=
  fun x _ hf hm => disc x (p := fun _ => p) (fun _ _ => h) (fun _ _ _ => Disc.const _) hi hf hm

theorem ni_space (hi : i ∈ n.times) : NearlyInternal (fold p i) :=
  h.ni_fold.holdLeft hi

theorem reg (hi : i ∈ n.times) : Regular (fold p i) :=
  (h.span_fold hi).reg (inv_pos.mpr h.pos) (h.ni_space hi)

theorem jet (hi : i ∈ n.times) (x) :
    JetBound {v | ‖v‖ ≤ r⁻¹} (fold p i - id) x A :=
  ((h.span_fold hi).sub Span.id).jet (inv_pos.mpr h.pos) ((h.ni_space hi).sub .id)
    (fun y => h.displacement y hi) x

end Small
end Count

end HarmonicTransfer.Tip.PrescribedStep

end

end OAI.MathematicalPhysics.NavierStokes
