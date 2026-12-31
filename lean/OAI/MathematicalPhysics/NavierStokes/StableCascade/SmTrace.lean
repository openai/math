module

public import OAI.Analysis.Calculus.JetBounds.Interpolation
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SmoothPayloads
public import OAI.Analysis.AsymptoticField.ValuationHistory.Definition
public import OAI.Analysis.AsymptoticField.Array
public import OAI.Analysis.AsymptoticField.Magnitude
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac
import OAI.Analysis.AsymptoticField.Saturation

/-!
# Modeled histories and spatial grading

* `Pkt.view`: model packets and arrays at various grades (common ambient
  space of fields).
* `Breeze.trace`, `PktStream.trace`: read a modeled history at a hyperreal time.
* All-order budgets for raw fields or histories can be sharpened by
  interpolation. This helps to get closed conditions on the model:
  existence of representatives nice at higher grades.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade
open Analysis.AsymptoticField
open scoped FastCol

section

variable [Scale] {m k : ℕ} {R : RepresentativeSequence ℝ}

abbrev CPkt (m : ℕ) (R : RepresentativeSequence ℝ) := DCol (fun i => Pkt m (R i))

namespace Pkt

/-- View at lower grade (zero if raised). -/
def view (k : ℕ) : CPkt m R →L[𝓡] Col (Sm k) :=
  if k ≤ m then cLin _ _ (fun _ p => p.toSm.atOrder k) else 0

lemma tracks_view (h : k ≤ m) :
    LinDesc (view (m := m) (R := R) k) (fun _ p => p.toSm.atOrder k) := by
  rw [view, ite_eq_left h]
  exact .contract (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ p => p.norm_atOrder_le h)

lemma view_le (p : CPkt m R) (k) : ‖view k p‖ ≤ ‖p‖ := by
  by_cases h : k ≤ m
  · exact (tracks_view h).bound p
  simp [view, h]

variable {ι : RepresentativeSequence Type} [∀ i, Fintype (ι i)]

abbrev Array (m : ℕ) (R : RepresentativeSequence ℝ)
    (ι : RepresentativeSequence Type) [∀ i, Fintype (ι i)] :=
  ColArray ι (fun i => Pkt m (R i))

/-- View the whole packet array. -/
def viewAll (k : ℕ) : Array m R ι →L[𝓡] ColArray ι (fun _ => Sm k) :=
  if k ≤ m then cLin _ _ (fun _ p j => (p j).toSm.atOrder k) else 0

lemma tracks_viewAll (h : k ≤ m) :
    LinDesc (viewAll (m := m) (R := R) (ι := ι) k) (fun _ p j => (p j).toSm.atOrder k) := by
  rw [viewAll, ite_eq_left h]
  exact .contract (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ p => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
      ((p j).norm_atOrder_le h).trans (norm_le_pi_norm ..))

lemma viewAll_le (p : Array m R ι) (k) : ‖viewAll k p‖ ≤ ‖p‖ := by
  by_cases h : k ≤ m
  · exact (tracks_viewAll h).bound p
  simp [viewAll, h]

@[simp] lemma cget_viewAll (p : Array m R ι) (k) (j : Ultra ι) :
    cget (viewAll k p) j = view k (cget p j) := by
  by_cases h : k ≤ m
  · obtain ⟨_, hp⟩ := exists_represents p
    obtain ⟨_, hj⟩ := exists_represents j
    exact (((tracks_viewAll h).rep hp).cget hj).eq ((tracks_view h).rep (hp.cget hj))
  simp [viewAll, view, h]

end Pkt

namespace Breeze

/-- Modeled history as a path of model values. -/
def trace : Col (Breeze m) →L[𝓡] CCad (Sm m) := cLin _ _ (fun _ => cad)

lemma tracks_trace : LinDesc (trace (m := m)) (fun _ => cad) :=
  cLin_const _ _ cad.toContinuousLinearMap

@[simp] lemma norm_trace (p : Col (Breeze m)) : ‖trace p‖ = ‖p‖ := by
  obtain ⟨_, hp⟩ := exists_represents p
  exact (tracks_trace.rep hp).norm_eq_norm_of_ev hp (holds_of_all fun _ => rfl)

lemma trace_represents {p₀ : RepresentativeSequence (Breeze m)}
    {p : Col (Breeze m)} (hp : Represents p₀ p)
    {t₀ t} (ht : Represents t₀ t) :
    Represents (fun i => p₀ i (t₀ i)) (trace p t) :=
  Rep.atCad (tracks_trace.rep hp) ht

end Breeze

abbrev CStream (m : ℕ) (R : RepresentativeSequence ℝ) := DCol (fun i => PktStream m (R i))

namespace PktStream

/-- Read at hyperreal time, yielding a packet. -/
def trace (t : Hyper ℝ) : CStream m R →L[𝓡] CPkt m R :=
  cLin _ _ fun i p => p.pkt (t.seq i)

lemma tracks_trace (t : Hyper ℝ) :
    LinDesc (trace (m := m) (R := R) t) (fun i p => p.pkt (t.seq i)) :=
  .contract (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ p => p.norm_apply_le _)

lemma trace_represents {p₀} {p : CStream m R} (hp : Represents p₀ p)
    {t₀ t} (ht : Represents t₀ t) :
    Represents (fun i => (p₀ i).pkt (t₀ i)) (trace t p) := by
  have e := Hyper.mk_eq.mp (t.mk_seq.trans (show Hyper.mk t₀ = t from ht).symm)
  exact ((tracks_trace t).rep hp).congr (e.mono fun i h => congrArg _ h)

end PktStream

end

/-! ## All-order budgets -/

open Set
open scoped FastVector

/-- Automatic sharpening. A log price increasing at a fixed rate per order,
for every finite order; another estimate at low order; then the latter can be used
as new intercept (provided ordinary interpolation holds). -/
theorem sharpen_growth [Scale] {E : ℕ → Type} {D : ℕ → ℕ → Type}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ k i, SeminormedAddCommGroup (D k i)]
    {F : ∀ i, E i} {G : ∀ k i, D k i} {a b r : ℝ}
    (hi : ∀ k i, ‖G k i‖ ≤ interpCost 1 ^ (2 * k) * √(‖F i‖ * ‖G (2 * k) i‖))
    (hg : F ≼ scalePower b)
    (ha : ∀ k : ℕ, G k ≼ scalePower (a + r * k)) :
    ∀ k : ℕ, G k ≼ scalePower (b + r * k) := by
  -- Each application of interpolation halves the loss in the intercept.
  have step (n : ℕ) (d : ℝ) (h : a - b ≤ 2 ^ n * d) :
      ∀ k : ℕ, G k ≼ scalePower (b + d + r * k) := by
    induction n generalizing d with
    | zero => exact fun k => (ha k).mono_scalePower (by linarith)
    | succ n ih =>
      intro k
      have hC := holds_of_all (hi k)
      have h' := ih (2 * d) (by rwa [← mul_assoc, ← pow_succ]) (2 * k)
      push_cast at h'
      rw [mul_left_comm r 2] at h'
      growth [hg, h', hC]
  intro k
  rw [growth_iff_le_scalePower]
  intro e he
  obtain ⟨d, pos, lt⟩ := exists_between (sub_pos.mpr he)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((a - b) / d) one_lt_two
  exact growth_iff_le_scalePower.mp (step n d ((div_lt_iff₀ pos).mp hn).le k) _ (by linarith)

variable {m : ℕ} {a b : ℝ}

theorem Sm.interp (k : ℕ) {f : Sm m} (hf : ‖f‖ ≤ a) (h : ‖f.atOrder (2 * k)‖ ≤ b) :
    ‖f.atOrder k‖ ≤ interpCost 1 ^ (2 * k) * √(a * b) := by
  apply (Sm.norm_le_iff _).mpr
  intro x _
  have j := (Sm.norm_le_iff _).mp h
  exact (j.subset (subset_univ _)).interp_half one_pos
    (fun y _ => (f.norm_apply_le y).trans hf)

theorem Breeze.interp (k : ℕ) {f : Breeze m} (hf : ‖f‖ ≤ a) (h : ‖f.atOrder (2 * k)‖ ≤ b) :
    ‖f.atOrder k‖ ≤ interpCost 1 ^ (2 * k) * √(a * b) :=
  (norm_le_iff _).mpr fun t => Sm.interp k ((f.norm_apply_le t).trans hf)
    (((f.atOrder (2 * k)).norm_apply_le t).trans h)

theorem Breeze.sharpen_flat [Scale] {F : RepresentativeSequence (Breeze m)} (hb : F ≼ scalePower b)
    (ha : ∀ k : ℕ, (fun i => (F i).atOrder k) ≼ scalePower a) :
    ∀ k : ℕ, (fun i => (F i).atOrder k) ≼ scalePower b := by
  simpa only [zero_mul, add_zero] using sharpen_growth (G := fun k i => (F i).atOrder k)
    (fun k _ => interp k le_rfl le_rfl) (r := 0) (a := a) hb (by simpa)

/-- A condition on model vectors: there should be a representative which
meets a schedule of log prices indexed by grade, up to adding some constant.
If the constant can then be sharpened automatically in terms of the model
norm, this condition is closed (by saturation). -/
theorem isClosed_price [Scale]
    {X : Type} {E : ℕ → Type} [Model X E]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [ModelNorm X E]
    {D : ℕ → ℕ → Type} [∀ k i, SeminormedAddCommGroup (D k i)]
    (read : ∀ k i, E i → D k i) (r : ℕ → ℝ)
    {S : Set X}
    (hs : ∀ ⦃x⦄, x ∈ S → ∀ a, ‖x‖ ≤ Real.exp a →
      ∃ F, Represents F x ∧ ∀ k, (fun i => read k i (F i)) ≼ scalePower (a + r k))
    (mk : ∀ ⦃x F⦄, Represents F x → ∀ a,
      (∀ k, (fun i => read k i (F i)) ≼ scalePower (a + r k)) → x ∈ S) :
    IsClosed S := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨x₀, hx₀⟩ := exists_represents x
  let a := ‖x‖
  -- Seeking one representative with the target prices and arbitrary closeness to x₀.
  let P (k : ℕ) (F : ∀ i, E i) := F - x₀ ≼ scalePower (-k) ∧
    (fun i => read k i (F i)) ≼ scalePower (a + r k)
  have ok : ∃ F, ∀ k, P k F := by
    apply saturation (fun k => by unfold P; ns_closed)
    intro n
    obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.mp hx _ (Real.exp_pos (-n))
    have hy' : ‖y‖ ≤ Real.exp a := calc
      _ ≤ ‖x‖ + dist x y := by simpa using dist_triangle 0 x y
      _ ≤ a + 1 := add_le_add le_rfl (d.le.trans (Real.exp_le_one_iff.mpr (by simp)))
      _ ≤ _ := Real.add_one_le_exp _
    obtain ⟨F, hF, c⟩ := hs hy _ hy'
    rw [dist_comm, dist_eq_norm] at d
    exact ⟨F, fun k hk => ⟨((hF.sub hx₀).norm_le_exp_iff.mp d.le).mono_scalePower (by gcongr), c k⟩⟩
  obtain ⟨F, hF⟩ := ok
  refine mk (hx₀.congr_rapid ?_) a (fun k => (hF k).2)
  intro b
  obtain ⟨k, hk⟩ := exists_nat_gt (-b)
  exact (hF k).1.mono_scalePower (by linarith)

/-! ## Spatial oscillation -/

/-- Deviation from the spatial constant (value at 0). -/
def Sm.swing : Sm m →L[ℝ] Sm m :=
  let c : R3 →ₗᵢ[ℝ] Sm m :=
    ⟨⟨⟨Sm.const, fun _ _ => rfl⟩, fun _ _ => rfl⟩, Sm.norm_const⟩
  ContinuousLinearMap.id _ _ - c.toContinuousLinearMap.comp (Sm.eval 0)

lemma Sm.swing_norm (x : Sm m) : ‖Sm.swing x‖ ≤ 2 * ‖x‖ := by
  rw [two_mul]
  exact (norm_sub_le x (Sm.const (x 0))).trans (add_le_add le_rfl
    ((Sm.norm_const _).trans_le (x.norm_apply_le 0)))

namespace Breeze

/-- Spatial oscillation of a whole history. -/
def gusts (f : Breeze m) : Breeze m :=
  mk (fun t => Sm.swing (f t)) fun k => (f.isCad_all k).map Sm.swing.continuous

@[simp] theorem gusts_apply (f : Breeze m) (t) : f.gusts t = Sm.swing (f t) := rfl

@[simp] theorem gusts_atOrder (f : Breeze m) (k) : f.gusts.atOrder k = (f.atOrder k).gusts := rfl

lemma growth_gusts [Scale] {F : RepresentativeSequence (Breeze m)} (h : F ≼ scalePower a) :
    (fun i => (F i).gusts) ≼ scalePower a := by
  have u : Ev i, ‖(F i).gusts‖ ≤ 2 * ‖F i‖ :=
    holds_of_all fun i => (norm_le_iff _).mpr fun t => (Sm.swing_norm _).trans
      (mul_le_mul_of_nonneg_left ((F i).norm_apply_le t) (by norm_num))
  growth [u, h]

theorem sharpen_osc [Scale] {F : RepresentativeSequence (Breeze m)}
    (hb : (fun i => (F i).gusts) ≼ scalePower b)
    (ha : ∀ k : ℕ, (fun i => (F i).atOrder k) ≼ scalePower a) :
    ∀ k : ℕ, (fun i => (F i).gusts.atOrder k) ≼ scalePower b := by
  apply sharpen_flat (a := a) hb
  intro k
  simp only [gusts_atOrder]
  exact growth_gusts (ha k)

end Breeze

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
