module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.B.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Disp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program.ClimbCost


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row H2 MeasureTheory _root_.Filter Filter Topology
open scoped Classical

variable {A : Slot} [Live A] {s : Profile A} {e : Env}

theorem Env.Ready.climb (hs : e.RMS s) : e.Ready (e.climb s) := by exact Program.ready_climb hs

theorem Env.drift_climb (hs : e.RMS s) :
    e.drift (e.climb s) = ∫ x, x ∂(e.spectrum s) := by
  rw [Env.drift, Place.tally_jac_climb, e.ζ_cash.mpr hs.mean]
  simp

namespace Cloud

/-- Stable under phases depending on the profile. Formulated using carry;
to prove by invariance as GL action use `Matches.act`. -/
@[expose] def Attuned (X : Cloud e A) (s : Profile A) : Prop :=
  ∀ z : ℕ → ℝ → ℂ, (∀ i t, ‖z i t‖ = 1) →
    X.Carry (diagOp fun i a => z i (s i a)) X

namespace Attuned
variable {X : Cloud e A}

theorem zero : Attuned (0 : Cloud e A) s :=
  fun _ h => Carry.free .refl (.diag_one (Eventually.of_forall fun _ _ => (h _ _).le))

theorem map (h : X.Attuned s) (f : ℝ → ℝ) : X.Attuned (s.map f) :=
  fun z hz => h (fun i => z i ∘ f) (fun _ _ => hz _ _)

private theorem phases (a : ℝ) (ha : |a| ≤ 1) :
    ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ z + w = a := by
  let b := a / 2
  let z : ℂ := ⟨b, √(1-b^2)⟩
  have hb : 0 ≤ 1 - b^2 := by dsimp [b]; nlinarith [sq_abs a, abs_nonneg a]
  have hn : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    change b*b + √(1-b^2)*√(1-b^2) = _
    rw [Real.mul_self_sqrt hb]
    ring
  refine ⟨z, (starRingEnd ℂ) z, hn, by simp [hn], ?_⟩
  apply Complex.ext <;> simp [z, b]

theorem contracts (h : X.Attuned s) (f : ℕ → ℝ → ℝ) (hf : ∀ i t, |f i t| ≤ 1) :
    X.Carry (diagOp fun i a => f i (s i a)) X := by
  choose z w hz hw he using fun i t => phases _ (hf i t)
  have k := (h z hz).add (h w hw)
  rw [← diagOp_add] at k
  convert k using 2
  funext
  simp [he]

private theorem compare (h : X.Attuned s) {f g : ℝ → ℝ}
    (hf : e.RMS (s.map f)) (hg : e.RMS (s.map g)) (k : ∀ x, f x ≤ g x) :
    act (e.climb (s.map f)) X ≤ act (e.climb (s.map g)) X := by
  rw [← carry_act_iff (.climb hf)]
  have r := h.contracts (fun i x => e.budget (f x - g x) i) (fun i x => by
    rw [abs_of_pos (e.budget_pos ..), ← e.budget_zero i]
    exact e.budget_mono (sub_nonpos.mpr (k x)) _)
  change X.Carry (e.climb (s.map f - s.map g)).mat X at r
  have u := r.mm (Matches.act (.climb hg) X).fwd
  rw [← BasisChange.mul_mat, ← Place.climb_add, add_sub_cancel] at u
  exact u

theorem join (h : X.Attuned s) (hs : e.RMS s) (t : ℝ) :
    act (e.climb s) X ⊔ shift t X =
      act (e.climb (s ⊔ Profile.flat t)) X := by
  have ht := Place.RMS.flat (A:=A) (p:=e.toPlace) t
  rw [← act_lift, ← Place.climb_flat]
  apply le_antisymm
  · exact sup_le
      (h.compare (f:=id) (g:=fun x => max x t) hs (hs.sup ht) (fun _ => le_max_left ..))
      (h.compare (f:=fun _ => t) (g:=fun x => max x t) ht (hs.sup ht) (fun _ => le_max_right ..))
  rw [← carry_act_iff (.climb (hs.sup ht))]
  have k :=
    (((h.contracts (fun _ x => if t ≤ x then 1 else 0) (by intros; split <;> simp)).mm
      (Matches.act (.climb hs) X).fwd).mono le_rfl le_sup_left).add
    (((h.contracts (fun _ x => if t ≤ x then 0 else 1) (by intros; split <;> simp)).mm
      (Matches.act (.climb ht) X).fwd).mono le_rfl le_sup_right)
  simp only [Place.climb_mat, ← diagOp_mul, ← diagOp_add] at k
  rw [Place.climb_mat]
  convert k using 2
  funext i a
  simp
  split
  · simp [max_eq_left ‹_›]
  · simp [max_eq_right (le_of_not_ge ‹_›)]

theorem displacement (h : X.Attuned s) (hs : e.RMS s) :
    disp X (act (e.climb s) X) = e.spectrum s := by
  refine disp_eq hs.spectrum_int fun t => ?_
  have ht := hs.sup (Place.RMS.flat t)
  rw [gap, h.join hs, vol_act (.climb ht), Env.drift_climb ht, vol_shift, mass_eq]
  have hv := (hs.call t).add_const t
  have he := tendsto_nhds_unique_of_eventuallyEq ht.mean hv (Eventually.of_forall fun i => by
    rw [show s ⊔ Profile.flat t = s.map (fun x => (x-t)⁺) + Profile.flat t by
      ext; simp [posPart_def]; grind]
    simp)
  rw [he]
  ring

theorem dist_sq (h : X.Attuned s) (hs : e.RMS s) :
    dist X (act (e.climb s) X) ^ 2 = ∫ x, x ^ 2 ∂(e.spectrum s) := by
  rw [← (near X _).disp_sq, h.displacement hs]

theorem dist_eq_zero_base (h : X.Attuned s) (hs : e.RMS s) :
    dist X (act (e.climb s) X) = dist (0 : Cloud e A) (act (e.climb s) 0) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, h.dist_sq hs, zero.dist_sq hs]

theorem dist_sq_le (h : X.Attuned s) {B}
    (hb : ∀ᶠ i in e.u, Profile.avg (s ^ 2) i ≤ B) :
    dist X (act (e.climb s) X) ^ 2 ≤ B := by
  have hs : e.RMS s := ⟨_, hb⟩
  rw [h.dist_sq hs]
  exact (moment_closed (B:=B) (continuous_id.pow 2) (fun x => sq_nonneg x) hs.tendsto
    (hb.mono fun _ hi =>
      ⟨s.integrable_empirical .., by rw [Profile.empirical_integral]; exact hi⟩)).2

theorem dist_sq_le_lim (h : X.Attuned s) {B}
    (hb : Tendsto (Profile.avg (s ^ 2)) e.u (𝓝 B)) :
    dist X (act (e.climb s) X) ^ 2 ≤ B := by
  rw [h.dist_sq (.of_tendsto hb)]
  exact Place.RMS.spectrum_sq_le hb

theorem smul (h : X.Attuned s) (a : ℝ) : X.Attuned (a • s) := h.map (a * ·)

private theorem spectrum_smul (hs : e.RMS s) (a : ℝ) :
    (e.spectrum (a • s) : Measure ℝ) = Measure.map (a * ·) (e.spectrum s) := by
  have hf : Continuous (a * ·) := by fun_prop
  have hw := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hs.tendsto hf
  suffices e.spectrum (a • s) = (e.spectrum s).map (a * ·) by
    rw [this, ProbabilityMeasure.toMeasure_map]
  refine tendsto_nhds_unique_of_eventuallyEq (hs.smul a).tendsto hw
    (Eventually.of_forall fun i => ?_)
  apply Subtype.ext
  change ((a • s).empirical i : Measure ℝ) = ((s.empirical i).map (a * ·) : Measure ℝ)
  rw [ProbabilityMeasure.toMeasure_map]
  ext t ht
  rw [Measure.map_apply hf.measurable ht]
  simp [Profile.empirical, Measure.coe_finsetSum, Measure.dirac_apply, Set.indicator]

theorem dist_smul (h : X.Attuned s) (hs : e.RMS s) (a : ℝ) :
    dist X (act (e.climb (a • s)) X) = |a| * dist X (act (e.climb s) X) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs,
    (h.smul a).dist_sq (hs.smul a), h.dist_sq hs,
    spectrum_smul hs, integral_map (by fun_prop) (by fun_prop)]
  simp [mul_pow, integral_const_mul]

theorem dist_pair (h : X.Attuned s) (hs : e.RMS s) (a b : ℝ) :
    dist (act (e.climb (a • s)) X) (act (e.climb (b • s)) X) =
      |b - a| * dist X (act (e.climb s) X) := by
  rw [← h.dist_smul hs, ← dist_act (.climb (hs.smul a)) X,
    ← act_mul (.climb (hs.smul a)) (.climb (hs.smul _)), ← Place.climb_add,
    ← add_smul, add_sub_cancel]

/-- Translation length is minimised at an attuned point.
(The displacement spectrum itself is identical across attuned points.) -/
theorem dist_min (h : X.Attuned s) (hs : e.RMS s) (Y : Cloud e A) :
    dist X (act (e.climb s) X) ≤ dist Y (act (e.climb s) Y) := by
  have up (n : ℕ) : dist Y (act (e.climb ((n : ℝ) • s)) Y) ≤ n * dist Y (act (e.climb s) Y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, Place.climb_add,
        act_mul (.climb (hs.smul _)) (.climb hs), add_mul, one_mul]
      apply (dist_triangle _ (act (e.climb ((n : ℝ) • s)) Y) _).trans
      rw [dist_act (.climb (hs.smul _))]
      gcongr
  by_contra! k
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * dist X Y / (dist X (act (e.climb s) X) -
      dist Y (act (e.climb s) Y)))
  rw [div_lt_iff₀ (sub_pos.mpr k)] at hn
  have g := dist_triangle4 X Y (act (e.climb ((n : ℝ) • s)) Y) (act (e.climb ((n : ℝ) • s)) X)
  rw [dist_act (.climb (hs.smul _)), dist_comm Y X, h.dist_smul hs,
    abs_of_nonneg (Nat.cast_nonneg _)] at g
  linarith [up n]

end Attuned
end Cloud
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
