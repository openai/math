module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.LocalFourierGaugeOnHorizontalPlots
public import OAI.Analysis.Fourier.RectangularTorus.Periodize
public import OAI.Analysis.Fourier.RectangularTorus.Char
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FlatCoordinates
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.EvalAux.HorizontalAndMixedSpectralBounds

/-!
# From local estimates to global ones

* Gevrey input (`fee_rule`): multiply by a Gevrey cutoff and periodize;
  then use Layer's `MixedCriterion`. Crucial that the cost is
  decided using sup, even with a much larger prefactor on the jets.
  We can simply interpolate before using the criterion.
* Local-to-global with cutoff (`beam`): wrap the cutoff.
  Glue estimates on small balls with a fixed collection of cutoffs.
  These cutoffs too are wrapped; by working strictly inside the
  period box we fit all supports without overlap of period copies.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Purify

open VortexLayer.Cell16 VortexLayer.Spec Filter Metric Set
open scoped Topology FastVector RealInnerProductSpace

namespace Counting

variable {p : TierBudgets} {w : Weight}
variable {A B r R : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : R2 → E}
variable {x : R2}

def disk (r : ℝ) := closedBall (0 : R2) r

theorem mem_disk : x ∈ disk r ↔ ‖x‖ ≤ r := mem_closedBall_zero_iff

theorem cube_small (hx : x ∈ cube2 2) : ‖x‖ ≤ 2.9 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  calc
    _ ≤ (2 : ℝ) ^ 2 + 2 ^ 2 := add_le_add (by gcongr; exact hx.1) (by gcongr; exact hx.2)
    _ ≤ _ := by norm_num

theorem cube_of (hx : ‖x‖ ≤ r) : x ∈ cube2 r :=
  ⟨(PiLp.norm_apply_le _ 0).trans hx, (PiLp.norm_apply_le _ 1).trans hx⟩

theorem wrap_inner (hx : ‖x‖ ≤ 7) : wrap x = x :=
  wrap_eq (hx.trans_lt (by norm_num))

omit [NormedSpace ℝ E] in
theorem per_wrap (hf : Function.support f ⊆ disk 7) (x) :
    periodize 16 f x = f (wrap x) :=
  (periodize_perShift 16 _ x _).symm.trans
    (periodize_eventuallyEq (by norm_num) (by norm_num) hf (wrap_mem x)).eq_of_nhds

theorem wave_wrap (k : Fin 2 → ℤ) (φ : ℝ) (x : R2) :
    wave (perFreq 16 k) φ (wrap x) = wave (perFreq 16 k) φ x := by
  have h (z : R2) : wave (perFreq 16 k) φ z =
      (perChar 16 k z).re * Real.cos φ - (perChar 16 k z).im * Real.sin φ := by
    simp [wave, Real.cos_add, perChar, dot_eq_inner]
  rw [h, h, wrap, (isPer_perChar 16 k).perShift]

variable {s t : Set R2}

/-- When transferring an estimate to a new domain with a cutoff, only
require the old estimate where the cutoff is active. -/
theorem mask (hf : BoundOn w s f A) (φ : R2 → R2) {η : R2 → ℝ}
    (hs : s.Nonempty) (hm : ∀ x ∈ t, η x ≠ 0 → φ x ∈ s)
    (hη : BoundOn w t η B)
    (hφ : ∀ {C} {g : R2 → E}, Atom w C g → BoundOn w t (fun x => g (φ x)) C) :
    BoundOn w t (fun x => η x • f (φ x)) (B * A) := by
  classical
  obtain ⟨a, ha⟩ := hs
  let ψ (x : t) : s := if h : φ x ∈ s then ⟨φ x, h⟩ else ⟨a, ha⟩
  have he (g : R2 → E) (x : t) : η x • g (ψ x) = η x • g (φ x) := by
    by_cases hz : η x = 0
    · simp [hz]
    · simp [ψ, hm x x.property hz]
  refine Gauge.Bounds.congr ?_ (he f)
  refine SheetBound.transfer hf ψ (fun x => ContinuousLinearMap.lsmul ℝ ℝ (η x)) _ hη.nonneg ?_
  intro C g hg
  have h := hη.smul (hφ hg)
  rw [sheet_loss, one_mul] at h
  exact h.congr fun x => (he g x).symm

theorem shift (hf : BoundOn w s f A) (x : R2) (hm : ∀ z ∈ t, z + x ∈ s) :
    BoundOn w t (fun z => f (z + x)) A :=
  SheetBound.shift hf (fun z => ⟨_, hm _ z.property⟩) x (fun _ => rfl)

theorem restrict (hf : BoundOn w s f A) (h : t ⊆ s) : BoundOn w t f A :=
  SheetBound.restrict hf (fun z => ⟨_, h z.property⟩) (fun _ => rfl)

theorem atom_wrap (hw : Nice p w) (hf : Atom w A f) :
    BoundOn w s (fun x => f (wrap x)) A := by
  refine boundOn_of_hor (Atom.bounds ?_)
  refine hf.low_cases ?_ ?_
  · exact fun _ h => .tiny fun x => h _
  · intro k hk φ u hu
    obtain ⟨i, rfl⟩ := hw.lattice hk
    simp only [wave_wrap]
    exact .plane _ _ _ hu

/-! ## Windowed periodization and gluing -/

def gauze (a : R2) (r R : ℝ) (x) := cutBall a r R (wrap x)

theorem gauze_cost (hr : 0 ≤ r) (hR : r < R) :
    ∀ᶠ p in funded, ∀ w, Nice p w → ∀ a : R2, ‖a‖ + R ≤ 7 →
      (Hor w).Bounds (gauze a r R) (p.tierBudget 156000) := by
  obtain ⟨C, hC⟩ := EvalAux.mixed 2 0
  filter_upwards [steep C, pennies (((R - r) / 8192)⁻¹)] with p hp hc
  simp only [Real.rpow_natCast] at hp
  intro w hw a ha
  have hs : Function.support (cutBall a r R) ⊆ disk 7 :=
    (subset_tsupport _).trans ((tsupport_cutBall hr hR).trans
      (closedBall_subset_closedBall' (by rwa [dist_zero_right, add_comm])))
  have hg := hC.hor (R := p.tierBudget 0) (by payfund []) (by payfund []) hw.cap
    (hw.allows.mono (by payfund [hp 155000 155100 (by decide)]))
    (isPer_periodize 16 _)
    (JetBoundOn.periodize (by norm_num) (by norm_num) hs
      ((jetOn_cutBall hr hR).shrink (by rw [inv_le_comm₀ (p.pos _) (by positivity)]; exact hc)))
  have he : (p.tierBudget 155000 * p.tierBudget 0) ^ C ≤ p.tierBudget 155100 :=
    le_trans (pow_le_pow_left₀ (by payfund []) (by payfund []) _) (hp 155010 _ (by decide))
  exact (hg.congr (per_wrap hs)).mono (by payfund [he])

def panel := gauze 0 3.1 4

def patch (f : R2 → E) (x : R2) := panel x • f (wrap x)

theorem panel_bound (x) : |panel x| ≤ 1 :=
  (abs_of_nonneg cutBall_nonneg).trans_le cutBall_le_one

theorem panel_reach {x} (h : panel x ≠ 0) : ‖wrap x‖ ≤ 4 :=
  mem_disk.mp (tsupport_cutBall (r := 3.1) (by norm_num) (by norm_num) (subset_tsupport _ h))

theorem panel_inner {x} (hx : ‖x‖ ≤ 3.1) : panel x = 1 ∧ wrap x = x := by
  change cutBall _ _ _ (wrap x) = 1 ∧ _
  rw [wrap_inner (hx.trans (by norm_num))]
  exact ⟨cutBall_one (by norm_num) (by rwa [dist_zero_right]), rfl⟩

theorem patch_core (hx : x ∈ cube2 2) : patch f x = f x := by
  obtain ⟨ha, hb⟩ := panel_inner ((cube_small hx).trans (by norm_num))
  rw [patch, ha, hb, one_smul]

theorem patch_bound (hf : ∀ x ∈ disk 6, ‖f x‖ ≤ A) (x) : ‖patch f x‖ ≤ A := by
  rw [patch, norm_smul]
  by_cases h : panel x = 0
  · rw [h, norm_zero, zero_mul]
    exact (norm_nonneg _).trans (hf 0 (mem_disk.mpr (by norm_num)))
  exact (mul_le_of_le_one_left (norm_nonneg _) (panel_bound x)).trans
    (hf _ (mem_disk.mpr ((panel_reach h).trans (by norm_num))))

/-- Glue by successively pasting in a new patch. -/
private theorem cover (hr : 0 < r)
    (hg : ∀ a ∈ disk 6, (Hor w).Bounds (gauze a (r / 2) r) (p.tierBudget 156000))
    (hf : ∀ a ∈ disk 6, BoundOn w (closedBall a r) f A)
    (s : Finset R2) (hs : ∀ a ∈ s, a ∈ disk 6) :
    ∃ g : R2 → E, BoundOn w (disk 6) g (p.tierBudget 156100 ^ s.card * A) ∧
      ∀ a ∈ s, ∀ x, x ∈ disk 6 → x ∈ ball a (r / 2) → g x = f x := by
  classical
  have hA := (hf 0 (mem_disk.mpr (by norm_num))).nonneg
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_mul]
    exact ⟨fun _ => 0, ((sheet w (disk 6)).zero (E := E)).mono hA, by simp⟩
  | @insert a s ha ih =>
    have ha' := hs _ (Finset.mem_insert_self ..)
    obtain ⟨g, hb, he⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    let η := gauze a (r / 2) r
    have hw : BoundOn w (disk 6) η (p.tierBudget 156000) := boundOn_of_hor (hg a ha')
    have heq (x) (hx : x ∈ disk 6) : η x = cutBall a (r / 2) r x :=
      congrArg (cutBall a (r / 2) r) (wrap_inner ((mem_disk.mp hx).trans (by norm_num)))
    have hm (x) (hx : x ∈ disk 6) (hne : η x ≠ 0) : x ∈ closedBall a r := by
      rw [heq x hx] at hne
      exact tsupport_cutBall (by positivity) (half_lt_self hr) (subset_tsupport _ hne)
    have hc := mask (hf a ha') id ⟨_, mem_closedBall_self hr.le⟩ hm hw
      (fun h => boundOn_of_hor h.bounds)
    refine ⟨fun x => g x + (η x • f x - η x • g x), (hb.add (hc.sub (hw.smul hb))).mono ?_, ?_⟩
    · rw [sheet_loss, Finset.card_insert_of_notMem ha, pow_succ]
      have h1 : 1 ≤ p.tierBudget 156100 ^ s.card := one_le_pow₀ (by payfund [])
      payfund [hA, h1]
    · intro z hz x hx hzx
      dsimp only
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [heq x hx, cutBall_one (half_lt_self hr) (mem_ball.mp hzx).le, one_smul, one_smul]
        rw [add_comm, sub_add_cancel]
      · rw [he z hz x hx hzx, sub_self, add_zero]

/-- Local bounds on each small disk pay a global bound on the
windowed field. Cost multiplier independent of radius; instead,
any fixed positive radius works given sufficient scale separation. -/
structure Beam (p : TierBudgets) (r : ℝ) : Prop where
  paid {w : Weight} (hw : Nice p w) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R2 → E} {A}
    (hf : ∀ a ∈ disk 6, BoundOn w (closedBall a r) f A) :
    (Hor w).Bounds (patch f) (p.tierBudget 157000 * A)

theorem beam (hr : 0 < r) (hr' : r ≤ 1) : ∀ᶠ p in funded, Beam p r := by
  obtain ⟨s, hs, hsf, hcov⟩ := (isCompact_closedBall (0 : R2) 6).finite_cover_balls (half_pos hr)
  filter_upwards [gauze_cost (r := 3.1) (R := 4) (by norm_num) (by norm_num),
    gauze_cost (half_pos hr).le (half_lt_self hr), steep hsf.toFinset.card] with p hp hg he
  constructor
  intro w hw E _ _ f A hf
  obtain ⟨g, hg', heq⟩ := cover hr
    (fun a ha => hg w hw a (by linarith only [mem_disk.mp ha, hr']))
    hf hsf.toFinset (fun a ha => hs (hsf.mem_toFinset.mp ha))
  have hb : BoundOn w (disk 6) f _ := hg'.congr fun x => by
    obtain ⟨a, ha, hax⟩ := mem_iUnion₂.mp (hcov x.property)
    exact heq a (hsf.mem_toFinset.mpr ha) x x.property hax
  refine boundOn_univ.mp ((mask hb wrap (η := panel)
    ⟨0, mem_disk.mpr (by norm_num)⟩
    (fun _ _ h => mem_disk.mpr ((panel_reach h).trans (by norm_num)))
    (boundOn_of_hor (hp w hw 0 (by norm_num))) (atom_wrap hw)).mono ?_)
  simp only [Real.rpow_natCast] at he
  payfund [he 156100 156200 (by decide), (hf 0 (mem_disk.mpr (by norm_num))).nonneg]

theorem Beam.atPlot (hb : Beam p r) (hw : Nice p w)
    (hf : ∀ a ∈ disk 6, BoundOn w (disk r) (fun z => f (a + z)) A) :
    (Hor w).Bounds (patch f) (p.tierBudget 157000 * A) := by
  refine hb.paid hw fun a ha => (shift (hf a ha) (-a) ?_).congr ?_
  · intro z hz
    rwa [mem_disk, ← sub_eq_add_neg, ← dist_eq_norm_sub]
  · intro z
    exact congrArg f (by rw [← sub_eq_add_neg, add_comm, sub_add_cancel])

theorem Beam.glue (hb : Beam p r) (hw : Nice p w)
    (hf : ∀ a ∈ disk 6, BoundOn w (disk r) (fun z => f (a + z)) A) :
    BoundOn w (cube2 2) f (p.tierBudget 157000 * A) :=
  (boundOn_of_hor (hb.atPlot hw hf)).congr fun z => patch_core z.property

end Counting

open Counting

/-! ## From Gevrey estimates -/

theorem fee_rule : ∀ᶠ p in funded, FeeRule p := by
  obtain ⟨C, hC⟩ := EvalAux.mixed 2 0
  filter_upwards [steep C] with p hp
  simp only [Real.rpow_natCast] at hp
  constructor
  intro w R hw hr hR ha E _ _ _ f H hjet hsup
  let η := cutBall (0 : R2) 2.9 3
  let g x := η x • f x
  have hH := (norm_nonneg _).trans (hsup 0 (cube_of (by norm_num)))
  have hg : Function.support g ⊆ disk 3 := by
    intro x hx
    apply tsupport_cutBall (r := 2.9) (by norm_num) (by norm_num)
    exact subset_tsupport η (show η x ≠ 0 from fun he => hx (by simp [g, he]))
  have hg' : Function.support g ⊆ disk 7 :=
    hg.trans (closedBall_subset_closedBall (by norm_num))
  have hbound (x) : ‖g x‖ ≤ H := by
    by_cases he : g x = 0
    · simpa [he]
    rw [show g x = η x • f x from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg cutBall_nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) cutBall_le_one).trans
      (hsup x (cube_of (mem_disk.mp (hg he))))
  have hj (k) : JetBoundOn k 2 (p.tierBudget 0 * R)⁻¹ g univ (36 * (p.tierBudget 299999 * H)) := by
    intro x _
    by_cases hx : x ∈ disk 3
    · refine ((jetAt_cutBall (by norm_num) (by norm_num)).shrink ?_).smul
        ((hjet k x (cube_of (mem_disk.mp hx))).shrink ?_)
      · norm_num
        payfund [hr]
      · payfund [hr]
    · apply (JetBoundAt.zero_of_notMem ?_).weaken (by payfund [hH])
      exact fun h => hx (closure_minimal hg isClosed_closedBall h)
  have hj' (k) : JetBoundOn k 2 (p.tierBudget 1 * R)⁻¹ g univ (12 * H) := by
    intro x _
    refine (interp_log (v := p.tierBudget 0) (fun k => (hj k).subset (subset_univ _))
      (by payfund [hr]) (by payfund []) ?_ (fun y _ => hbound y)).shrink ?_
    · payfund [hH, p.bond_eq 0]
    · payfund [hr]
  have he : (p.tierBudget 155000 * (p.tierBudget 1 * R)) ^ C ≤ p.tierBudget 226100 :=
    le_trans (pow_le_pow_left₀ (by payfund [hr]) (by payfund [hr, hR]) _)
      (hp 226010 _ (by decide))
  have hd := hC.hor (by payfund []) (by payfund [hr]) hw.cap
    (ha.mono (by payfund [hp 155000 155100 (by decide), hr]))
    (isPer_periodize 16 g)
    (JetBoundOn.periodize (by norm_num) (by norm_num) hg' (hj' _))
  refine ((boundOn_of_hor hd).congr ?_).mono (by payfund [he, hH])
  intro x
  have hx := cube_small x.property
  rw [per_wrap hg', wrap_inner (hx.trans (by norm_num))]
  unfold g η
  rw [cutBall_one (by norm_num) (by rwa [dist_zero_right]), one_smul]

end VorticityPreparation.LayerGeneration.Purify

end

end OAI.MathematicalPhysics.NavierStokes
