module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpectralCounts
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TrackingTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.BasinTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TangentDynamics
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.PersistentFrames

/-!
# Infinitely many stable moving classes

Conclusion of the proof of Paper V Theorem 1.5.
-/

open scoped OAI.Analysis.NormEstimates

public section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set

private theorem minimal (P : ProfileClass) : P.transverseRank = 4 ↔ P.Stable := by
  unfold ProfileClass.transverseRank ProfileClass.Stable
  omega

variable [SagaTheory] [BasinTheory] [SpaceTheory] [FlowTheory]

/-- Interior forces all the nondecaying directions to be accounted for
by settings: otherwise the basin would be meagre. -/
private theorem interval (L : ℝ) :
    ∃ (p : ProfileClass) (m M : ℝ), p ∈ movingMinimal ∧
      IsLeast (norm '' p.poses) m ∧ L ≤ m ∧ m ≤ M ∧ ∀ y ∈ p.poses, ‖y‖ ≤ M := by
  obtain ⟨p, hp, hi, hL⟩ := SagaTheory.large L
  have stable : p.Stable := by
    by_contra h
    exact not_isMeagre_of_isOpen isOpen_interior hi
      ((BasinTheory.basin_meagre h).mono interior_subset)
  have hc := p.compact.image continuous_norm
  have hn := p.nonempty.image norm
  have h := hc.isLeast_sInf hn
  have u := hc.isGreatest_sSup hn
  exact ⟨p, _, _, ⟨hp, (minimal p).mpr stable⟩, h,
    h.1.elim (by rintro y ⟨hy,e⟩; exact (hL y hy).trans e.le),
    u.2 h.1, fun y hy ↦ u.2 ⟨y,hy,rfl⟩⟩

variable [RecognitionTheory]

theorem prove_rank [TangentDynamics] : StableReturningProfiles := by
  have bound (P : ProfileClass) : 4 ≤ P.Nplus ∧ P.Nplus + P.b ≤ P.N :=
    ⟨TangentDynamics.Nplus_bound P, TangentDynamics.N_bound P⟩
  -- Take the next orbit far beyond the maximum norm so far.
  choose P m M hP hm low order high using interval
  let a : ℕ → ℝ := Nat.rec 0 (fun k x ↦ M (x + k))
  let L (k : ℕ) := a k + k
  have ha : Monotone a :=
    monotone_nat_of_le_succ fun k ↦ le_trans (le_add_of_nonneg_right k.cast_nonneg)
      ((low (L k)).trans (order (L k)))
  have gaps (i k : ℕ) (hik : i < k) : M (L i) + k ≤ m (L k) :=
    le_trans (add_le_add_left (ha (Nat.succ_le_of_lt hik)) k) (low (L k))
  have inj : Function.Injective (P ∘ L) := by
    refine .of_lt_imp_ne fun i k hik (h : P (L i) = P (L k)) ↦ ?_
    obtain ⟨y, hy⟩ := (P (L i)).nonempty
    have hk : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.zero_le i |>.trans_lt hik)
    apply (lt_add_of_pos_right ‖y‖ hk).not_ge
    calc
      _ ≤ M (L i) + k := add_le_add_left (high _ _ hy) _
      _ ≤ m (L k) := gaps i k hik
      _ ≤ ‖y‖ := (hm _).2 ⟨y, h ▸ hy, rfl⟩
  refine {
    countable := BasinTheory.countable_stable.mono fun p hp ↦ (minimal p).mp hp.2
    infinite := (infinite_range_of_injective inj).mono (range_subset_iff.mpr fun k ↦ hP (L k))
    bounds := bound
    minimal := minimal
    counts := ?_
    basins := ?_
    disjoint := fun {p _} h ν ↦ (p.disjoint_basin h).preimage (ν⁻¹ • ·)
    escapes := ⟨_, inj, fun k ↦
      ⟨hP _, _, le_trans (le_add_of_nonneg_left (ha k.zero_le)) (low (L k)), hm _,
        fun i hik y hy ↦ le_trans (add_le_add_left (high _ _ hy) _) (gaps i k hik)⟩⟩
  }
  · intro p hp
    have hb : p.b = 4 := ite_eq_left hp.1
    have hs : p.N = 4 + p.b := (minimal p).mp hp.2
    have := bound p
    omega
  · intro p ν h hν
    obtain ⟨f,hf⟩ := BasinTheory.basin_nonempty p
    refine ⟨⟨ν • f, ?_⟩, (BasinTheory.isOpen_basin h).preimage
      (continuous_const_smul ν⁻¹)⟩
    change ν⁻¹ • ν • f ∈ p.basin
    rwa [inv_smul_smul₀ hν.ne']

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
