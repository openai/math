module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BoundOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands

/-!
# Exact place bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open Filter Pole

/-- Majorize the place part by a pin valid at every level. -/
theorem Pole.exists_valid_envelope (p : Pole) :
    ∃ b : Pole, (∀ F, b.Valid F) ∧ 0 ≤ b ∧ ∀ v, p (.inl v) ≤ b (.inl v) := by
  obtain ⟨B,hB,h⟩ := p.exists_bound
  let s := p.finite_baseSupport.toFinset
  let a := ∑ w ∈ s, Pole.atBase w
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => atBase_nonneg _
  refine ⟨B • a, ?_, smul_nonneg hB ha, ?_⟩
  · intro F
    exact ⟨(IsPin.sum fun _ _ => isPin_atBase _).smul _,
      (AtLevel.sum fun _ _ => atLevel_atBase _ F).smul _⟩
  · intro v
    by_cases hv : p (.inl v) = 0
    · rw [hv]
      exact (smul_nonneg hB ha) _
    · have hv' : v.base ∈ s := (Set.Finite.mem_toFinset _).mpr (mem_baseSupport hv)
      have hs : a (.inl v) = 1 := by
        rw [sum_apply, Finset.sum_eq_single_of_mem v.base hv']
        · simp [atBase_inl]
        · intro w _ hw; simp [atBase_inl, Ne.symm hw]
      rw [smul_apply, hs, mul_one]
      exact le_trans (le_abs_self _) (h (.inl v))

namespace Count

variable (σ : Scale)

/-- Exact bound on one scalar. -/
def Exact (F : Level) (p : Pole) (n : ℕ) (x : Qbar) : Prop :=
  x ∈ F.toIntermediateField ∧ ∀ v : AbsPlace, v.abs x ≤ σ.rad n (p (.inl v))

variable {σ} {F : Level} {p q : Pole}

namespace Exact

variable {n : ℕ} {x y : Qbar}

theorem mono (hx : Exact σ F p n x) (h : p ≤ q) : Exact σ F q n x :=
  ⟨hx.1, fun v => (hx.2 v).trans (σ.rad_mono _ (h _))⟩

theorem inf (hx : Exact σ F p n x) (hy : Exact σ F q n x) :
    Exact σ F (p ⊓ q) n x := by
  refine ⟨hx.1, fun v => ?_⟩
  rw [inf_apply, Monotone.map_min (σ.rad_mono _)]
  exact le_min (hx.2 _) (hy.2 _)

theorem zero : Exact σ F p n 0 :=
  ⟨zero_mem _, fun v => by rw [map_zero]; exact (σ.rad_pos ..).le⟩

theorem mul (hx : Exact σ F p n x) (hy : Exact σ F q n y) :
    Exact σ F (p+q) n (x*y) := by
  refine ⟨mul_mem hx.1 hy.1, fun v => ?_⟩
  rw [map_mul, add_apply, Scale.rad_add]
  exact mul_le_mul (hx.2 _) (hy.2 _) (v.abs.nonneg _) (σ.rad_pos ..).le

end Exact

variable {I : ℕ → Type} {x : ∀ n, I n → Qbar}

theorem Bound.of_exact (h : ∀ᶠ n in σ.f, ∀ i, Exact σ F p n (x n i)) :
    Bound σ F p x where
  mem := h.mono fun _ hn i => (hn i).1
  point v ε hε := h.mono fun _ hn i =>
    ((hn i).2 v).trans (σ.rad_mono _ (le_add_of_nonneg_right hε.le))
  outside := by
    refine ⟨_, h.mono (fun _ hn i v (hv : v.base ∉ p.finite_baseSupport.toFinset) => ?_)⟩
    have : p (.inl v) = 0 := by_contra fun he =>
      hv ((Set.Finite.mem_toFinset _).mpr (mem_baseSupport he))
    simpa [this] using (hn i).2 v

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
