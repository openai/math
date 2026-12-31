module

public import OAI.NumberTheory.Langlands.Degree.GridEnergy
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Grid energy calculus

Theorem interfaces on second moments of slope distributions,
regular endpoints and subdivision. Used for Paper 9 S6–7.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped ENNReal NNReal
open MeasureTheory Set

namespace Degree

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- Gain relative to taking the whole space, at negative strike. -/
def loss (D : Degree L) (t : ℝ) :=
  D.profit (-t) - (D.total + t * rk (⊤ : L))

variable [CutOK L] (D : Degree L)

/-- Energy identities and regularity criteria. -/
structure EnergyFacts : Prop where
  energy_eq : D.energy =
    2 * ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (D.profit t + D.loss t)
  energy_eq_pair (h : D.hn.L2) : D.energy.toReal = D.hn.pair D.hn
  energy_smul (a : ℝ≥0) : (a • D).energy = (a : ℝ≥0∞) ^ 2 * D.energy
  add_flat (s : ℝ) (h : D.hn.L2) :
    (D + flat s).hn.L2 ∧
    (D + flat s).energy.toReal =
      D.energy.toReal + 2 * s * D.total + s ^ 2 * rk (⊤ : L)
  sliceEnergy_univ : D.sliceEnergy (bot_le (a := (⊤ : L))) = D.energy
  sliceEnergy_trans {x y z : L} (h : x ≤ y) (k : y ≤ z) :
    D.sliceEnergy (h.trans k) ≤ D.sliceEnergy h + D.sliceEnergy k
  sliceEnergy_self {x : L} (hx : D x ≠ ⊥) :
    D.sliceEnergy (le_refl x) = 0
  slice_sliceEnergy {x y : L} (h : x ≤ y) (hx : D x ≠ ⊥) (hy : D y ≠ ⊥)
      {a b : RankIcc h} (le : a ≤ b) :
    (D.slice' h).sliceEnergy le = D.sliceEnergy (show a.val ≤ b.val from le)
  regular_bot : D.Regular ⊥ ↔ D.hn.L2
  regular_top : D.Regular ⊤ ↔ D.hn.L2
  regular_slice_ft {x y : L} (h : x ≤ y) (hx : D.Regular x) (hy : D.Regular y) :
    (D.slice' h).hn.L2
  regular_slice {x y : L} (h : x ≤ y) (hx : D.Regular x) (hy : D.Regular y)
      (z : RankIcc h) :
    (D.slice' h).Regular z ↔ D.Regular z.val
  regular_ge (t : ℝ) (h : D.hn.L2) : D.Regular (D.hn.ge t)
  regular_gt (t : ℝ) (h : D.hn.L2) : D.Regular (D.hn.gt t)
  regular_join_approx {x y} (hx : D.Regular x) (hy : D.Regular y) {ε : ℝ} (he : 0 < ε) :
    ∃ z, D.Regular z ∧ x ≤ z ∧ y ≤ z ∧ rk z ≤ rk (x ⊔ y) + ε
  gridEnergy_one : D.gridEnergy .one = D.energy
  gridEnergy_mono {n m} (C : FlagChain L n) (C' : FlagChain L m)
      (h : range C.cut ⊆ range C'.cut) :
    D.gridEnergy C ≤ D.gridEnergy C'
  grid_finite {n} (C : FlagChain L n) :
    D.gridEnergy C < ⊤ ↔ ∀ k, D.Regular (C.cut k)

universe u

class EnergyAPI : Prop where
  ef {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    (D : Degree L) : D.EnergyFacts

export EnergyAPI (ef)

end Degree

namespace Degree

universe u

variable {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
variable [EnergyAPI.{u}] (D : Degree L)

theorem energy_le_gridEnergy {n} (C : FlagChain L n) : D.energy ≤ D.gridEnergy C := by
  rw [← D.ef.gridEnergy_one]
  apply D.ef.gridEnergy_mono
  rintro _ ⟨k,rfl⟩
  cases k using Fin.cases with
  | zero => exact ⟨0, by simp⟩
  | succ k =>
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact ⟨Fin.last _, C.cut_last⟩

variable {D}

/-- Dot-notation helper. -/
theorem Regular.hn_slice {x y : L} (hx : D.Regular x) (hy : D.Regular y) (h : x ≤ y) :
    (D.slice' h).hn.L2 :=
  D.ef.regular_slice_ft h hx hy

theorem Regular.sliceEnergy_lt {x y : L} (hx : D.Regular x) (hy : D.Regular y) (h : x ≤ y) :
    D.sliceEnergy h < ⊤ :=
  (D.sliceEnergy_lt_top _).mpr ⟨hx.finite,hy.finite,hx.hn_slice hy _⟩

theorem Regular.hn_l2 {x : L} (hx : D.Regular x) : D.hn.L2 := by
  apply D.energy_lt_top.mp
  rw [← D.ef.sliceEnergy_univ]
  obtain ⟨a,b⟩ := D.regular_iff.mp hx
  exact (D.ef.sliceEnergy_trans (bot_le (a := x)) le_top).trans_lt (ENNReal.add_lt_top.mpr ⟨a,b⟩)

end Degree

-- Isomorphism helpers for EnergyAPI.
section

open MeasureTheory

universe u
variable {L K : Type u}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice K] [Ranked K] [CutOK K]
  [Degree.EnergyAPI.{u}]

theorem Degree.energy_congr (D : Degree L) (E : Degree K)
    (f : L → K) (hs : Function.Surjective f) (ht : f ⊤ = ⊤) (hr : ∀ x, rk (f x) = rk x)
    (hv : ∀ x, E (f x) = D x) :
    E.energy = D.energy := by
  have p : E.profit = D.profit := by
    ext t
    unfold Degree.profit
    rw [← hs.iSup_comp]
    simp [Degree.net,hv,hr]
  have l : E.loss = D.loss := by
    ext
    rw [Degree.loss,Degree.loss,p,Degree.total,Degree.total,← ht,hv,hr]
  rw [E.ef.energy_eq,D.ef.energy_eq,p,l]

theorem Degree.sliceEnergy_iso (D : Degree L) (E : Degree K) (e : L ≃o K)
    (hr : ∀ x, rk (e x) = rk x) (hv : ∀ x, E (e x) = D x)
    {x y u v} (h : x ≤ y) (k : u ≤ v) (hex : e x = u) (hey : e y = v) :
    E.sliceEnergy k = D.sliceEnergy h := by
  subst u v
  rw [Degree.sliceEnergy,Degree.sliceEnergy,hv,hv]
  split
  · rename_i hh
    have hx : E (e x) ≠ ⊥ := by rw [hv]; exact hh.1
    have hy : E (e y) ≠ ⊥ := by rw [hv]; exact hh.2
    let f (a : RankIcc h) : RankIcc k := ⟨e a.val, e.monotone a.lower, e.monotone a.upper⟩
    refine Degree.energy_congr _ _ f ?_ rfl ?_ ?_
    · rintro ⟨a,l,r⟩
      obtain ⟨b,rfl⟩ := e.surjective a
      exact ⟨⟨b,e.le_iff_le.mp l,e.le_iff_le.mp r⟩,rfl⟩
    · intro a
      change rk (e a.val) - rk (e x) = _
      rw [hr,hr]; rfl
    · intro a
      rw [E.slice'_apply hx hy,D.slice'_apply hh.1 hh.2,hv]
      rw [hv]
  · rfl

theorem Degree.regular_iso (D : Degree L) (E : Degree K) (e : L ≃o K)
    (hr : ∀ x, rk (e x) = rk x) (hv : ∀ x, E (e x) = D x) (x) :
    E.Regular (e x) ↔ D.Regular x := by
  rw [E.regular_iff,D.regular_iff,D.sliceEnergy_iso E e hr hv bot_le bot_le e.map_bot rfl,
    D.sliceEnergy_iso E e hr hv le_top le_top rfl e.map_top]

end

end OAI.NumberTheory.Langlands
