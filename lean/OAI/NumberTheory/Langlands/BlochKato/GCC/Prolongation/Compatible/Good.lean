module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.ProlongDefs
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Tabs
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Square
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Component
import OAI.NumberTheory.Langlands.BridgeFactors

/-!
# Goodness via any joint pair
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation

open WeilDegree _root_.NumberField

open Function
variable {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]
    {G : Type} [Group G] [TopologicalSpace G]
    {r : W →ₜ* G}
    [PeriodRings] [LocalWDData]
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (A : Label p W)
    {v : FinPlace ℚ} (l : ClosureHom ℚ v.Comp) {L : Source v →ₜ* G}

variable {ι A l}

theorem Compatible.good_iff [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (full : Full A) (hr : Surjective r)
    (h : Compatible ι A r l L) :
    Good ι A r v ↔ ∀ y : Source v, deg y.1 = 0 → L y = 1 := by
  have mem (w : W) : w ∈ KF W (.id ℚ) :=
    (mem_KF _ _ _).mpr ⟨_, ClosureHom.id_galMap_apply _⟩
  let q := r.comp (KF.subtype W (.id ℚ))
  have hq : Surjective q := by
    intro x
    obtain ⟨w, rfl⟩ := hr x
    exact ⟨⟨w, mem w⟩, rfl⟩
  have key (X : FRep (QpBar p) (AbsGal ℚ))
      (hg : X.Geometric) (hs : X.Simple)
      (hf : Factors r (A.row (.id ℚ) X))
      (y : Source v) (z : KF W (.id ℚ)) (hz : q z = L y) :
      (A.row (.id ℚ) X).ρ z = 1 ↔ (localType ι X v).rep.ρ y = 1 :=
    ((h.realization (Extension.self l) X (fun w _ => mem w) hg hs hf).eval
      y z (hz.trans (congrArg L (Extension.self_map l y).symm))).2
  constructor
  · intro g y hy
    obtain ⟨z, hz⟩ := hq (L y)
    rw [← hz, ← isConj_one_left, ← map_one q]
    refine row_test r full q hq (fun _ h => h) z 1 ?_
    intro X hg hs hf
    have u : (localType ι X v).Unramified :=
      (WD.unramified_toParam _).mpr (g X hg hs hf)
    have tr := (key X hg hs hf y z hz).mpr (u ⟨hy, trivial⟩)
    rw [FRep.char, FRep.char, map_one, tr]
  intro hL X hg hs hf
  apply (WD.unramified_toParam _).mp
  intro y hy
  exact (key X hg hs hf y 1 (by rw [map_one, hL y hy.1])).mp (map_one _)

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

include K in
theorem Compatible.specified_iff [ComponentArtin W] [IsCompactLie G]
    (full : Full A) (hr : Surjective r)
    (h : Compatible ι A r l L)
    (g : Good ι A r v) (y : Source v) (hy : deg y.1 = 1)
    (x : G) :
    Specified ι A r l x ↔ ConnectedConj x (L y) := by
  have e : L y = L (frob _, 1) := by
    rw [← div_eq_one, ← map_div]
    exact (h.good_iff full hr).mp g _ (by simp [hy])
  rw [e]
  constructor
  · rintro ⟨M, hM, he⟩
    exact he.trans (Compatible.conj K full hr hM h _)
  exact fun he => ⟨_, h, he⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation
