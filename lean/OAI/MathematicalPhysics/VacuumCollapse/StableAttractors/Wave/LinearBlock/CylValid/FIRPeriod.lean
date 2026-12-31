module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralFloquetDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRPeriodAux

-- internal

/-!
# Classical wave period principle

Classical criteria for stability. `quasi` (and the family refinement
`quasi_at`) is a spectral statement; `stable_of_observed` uses it to deduce
stability from observation decay plus detectability of unstable modes.
In particular, for observation on the whole cylinder, `Dies` is equivalent
to power stability (assuming the stated regularities and transport decay).

Also: solving with forcing and seam conditions in the stable case.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Torus
open scoped Topology

open FIR -- internal

variable {ι : Type} [Fintype ι]

variable {b : LinearBlock ι} {bc : Boundary} {D : Set (X 3)} {t u s r : ℝ} {k : ℕ}

variable [DecidableEq ι]
variable (hb : b.CylValid k bc D t u) (hk : 200 ≤ k)
include hb hk

section
variable (hs : 1 ≤ s) (hs' : s + 10 ≤ k) (hd : b.CylDecay 100 D t u s)
include hs hs' hd

theorem quasi : QuasiCompact (b.mono s bc D t u) 1 := /-impl-/ by
  exact Stage.quasi ⟨hb, hk, hs, hs'⟩ hd

/-- Stability passes levels. Only the target needs transport decay. -/
theorem stable_of_stable {q : ℝ} (hq : 1 ≤ q) (hq' : q + 10 ≤ k)
    (h : b.Stable q bc D t u) : b.Stable s bc D t u := /-impl-/ by
  exact Stage.transfer ⟨hb, hk, hs, hs'⟩ hd ⟨hb, hk, hq, hq'⟩ h

/-- Decay observed on a subset suffices, if it detects unstable modes. -/
theorem stable_of_observed (hs₀ : 10 ≤ s)
    {W : Set (X 4)} (hw : W ⊆ cyl D t u)
    {m : ℕ} (hm : 2 ≤ m) (hm' : m + 30 ≤ k)
    (hdec : ∀ h, ClassicalChain b.resid m bc D t u h →
      ∀ x ∈ W, Tendsto (h · x) atTop (𝓝 0))
    (hdet : ∀ z h j, ClassicalMode b.resid 2 bc D t u z h j → 1 ≤ ‖z‖ →
      (∀ x ∈ W, h x = 0 ∧ j x = 0) → ∀ x ∈ cyl D t u, h x = 0 ∧ j x = 0) :
    b.Stable s bc D t u := /-impl-/ by
  exact Stage.observed ⟨hb, hk, hs, hs'⟩ hd hs₀ hw hm hm' hdec hdet

/-- Convergence, including stability in the stable case. -/
theorem quasi_at {a : ℋ (LinearBlock ι)} (ha : Ev (a.CylValid k bc D t u))
    (hc : BlockCv k (cyl D t u) a b) :
    QuasiCompactAt (fun i => (@a i).mono s bc D t u) curU (b.mono s bc D t u) 1 := /-impl-/ by
  exact Stage.quasi_at ⟨hb, hk, hs, hs'⟩ hd ha hc

end

omit [DecidableEq ι] in
theorem dies_of_stable (h : b.Stable 10 bc D t u) : Dies b.resid 30 bc D t u := /-impl-/ by
  exact (hb.ten hk).decays h

theorem dies_iff (hd : b.CylDecay 100 D t u 1) (hd' : b.CylDecay 100 D t u 10) :
    Dies b.resid 30 bc D t u ↔ b.Stable 1 bc D t u := /-impl-/ by
  have d := hb.ten hk
  have e := hb.one hk
  constructor
  · intro h
    exact e.transfer hd d (d.observed hd' le_rfl (subset_refl _) (m := 30) (by decide)
      (by omega) h (fun _ _ _ _ _ f => f))
  · intro h
    exact d.decays (d.transfer hd' e h)

omit [DecidableEq ι]

/-- Time-periodic forced equation. -/
theorem periodic {m : ℕ} (hm : 2 ≤ m) (hm' : m + 30 ≤ k)
    (hstable : b.Stable (m + 10) bc D t u)
    (hseam : b.Seam m D t u) :
    ∃ C > 0, ∀ {p B}, 0 ≤ B → CylReg (m + 20) bc D t u p →
      JetsBd (m + 20) p (cyl D t u) B → JetsSeam m D t u p →
      ∃ h, CylReg m bc D t u h ∧ JetsBd m h (cyl D t u) (C * B) ∧
        EqOn (b.resid h) p (cyl D t u) ∧
        Function.Periodic h (X.cons (u - t) 0) := /-impl-/ by
  obtain ⟨_, pos, r⟩ := hb.repeater hk hm hm' hseam hstable
  refine ⟨_, pos, ?_⟩
  intro p B nn reg bd js
  obtain ⟨g, gg, gb, per, e⟩ := r.solve 1 (fun _ => p) B nn (fun _ => rfl)
    (fun _ => reg) (fun _ => bd) (fun _ _ hx =>
      self_link hb.lt hx (reg.smooth.lower le_self_add) js)
  have piece0 : piece t u g 0 = g := by simp [piece, T_zero]
  exact ⟨g, piece0 ▸ gg.part t u 0,
    ⟨fun x hx => gb.smooth x hx.2, fun w hw x hx => gb.bound w hw x hx.2⟩,
    piece0 ▸ e 0, by simpa [dt] using per⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid
