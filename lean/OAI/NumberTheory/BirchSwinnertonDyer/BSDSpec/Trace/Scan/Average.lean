module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Class

/-!
# Prime averages from a rate
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan

open Sums BSD BSD.Common Filter
open scoped Topology

variable {K : Type} [Field K] [NumberField K] [Places K]
variable {s : Set (FPlace K)} {c : FPlace K → ℂ} {M : ℂ} {Z : ℝ} {Y : ℝ → ℝ}

theorem initial (h : Rate (aggregate FPlace.q c) 0 0 M Z) (hs : s ∈ cofinite) :
    Tendsto (fun t : ℝ =>
        let I := {v ∈ s | (v.q : ℝ) ≤ t}
        (∑ᶠ v ∈ I, c v) / I.ncard)
      atTop (𝓝 M) := by
    exact (whole_target hs h).initial

theorem initial_card (hs : s ∈ cofinite) :
    ∀ᶠ t : ℝ in atTop, 0 < {v ∈ s | (v.q : ℝ) ≤ t}.ncard := by
    exact (whole_wide hs).present

theorem intervals (h : Rate (aggregate FPlace.q c) 0 0 M Z) (hs : s ∈ cofinite)
    (hy : ∀ᶠ t in atTop, Y t ≤ t) (hy' : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop, t ^ (1-δ) ≤ Y t) :
    Tendsto (fun t : ℝ =>
        let I := {v ∈ s | (v.q : ℝ) ∈ Set.Icc t (t + Y t)}
        (∑ᶠ v ∈ I, c v) / I.ncard)
      atTop (𝓝 M) := by
    let t := whole_target hs h
    obtain ⟨η,hη,d⟩ := exists_between t.pos
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    filter_upwards [hy,hy' η hη,t.near hη d hε] with x hx hx' H
    rw [dist_eq_norm]
    exact H _ _ (closedWindow hx' hx)

theorem intervals_card (hs : s ∈ cofinite)
    (hy : ∀ᶠ t in atTop, Y t ≤ t) (hy' : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop, t ^ (1-δ) ≤ Y t) :
    ∀ᶠ t : ℝ in atTop, 0 < {v ∈ s | (v.q : ℝ) ∈ Set.Icc t (t + Y t)}.ncard := by
    let t := whole_wide hs
    obtain ⟨η,hη,d⟩ := exists_between t.pos
    filter_upwards [hy,hy' η hη,t.present_short hη d] with x hx hx' H
    exact H _ _ (closedWindow hx' hx)

theorem density {D : Type} [Group D] [Finite D] (π : Abelian.Galois K →* D)
    (hsurj : Function.Surjective π) (hop : IsOpen (π.ker : Set (Abelian.Galois K)))
    (hs : s ∈ cofinite) {r : ℝ} (hr : r < 1) :
    ∀ᶠ X : ℝ in atTop,
      X ^ r ≤ ({v ∈ s | (v.q : ℝ) ≤ X ∧ π v.arithFrob = 1}.ncard : ℝ) := by
    let := Fintype.ofFinite D
    obtain ⟨b,hb,eq⟩ := label_mass (1 : D)
    have h := class_rate hs le_rfl π hsurj hop 1
    rw [eq] at h
    filter_upwards [(wide (standard_goodQ K) hb h).many hr] with X hX
    have eq' : {v ∈ s | (v.q : ℝ) ≤ X ∧ π v.arithFrob = 1} =
        Recognition.sample FPlace.q (Recognition.inClass (standard K) s π 1) (Set.Iic X) := by
      ext v
      change (_ ∧ _ ∧ _) ↔ (v ∈ s ∧ IsConj (π v.arithFrob) 1) ∧ (v.q : ℝ) ≤ X
      rw [isConj_one_left]
      tauto
    rw [eq']
    exact hX

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan
