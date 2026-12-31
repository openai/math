module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineSingular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineContrast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallRecordHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness.PrescriptionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineCKV
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerMenu
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastSkyBeacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndReadings

/-!
# Reflecting results (joint statement)

See “Smooth branching and radiation at the anti-de Sitter boundary”:
`Results` gives

* “Visible collapse at fixed charges”,
* “Smooth wall records”,
* “Bulk and both radiation fields”,

with the observation and prescription conclusions.

This includes small-data formation and completeness on the reference
side, while on the visible-collapse side including the causal structure,
branching and observational experiments and even AF tangent developments
(center realized, and radiation at the wall). We get *one* sequence
of scales working simultaneously for the singular and regular experiments,
even for **all** singular experiment requests, with their programs.

Clocks: `Scale.KeepsTime` and related finite-precision bounds are used
throughout, with epsilon as the regular compactified spacetime-jet norm
of “The reflecting problem”. The comparison gauge respects the marking,
and the gauge used in all the clock estimates, smallness and agreement
bounds is the same. Agreements with the reference also include separately
its ten charges (which can be matched exactly); see `MarkingLaws`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set ADS.Tangent
open scoped ContDiff Matrix

/-! ## Conventions and properties -/

/-- Completeness witness: the slice metric is uniformly comparable with
hyperbolic space on the ball (in particular complete). -/
def IData.Comparable (d : IData) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ interior disk, ∀ v : V 3,
    defZ (tx 0 x) ^ 2 * bil (d.h x) v v ∈ Icc (c * (v ⬝ᵥ v)) (C * (v ⬝ᵥ v))

/-- The wall future really uses exactly nonnegative times in the marked domain. -/
def Universe.WallFuture (X : Universe) : Prop :=
  X.W.dom X.future = {q ∈ X.dom | 0 ≤ q.1}

/-- Event horizon in the physical future: black but on the relative frontier
of the visible region. -/
def Universe.HorizonEvent (X : Universe) : Prop :=
  ∃ x ∈ X.phys ∩ X.future, x ∉ X.visible ∧ x ∈ closure (X.phys ∩ X.future ∩ X.visible)

/-- Facts about the formulation, notably the invariant meaning of the
charge coordinates and of the stress. -/
structure MarkingLaws : Prop where
  dev {M : Mfd 4} {W : Wall M} {U : Set M} {σ} :
    W.Local ∞ U → W.Slice U σ → W.h.Cauchy U (σ '' disk) → W.Dev U σ
  ward {M : Mfd 4} {W : Wall M} {U} {k : ℕ∞ω} :
    W.Good k U → 16 ≤ k →
    ∀ r : ℕ∞ω, r + 3 ≤ k → IsStress r (W.dom U) (W.stress U)
  retains {M : Mfd 4} {W : Wall M} {U D} {k k' : ℕ∞ω} :
    W.Good k U → W.Good k' D → U ⊆ D → EqOn (W.stress U) (W.stress D) (W.dom U)
  collar {M : Mfd 4} {W : Wall M} {U} {k : ℕ∞ω} :
    W.Good k U → ∀ q ∈ W.dom U,
    ∀ r : ℕ∞ω, 6 ≤ r → r + 8 ≤ k →
    ∃ c : Wall.Collar M, c.Valid W r U ∧ InjOn c.e c.D ∧ q ∈ c.base
  expansion {M : Mfd 4} {W : Wall M} {U} {k : ℕ∞ω} :
    W.Good k U → 16 ≤ k → ∀ (c : Wall.Collar M) (r), c.Valid W r U →
    ∀ q ∈ c.base, c.Expansion W q ∧ W.stressIn c.edge q = W.stress U q
  fields (Y) : IsCKV Y ↔ ∃! x, Y = ckv x
  generators (x) : IsCKV (ckv x)
  charge_eq {X : Universe} : X.Dev → ∀ t, (∀ n, (t, n) ∈ X.dom) →
    (∀ x : ChargeVec, charge X.stress t (ckv x) = x.pair X.data.charges) ∧
    charge X.stress t (fun _ => Pi.single 0 1) = X.data.charges.1
  future {X : Universe} : X.Dev → X.WallFuture
  horizon {X : Universe} : X.Dev → X.initial ⊆ X.visible →
    ((X.phys ∩ X.future) \ X.visible).Nonempty → X.HorizonEvent
  trap {X : Universe} {P : Mfd 2} {i : P → X.M} :
    X.Dev → X.g.WeakTrap X.phys P i → Disjoint (range i) X.visible
  comparable {d : IData} : d.Admissible → d.Comparable
  empty : Rep.Germ bg
  germ {X : Universe} {a : Rep} {L : ℝ} :
    X.Dev → X.Match L a → 0 ≤ L → a.Germ ∧ a.data = X.data
  /-- In particular for every slice in a Match slab. -/
  slabs {X : Universe} {a : Rep} {D : Set (V 4)} {f t} :
    X.Dev → a.Thread D → a.wall.Good ∞ D → a.wall.Emb X.W ∞ D X.U f →
    tx t '' disk ⊆ D → X.W.Whole X.U (f ∘ tx t)
  contrast : Contrast
  shrink (O : Set IData) : IData.Open O → Rep.data bg ∈ O →
    ∀ᶠ k in atTop, ∀ R : Scale, R.Good k →
      R.ref.data ∈ O ∧ ∀ X, R.Comp k X → X.data ∈ O

/-! ## Prescription -/

open Computation.Randomness in
/-- Simultaneous prescription and two random exponents: available programs.
Use with `Runaway.WithWatch` on the resulting collapse. -/
structure Programs (fw : ℕ → Firmware → Prop) (K : ℕ) (f : Firmware) : Prop where
  valid : f.Valid
  prescribe {J u v : ℝ} : Targets f J u v →
    ∃ s, Wanted fw ⟨K, f, s⟩ ∧
      f.J s = J ∧ f.vLo s = u ∧ f.vHi s = v
  available (o : Oracle) : Nonempty (ΩSetting o)
  random :
    ∃ c₁ C₁ c₂ C₂ : ℚ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (a : ΩSetting 0) (b : ΩSetting (jump 0)),
        ∃ s, Wanted fw ⟨K, f, s⟩ ∧ RandomScript f c₁ C₁ c₂ C₂ a b s

/-! ## Instantiating at the exact charges -/

section

variable [Contrast] {R : ℕ → Scale} {O : ℕ → Offset}

private lemma choose_exact {P : ℕ → Universe → Offset → Prop}
    (h : ∀ᶠ n in atTop, Shared (R n) (O n) (n + 1) (P n)) :
    ∃ X : ℕ → Universe, ∃ o : ℕ → Offset, ∀ᶠ n in atTop,
      (R n).Exact (X n).data ∧ (X n).data.grade ≠ (R n).ref.data.grade ∧
        (R n).Comp (n + 1) (X n) ∧ P n (X n) (o n) := by
  have hall : ∀ᶠ n in atTop, ∃ X o,
      (R n).Exact X.data ∧ X.data.grade ≠ (R n).ref.data.grade ∧
        (R n).Comp (n + 1) X ∧ P n X o := by
    filter_upwards [h] with n hn
    obtain ⟨o, _, hm⟩ := hn
    obtain ⟨_, _, ⟨d, hd, he⟩, hall⟩ := hm.distinct
    obtain ⟨X, rfl, hc, hp, hg⟩ := hall d hd
    exact ⟨X, o, he, hg, hc, hp⟩
  obtain ⟨X, hX⟩ := hall.choice
  exact ⟨X, hX.choice⟩

lemma Tangent.Regular.exact_tail {E : Experiment} (h : Regular R O E) :
    ∃ (X : ℕ → Universe) (o : ℕ → Offset),
      (∀ᶠ n in atTop, (R n).Exact (X n).data ∧ (R n).Comp (n + 1) (X n) ∧
        (X n).data.grade ≠ (R n).ref.data.grade) ∧
      E.Occurs R O X o := by
  obtain ⟨_, h, lim⟩ := h
  obtain ⟨X, o, ho⟩ := choose_exact h
  exact ⟨X, o, ho.mono (fun _ h => ⟨h.1, h.2.2.1, h.2.1⟩), lim X o (ho.mono fun _ h => h.2.2)⟩

lemma Tangent.Single.exact_tail {A : Set Experiment} (h : Single R O A) :
    ∃ (X : ℕ → Universe) (o : ℕ → Offset),
      (∀ᶠ n in atTop, (R n).Exact (X n).data ∧ (R n).Comp (n + 1) (X n) ∧
        (X n).data.grade ≠ (R n).ref.data.grade) ∧
      ∀ E ∈ A, ∃ f : ℕ → ℕ, StrictMono f ∧ E.Occurs (R ∘ f) (O ∘ f) (X ∘ f) (o ∘ f) := by
  obtain ⟨_, h, lim⟩ := h
  obtain ⟨X, o, ho⟩ := choose_exact h
  refine ⟨X, o, ho.mono (fun _ h => ⟨h.1, h.2.2.1, h.2.1⟩), fun E he => ?_⟩
  obtain ⟨f, hm, hx⟩ := lim E he
  exact ⟨f, hm, hx X o (ho.mono fun _ h => h.2.2)⟩

lemma Singular.exact_tail {Q : Quest} {s : Seat} {w : Obs.Dials} (h : Singular R O Q s w) :
    ∃ (X : ℕ → Universe) (o : ℕ → Offset),
      (∀ᶠ n in atTop, (R n).Exact (X n).data ∧ (R n).Comp (n + 1) (X n) ∧
        (X n).data.grade ≠ (R n).ref.data.grade ∧
        ∃ r, (R n).Witness (n + 1) (X n) (o n) Q s w r ∧
          (∀ θ, 20 ≤ r.d θ) ∧
          ClockClose Q.K (2 * tol (n + 1)) r.d (fun _ => (R n).T + Real.pi / 2)) ∧
      s.exp.Occurs R O X o := by
  obtain ⟨_, h, lim⟩ := h
  obtain ⟨X, o, ho⟩ := choose_exact h
  exact ⟨X, o, ho.mono (fun _ h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2⟩),
    lim X o (ho.mono fun _ h => ⟨h.2.2.1, h.2.2.2.1⟩)⟩

end

/-! ## Joint result -/

/-- Three reflecting theorems. For visible collapse at fixed charges,
`wanted_nonempty` gives requests at each high order (or prescribe the
observation outcomes), and see `Singular.exact_tail` for convenience.

`Regular`, `Single` and `Singular` include openness as in “Visible collapse at
fixed charges”. The extension properties apply in full on these open sets:
`IsCollapse` covers visibility, obstruction and passage;
`WithReadings` gives item 4; `WithRecords` gives “Smooth wall records” and
a finite-order version. -/
structure Results : Prop where
  marking : MarkingLaws
  calibration : Box.NewsAPI

  reflecting : ∃ (fw : ℕ → Firmware → Prop) (R : ℕ → Scale) (O : ℕ → Offset),
    (∀ K ≥ 100, DialBand (fw K) ∧ ∀ f, fw K f → Programs fw K f) ∧
    (∀ n, (R n).Good (n + 1) ∧ Formed (R n).ref ∧ (R n).Beacon (n + 1)) ∧
    (∀ n, (R (n+1)).E < (R n).E/2) ∧
    (∀ E ∈ Eligible, E.Valid ∧ Regular R O E) ∧
    Single R O Eligible ∧
    ∃ q : ℕ → ℕ, ∀ Q, Wanted fw Q → ∃ s w, ValidSeat Q (q Q.K) s w ∧ Singular R O Q s w

  readings {X : Universe} {r : Runaway X} :
    X.MG → r.IsCollapse 2 → r.WithReadings

  records {X : Universe} {r : Runaway X} {k : ℕ} :
    X.MG → r.IsCollapse (Record.price k) → (∀ θ, 20 ≤ r.d θ) → r.WithRecords k

lemma Results.extensions (h : Results)
    {R : Scale} {k : ℕ} {X : Universe} {o : Offset} {Q : Quest} {s : Seat}
    {w : Obs.Dials} {r : Runaway X} (hc : R.Comp k X) (hw : R.Witness k X o Q s w r)
    (hd : ∀ θ, 20 ≤ r.d θ) :
    r.WithReadings ∧ r.WithRecords Q.K := by
  obtain ⟨_, hx⟩ := hc
  exact ⟨h.readings hx.mg (hw.1.mono (by omega)), h.records hx.mg hw.1 hd⟩

/-- Convenience: take just one singular experiment of given order. -/
theorem Results.example_singular (h : Results) (K : ℕ) (hk : 100 ≤ K) :
    ∃ (R : ℕ → Scale) (O : ℕ → Offset) (Q : Quest) (s : Seat) (w : Obs.Dials),
      (∀ n, (R n).Good (n+1)) ∧ Q.K = K ∧ Singular R O Q s w := by
  obtain ⟨fw, R, O, p, hg, _, _, _, _, hq⟩ := h.reflecting
  obtain ⟨f, hf⟩ := (p K hk).1.exists_of
  obtain ⟨Q, hk, hw⟩ := wanted_nonempty fw K hk f hf ((p K hk).2 _ hf).valid
  obtain ⟨s, w, _, hs⟩ := hq Q hw
  exact ⟨R, O, Q, s, w, fun n => (hg n).1, hk, hs⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
