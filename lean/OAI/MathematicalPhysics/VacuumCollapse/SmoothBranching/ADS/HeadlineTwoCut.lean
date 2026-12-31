module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineStatement

/-!
# News from two cuts

A companion to "Bulk and both radiation fields". This applies to
`Experiment.Occurs` in all the outcomes for regular and singular seeds,
including on subsequences as well as full tails (one takes the corresponding
sequence for `R`, `X` etc.). On each such occurrence, the universes eventually
satisfy `Dev` by the comparison conclusions.

The assertion concerns actual readings on the two cuts, known clocks (including
their angular derivatives), and the calibrated news. The two-cut limit
is smooth (all angular jets, uniformly). Together with stable inversion for divergence
(on symmetric trace-free tensors), this gives exact determination of the difference.
Moreover it can be approximated by projection at finite index, with convergence
in the uniform norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open ADS.Tangent Filter
open scoped Matrix Topology

namespace TwoCut

/-- The angular one-form read on the cut at calibrated time `u`.

Both slots τ are in cylinder frames. `o` uses cylinder time.
In the manuscript formula here `c = p.sign * o`. -/
def reading (p : Pol) (m : ℝ) (τ : cyl → Mat 3 3) (o : sph 2 → ℝ)
    (u : ℝ) (θ : sph 2) : V 2 :=
  let s := τ (Tangent.stamp m p o (u, θ))
  let d := (sph 2).gradUp sph.round o θ
  fun i => p.sign * (s 0 i.succ + ∑ j : Fin 2, d j * s j.succ i.succ)

/-- Divergence on the sphere, contracting the first slot with the derivative. -/
def divergence (f : V 3 → Mat 3 3) : sph 2 → V 2 :=
  (sph 2).div sph.round ((sph 2).pullback (flat 3) (fun θ => θ.1) f)

open scoped Matrix.Norms.Elementwise in
/-- Extrinsic tensor, regular, tangential, symmetric and trace free. -/
structure STF (f : V 3 → Mat 3 3) : Prop where
  cd (θ : sph 2) : ContDiffAt ℝ 1 f θ.1
  tangent (θ : sph 2) : f θ.1 *ᵥ θ.1 = 0
  symm (θ : sph 2) : (f θ.1).IsSymm
  trace (θ : sph 2) : (f θ.1).trace = 0

def Valid (seed : AFSeed) (p : Pol) (b : Box) : Prop :=
  match p with
  | .past => seed.Quiet b
  | .future => seed.Test b

def Full (p : Pol) (b : Box) (u : ℝ) : Prop :=
  ∀ θ, (u, θ) ∈ (b.wave p).dom

/-- Extrinsic tensor of news difference. -/
def newsChange (N : V 4 → Mat 3 3) (u v : ℝ) (x : V 3) : Mat 3 3 :=
  N (tx u x) - N (tx v x)

/-- How a tensor is encoded in limiting fluxes. -/
def coded (f : V 3 → Mat 3 3) : sph 2 → V 2 :=
  (2 / 3 : ℝ) • divergence f

/-- Project onto the divergence image (C¹ tensors) then invert,
given just the flux difference and an accuracy stage. Rationale:
pick an approximately closest vector; in case of *exact*
feasibility pick that vector so this is a set-theoretic retraction
in flux space. No continuity, linearity or computability requirement. -/
structure Projection (P : ℕ → (sph 2 → V 2) → V 3 → Mat 3 3) : Prop where
  stf : ∀ n F, STF (P n F)
  exact (n) {f} : STF f → coded (P n (coded f)) = coded f
  near (n F) {f ε} : STF f → (∀ θ, ‖F θ - coded f θ‖ ≤ ε) →
    ∀ θ, ‖F θ - coded (P n F) θ‖ ≤ ε + tol n

/-- Angular one-form components in a preferred stereographic chart. -/
def components (θ : sph 2) (f : sph 2 → V 2) (y : V 2) : V 2 :=
  (jac (flat 2) (sph 2) ((sph 2).chart θ).symm y)ᵀ *ᵥ f (((sph 2).chart θ).symm y)

structure AngularClose (k : ℕ) (ε : ℝ) (f g : sph 2 → V 2) (θ : sph 2) : Prop where
  left : ContDiffAt ℝ k (components θ f) ((sph 2).chart θ θ)
  right : ContDiffAt ℝ k (components θ g) ((sph 2).chart θ θ)
  jets : jnorm k (components θ f - components θ g) ((sph 2).chart θ θ) ≤ ε
  point : ‖f θ - g θ‖ ≤ ε

end TwoCut
open TwoCut

open scoped Matrix.Norms.Elementwise in
/-- Two-cut determination. In `formula`, `p` specifies which window;
`o` is the calibrated offset; `seed` can be from any of the experiments.
`hb` is exactly membership as used to form the seed experiment (incoming:
quiet box; outgoing: regular future box).
-/
class TwoCutAPI : Prop where
  unique {f g : V 3 → Mat 3 3} :
    STF f → STF g → divergence f = divergence g → ∀ θ : sph 2, f θ.1 = g θ.1

  /-- Stable inversion from two-cut limiting flux. -/
  stable :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g} {ε : ℝ}, STF f → STF g →
      (∀ θ, ‖coded f θ - coded g θ‖ ≤ ε) →
      ∀ θ : sph 2, ‖f θ.1 - g θ.1‖ ≤ C * ε

  project : ∃ P, Projection P

  /-- Exact moving-cut divergence identity, with m inside the divergence.
  Derivative in calibrated time, divergence in angle keeping calibrated
  time fixed. In particular the pullback here takes the angular part in
  the ordinary cylinder frame: *after* the sample (argument change). -/
  ward {U τ p m} {o : sph 2 → ℝ} {u : ℝ} {θ : sph 2} :
    IsStress 1 U τ → Cd (sph 2) line 1 o → Tangent.stamp m p o (u, θ) ∈ U →
    HasDerivAt (fun t => reading p m τ o t θ)
      ((sph 2).div sph.round
        ((sph 2).pullback cyl (fun φ => (u, φ)) (m • τ ∘ Tangent.stamp m p o)) θ)
      u

  /-- A pointwise finite-error estimate for one stress field (on
  that part of a cylinder where defined) and one smooth news test,
  using just the tests along an angular generator. Angular correction
  is in the reading, so no need to control derivatives of the offset.
  This form is also suitable against continued outgoing news and
  moving deadlines, on segments covered by the comparison and
  where the chosen stress extension satisfies Ward. -/
  estimate (k : ℕ) :
    ∃ C : ℝ, ∀ (θ : sph 2) {p U τ m} {o : sph 2 → ℝ} {N : V 4 → Mat 3 3} {u v ε : ℝ},
      IsStress (k + 1) U τ → Cd (sph 2) line (k + 1) o →
      (∀ w ∈ Set.uIcc u v, ContDiffAt ℝ (k + 2) N (tx w θ.1)) →
      (∀ w ∈ Set.uIcc u v, Pulse U τ m p o (radiation N) (k + 1) ε (w, θ)) →
      AngularClose k (C * ε * |u - v|) (reading p m τ o u - reading p m τ o v)
        (coded (newsChange N u v)) θ

  formula (h : Results) {seed : AFSeed} {p : Pol} {b : Box} (hb : Valid seed p b)
      {R : ℕ → Scale} {O : ℕ → Offset} {X : ℕ → Universe} {o : ℕ → Offset}
      (hd : ∀ᶠ n in atTop, (X n).Dev) (hx : seed.experiment.Occurs R O X o)
      {u u₀ : ℝ} (hu : Full p b u) (hu₀ : Full p b u₀) :
    let S := newsChange b.news u u₀
    let F (n : ℕ) :=
      let atCut := reading p (R n).m (X n).stress (o n p)
      atCut u - atCut u₀
    STF S ∧ TendstoUniformly F (coded S) atTop ∧
      (∀ k ε, 0 < ε → ∀ᶠ n in atTop, ∀ θ, AngularClose k ε (F n) (coded S) θ) ∧
      ∀ P, Projection P →
        TendstoUniformly (fun n (θ : sph 2) => P n (F n) θ.1) (fun θ => S θ.1) atTop

  /-- Even for the tested intervals up to and including the moving
  deadline. Use the seat witness from `ValidSeat.seed`, with the
  **continuing** news. Readings here use the high-order extension,
  so also read the original stress wherever in its marked domain
  (`MarkingLaws.retains`). -/
  moving_estimate (h : Results) (j : ℕ) :
    ∃ C : ℝ, ∀ {R : Scale} {k X} {o : Offset} {Q : Quest} {l : Star.Leg}
      {past w} {r : Runaway X} {u v : ℝ},
      j + 1 ≤ Q.K →
      l.box.FoldCalibration ((Q.K + 10 : ℕ) : WithTop ℕ∞) →
      R.Witness k X o Q (l.seat past) w r →
      Cd (sph 2) line (j + 1) (o .future) →
      (∀ θ, Set.uIcc u v ⊆ Set.Icc (-(k : ℝ)) (moving R.m (o .future) r.d θ)) →
      let S := newsChange l.box.news u v
      let F := reading .future R.m (X.W.stress r.D) (o .future)
      STF S ∧ ∀ θ, AngularClose j (C * tol k * |u - v|) (F u - F v) (coded S) θ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
