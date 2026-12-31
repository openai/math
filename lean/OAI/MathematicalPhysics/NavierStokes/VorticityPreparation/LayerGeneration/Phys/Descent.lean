module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Ledger
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.DescentPropagationEstimates

/-!
# The unwind bootstrap

This step (also for Euler) only requires crudes at low order. It will be
applied to the *single* surviving pair of impulses: we may forget tags.
`Stage` is a crude survival proposition, `Reach` the bootstrap
improvement. `Stage.boot` reduces this improvement to LP estimates
assuming somewhat tight velocities, via purely instantaneous estimates:
vorticity controls velocity gradient; impulses and their gauged tangents
control velocity and its tangent. This costs only logarithmic losses
from the crudes.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set
open scoped ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys

open LP

variable {d : Rigging} {r : Push} {P : Pair}

namespace Fall

class Tax (p : TierBudgets) : Prop where
  singular : singularC 3 newtonC ≤ p.tierBudget 0

open Filter in
lemma Tax.eventually : ∀ᶠ p in funded, Tax p :=
  (pennies (singularC 3 newtonC)).mono fun _ h => ⟨h⟩

variable [KernelTheory] [Tax d.p]

/-- Periodic logarithmic estimate with fixed crudes and split radius. -/
lemma logGradient (h : d.OK) {w : R3 → R3} {A}
    (hi : JetBoundOn 1 1 1 w univ (d.p.bond 130100))
    (floor : (d.p.tierBudget 260000)⁻¹ ≤ A)
    (hw : ∀ x, ‖w x‖ ≤ A) (x) :
    ‖fderiv ℝ (biotSavart d.L w) x‖ ≤ d.p.tierBudget 132000 * A := by
  let r := (d.p.bond 131000)⁻¹
  refine (biotSavart_log hi (.self h.length_pos) (show 0 < r by pay [])
    (by payfund [h.length_lower]) hw).trans ?_
  have f := log_cost d.p 131500 (x := d.L / r) (by payfund [h.length_lower])
    (by payfund [h.length_pos, h.lengthShort])
  unfold r at f ⊢
  payfund [f, floor, Tax.singular (p := d.p)]

lemma logSpeed (h : d.OK) {m w : R3 → R3} {A}
    (hi : JetBoundOn 1 1 1 m univ (d.p.bond 130100))
    (floor : (d.p.tierBudget 260000)⁻¹ ≤ A)
    (hm : ∀ x, ‖m x‖ ≤ A) (e : curl m = w) (x) :
    ‖biotSavart d.L w x‖ ≤ d.p.tierBudget 132500 * A := by
  rw [← e, biotSavart_curl hi.contDiff (.inl h.length_pos), curl_op.clm_eq]
  payfund [(curl_op (𝕜 := ℝ)).norm_diffCLM, logGradient h hi floor hm x, floor]

end Fall

section
variable {L A C : ℝ} {I J : Set ℝ} {i j : ℕ}

lemma Push.Reg.trim (h : r.Reg L I i A) (b : A ≤ C) (j' : j ≤ i := by omega) :
    r.Reg L I j C := ⟨h.v.trim b, h.v'.trim b, h.div, h.div'⟩

lemma Pair.High.trim (h : P.High L I i A) (b : A ≤ C) (j' : j ≤ i := by omega) :
    P.High L I j C := ⟨h.m.trim b, h.m'.trim b, h.w.trim b, h.w'.trim b⟩

lemma Supply.mono (h : Supply d r P I) (hj : J ⊆ I) :
    Supply d r P J :=
  ⟨fun _ ht => h.err _ (hj ht), fun _ ht => h.tangent _ (hj ht)⟩
end

def Pair.pack (P : Pair) (B : LP.Field ℝ) : Bundle := ⟨P.m, P.w, P.g B, B⟩

namespace Fall

/-- A segment with a surviving impulse package and all needed crudes.
The unwind estimate itself doesn't need all the derivatives here.
It's convenient to keep high estimates on the package, matching how
we obtain the gauged impulse relation in the first place. -/
structure Stage (d : Rigging) (s : Segment) (σ : ℝ) (r : Push) (P : Pair) (B : LP.Field ℝ) :
    Prop extends runway : Runway d s where
  first : d.g ≤ s.a
  air : r.Reg d.L s.I 10 (d.p.bond 130000)
  σ_range : σ ∈ Icc 0 d.p.V⁻¹
  wet : |r.ν - σ ^ 2| ≤ σ ^ 2 / d.p.tierBudget 159000
  wet' : |r.ν'| ≤ σ ^ 2 / d.p.tierBudget 159000
  supply : Supply d r P s.I
  eqn : P.Gauged r B s.I
  pair : P.High d.L s.I 10 (d.p.bond 130000)
  scalar : Band true d.L s.I 10 B (d.p.bond 130000)

/-- Global prices needed for velocity gradient (w) and velocity (m, g). -/
structure Stats (z : Bundle) (t M W : ℝ) : Prop where
  m : ∀ x, ‖z.m t x‖ ≤ M
  g : ∀ x, ‖z.g t x‖ ≤ M
  w : ∀ x, ‖z.w t x‖ ≤ W

abbrev Strong (d : Rigging) (z : Bundle) (t : ℝ) :=
  Stats z t (d.R t ^ (-1.43 : ℝ)) (d.R t ^ (-0.30 : ℝ))

abbrev Easy (d : Rigging) (z : Bundle) (t : ℝ) :=
  Stats z t (d.R t ^ (-1.41 : ℝ)) (d.R t ^ (-0.29 : ℝ))

/-- A successful descent on the segment. -/
structure Reach (d : Rigging) (s : Segment) (σ : ℝ) (r : Push) (P : Pair) (B : LP.Field ℝ) :
    Prop extends stage : Stage d s σ r P B where
  strong : ∀ t ∈ s.I, Strong d (P.pack B) t

abbrev Flow (d : Rigging) (s : Segment) (σ : ℝ) (r : Push) (P : Pair) (B : LP.Field ℝ) :=
  Evolution d s σ (fun _ => r.ν) (fun _ => r.ν') r.v r.v' (P.pack B)

variable {s : Segment} {σ t : ℝ} {B : LP.Field ℝ}

namespace Stage

variable (h : Stage d s σ r P B)
include h

lemma times : s.I ⊆ Icc d.g d.f :=
  Icc_subset_Icc h.first h.last

lemma gauge : Band true d.L s.I 2 (P.g B) (d.p.bond 130100) :=
  (h.pair.g h.scalar).trim (by payfund [h.ok.lengthShort, h.ok.length_pos])

lemma sub {u : Segment} (le : u.a ≤ u.b) (hs : u.I ⊆ s.I) :
    Stage d u σ r P B :=
  ⟨h.runway.mono le hs, h.first.trans (hs ⟨le_rfl, le⟩).1, h.air.mono hs, h.σ_range, h.wet, h.wet',
    h.supply.mono hs, h.eqn.mono hs, h.pair.mono hs, h.scalar.mono hs⟩

lemma buffer : Buffer s.I (Strong d (P.pack B)) (Easy d (P.pack B)) := by
  have ct (a : ℝ) : ContinuousOn (fun t => d.R t ^ a) s.I :=
    h.ok.clock.smooth.continuous.continuousOn.rpow_const
      (fun _ ht => Or.inl (by payfund [h.ok.r_slow (h.times ht)]))
  have pos := h.ok.length_pos
  have lt t (ht : t ∈ s.I) : d.R t ^ (-1.43 : ℝ) < d.R t ^ (-1.41 : ℝ) := by
    payfund [h.ok.r_slow (h.times ht)]
  exact ((Buffer.norm pos h.pair.m.two (ct _) (ct _) lt).and
    ((Buffer.norm pos h.gauge.two (ct _) (ct _) lt).and
      (Buffer.norm pos h.pair.w.two (ct (-0.30)) (ct (-0.29))
        (fun _ ht => by payfund [h.ok.r_slow (h.times ht)])))).mono
    (fun _ _ a => ⟨a.m, a.g, a.w⟩) (fun _ _ b => ⟨b.1, b.2.1, b.2.2⟩)

variable [KernelTheory] [Tax d.p]

lemma pricing (ht : t ∈ s.I) (b : Easy d (P.pack B) t) (x) :
    ‖r.v t x - d.H t x‖ ≤ d.R t ^ (-1.27 : ℝ) ∧ ‖r.v' t x‖ ≤ d.R t ^ (-1.27 : ℝ) ∧
      ‖fderiv ℝ (r.v t - d.H t) x‖ ≤ d.R t ^ (-0.25 : ℝ) := by
  have R := h.ok.r_slow (h.times ht)
  have e := h.supply.err t ht x trivial
  have e' := h.supply.tangent t ht x trivial
  have lo : (d.p.tierBudget 260000)⁻¹ ≤ d.R t ^ (-1.41 : ℝ) := by payfund [R]
  have fee := fee_slow h.ok (h.times ht).1
  have pos := (fee_range h.ok (h.times ht).2).1
  have hw := h.pair.w.down 1
  refine ⟨?_, ?_, ?_⟩
  · have a := logSpeed h.ok (((h.pair.m.down 1).jet ht).weaken (by payfund []))
      lo b.m (h.eqn.curl t ht) x
    rw [← sub_add_cancel (r.v t x - d.H t x) (biotSavart d.L (P.w t) x)]
    exact (norm_add_le ..).trans ((add_le_add e.norm_le a).trans (by payfund [R, fee, pos]))
  · have a := logSpeed h.ok ((h.gauge.down 1).jet ht) lo b.g (h.eqn.curl_g t ht) x
    rw [← sub_add_cancel (r.v' t x) (biotSavart d.L (P.w' t) x)]
    exact (norm_add_le ..).trans ((add_le_add e'.norm_le a).trans (by payfund [R, fee, pos]))
  · rw [← sub_add_cancel (r.v t - d.H t) (biotSavart d.L (P.w t)), fderiv_add
      (e.smooth.differentiableAt (by simp))
      (((hw.slice ht).biotSavart hw.pos).smooth.differentiable (by simp) x)]
    refine (norm_add_le ..).trans ((add_le_add (e.fderiv_le one_pos le_rfl)
      (logGradient h.ok ((hw.jet ht).weaken (by payfund [])) (by payfund [R]) b.w x)).trans ?_)
    payfund [R, fee, pos]

lemma flow (b : ∀ t ∈ s.I, Easy d (P.pack B) t) : Flow d s σ r P B where
  segment := h.runway.good
  wind := ⟨h.air.v.one, h.air.div, fun _ _ => continuousWithinAt_const, h.σ_range,
    fun _ _ => h.wet,
    fun t ht x => (h.pricing ht (b t ht) x).1,
    fun t ht x => (h.pricing ht (b t ht) x).2.2⟩
  regν' _ _ := continuousWithinAt_const
  diffν' _ _ := h.wet'
  vel' t ht x := (h.pricing ht (b t ht) x).2.1
  regm := h.pair.m.two
  regw := h.pair.w.two
  regg := h.gauge.two
  regB := h.scalar.two
  smallm := h.pair.m.small (by payfund [])
  smallw := h.pair.w.small (by payfund [])
  smallg := h.gauge.small (by payfund [])
  smallB := h.scalar.small (by payfund [])
  impulse := h.eqn.m
  vorts := h.eqn.w
  gauge := h.eqn.impulse
  scalar := h.eqn.scalar

/-- Close the bootstrap from a primary output estimate valid as long as
the velocity budget is obeyed. -/
lemma boot (out : ℝ → Prop) (hi : Strong d (P.pack B) s.a)
    (step : ∀ t ∈ s.I, Flow d (s.stop t) σ r P B → out t)
    (pass : ∀ t ∈ s.I, out t → Strong d (P.pack B) t) :
    Reach d s σ r P B ∧ ∀ t ∈ s.I, out t := by
  have hs := h.buffer.boot (h.buffer.self ⟨le_rfl, h.le⟩ hi) (fun t ht b =>
    pass t ht (step t ht ((h.sub (u := s.stop t) ht.1 (Icc_subset_Icc_right ht.2)).flow b)))
  refine ⟨⟨h, hs⟩, fun t ht => step t ht ?_⟩
  have sub : (s.stop t).I ⊆ s.I := Icc_subset_Icc_right ht.2
  exact (h.sub (u := s.stop t) ht.1 sub).flow fun _ hu => h.buffer.self (sub hu) (hs _ (sub hu))

end Stage

lemma Reach.flow [KernelTheory] [Tax d.p] (h : Reach d s σ r P B) : Flow d s σ r P B :=
  h.stage.flow fun t ht => h.buffer.self ht (h.strong t ht)

end Fall

/-! ## Extracting output bounds -/

open Fall
variable {s : Segment} {σ t u : ℝ} {B : LP.Field ℝ} {f : Pool}

lemma Fall.Stage.spool (h : Stage d s σ r (f.pair u true) B) (ht : t ∈ s.I) :
    f.Spool d.L u t (B t) :=
  ⟨h.scalar.slice ht, h.eqn.curl_g t ht⟩

lemma Pool.base {tan y a b c}
    (h : ((f.pair u tan).pack B).Bounds t y a b c) :
    ‖f.m u t y‖ ≤ a ∧ ‖f.w u t y‖ ≤ b :=
  ⟨h.m, h.w⟩

lemma asPrices {y R A}
    (h : ((f.pair u true).pack B).active t y A R) :
    f.Prices u t (B t) y R A :=
  ⟨h.m, h.w, h.B, h.g⟩

lemma Pool.light {c : Course}
    (run : ∀ u, c.hits u → ∃ tan B, (c.turns u → tan = true) ∧
        Reach d s σ (f.push u tan) (f.pair u tan) B) :
    f.Light c d.L d.R s.I where
  base t ht u hu y := by
    obtain ⟨_, _, _, h⟩ := run u hu
    exact ((h.strong t ht).m y).trans (by payfund [h.ok.r_slow (h.times ht)])
  tan t ht u hu := by
    obtain ⟨tan, _, b, h⟩ := run u hu.1
    cases b hu
    exact ⟨_, h.spool ht, fun y => ((h.strong t ht).g y).trans
      (by payfund [h.ok.r_slow (h.times ht)])⟩

/-! ## The three stretches and the Euler rival -/

namespace Fall

variable {z : Bundle}

lemma late_stats (h : d.OK) (ht : t ∈ Icc d.g d.f) {K}
    (hK : K ≤ d.p.tierBudget 175030) (a : ∀ x, z.active t x K (d.R t)) :
    Strong d z t :=
  have m : K / d.R t ^ 2 ≤ d.R t ^ (-1.43 : ℝ) := by payfund [h.r_slow ht, hK]
  ⟨fun x => (a x).m.trans m, fun x => (a x).g.trans m,
    fun x => (a x).w.trans (by payfund [h.r_slow ht, hK])⟩

lemma early_stats (h : d.OK) (ht : t ∈ Icc d.g d.b) {K a e}
    (hK : K ≤ d.p.tierBudget 118000) (ha : 0 ≤ a) (he : e ≤ (d.p.bond 7000)⁻¹)
    (g : EarlyGate d z t K a e) : Strong d z t := by
  have all x : ‖z.m t x‖ ≤ d.R t ^ (-1.43 : ℝ) ∧ ‖z.g t x‖ ≤ d.R t ^ (-1.43 : ℝ) ∧
      ‖z.w t x‖ ≤ d.R t ^ (-0.30 : ℝ) := by
    have claim {A W C} (h : z.Bounds t x A W C) (m : A ≤ d.R t ^ (-1.43 : ℝ))
        (w : W ≤ d.R t ^ (-0.30 : ℝ)) :=
      And.intro (h.m.trans m) (And.intro (h.g.trans m) (h.w.trans w))
    have R := h.r_early ht
    by_cases u : 0 < d.ufire t x
    · apply claim (g.active x u) <;> payfund [R, hK]
    by_cases p : 0 < d.sfire t x ∨ 0 < d.pfire t x
    · apply claim (g.park x p) <;> payfund [R, hK]
    push Not at p
    apply claim (g.tail x ((not_lt.mp u).trans ha) (p.1.trans ha) (p.2.trans ha)) <;>
      payfund [R, he]
  exact ⟨fun x => (all x).1, fun x => (all x).2.1, fun x => (all x).2.2⟩

namespace Stage

variable [KernelTheory] [Tax d.p]

lemma early (h : Stage d s σ r P B) (ht : s.b ≤ d.b)
    (hi : EarlyIn d (P.pack B) s.a) :
    Reach d s σ r P B ∧ ∀ t ∈ s.I, EarlyOut d (P.pack B) t :=
  h.boot _ (early_stats h.ok ⟨h.first, h.le.trans ht⟩ (by pay []) (by norm_num)
    (by payfund []) hi)
    (fun _ hu e => Descent.early h.ok e h.first (hu.2.trans ht) hi _ ⟨hu.1, le_rfl⟩)
    (fun _ hu => early_stats h.ok ⟨h.first.trans hu.1, hu.2.trans ht⟩ le_rfl
      (by norm_num) le_rfl)

lemma middle (h : Stage d s σ r P B) (lo : d.b ≤ s.a) (ht : s.b ≤ d.s)
    (hi : FirstIn d (P.pack B) s.a) :
    Reach d s σ r P B ∧ ∀ t ∈ s.I, FirstOut d (P.pack B) t :=
  h.boot _ (late_stats h.ok (h.times ⟨le_rfl, h.le⟩) (by payfund []) hi.active)
    (fun _ hu e => Descent.first h.ok e lo (hu.2.trans ht) hi _ ⟨hu.1, le_rfl⟩)
    (fun _ hu o => late_stats h.ok (h.times hu) (by payfund []) o.active)

lemma final (h : Stage d s σ r P B) (lo : d.s ≤ s.a)
    (hi : LastIn d (P.pack B) s.a) :
    Reach d s σ r P B ∧ ∀ t ∈ s.I, LastOut d (P.pack B) t :=
  h.boot _ (late_stats h.ok (h.times ⟨le_rfl, h.le⟩) (by payfund []) hi.active)
    (fun _ hu e => Descent.last h.ok e lo (hu.2.trans h.last) hi _ ⟨hu.1, le_rfl⟩)
    (fun _ hu o => late_stats h.ok (h.times hu) (by payfund []) o.active)

lemma euler (h : Stage d s σ r P B) (zero : σ = 0) (lo : d.s ≤ s.a)
    (hi : EulerIn d (P.pack B) s.a) :
    Reach d s σ r P B ∧ ∀ t ∈ s.I, EulerOut d (P.pack B) t :=
  h.boot _ (late_stats h.ok (h.times ⟨le_rfl, h.le⟩) (by payfund []) hi.active)
    (fun _ hu e => Descent.euler h.ok e zero lo (hu.2.trans h.last) hi _ ⟨hu.1, le_rfl⟩)
    (fun _ hu o => late_stats h.ok (h.times hu) (by payfund []) o.active)

end Stage

/-- Gates supplied during late unwinding. -/
structure Gates (d : Rigging) (z : Bundle) (t : ℝ) : Prop where
  middle : t ≤ d.s → FirstOut d z t
  deep : d.s ≤ t → LastOut d z t

lemma Stage.late [KernelTheory] [Tax d.p] (h : Stage d s σ r P B)
    (lo : s.a ∈ Icc d.b d.s) (hi : FirstIn d (P.pack B) s.a) :
    Reach d s σ r P B ∧ ∀ t ∈ s.I, Gates d (P.pack B) t := by
  suffices o : ∀ t ∈ s.I, Strong d (P.pack B) t ∧ Gates d (P.pack B) t from
    ⟨⟨h, fun t ht => (o t ht).1⟩, fun t ht => (o t ht).2⟩
  have m u (hu : u ∈ s.I) (us : u ≤ d.s) :
      Strong d (P.pack B) u ∧ FirstOut d (P.pack B) u :=
    have g := (h.sub (u := s.stop u) hu.1 (Icc_subset_Icc_right hu.2)).middle lo.1 us hi
    ⟨g.1.strong u ⟨hu.1, le_rfl⟩, g.2 u ⟨hu.1, le_rfl⟩⟩
  intro t ht
  rcases lt_or_ge t d.s with lt | ge
  · exact ⟨(m t ht lt.le).1, fun _ => (m t ht lt.le).2,
      fun h => (lt.not_ge h).elim⟩
  have g := (h.sub (u := ⟨d.s, s.b⟩) (ge.trans ht.2) (Icc_subset_Icc_left lo.2)).final le_rfl
    (Descent.changeover h.ok (m d.s ⟨lo.2, ge.trans ht.2⟩ le_rfl).2)
  exact ⟨g.1.strong t ⟨ge, ht.2⟩, fun le => (m t ht le).2, fun _ => g.2 t ⟨ge, ht.2⟩⟩

end Fall
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
