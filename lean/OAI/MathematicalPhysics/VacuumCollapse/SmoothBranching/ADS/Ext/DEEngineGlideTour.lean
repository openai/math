module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineOffice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor

/-!
# Symmetries and causal regions for the era oscillator

ADS `dann`, F D: the axial reduction uses not just reality and
deck equivariance but also exact support and causality properties.
Here we spell out the certificates. Using `VentTheory`, they apply
to the entire oscillator solve and optical elimination, yielding
for instance dilation symmetry of homogeneous optical fields,
or exact matching up to a depth.

A key geometric notion is a **trip**: a possible sampling dependency
from a target to a source. It's constrained to a permissible radial
scale, and above a small positive threshold the dependency
is one-sided. Trips capture dynamics, while the solve on a closed region
also uses the wide-germ property.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-! ## Conjugation for slice tests -/

section
namespace Axis.Plan

open ZoomCalc
open scoped ComplexConjugate Matrix

variable [Zoom] {i : Type}

/-- At this mode and spacetime point, all windows see a sliced field. -/
def Cross (m : Plan i) (k : Clock i) (x : K4) (A : KM) : Prop :=
  ∀ ⦃w⦄, w ∈ m.windows k → ∀ ⦃z⦄, z ∈ w.S → w.chart z = x →
    SW.Slice (w.v z) (w.Y (fun _ => A) z)

/-- At opposite allowed modes, conjugation preserves slice tests. -/
def Polar [Finite i] (m : Plan i) : Prop :=
  ∀ ⦃k⦄, m.Has k → m.Has (-k) → ∀ ⦃x⦄, x ∈ m.face k → x ∈ m.face (-k) →
    ∀ ⦃A⦄, m.Cross k x A → m.Cross (-k) x (A.map conj)

variable {m : Plan i} {k : Clock i} {x : K4} {A B : KM}

theorem Cross.zero : m.Cross k x 0 := by
  intro _ _ _ _ _
  simpa [Window.Y, Window.metric] using SW.slice_zero _

theorem Cross.add (a : m.Cross k x A) (b : m.Cross k x B) : m.Cross k x (A + B) := by
  intro w hw z hz e
  simpa only [Window.Y, Window.metric, mul_add, add_mul, smul_add]
    using (a hw hz e).add (b hw hz e)

theorem Cross.smul (a : m.Cross k x A) (c : KC) : m.Cross k x (c • A) := by
  intro w hw z hz e
  simp only [Window.Y, Window.metric, Matrix.mul_smul, Matrix.smul_mul]
  rw [smul_comm _ c, smul_comm _ c]
  exact (a hw hz e).smul c

theorem sliced_iff_cross [Finite i] {f : MP i} :
    m.Sliced f ↔ ∀ k, m.Has k → ∀ x, m.Cross k x (Clock.mode f k x) :=
  ⟨by rintro h k hk x w hw z hz rfl; exact h k hk w hw z hz,
   fun h k hk _ hw _ hz => h k hk _ hw hz rfl⟩

end Axis.Plan
end

namespace D.E.Engine

open ZoomCalc Place Rotate

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Trips -/

/-- Permissible scale. A bare oracle has no trips. -/
def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Book.capDepth (b : Book) : Load → K
  | .bare => 0
  | .first => 2 * b.dial.Ldiam
  | .second => 2 * b.dial.Odiam
  | .full => 2 * b.dial.Hdiam

/-- Possible sampling dependency of target x on source y.
Trip doors are fuzzy in radial depth (relative infinitesimal halos),
and the specified aperture conditions propagate in either direction. -/
structure Trip (b : Book) (l : Load) (x y : K4) : Prop where
  ap ⦃t : K⦄ : 540 ≤ t → t ≤ 980 →
    (b.dial.Admit b.ann t x ↔ b.dial.Admit b.ann t y)
  nonbare : l ≠ .bare
  start : Fuzzy |b.ann.level x| (b.capDepth l)
  stop : Fuzzy |b.ann.level y| (b.capDepth l)
  start_full : Fuzzy |b.ann.level x| (b.capDepth .full)
  stop_full : Fuzzy |b.ann.level y| (b.capDepth .full)
  before : Fuzzy (1e-25 * b.dial.Ldiam) (b.ann.level x) → Fuzzy (b.ann.level x) (b.ann.level y)

/-- Closed under trips, e.g. suitable apertures and door suffixes. -/
def Closed (b : Book) (l : Load) (U : Set K4) : Prop :=
  ∀ ⦃x y⦄, x ∈ U → Trip b l x y → y ∈ U

variable {b : Book} {l : Load} {x y : K4} {U V : Set K4}

theorem Trip.full (h : Trip b l x y) : Trip b .full x y :=
  { h with nonbare := by decide, start := h.start_full, stop := h.stop_full }

namespace Closed

theorem bare : Closed b .bare U :=
  fun _ _ _ t => (t.nonbare rfl).elim

theorem of_full (h : Closed b .full U) : Closed b l U :=
  fun _ _ hx t => h hx t.full

theorem univ : Closed b l Set.univ :=
  fun _ _ _ _ => trivial

theorem inter (h : Closed b l U) (k : Closed b l V) : Closed b l (U ∩ V) :=
  fun _ _ hx t => ⟨h hx.1 t, k hx.2 t⟩

theorem union (h : Closed b l U) (k : Closed b l V) : Closed b l (U ∪ V) :=
  fun _ _ hx t => Or.imp (h · t) (k · t) hx

theorem admit {t : K} (lo : 540 ≤ t) (hi : t ≤ 980) :
    Closed b l {x | b.dial.Admit b.ann t x} :=
  fun _ _ hx h => (h.ap lo hi).mp hx

theorem not_admit {t : K} (lo : 540 ≤ t) (hi : t ≤ 980) :
    Closed b l {x | ¬ b.dial.Admit b.ann t x} :=
  fun _ _ hx h hy => hx ((h.ap lo hi).mpr hy)

/-- Can always close the trajectory at a (sufficiently large)
upper endpoint. -/
theorem fuzzy_high {r : K} (h : Fuzzy (b.capDepth l) r) :
    Closed b l {x | Fuzzy (b.ann.level x) r} := by
  intro x y _ t
  exact (t.stop.trans h).trans_left (le_abs_self _)

theorem fuzzy_low {r : K} (h : Fuzzy (1e-25 * b.dial.Ldiam) r) :
    Closed b l {x | Fuzzy r (b.ann.level x)} :=
  fun _ _ hx t => Fuzzy.trans hx (t.before (h.trans hx))

theorem fuzzy_strict {r : K} (h : Fuzzy (1e-25 * b.dial.Ldiam) r) :
    Closed b l {x | ¬ Fuzzy (b.ann.level x) r} := by
  intro x y hx t hy
  apply hx
  rcases le_total (b.ann.level x) r with e | e
  · exact .of_le e
  exact (t.before (h.trans_right e)).trans hy

end Closed

/-! ## Operator certificate -/

theorem Dance.refl {a} : Dance b a a .ident :=
  .rest (by simp) (by simp [Sky.turn])

theorem Dance.axial {a a' φ} (e : Dance b a a' φ) :
    ∃ t z, φ = .az t z := by
  cases e with
  | beat _ h => exact ⟨0, 0, h.trans Iso.az_zero.symm⟩
  | rest _ h => exact ⟨_, _, h⟩

variable {i : Type} [Finite i]

namespace Dock

/-- A profile operator respects matching on all basic inputs. -/
def Aligns (d : Dock i) (φ : Rotate.Map) (U : Set K4) (Kop : MP i → MP i) : Prop :=
  ∀ ⦃h f g⦄, d.plan.Basic f → d.plan.Basic g →
    ProfileMatch φ U (Shift h) f g →
    ProfileMatch φ U (Shift h) (Kop f) (Kop g)

/-- Rotation, conjugation and causality checks. Arbitrary rigid clock
translation is included. The trimmed operators for each retention include
the full operators as the special case `r = .full`. -/
structure Turns (d : Dock i) (φ : Rotate.Map) (U : Set K4) : Prop where
  buzz (r) : d.Aligns φ U (d.buzz r).play
  C (r) : d.Aligns φ U (d.ops r).C
  T (r) : d.Aligns φ U (d.ops r).T

omit [Request] [Design] [Forecast] in
theorem Turns.opsLink [Axis.Theory] {r : Rig i} {φ}
    (h : r.dock.Turns φ U) (t k) :
    r.OpsLink t φ U k :=
  ⟨fun hf hg => h.C t hf.1.fineM_basic hg.1.fineM_basic, fun hf hg => h.T t hf hg⟩

end Dock

/-- Phase portion over an observation region. -/
def Oracle.view (r : Oracle) (U : Set K4) : Avg.Port :=
  r.Ω ∩ Prod.fst ⁻¹' U

/-- Sky change allowed in local comparisons. -/
def Salute (b : Book) (U : Set K4) (a a' : Air) : Prop :=
  a = a' ∨ ((∃ v, a' = a + Pi.single 1 v) ∧
    ∀ x ∈ U, Fuzzy |b.ann.level x| (2 * b.dial.Hdiam))

namespace Office

variable [E.Size]

/-- Symmetry and causality certificate for an office. -/
structure Tour (o : Office b) : Prop where
  servo {φ : Rotate.Map} {a a' c} : Dance b a a' φ.iso → 0 < c → ExactPrice 0 c →
    ∀ l, o.rig.Servo l a a' φ Set.univ o.oracle.Ω c
  turns {φ : Rotate.Map} : (∃ t z, φ.iso = .az t z) → o.rig.dock.Turns φ Set.univ
  local_servo {l U a a'} : Closed b l U → WideZ U → Salute b U a a' →
    o.rig.Servo l a a' .ident U (o.oracle.view U) 1
  local_turns {U : Set K4} : Closed b .full U → WideZ U → o.rig.dock.Turns .ident U
  polar : o.plan.Polar
  echo {l E} : E ∈ (o.oracle.cue l).move → ∀ a a' {x f g}, Lifts f → Lifts g →
    (∀ y, Trip b l x y → f y = g y) → E a f x = E a' g x

end Office

/-! ## Consequences at a solve or finish -/

open scoped ComplexConjugate Matrix

namespace Output

/-- The outputs are real, including the optical fields on the port. -/
structure Real (r : Output i) (Ω : Avg.Port) : Prop where
  y (a z i j) : conj (r.y a z i j) = r.y a z i j
  F (a z i j) : conj (r.F a z i j) = r.F a z i j
  eff (a z i j) : conj (r.eff a z i j) = r.eff a z i j
  H (a θ z) : z ∈ Ω → conj (r.H a (θ, z)) = r.H a (θ, z)
  J (a z) : z ∈ Ω → conj (r.J a z) = r.J a z
  G (ℓ a θ z) : z ∈ Ω → conj (r.G ℓ a (θ, z)) = r.G ℓ a (θ, z)
  V (ℓ a z) : z ∈ Ω → conj (r.V ℓ a z) = r.V ℓ a z

/-- Homogeneity in momentum at scale `c`. -/
structure Scaled (r : Output i) (Ω : Avg.Port) (c : K) : Prop where
  H (a θ z) : z ∈ Ω → r.H a (θ, z.1, c • z.2) = c ^ 2 • r.H a (θ, z)
  J (a z) : z ∈ Ω → r.J a (z.1, c • z.2) = c ^ 2 • r.J a z
  G (ℓ a θ z) : z ∈ Ω → r.G ℓ a (θ, z.1, c • z.2) = c • r.G ℓ a (θ, z)
  V (ℓ a z) : z ∈ Ω → r.V ℓ a (z.1, c • z.2) = c ^ 2 • r.V ℓ a z

/-- Two outputs agree on a region up to a clock translation. -/
structure Parallel (r r' : Output i) (a a' : Air) (Ω : Avg.Port)
    (U : Set K4) (k : Clock i) : Prop where
  y (θ x) : x ∈ U → r.y a (θ, x) = r'.y a' (θ + k, x)
  F (θ x) : x ∈ U → r.F a (θ, x) = r'.F a' (θ + k, x)
  eff (x : K4) : x ∈ U → r.eff a x = r'.eff a' x
  H (θ z) : z ∈ Ω → z.1 ∈ U → r.H a (θ, z) = r'.H a' (θ + k, z)
  J (z) : z ∈ Ω → z.1 ∈ U → r.J a z = r'.J a' z
  G (ℓ θ z) : z ∈ Ω → z.1 ∈ U → r.G ℓ a (θ, z) = r'.G ℓ a' (θ + k, z)
  V (ℓ z) : z ∈ Ω → z.1 ∈ U → r.V ℓ a z = r'.V ℓ a' z

end Output

variable [E.Size]

/-- Equivariance for spectator and deck symmetries. -/
structure Output.Moves (b : Book) (r : Output (Fin (G.dim b.page))) (Ω : Avg.Port) : Prop where
  y : b.Moving r.y
  F : b.Moving r.F
  eff : b.Flowing r.eff
  H ⦃a a' φ⦄ : Dance b a a' φ → ∀ θ z, z ∈ Ω →
    r.H a' (θ, φ.pos z.1, φ.m *ᵥ z.2) = r.H a (θ, z)
  J ⦃a a' φ⦄ : Dance b a a' φ → ∀ z, z ∈ Ω →
    r.J a' (φ.pos z.1, φ.m *ᵥ z.2) = r.J a z
  G (ℓ) ⦃a a' φ⦄ : Dance b a a' φ → ∀ θ z, z ∈ Ω →
    r.G ℓ a' (θ, φ.pos z.1, φ.m *ᵥ z.2) = r.G ℓ a (θ, z)
  V (ℓ) ⦃a a' φ⦄ : Dance b a a' φ → ∀ z, z ∈ Ω →
    r.V ℓ a' (φ.pos z.1, φ.m *ᵥ z.2) = r.V ℓ a z

namespace Office

/-- Movement information between two invocations of either the
solver (second argument is seed; trips up to full depth)
or the finishing procedure (second argument is oscillation;
trips up to the given load suffice).
-/
structure Exchange (o : Office b) (l : Load)
    (g : Air → MF) (s : Air → MP (Fin (G.dim b.page))) (r : Output (Fin (G.dim b.page)))
    (g' : Air → MF) (s' : Air → MP (Fin (G.dim b.page))) (r' : Output (Fin (G.dim b.page))) : Prop where
  around {φ : Rotate.Map} {a a' c k} : Dance b a a' φ.iso → 0 < c → ExactPrice 0 c →
    FieldMatch φ Set.univ (g a) (g' a') → ProfileMatch φ Set.univ (Shift k) (s a) (s' a') →
    r.Match r' a a' φ Set.univ o.oracle.Ω c k
  inside {U a a' k} : Closed b l U → WideZ U → Salute b U a a' →
    FieldMatch .ident U (g a) (g' a') → ProfileMatch .ident U (Shift k) (s a) (s' a') →
    r.Match r' a a' .ident U (o.oracle.view U) 1 k

namespace Exchange

variable {o : Office b}
  {g g' : Air → MF}
  {s s' : Air → MP (Fin (G.dim b.page))} {r r' : Output (Fin (G.dim b.page))}

section
omit [Request] [Design] [Forecast] [Size] [Finite i]

private theorem field_ident {f f' : MF} (h : FieldMatch .ident U f f') (hx : x ∈ U) :
    f x = f' x := by
  simpa using (h hx).symm

private theorem phase_ident {Y d} {f f' : OH} (h : PhaseMatch .ident Y 1 d f f') {z} (hz : z ∈ Y) :
    f z = f' z := by
  simpa using (h hz).symm

private theorem field_real {f : MF} (h : FieldMatch .real Set.univ f f) (x i j) :
    conj (f x i j) = f x i j := by
  simpa using congrArg (fun t : KM => t i j) (h (Set.mem_univ x)).symm

private theorem real_field {f : MF} (h : ∀ x i j, conj (f x i j) = f x i j) :
    FieldMatch .real Set.univ f f := by
  intro x _
  rw [Map.iso_real, Iso.pos_ident, Map.mat_real]
  exact Matrix.ext fun i j => (h x i j).symm

private theorem phase_real {Y d} {f : OH} (h : PhaseMatch .real Y 1 d f f) (z) (hz : z ∈ Y) :
    conj (f z) = f z := by
  simpa using (h hz).symm

private theorem refl_shift (θ : Clock i) : Shift 0 θ θ :=
  (add_zero θ).symm

private theorem shift_refl {θ θ' : Clock i} (h : Shift 0 θ θ') : θ = θ' :=
  (h.trans (add_zero _)).symm

private theorem phase_scale {Y c d} {f : OH} (h : PhaseMatch .ident Y c d f f) (z) (hz : z ∈ Y) :
    f (z.1, c • z.2) = c ^ d • f z := by
  simpa [Map.lift] using h hz

private theorem phase_move {φ Y d} {f f' : OH} (h : PhaseMatch ⟨φ, false⟩ Y 1 d f f')
    (z) (hz : z ∈ Y) : f' (φ.pos z.1, φ.m *ᵥ z.2) = f z := by
  simpa [Map.lift, Map.scalar_apply] using h hz

end

theorem parallel (h : o.Exchange l g s r g' s' r') {a a' k}
    (hU : Closed b l U) (hw : WideZ U) (ha : Salute b U a a')
    (hg : Set.EqOn (g a) (g' a') U)
    (hs : ∀ θ x, x ∈ U → s a (θ, x) = s' a' (θ + k, x)) :
    r.Parallel r' a a' o.oracle.Ω U k := by
  have m := h.inside (k := k) hU hw ha
    (fun x hx => by simpa using (hg hx).symm)
    (fun θ θ' e x hx => by cases e; simpa using (hs θ x hx).symm)
  exact {
    y θ _ hx := field_ident (m.y.freeze (θ := θ) rfl) hx
    F θ _ hx := field_ident (m.F.freeze (θ := θ) rfl) hx
    eff _ := field_ident m.eff
    H θ _ hz hx := phase_ident (m.H.freeze (θ := θ) rfl) ⟨hz, hx⟩
    J _ hz hx := phase_ident m.J ⟨hz, hx⟩
    G ℓ θ _ hz hx := phase_ident ((m.G ℓ).freeze (θ := θ) rfl) ⟨hz, hx⟩
    V ℓ _ hz hx := phase_ident (m.V ℓ) ⟨hz, hx⟩
  }

theorem real (h : o.Exchange l g s r g s r)
    (hg : ∀ a x i j, conj (g a x i j) = g a x i j)
    (hs : ∀ a z i j, conj (s a z i j) = s a z i j) :
    r.Real o.oracle.Ω := by
  have m (a) : r.Match r a a .real Set.univ o.oracle.Ω 1 0 :=
    h.around .refl one_pos .one (real_field (hg a)) (by
      intro θ θ' e
      cases shift_refl e
      exact real_field (f := freeze (s a) θ) (fun x => hs a (θ, x)))
  exact {
    y a z := field_real ((m a).y.freeze (refl_shift z.1)) z.2
    F a z := field_real ((m a).F.freeze (refl_shift z.1)) z.2
    eff a := field_real (m a).eff
    H a θ := phase_real ((m a).H.freeze (refl_shift θ))
    J a := phase_real (m a).J
    G ℓ a θ := phase_real (((m a).G ℓ).freeze (refl_shift θ))
    V ℓ a := phase_real ((m a).V ℓ)
  }

theorem scale (h : o.Exchange l g s r g s r) {c} (hpos : 0 < c) (hc : ExactPrice 0 c) :
    r.Scaled o.oracle.Ω c := by
  have m (a) : r.Match r a a .ident Set.univ o.oracle.Ω c 0 :=
    h.around .refl hpos hc (fun x _ => by simp)
      (fun _ _ e _ _ => by cases shift_refl e; simp)
  exact {
    H a θ := phase_scale ((m a).H.freeze (refl_shift θ))
    J a := phase_scale (m a).J
    G ℓ a θ z hz := by
      have e := phase_scale (((m a).G ℓ).freeze (refl_shift θ)) z hz
      rw [pow_one] at e
      exact e
    V ℓ a := phase_scale ((m a).V ℓ)
  }

theorem moves (h : o.Exchange l g s r g s r) (hg : b.Flowing g) (hs : b.Moving s) :
    r.Moves b o.oracle.Ω := by
  have m ⦃a a' φ⦄ (e : Dance b a a' φ) :
      r.Match r a a' ⟨φ, false⟩ Set.univ o.oracle.Ω 1 0 :=
    h.around e one_pos .one (hg e) (fun _ _ h => hs e (shift_refl h))
  exact {
    y := fun _ _ _ e θ _ h => by cases h; exact (m e).y (refl_shift θ)
    F := fun _ _ _ e θ _ h => by cases h; exact (m e).F (refl_shift θ)
    eff := fun _ _ _ e => (m e).eff
    H _ _ _ e θ := phase_move ((m e).H.freeze (refl_shift θ))
    J _ _ _ e := phase_move (m e).J
    G ℓ _ _ _ e θ := phase_move (((m e).G ℓ).freeze (refl_shift θ))
    V ℓ _ _ _ e := phase_move ((m e).V ℓ)
  }

end Exchange
end Office

end D.E.Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
