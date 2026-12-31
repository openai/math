module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Program
import Mathlib.MeasureTheory.Integral.DominatedConvergence -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.AccessAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseXS -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohResult -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Annulus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveLawGas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatNoiseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Selection of the statistical script

Assemble Raw with Gaussian section selection. Compare [V] D0 and D9.2;
here our noise may vary continuously over the macro parameter cube,
but is independent of adaptive inputs.
We use one test for strict gains (`tight`) and countably many tests
to get bounds with arbitrarily small slack (`loose`, each with specified
probe and slack). For openness we compare moments to a majority
of other noises; this avoids needing the frozen data in tests.
Comparison is on the fundamental annulus and used everywhere
via echo symmetry, even without knowing how frozen targets move.

* Regularity extension: use degree on the whole noise space.
* Tests are open; tube over states and lines.
* On a sphere of combinations, fixed-degree polynomial sampling
  gives many-test success. Includes residual costs, using their
  cone structure.
* Saturate for strict gains; failure probability over noise tuples
  small uniformly in the cube for the strict test and any finite set of
  other tests. (We don't need *negligible* tallied failure for a fixed
  gain.) Apply the finite continuous section theorem and saturate.
* Read off the assertions, using majority comparison and that amplitude
  controls packet seminorms.

The input state set need not have nonempty fibers here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

attribute [local instance] Run.curr

-- begin internal

namespace Pick
open scoped Dominance StableAttractors.Price
open Stat Set Filter MeasureTheory
open Poly renaming Map → Deg
open scoped Topology
open scoped FastGear

/-! ## Tests

The desired events (over macro parameter × noise) for simultaneous
success on the whole fiber. For continuous selection we need sufficiently
small failure probability for a tuple of noises mixed with arbitrary unit
coefficients. `J` indexes this tuple; `I` indexes the components of a noise.
`Showbook`: candidate scripts. `Win`: section success. -/

abbrev J := Corner 4
abbrev Showbook (I : Type) := X 4 → (I → ℝ) → Script
abbrev Event (I : Type) := X 4 → (I → ℝ) → Prop

def Open {I : Type} (U : Event I) : Prop :=
  IsOpen {v : cube × (I → ℝ) | U v.1 v.2}

def Mixed {I : Type} (U : Event I) (u : X 4) (w : J × I → ℝ) : Prop :=
  ∀ a ∈ weights J, U u (mix a w)

def failure {I : Type} [Fintype I] (U : Event I) (u : X 4) : ℝ :=
  (gauss (J × I)).real {w | ¬ Mixed U u w}

def Win {I : Type} (f : X 4 → I → ℝ) (U : Event I) : Prop :=
  Continuous f ∧ ∀ u ∈ cube, U u (f u)

section
variable [Trial]

/-- Open ball on which we have packet bounds and continuity. -/
def zone (I : Type) [Fintype I] := {d : I → ℝ | ‖d‖ < freq}

/-- Compact fundamental annulus. -/
abbrev shell : Set (X 4) := Annulus.shell (2 ^ per)

abbrev Lines (k : ℕ) := X 4 × X 4 × (Fin k → X 4)
abbrev spanBox (k : ℕ) : Set (Lines k) :=
  shell ×ˢ {y | ‖y‖ ≤ powN 0.21} ×ˢ {b | ‖b‖ ≤ powN 0.46}

abbrev field {k : ℕ} (p : Fin k → JetProbe) (l : Lines k) (a : Met) (t : ℝ) :=
  ∏ i, (p i).read freq a l.1 (l.2.2 i + t • l.2.1)

/-- The line moment at (center, velocity, offsets); `error` subtracts the target. -/
def obs {k : ℕ} (p : Fin k → JetProbe) (l : Lines k) (a : Met) : ℝ :=
  ∫ t in (0 : ℝ)..1, field p l a t

abbrev error [Cut] {k : ℕ} (u : X 4) (p : Fin k → JetProbe) (l : Lines k) (a : Met) :=
  (spectrum (wheel u)).discrepancy freq a l.1 l.2.1 p l.2.2

def decay (y : X 4) := (1 + ‖y‖) ^ (-0.1 : ℝ)

def Amp (e : ℝ) (a : Met) : Prop := ∀ x ∈ shell, ‖a x‖ < powN e

variable {I : Type} [Fintype I] [Cut]

abbrev miss (b : Script) (i : Inlet) : Met := freq • b.a i - b.shadow
abbrev tail (b : Script) (i : Inlet) : Met := b.wave i - b.a i

def Sharp (η : ℝ) (b : Script) (u : X 4) (i : Inlet) : Prop :=
  (∃ r < strict η, Clears (bg u) (defect u i (b.wave i)) r) ∧
  (∃ r < strict η, FBall m (-1) (capQuad u (b.a i)) r) ∧
  Amp (-1000*η) (miss b i)

def Many (P : (I → ℝ) → Prop) : Prop :=
  ∃ K ⊆ zone I, IsCompact K ∧ (gauss I).real Kᶜ < 1/2 ∧ ∀ d ∈ K, P d

variable (s : Showbook I)

/-- Mutual shadow comparison; avoids topological conditions on the frozen moments. -/
def Peers {k : ℕ} (p : Fin k → JetProbe) (e : ℝ) (u : X 4) (d : I → ℝ) : Prop :=
  Many fun d' => ∀ l ∈ spanBox k,
    |obs p l (s u d).shadow - obs p l (s u d').shadow| < powN e * decay l.2.1

/-- Strict gain test. -/
def tight (η : ℝ) : Event I :=
  fun u d => d ∈ zone I ∧ ∀ z ∈ broad u, Sharp η (s u d) u (feed u z)

/-- Tests with prescribed slack (still strict inequalities). -/
def loose {k : ℕ} (p : Fin k → JetProbe) (e : ℝ) : Event I :=
  fun u d => d ∈ zone I ∧ ∀ z ∈ broad u,
    Amp e (s u d).shadow ∧ Amp (-1.55+e) (tail (s u d) (feed u z)) ∧ Peers s p e u d

end

/-! ## Deterministic bounds

For degree arguments we extend regularity from `zone` to all noises.
This uses no estimates, just polynomial extrapolation. -/

set_option backward.isDefEq.respectTransparency.types false in
inductive Role | shade | hard | wave deriving Fintype

def part (r : Role) (b : Script) (i : Inlet) : Met :=
  match r with
  | .shade => b.shadow
  | .hard => b.a i
  | .wave => b.wave i

lemma extend [Trial] {n : ℕ} {I : Type} [Fintype I] {f : (I → ℝ) → Met}
    (hf : Deg n f) (V : Submodule ℝ Met) (h : ∀ d ∈ zone I, f d ∈ V) (d : I → ℝ) :
    f d ∈ V := by
  let b := 1+‖d‖
  have hb : 0 < b := by unfold b; positivity
  have ht := hf.comp_one (Deg.id.smul_const (b⁻¹ • d))
  rw [← smul_inv_smul₀ hb.ne' d]
  refine ht.mem V (fun t he => h _ (lt_of_le_of_lt ?_ one_lt_freq)) b
  rw [norm_smul, norm_smul, Real.norm_of_nonneg he.1, norm_inv, Real.norm_of_nonneg hb.le]
  exact (mul_le_of_le_one_left (by positivity) he.2).trans ((inv_mul_le_iff₀ hb).mpr (by price!))

def Stage [Cut] [Trial] (I : Type) [Fintype I] :=
  inletGraph trays ×ˢ zone I

abbrev play {I : Type} (s : Showbook I) (r : Role)
    (v : (X 4 × Inlet) × (I → ℝ)) : Met :=
  part r (s v.1.1 v.2) v.1.2

section
variable [Cut] [Run] {I : ℋ Type} [∀ [Cur], Fintype I] {s : ℋ (Showbook I)} {n : ℕ}

variable (h : Raw trays I n s)
include h

variable {u : ℋ (X 4)} {i : ℋ Inlet} {d : ℋ (I → ℝ)}

lemma packet (r : Role) (hu : Here u) (hi : Ev (i ∈ trays u)) (hd : Ev (d ∈ zone I)) :
    Packet 0 1 (part r (s u d) i) := by
  obtain ⟨ha, hb, hc, _⟩ := h.regular hu hd hi
  cases r
  · exact ha
  · exact hb
  · exact hc

lemma regular (r : Role) (k : ℝ) (hu : Here u) (hi : Ev (i ∈ trays u))
    (hd : Ev (Deg n fun d => (s u d).read i)) :
    Ev (∀ d, Gear.Has per k (part r (s u d) i)) := by
  have h0 : Ev (∀ d ∈ zone I, Gear.Has per k (part r (s u d) i)) := by
    refine Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun hz => ?_
    have hp := packet h r hu hi hz
    exact hp.zero.and (hp.has k)
  evt [hd, h0]
  refine extend (n := n) ?_ (vectors (E := Met) k) h0
  cases r
  · exact hd.fst
  · exact hd.snd.fst
  · exact hd.snd.snd

lemma continuity (r : Role) :
    Ev (ContinuousOn (play s r) (Stage I)) := by
  evt [h.cont] with hc
  cases r
  · exact hc.fst
  · exact hc.snd.fst
  · exact hc.snd.snd

lemma stage_packet (r : Role) (v : ℋ ↥(Stage I)) : Packet 0 1 (play s r v) :=
  packet h r (.all v.property.1.1) (.all v.property.1.2) (.all v.property.2)

lemma joint (r : Role) (k : ℕ) :
    Ev (∀ p x, x ≠ 0 → Joint k (fun v : Stage I => play s r v) p x) := by
  let : ∀ [Cur], Nonempty ↥(Stage I) :=
    fun [_] => ⟨⟨((0, 0), 0), ⟨by show ‖(0 : X 4)‖ ≤ 1; simp,
      Or.inl rfl⟩, by show ‖(0 : I → ℝ)‖ < _; simpa using freq_pos⟩⟩
  exact Scale.Reg.joint (fun v => (stage_packet h r v).reg)
    ((continuity h r).mono fun hc => hc.domRestrict) k

lemma chart (r : Role) (k : ℝ) : Ev (Chart k (play s r) (Stage I)) := by
  have hb : Ev (∀ v, v ∈ Stage I →
      Gear.Bd per k (play s r v) (√(per : ℝ) * powN freq)) := by
    refine Ev.forall_dep.mpr fun v => Ev.imp_iff.mpr fun hv => ?_
    have hp : Packet 0 1 (play s r v) :=
      packet h r (hv.mono fun h => h.1.1) (hv.mono fun h => h.1.2) (hv.mono fun h => h.2)
    obtain ⟨b, ⟨e, he⟩, hu⟩ := hp.reg.ub k
    have ht : Ev (e+1 ≤ freq) := N.large _
    evt [hp.zero, hp.echo, hu, ht, he (e+1) (by price)] with hz hp hu ht he
    have hw : b ≤ powN freq := (le_abs_self _).trans (he.trans
      (powN_mono ht))
    obtain ⟨h1, h2⟩ := (hu.mono hw).bd hp
    exact ⟨⟨hz, h1⟩, h2⟩
  evt [continuity h r, hb] with hc hb
  exact ⟨hc, _, hb⟩

end

/-! ## Line tests -/

section
variable [Trial] {k : ℕ}

abbrev offset (l : Lines k) (t : ℝ) (i : Fin k) :=
  l.1 + (len l.1 / freq) • (l.2.2 i + t • l.2.1)

def Inside (l : Lines k) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, offset l t i ≠ 0

def order (p : Fin k → JetProbe) := Finset.univ.sup fun i => (p i).w.length

omit [Trial] in
lemma le_order (p : Fin k → JetProbe) (i) : (p i).w.length ≤ order p :=
  Finset.le_sup (f := fun j => (p j).w.length) (Finset.mem_univ i)

variable {p : Fin k → JetProbe}

lemma field_cont {Y : Type} [TopologicalSpace Y]
    {a : Y → Met} (ha : ∀ v x, x ≠ 0 → Joint (order p) a v x)
    {l : Y → Lines k} (hl : Continuous l) (hm : ∀ y, Inside (l y))
    {t : Y → ℝ} (ht : Continuous t) (hu : ∀ y, t y ∈ Icc (0 : ℝ) 1) :
    Continuous fun y => field p (l y) (a y) (t y) := by
  refine continuous_finsetProd _ fun i _ => (((continuous_len.comp hl.fst).div_const _).pow _).mul
    ((continuous_apply _).comp ((continuous_apply _).comp ?_))
  let z y := offset (l y) (t y) i
  have cz : Continuous z :=
    hl.fst.add (((continuous_len.comp hl.fst).div_const _).smul
      (((continuous_apply i).comp hl.snd.snd).add (ht.smul hl.snd.fst)))
  have h y : Joint (p i).w.length a y (z y) :=
    (ha _ _ (hm y _ (hu y) i)).of_le (by exact_mod_cast le_order p i)
  have c : Continuous (fun y => iteratedFDeriv ℝ (p i).w.length (a y) (z y)) :=
    continuous_iff_continuousAt.mpr fun y => ((h y).continuousAt_iteratedFDeriv le_rfl).comp
      (f := fun y => (y, z y)) (continuous_id.prodMk cz).continuousAt
  exact (((ContinuousMultilinearMap.apply ℝ _ (Mat 4) _).continuous).comp c).congr
    fun y => (pds_eq_iter _ (h y).contDiffAt).symm

lemma obs_cont {P : Type} [TopologicalSpace P]
    (hs : ∀ l ∈ spanBox k, Inside l)
    {a : P → Met} (ha : ∀ v x, x ≠ 0 → Joint (order p) a v x) :
    Continuous fun q : P × spanBox k => obs p q.2 (a q.1) := by
  let c := fun t : ℝ => max 0 (min 1 t)
  have hc : Continuous fun q : (P × spanBox k) × ℝ =>
      field p q.1.2 (a q.1.1) (c q.2) :=
    field_cont
      (fun _ x hx => (ha _ x hx).param' continuous_fst.fst)
      (continuous_subtype_val.comp continuous_fst.snd)
      (fun q => hs _ q.1.2.property) (by unfold c; fun_prop)
      (fun _ => ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩)
  have hz := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (q : P × spanBox k) t => field p q.2 (a q.1) (c t)) hc 0 1
  refine hz.congr fun y => intervalIntegral.integral_congr ?_
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => congrArg _ (by simp [c, ht.1, ht.2])

abbrev Smooth (p : Fin k → JetProbe) (a : Met) := Gear.Has per ((order p : ℝ)+3) a

lemma sm_at {a : Met} (ha : Smooth p a) {x : X 4}
    (hx : x ≠ 0) : CAt (order p) a x :=
  ha.2.cOn (by price) x hx

lemma sm_int {l : Lines k} (hl : Inside l)
    {a : Met} (ha : Smooth p a) :
    IntervalIntegrable (field p l a) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one, continuousOn_iff_continuous_domRestrict]
  change Continuous fun t : Icc (0 : ℝ) 1 => field p l a t
  exact field_cont (fun _ _ hx => joint_const_param (sm_at ha hx))
    continuous_const (fun _ => hl)
    continuous_subtype_val (fun t => t.property)

lemma obs_deg {l : Lines k} (hl : Inside l)
    {I : Type} {a : (I → ℝ) → Met}
    {n : ℕ} (hd : Deg n a) (ha : ∀ d, Smooth p (a d)) :
    Deg (k*n) fun d => obs p l (a d) := by
  refine Deg.interval (f := fun d => field p l (a d)) ?_ (fun d => sm_int hl (ha d))
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have read (i) : Deg n (fun d => (p i).read freq (a d) l.1 (l.2.2 i + t • l.2.1)) := by
    have hn := hl t ht i
    have h {b} (hb : Smooth p b) : CAt (p i).w.length b (offset l t i) :=
      (sm_at hb hn).lower (by exact_mod_cast le_order p i)
    have hg := deg_map hd ha (fun b => pds (p i).w b (offset l t i))
      (fun _ _ hb hc => pds_add _ (h hb) (h hc))
      (fun _ hb c => pds_clm (c • ContinuousLinearMap.id ℝ (Mat 4)) _ (h hb))
    exact ((hg.eval _).eval _).const_smul _
  simpa [field] using Deg.finprod Finset.univ (fun i _ => read i)

end

lemma inside [Run] {k} {x y : ℋ (X 4)} {b : ℋ (Fin k → X 4)}
    (hx : Ev (x ≠ 0))
    (hy : Ev (‖y‖ ≤ N.val ^ (0.21 : ℝ)))
    (hb : Ev (‖b‖ ≤ N.val ^ (0.46 : ℝ))) :
    Ev (Inside (x, y, b)) := by
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => Ev.forall_finite.mpr fun i => ?_
  have h : Ev (‖(len x / N.val) • (b i + t • y)‖ < ‖x‖) := by
    dominance [hx.mono (fun h => norm_pos_iff.mpr h), Ev.all (len_nonneg x),
      Ev.all (len_le x), ht.mono And.left, ht.mono And.right, Ev.all (norm_le_pi_norm b i)]
  evt [h]
  intro he
  exact h.ne' ((congrArg norm (eq_neg_of_add_eq_zero_left he)).trans (norm_neg _))

lemma inside_box [Run] (k : ℕ) : Ev (∀ l ∈ spanBox k, Inside l) :=
  Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun h =>
    inside (h.mono fun h => Annulus.ne_zero h.1) (h.mono fun h => h.2.1) (h.mono fun h => h.2.2)

/-! ## Openness -/

section
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

lemma tube_set {S : Set Z} (hc : IsCompact S) {P : Y → Z → Prop}
    (h : IsOpen {q : Y × S | P q.1 q.2}) :
    IsOpen {y | ∀ z ∈ S, P y z} := by
  have := isCompact_iff_compactSpace.mp hc
  convert (isClosedMap_fst_of_compactSpace _ h.isClosed_compl).isOpen_compl using 1
  ext y
  constructor
  · rintro hy ⟨⟨y, z⟩, hv, rfl⟩
    exact hv (hy z z.property)
  · exact fun hy z hz => Classical.byContradiction fun hv => hy ⟨(y, ⟨z, hz⟩), hv, rfl⟩

lemma of_univ {P : Y → Prop}
    (h : IsOpen {y : (univ : Set Y) | P y}) : IsOpen {y | P y} :=
  h.preimage (Homeomorph.Set.univ Y).symm.continuous

lemma solid_compact {E : Type} [NormedAddCommGroup E] [ProperSpace E] (r : ℝ) :
    IsCompact {x : E | ‖x‖ ≤ r} := by
  simpa [Metric.closedBall] using isCompact_closedBall (0 : E) r

variable [Trial] {I : Type} [Fintype I]

lemma shell_compact : IsCompact shell := Annulus.compact _

lemma open_amp (e : ℝ) {a : Y → Met}
    (h : Continuous fun v : Y × shell => a v.1 v.2) :
    IsOpen {v | Amp e (a v)} :=
  tube_set shell_compact (isOpen_lt h.norm continuous_const)

lemma open_many {P : Y → (I → ℝ) → Prop}
    (h : IsOpen {q : Y × zone I | P q.1 q.2}) :
    IsOpen {y | Many (P y)} := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨K, hK, hc, hm, hp⟩
  refine ⟨{y | ∀ d ∈ K, P y d}, fun z hz => ⟨K, hK, hc, hm, hz⟩, tube_set hc ?_, hp⟩
  exact h.preimage (f := fun q : Y × K => (q.1, ⟨q.2, hK q.2.property⟩))
    (by fun_prop)

variable [Cut]

lemma tray {u : X 4} {z} (h : z ∈ broad u) : feed u z ∈ trays u :=
  Or.inr ⟨z, h, rfl⟩

abbrev Venue (I : Type) [Fintype I] := Broad × zone I

lemma open_fiber (hc : IsCompact Broad) {P : X 4 → (I → ℝ) → State → Prop}
    (hp : IsOpen {v : Venue I | P v.1.val.1 v.2 v.1.val.2}) :
    Open fun u d => d ∈ zone I ∧ ∀ z ∈ broad u, P u d z := by
  have h : IsOpen {q : cube × zone I | ∀ v ∈ Broad,
      q.1.val ≠ v.1 ∨ P v.1 q.2 v.2} :=
    tube_set hc ((isOpen_ne_fun (by fun_prop) (by fun_prop)).union
      (hp.preimage (f := fun t : (cube × zone I) × Broad => (t.2, t.1.2)) (by fun_prop)))
  have hz : IsOpen (zone I) := isOpen_lt continuous_norm continuous_const
  have ht := (IsOpenMap.id.prodMap hz.isOpenMap_subtype_val) _ h
  unfold Open
  convert ht using 1
  ext ⟨u, d⟩
  constructor
  · rintro ⟨hd, hd'⟩
    refine ⟨(u, ⟨d, hd⟩), ?_, rfl⟩
    rintro ⟨v, z⟩ hv
    by_cases e : u.val = v
    · subst v
      exact Or.inr (hd' z hv.2)
    exact Or.inl e
  · rintro ⟨⟨u, d⟩, hd, he⟩
    cases he
    exact ⟨d.property, fun z hz => (hd (u, z) ⟨u.property, hz⟩).resolve_left (· rfl)⟩

def bring (v : Venue I) : Stage I :=
  ⟨((v.1.val.1, feed v.1.val.1 v.1.val.2), v.2),
    ⟨v.1.property.1, tray v.1.property.2⟩, v.2.property⟩

lemma bring_cont (h : Access) : Continuous (bring (I := I)) := by
  unfold bring
  exact ((((continuous_subtype_val.comp continuous_fst).fst.prodMk
    (h.feed_cont.domRestrict.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

variable {s : Showbook I}

def Together (k : ℕ) (s : Showbook I) : Prop :=
  ∀ r v x, x ≠ 0 → Joint k (fun w : Stage I => play s r w) v x

lemma Together.eval {k} (h : Together k s) (ha : Access) (r) :
    Continuous fun q : Venue I × shell =>
      part r (s q.1.1.val.1 q.1.2) (feed q.1.1.val.1 q.1.1.val.2) q.2 := by
  rw [continuous_iff_continuousAt]
  intro q
  exact (h r (bring q.1) q.2 (Annulus.ne_zero q.2.property)).continuousAt.comp
    (f := fun v : Venue I × shell => (bring v.1, v.2.val)) (x := q)
    (((bring_cont ha).comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).continuousAt

lemma open_tight (ha : Access) (h : Together 0 s)
    (hc : ∀ r, Chart (m+20) (play s r) (Stage I)) (η) : Open (tight s η) := by
  have := ha.metrizable
  have cv : ContinuousOn (fun w : Venue I => w.1.val) univ :=
    (continuous_subtype_val.comp continuous_fst).continuousOn
  have mv : MapsTo (fun w : Venue I => w.1.val) univ Broad := fun w _ => w.1.property
  have mu : MapsTo (fun w : Venue I => w.1.val.1) univ cube := fun w _ => w.1.property.1
  have cz (r) : Chart (m+20) (fun w : Venue I => play s r (bring w)) univ := by
    obtain ⟨h0, c, hc⟩ := hc r
    exact ⟨(h0.domRestrict.comp (bring_cont ha)).continuousOn, c,
      fun w _ => hc _ (bring w).property⟩
  refine open_fiber ha.compact (P := fun u d z => Sharp η (s u d) u (feed u z)) ?_
  unfold Sharp
  rw [ofPred_and, ofPred_and]
  refine (of_univ (ha.open_wave mu cv.fst (ha.defect_chart mv cv (cz .wave)) _)).inter
    ((of_univ (ha.open_cap (ha.cap_chart mu cv.fst (cz .hard)) _)).inter ?_)
  apply open_amp
  exact ((h.eval ha .hard).const_smul freq).sub (h.eval ha .shade)

lemma open_loose {k} (ha : Access) (hs : ∀ l ∈ spanBox k, Inside l)
    {p : Fin k → JetProbe} (h : Together (order p) s) (e) :
    Open (loose s p e) := by
  unfold loose
  apply open_fiber ha.compact
  rw [ofPred_and, ofPred_and]
  refine IsOpen.inter (open_amp _ ?_) (IsOpen.inter (open_amp _ ?_) ?_)
  · exact h.eval ha .shade
  · exact (h.eval ha .wave).sub (h.eval ha .hard)
  unfold Peers
  apply open_many
  apply tube_set (shell_compact.prod ((solid_compact _).prod (solid_compact _)))
  apply isOpen_lt
  · have hc := obs_cont hs (h .shade)
    have ct := bring_cont (I := I) ha
    exact ((hc.comp ((ct.comp continuous_fst.fst).prodMk continuous_snd)).sub
      (hc.comp ((ct.comp (continuous_fst.fst.fst.prodMk continuous_fst.snd)).prodMk
        continuous_snd))).abs
  · unfold decay
    apply continuous_const.mul
    apply Continuous.rpow_const (by fun_prop)
    intro; left; positivity

end

/-! ## Interpolation on a fixed sphere

Obtain simultaneously good estimates for every unit combination of
a tuple. Different line tests have different degrees; we sample for
all degree bounds separately. -/

def net (n : ℕ) : Poly.Sampler n (weights J) := Classical.ofNonempty

lemma mix_deg {I : Type} (w : J × I → ℝ) : Deg 1 fun a => mix a w := by
  apply Deg.pi
  intro i
  apply Deg.sum
  intro j _
  exact (Deg.id.eval j).smul_const _

section
variable [Run]

lemma early_stable {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {p : ℋ (Y → ℝ → Prop)} (hp : Ev (Cone p)) :
    Combine (Early p) :=
  ⟨Early.zero hp, Early.add hp, fun h hc => Early.smul hp h hc, Early.congr⟩

lemma dom_stable (r : ℋ ℝ) : Combine fun x : ℋ ℝ => N.g.Dom x r where
  zero := .zero
  add := Gauge.Dom.add
  smul hv hc := by simpa using hc.dom.smul hv
  congr := Gauge.Dom.congr

lemma bd_stable {Y : ℋ Type} [∀ [Cur], NormedAddCommGroup Y]
    [∀ [Cur], NormedSpace ℝ Y] (e : ℝ) : Combine fun x : ℋ Y => N.Bd e x where
  zero := .zero
  add := Scale.Bd.add
  smul hv hc := by simpa using hc.smul hv
  congr := Scale.Bd.congr

abbrev Size (e : ℝ) (v : ℋ Met) : Prop := Cost 0 1 .sup e v
def Saving (v : ℋ Met) : Prop := ∃ e < (0 : ℝ), Size e v

lemma size_stable (e) : Combine (Size e) where
  zero := Cost.zero
  add := Cost.add
  smul hv hc := (Cost.smul hv hc).up (by price)
  congr := Cost.congr

lemma saving_stable : Combine Saving where
  zero := ⟨-1, by norm_num, (size_stable _).zero⟩
  add := by
    rintro _ _ ⟨e, he, hv⟩ ⟨d, hd, hw⟩
    exact ⟨_, max_lt he hd,
      (Cost.up hv (le_max_left ..)).add (Cost.up hw (le_max_right ..))⟩
  smul := by
    rintro _ _ ⟨e, he, hv⟩ hc
    exact ⟨_, he, (size_stable _).smul hv hc⟩
  congr := by
    rintro _ _ ⟨e, he, hv⟩ hw
    exact ⟨_, he, (size_stable _).congr hv hw⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Combine.interpolate
    {Y : ℋ Type} [∀ [Cur], AddCommGroup Y] [∀ [Cur], Module ℝ Y]
    {P : (ℋ Y) → Prop} (h : Combine P)
    {I : ℋ Type} {a : ℋ (J → ℝ)} (ha : Ev (a ∈ weights J)) (w : ℋ (J × I → ℝ))
    (f : ℋ ((I → ℝ) → Y)) (n : ℕ) (hd : Ev (Deg n f))
    (hs : ∀ i, P (f (mix ((net n).pt i) w))) :
    P (f (mix a w)) := by
  let q := net n
  refine h.congr (h.merge (compact_weights J) ha q.coeff
    (fun i => (continuous_apply i).comp q.continuous)
    (f := fun i => f (mix (q.pt i) w)) hs) ?_
  evt [ha, hd]
  exact (q.recover (hd.comp_one (mix_deg w)) ha).symm

end

section
variable [Cut] [Run]
    {I : ℋ Type} [∀ [Cur], Fintype I]
    {s : ℋ (Showbook I)} {n : ℕ} {u : ℋ (X 4)}

/-- Estimates implying the tests. -/
structure Good (s : ℋ (Showbook I)) (u : ℋ (X 4)) (d : ℋ (I → ℝ)) : Prop where
  bd : N.Bd 0 d
  at_state (z : ℋ State) : Ev (z ∈ broad u) → Works u (s u d) (feed u z)

lemma good_noise (h : Raw trays I n s) (nf : Few N I) (hu : Here u) :
    ∀ᶠ d in safe N I, Good s u d := by
  filter_upwards [safe_noise nf, h.realized hu] with d hd hw
  exact ⟨hd, fun z hz => hw _ (hz.mono tray)⟩

lemma good_mix_of_samples (h : Raw trays I n s) (hu : Here u)
    {w : ℋ (J × I → ℝ)}
    (hs : ∀ k j, Good s u (mix ((net k).pt j) w))
    {a : ℋ (J → ℝ)} (ha : Ev (a ∈ weights J)) :
    Good s u (mix a w) := by
  refine ⟨(bd_stable _).interpolate ha w (fun x => x) 1 (.all (by intro; exact Deg.id))
    (fun j => (hs _ j).bd), ?_⟩
  intro z hz
  let i : ℋ Inlet := feed u z
  have hv (k j) := (hs k j).at_state z hz
  have hi : Ev (i ∈ trays u) := hz.mono tray
  unfold Here at hu
  have hd : Ev (Deg n fun d => (s u d).read i) := by
    evt [h.deg_noise, hu, hi] with h hu hi
    exact h _ hu _ hi
  constructor
  · refine (early_stable (.all cone_Clears)).interpolate ha w
      (fun d => defect u i ((s u d).wave i)) (3*n) ?_ (fun j => (hv _ j).wave)
    evt [access, hd, regular h .wave 30 hu hi hd, hu, hz] with ac hd hr hu hz
    exact ac.deg_defect hu (Deg.const i) hd.snd.snd
      (fun _ => (ac.cell_reg ⟨hu, hz⟩).lower (by price [m_big])) hr
  · refine (early_stable (.all cone_FBall)).interpolate ha w
      (fun d => capQuad u ((s u d).a i)) (2*n) ?_ (fun j => (hv _ j).cap)
    evt [access, hd, regular h .hard 30 hu hi hd, hu] with ac hd hr hu
    exact ac.deg_cap hu hd.snd.fst hr
  · intro k p x y b hx hy hb
    refine (dom_stable _).interpolate ha w (fun d => error u p (x, y, b) (s u d).shadow) (k*n)
      ?_ (fun j => (hv _ j).line p x y b hx hy hb)
    evt [hd, regular h .shade ((order p : ℝ)+3) hu hi hd, inside hx hy hb] with hd hr hc
    exact (obs_deg hc hd.fst (p := p) hr).sub (Deg.const _)
  · exact (size_stable _).interpolate ha w (fun d => (s u d).shadow) n
      (hd.mono fun h => h.fst) (fun j => (hv _ j).shadow)
  · exact saving_stable.interpolate ha w (fun d => miss (s u d) i) n
      (hd.mono fun h => (h.snd.fst.const_smul _).sub h.fst) (fun j => (hv _ j).match_a)
  · exact (size_stable _).interpolate ha w (fun d => tail (s u d) i) n
      (hd.mono fun h => h.snd.snd.sub h.snd.fst) (fun j => (hv _ j).tail)

lemma good_mix (h : Raw trays I n s) (nf : Few N I) (hu : Here u) :
    ∀ᶠ w : ℋ (J × I → ℝ) in safe N (J × I), ∀ a : ℋ (J → ℝ),
      Ev (a ∈ weights J) → Good s u (mix a w) := by
  have hs : ∀ᶠ w : ℋ (J × I → ℝ) in safe N (J × I),
      ∀ k j, Good s u (mix ((net k).pt j) w) := by
    simp only [eventually_countable_forall]
    intro k j
    exact (safe_mix (.all ((net k).mem j))).eventually (good_noise h nf hu)
  exact hs.mono fun _ hs _ ha => good_mix_of_samples h hu hs ha

end

/-! ## Small failure from the estimates and overspill -/

lemma pow_lt [Trial] {a b : ℝ} (h : a < b) : powN a < powN b :=
  Real.rpow_lt_rpow_of_exponent_lt one_lt_freq h

lemma decay_pos (y : X 4) : 0 < decay y := by unfold decay; positivity

section
variable [Run]

lemma amp {a : ℋ Met} {e e' : ℝ} (h : Size e a) (le : e < e') :
    Ev (Amp e' a) := by
  refine Ev.forall_iff.mpr fun x => ?_
  obtain ⟨d, hd, hd'⟩ := exists_between le
  exact (h.bd x d hd).mono fun h _ => h.trans_lt (pow_lt hd')

lemma decay_lt {a : ℋ ℝ} {y : ℋ (X 4)} (h : N.g.Dom a (decay y)) {e : ℝ} (he : 0 < e) :
    Ev (|a| < powN e * decay y) := by
  change Ev (|a| < N.val ^ e * decay y)
  dominance [Ev.all (decay_pos y)]

lemma negl_lt {a : ℋ ℝ} (h : N.Negl a) {c : ℝ} (hc : 0 < c) : Ev (a < c) := by
  dominance

variable [Cut] {u : ℋ (X 4)}

lemma sharp {b : ℋ Script} {i : ℋ Inlet} (h : Works u b i) {η : ℋ ℝ}
    (hη : Cv η 0) : Ev (Sharp η b u i) := by
  obtain ⟨w, hw, hw'⟩ := h.wave
  obtain ⟨c, hc, hc'⟩ := h.cap
  obtain ⟨e, he, he'⟩ := h.match_a
  let a := min (min (radExp-w) (radExp-c)) (-e) / 2000
  have hle : Ev (η ≤ a) := hη.eventually (ge_mem_nhds (by price!))
  evt [hle, hw', hc', amp he' (e' := -1000*a) (by price!)] with ha W C E
  exact ⟨⟨_, pow_lt (by price!), W⟩, ⟨_, pow_lt (by price!), C⟩,
    fun x hx => (E x hx).trans_le (powN_mono (by price))⟩

variable {I : ℋ Type} [∀ [Cur], Fintype I]
    {s : ℋ (Showbook I)} {d : ℋ (I → ℝ)}

lemma Good.zone_mem (h : Good s u d) : Ev (d ∈ zone I) := by
  change Ev (‖d‖ < N.val)
  dominance [h.bd]

lemma Good.loose (h : Good s u d)
    (hs : ∀ᶠ d' in safe N I, Good s u d')
    {k : ℕ} (p : Fin k → JetProbe) {e : ℝ} (he : 0 < e) :
    Ev (loose s p e u d) := by
  refine h.zone_mem.and (Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_)
  have hd := h.at_state z hz
  refine (amp hd.shadow he).and ((amp hd.tail (by price)).and ?_)
  obtain ⟨K, hc, hm, hK⟩ := safe_compact hs
  have hv : Ev (K ⊆ zone I) :=
    Ev.forall_dep.mpr fun d' => Ev.imp_iff.mpr fun hk => (hK d' hk).zone_mem
  have hp : Ev (∀ d' ∈ K, ∀ l ∈ spanBox k,
      |obs p l (s u d).shadow - obs p l (s u d').shadow| < powN e * decay l.2.1) := by
    refine Ev.forall_dep.mpr fun d' => Ev.imp_iff.mpr fun hk =>
      Ev.forall_iff.mpr fun l => Ev.imp_iff.mpr fun hl => ?_
    have hd' := (hK d' hk).at_state z hz
    have hx := hl.mono fun h => Annulus.ne_zero h.1
    have hy := hl.mono fun h => h.2.1
    have hb := hl.mono fun h => h.2.2
    refine decay_lt (((hd.line p _ _ _ hx hy hb).sub (hd'.line p _ _ _ hx hy hb)).congr ?_) he
    evt []
    exact sub_sub_sub_cancel_right _ _ _
  evt [hv, hp, negl_lt hm (by norm_num : (0 : ℝ) < 1/2)] with hv hp hm
  exact ⟨K, hv, hc, hm, hp⟩

variable {n : ℕ}

lemma failure_of_good (h : Raw trays I n s) (nf : Few N I) {c : ℝ} (hc : 0 < c)
    {U : ℋ (Event I)}
    (g : ∀ (u : ℋ (X 4)) (d : ℋ (I → ℝ)), Here u → Good s u d → Ev (U u d)) :
    Ev (∀ u ∈ cube, failure U u < c) := by
  refine Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => negl_lt ?_ hc
  refine (safe_ev_iff (p := Mixed U u)).mp ((good_mix h nf hu).mono fun _ hw =>
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun ha => g _ _ hu (hw _ ha))

lemma failure_tight (h : Raw trays I n s) (nf : Few N I) {c : ℝ} (hc : 0 < c) :
    ∃ η, Tiny η ∧ Ev (∀ u ∈ cube, failure (tight s η) u < c) := by
  have ht : ∀ᶠ η : ℝ in 𝓝[>] 0, Tiny η :=
    Ioc_mem_nhdsGT (by price [beta_info])
  refine (ht.and (Eventually.filter_mono nhdsWithin_le_nhds (Spillover.standard ?_))).exists
  exact fun _ hη => failure_of_good h nf hc fun _ _ _ hd =>
    hd.zone_mem.and (Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hz =>
      sharp (hd.at_state _ hz) hη)

end

/-! ## Saturation of sections -/

local instance : Countable JetProbe :=
  Function.Injective.countable (f := fun p : JetProbe => (p.w, p.i, p.j))
    (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩; simp)

abbrev Tests := (Σ k, Fin k → JetProbe) × ℕ

def eps (n : ℕ) := 1 / ((n : ℝ)+1)
lemma eps_pos (n) : 0 < eps n := by unfold eps; positivity

section
variable [Cut]

def batch [Trial] {I : Type} [Fintype I] (s : Showbook I)
    (t : Finset Tests) : Event I :=
  fun u d => ∀ i : t, loose s i.val.1.2 (eps i.val.2) u d

section
variable [Run] {I : ℋ Type} [∀ [Cur], Fintype I]
    {s : ℋ (Showbook I)} {n : ℕ} (h : Raw trays I n s)

include h

lemma together (k) : Ev (Together k s) := Ev.forall_finite.mpr fun r => joint h r k

lemma open_tight_ev (η) : Ev (Open (tight s η)) := by
  have hc : Ev (∀ r, Chart (m+20) (play s r) (Stage I)) :=
    Ev.forall_finite.mpr fun r => chart h r _
  evt [hc, together h 0, access] with hc ht ha
  exact open_tight ha ht hc η

lemma open_batch (t) : Ev (Open (batch s t)) := by
  have hc : Ev (∀ i : t, Open (loose s i.val.1.2 (eps i.val.2))) := by
    refine Ev.forall_finite.mpr fun i => ?_
    evt [together h (order i.val.1.2), access, inside_box i.val.1.1] with ht ha hs
    exact open_loose ha hs ht _
  evt [hc]
  unfold Open batch
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite hc

lemma failure_batch (nf : Few N I) {c : ℝ} (hc : 0 < c) (t) :
    Ev (∀ u ∈ cube, failure (batch s t) u < c) := by
  exact failure_of_good h nf hc fun _ _ hu hd =>
    Ev.forall_finite.mpr fun _ => hd.loose (good_noise h nf hu) _ (eps_pos _)

structure Winner (s : ℋ (Showbook I)) (η : ℝ) (f : ℋ (X 4 → I → ℝ)) : Prop where
  tiny : Tiny η
  strict : Ev (Win f (tight s η))
  regular {k : ℕ} (p : Fin k → JetProbe) (m : ℕ) : Ev (Win f (loose s p (eps m)))

lemma winners (nf : Few N I) : ∃ η f, Winner s η f := by
  obtain ⟨c, hc, sel⟩ := selection 4
  have he := half_pos hc
  obtain ⟨η, hη, ht⟩ := failure_tight h nf he
  let U (t : Finset Tests) : ℋ (Event I) :=
    fun u d => tight s η u d ∧ batch s t u d
  have finite (t) : ∃ f : ℋ (X 4 → I → ℝ), Ev (Win f (U t)) := by
    refine (Ev.exists_dep (r := fun f => Win f (U t))).mp ?_
    evt [open_tight_ev h η, open_batch h t, ht, failure_batch h nf he t] with ho hp ht hb
    refine sel {p | U t p.1 p.2} (solid_compact 1) (ho.inter hp) ?_
    intro u hu
    have hc' : failure (tight s η) u + failure (batch s t) u < c :=
      (add_lt_add (ht u hu) (hb u hu)).trans_eq (add_halves c)
    refine lt_of_le_of_lt ?_ hc'
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro w hw
    by_cases hg : Mixed (tight s η) u w
    · exact Or.inr fun h => hw (fun a ha => ⟨hg a ha, h a ha⟩)
    exact Or.inl hg
  obtain ⟨f, hf⟩ := Sat.compact
    (fun (i : Tests) => Sat.ev (fun f => Win f (tight s η) ∧ Win f (loose s i.1.2 (eps i.2))))
    (fun t => (finite t).imp fun _ hw i hi => hw.mono fun h =>
      ⟨⟨h.1, fun u hu => (h.2 u hu).1⟩, ⟨h.1, fun u hu => (h.2 u hu).2 ⟨i, hi⟩⟩⟩)
  exact ⟨η, f, hη, (hf (⟨0, Fin.elim0⟩, 0)).mono And.left,
    fun p m => (hf (⟨_, p⟩, m)).mono And.right⟩

end
end

/-! ## Reading tests on the whole spacetime -/

section
variable [Trial]

lemma move {x : X 4} (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r • x ∈ shell ∧
      ∀ a : Met, DSS.Per per a → (fun y => a (r • y)) = a := by
  obtain ⟨n, hn⟩ := Annulus.move
    (show 1 < (2 : ℝ) ^ per from one_lt_pow₀ (by norm_num) per_pos.ne') hx
  exact ⟨_, by positivity, hn, fun _ ha => funext (Annulus.scale_inv ha n)⟩

lemma obs_move {a : Met} {r : ℝ} (hr : 0 < r) (ha : (fun y => a (r • y)) = a)
    {k} (p : Fin k → JetProbe) (x y b) :
    obs p (r • x, y, b) a = obs p (x, y, b) a :=
  intervalIntegral.integral_congr fun t _ => Finset.prod_congr rfl fun i _ =>
    (p i).read_echo hr ha freq x (b i + t • y)

end

variable [Run]

lemma size_of_tests {a : ℋ Met} (ha : Packet 0 1 a)
    {e : ℝ} (h : ∀ m, Ev (Amp (e+eps m) a)) : Size e a := by
  refine Cost.sup_iff.mpr ⟨ha, ?_⟩
  intro x c hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
  have hle : e+eps m ≤ c := by unfold eps; price
  evt [h m, ha.echo, ha.zero] with hm ha hz
  by_cases hx : x = 0
  · rw [hx, hz, norm_zero]
    exact (powN_pos _).le
  obtain ⟨r, _, hr, he⟩ := move hx
  rw [← he a ha]
  exact (hm _ hr).le.trans (powN_mono hle)

lemma Size.full {a : ℋ Met} {e} (h : Size e a) :
    Full freq a (powN e) :=
  let ⟨ha, hb⟩ := Cost.sup_iff.mp h
  ⟨ha.zero.and ha.echo, fun x hx => by simpa using! ha.sym hb hx⟩

variable {I : ℋ Type} [∀ [Cur], Fintype I]

lemma shared {P : ℋ ((I → ℝ) → Prop)} {Q : (ℋ (I → ℝ)) → Prop}
    (hp : Ev (Many P)) (hq : Filter.Eventually Q (safe N I)) :
    ∃ d : ℋ (I → ℝ), Ev (P d) ∧ Q d := by
  obtain ⟨K, hK, hq⟩ := safe_iff.mp hq
  have he : Ev (∃ d, P d ∧ d ∈ K) := by
    evt [hp, negl_lt hK (by norm_num : (0 : ℝ) < 1/2)] with hp hK
    obtain ⟨L, _, _, hL, h⟩ := hp
    by_contra hn
    have hs : univ ⊆ Lᶜ ∪ Kᶜ := by
      intro d _
      by_cases hd : d ∈ L
      · exact Or.inr fun hd' => hn ⟨d, h d hd, hd'⟩
      exact Or.inl hd
    have hlt := ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans_lt
      (add_lt_add hL hK)
    norm_num at hlt
  obtain ⟨d, hd⟩ := Ev.exists_dep.mp he
  exact ⟨d, hd.mono And.left, hq _ (hd.mono And.right)⟩

variable [Cut] {s : ℋ (Showbook I)} {n : ℕ} {u : ℋ (X 4)}

/-- Compare with a successful raw script; move the *difference* of
observed moments to the annulus by echo symmetry. -/
lemma peers_line (h : Raw trays I n s) (hu : Here u) {d : ℋ (I → ℝ)}
    (ha : Ev (DSS.Per per (s u d).shadow))
    (hp : ∀ {k : ℕ} (p : Fin k → JetProbe) m, Ev (Peers s p (eps m) u d)) :
    Spectrum.GoodLine N (spectrum (wheel u)) (s u d).shadow := by
  intro k p x y b hx hy hb e he
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
  obtain ⟨d', hd, hw⟩ := shared (hp p m) (h.realized hu)
  have hg := hw 0 (.all (Or.inl rfl))
  let v : ℋ ℝ := error u p (x, y, b) (s u d).shadow
  let w : ℋ ℝ := error u p (x, y, b) (s u d').shadow
  have hw : N.g.Dom w (decay y) := hg.line p x y b hx hy hb
  have hc : Ev (|v - w| < N.val ^ eps m * decay y) := by
    evt [ha, hg.shadow.packet.echo, hx, hy, hb, hd] with ha ha' hx hy hb hd
    obtain ⟨r, hr, hx', hr'⟩ := move hx
    have ht := hd (r • x, y, b) ⟨hx', hy, hb⟩
    rw [obs_move hr (hr' _ ha), obs_move hr (hr' _ ha')] at ht
    dsimp only [v, w, error, Spectrum.discrepancy]
    rw [sub_sub_sub_cancel_right]
    exact ht
  change Ev (‖v‖ ≤ N.val ^ e * |decay y|)
  change eps m < e at hm
  dominance only [he, hm, hw, hc, Ev.all (sub_add_cancel v w).symm]

omit [Cut] in
lemma hard_size {a b : ℋ Met} {e} (he : e ≤ 0) (hb : Size 0 b)
    (hm : Size e (freq • a - b)) :
    Size (-1) a := by
  have h := (Cost.up hm he).add hb
  have hf : N.Bd (-1) freq⁻¹ := N.val_mag.lo.inv
  exact ((h.smul hf).up (by price)).congr
    (.all (by intro; rw [sub_add_cancel, inv_smul_smul₀ freq_pos.ne']))

lemma extract (h : Raw trays I n s) {η} {f : ℋ (X 4 → I → ℝ)}
    (hf : Winner s η f) :
    Ready η (fun u => s u (f u)) := by
  refine ⟨hf.tiny, ⟨n, h.deg_input.mono fun h u hu => h u hu _⟩, ?_, ?_⟩
  · evt [access, hf.strict, h.cont] with hac hf h
    let k := fun v : X 4 × State => ((v.1, feed v.1 v.2), f v.1)
    have hc : ContinuousOn k Broad :=
      (continuous_fst.continuousOn.prodMk hac.feed_cont).prodMk
        (hf.1.comp continuous_fst).continuousOn
    exact h.comp hc
      (fun v hv => ⟨⟨hv.1, tray hv.2⟩, (hf.2 _ hv.1).1⟩)
  intro u z hu hz
  let i : ℋ Inlet := feed u z
  let d : ℋ (I → ℝ) := f u
  let b : ℋ Script := s u d
  unfold Here at hu
  have hv : Ev (d ∈ zone I ∧ Sharp η b u i) := by
    evt [hu, hz, hf.strict] with hu hz ht
    exact ⟨(ht.2 u hu).1, (ht.2 u hu).2 z hz⟩
  have hl (m) {k} (p : Fin k → JetProbe) :
      Ev (Amp (eps m) b.shadow ∧ Amp (-1.55+eps m) (tail b i) ∧ Peers s p (eps m) u d) := by
    evt [hu, hz, hf.regular p m] with hu hz ht
    exact (ht.2 u hu).2 z hz
  have hi : Ev (i ∈ trays u) := hz.mono tray
  obtain ⟨hs, ha, hw, sym⟩ := h.regular hu (hv.mono And.left) hi
  have ht : Packet 0 1 (tail b i) := hw.sub ha
  have hm : Packet 0 1 (miss b i) := (ha.smul N.val_mag.bd.modt).sub hs
  have ms : Size 0 b.shadow :=
    size_of_tests hs fun m => by rw [zero_add]; exact (hl m Fin.elim0).mono And.left
  have mt : Size (-1.55) (tail b i) :=
    size_of_tests ht fun m => (hl m Fin.elim0).mono (fun h => h.2.1)
  have mm : Size (-1000*η) (miss b i) :=
    size_of_tests hm fun m => hv.mono fun h x hx =>
      (h.2.2.2 x hx).trans (pow_lt (by price [eps_pos m]))
  constructor
  · exact peers_line h hu hs.echo (fun p m => (hl m p).mono fun h => h.2.2)
  · exact sym
  · simpa using! ms.full
  · exact (hard_size (by price [hf.tiny]) ms mm).full
  · exact fun x hx => (mm.full.jet x hx).lower le_top
  · exact mt.full
  · exact hv.mono fun h => let ⟨_, hr, h⟩ := h.2.1; cone_Clears.mono h hr.le
  · exact hv.mono fun h => let ⟨_, hr, h⟩ := h.2.2.1; cone_FBall.mono h hr.le

end Pick

-- end internal

public theorem ready [Cut] [Run] : ∃ η s, Ready η s := /-impl-/ by
  obtain ⟨_, _, _, _, nf, h⟩ := rawFew trays admits
  obtain ⟨_, _, hf⟩ := Pick.winners h nf
  exact ⟨_, _, Pick.extract h hf⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
