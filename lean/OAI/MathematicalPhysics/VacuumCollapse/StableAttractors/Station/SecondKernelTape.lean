module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
public import Mathlib.Data.Set.Finite.List
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelSpeaker
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff

/-!
# Economy of test functions

A compactly supported smooth acceleration test in aligned coordinates
changes to a lab force by a degree-zero operation. Its bounded finite
seminorms imply payable input costs at a fixed finite order. High-order
history estimates apply for a fixed test.

This lets us regard retarded functionals simply as distributions.
We use this on the clear domain; the input bounds themselves do not
require avoiding the source.

A “tape” is a receiver action recording responses to tests:

* `bass` records the unstable projection (after forcing ends);
* `alto` records the whole readout;
* `treble` records the *stable* readout at echo n, amplified exponentially
  (with spare decay).

`bass_param`, `alto_param`, `twilight_param` give the parametric distribution
properties we need for these tapes: continuity on tests, smooth readings,
uniformity over late echoes for treble. We use nonstandard estimates:
low-order for continuity, high-order on just **fixed** tests for smoothness
and uniformity. These are then inputs to the (standard) distribution
calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

noncomputable section

open Filter Topology Set Weak ER Kernel Gauge Veil Aug Tail
open scoped ContDiff Accelerate FastAdditive

/-! ## Nonstandard criteria -/

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem bd_static {E I : Type} [Norm E] {f : I → E} {p : I → Prop}
    (h : ∀ i : ℋ I, Ev (p i) → ordinary.Dom (f i) 1) :
    ∃ C > 0, ∀ i, p i → ‖f i‖ ≤ C := by
  cases isEmpty_or_nonempty I
  · exact ⟨1, zero_lt_one, isEmptyElim⟩
  obtain ⟨c, _, hc⟩ := Dom.uniform (x := f) (a := fun _ => 1) h
  apply Ev.const_iff.mp
  evt [hc]
  exact ⟨c, zero_lt_one.trans_le hc.1, fun i hi => by simpa using hc.2 i hi⟩

public theorem uniform_cv {A : Type} {D : Set E} {f : A → E → F}
    (h : ∀ (a : ℋ A) x, x ∈ D → ∀ y : ℋ E, Cv y x → ordinary.Sym ⊤ (f a) y 1 1) :
    UniformOn D f := by
  refine ⟨fun a x hx => (h a x hx x cv_const).uc.cAt,
    fun {K} hK hd w => ?_⟩
  obtain ⟨C, _, e⟩ := bd_static (f := fun i : A × E => pds w (f i.1) i.2) (p := fun i => i.2 ∈ K)
    (by
      intro i hi
      obtain ⟨x, hx, c⟩ := exists_cv_mem hK hi
      exact (h i.1 x (hd hx) _ c).bound_one w le_top)
  exact ⟨C, fun a x => e (a, x)⟩

/-- To check continuity of a distribution, check boundedness on
bounded inputs (through some finite order). -/
theorem action_cv {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {D : Set E} {T : (E → F) → H} (m : ℕ) (hl : TestLinear D T)
    (h : ∀ K, IsCompact K → K ⊆ D → ∀ f : ℋ (E → F), Ev (Test K f) →
      (∀ y : ℋ E, ordinary.Sym m f y 1 1) → ordinary.Dom (T f) 1) :
    Action D T := by
  refine ⟨hl, fun {K} hK hd => ?_⟩
  obtain ⟨C, hC, u⟩ := bd_static (f := T) (p := fun f => Test K f ∧ CBd m f 1)
    (fun f hf => h K hK hd f (hf.mono And.left) (Sym.of_cb (hf.mono And.right)))
  refine ⟨m, C, hC, fun {f} hf {r} hb _ => ?_⟩
  change ‖T f‖ ≤ _
  rcases hb.nonneg.eq_or_lt with rfl | hr
  · have hz : f = 0 := funext fun x => norm_le_zero_iff.mp (hb.le x)
    rw [hz, hl.zero, norm_zero, mul_zero]
  have cb := hb.const_smul (r⁻¹)
  rw [Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_cancel₀ hr.ne'] at cb
  have hu := u _ ⟨hf.const_smul _, cb⟩
  rwa [hl.smul (hf.mono hd), norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le,
    inv_mul_le_iff₀ hr, mul_comm] at hu

/-! ## From tests to input estimates -/

/-- For symbol bounds on a compactly supported family, assume the observation point
converges. -/
theorem on_support {f : ℋ (E → F)} {A} {G : Gauge} {k : ℕ∞}
    {y : ℋ E} {r : ℋ ℝ} (hA : IsCompact A) (hs : Ev (tsupport f ⊆ A))
    (h : ∀ x ∈ A, Cv y x → G.Sym k f y 1 r) :
    G.Sym k f y 1 r := by
  refine .of_tsupport fun hy => ?_
  obtain ⟨x, hx, cy⟩ := exists_cv_mem hA ((hs.and hy).mono (fun h => h.1 h.2))
  exact h x hx cy

theorem test_weight {f : E → F} {A} {G : Gauge} (hf : Test A f)
    {w : E → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x) (x : ℋ E) :
    G.Sym ⊤ f x 1 (w x) :=
  on_support hf.compact (.all (fun h => h)) fun _ _ cx =>
    ((CvJet.fixed hf.smooth.contDiffAt cx).sym.mono
      ((cx.post hw.continuousAt).lower_dom (hp _).ne')).of_ordinary

variable {c : Source.Config} {s : Station c}
local notation "o" => (s.orbit)

namespace Good
open scoped Dominance
variable [c.Ready] (hs : s.Good)
include hs

theorem lab_sym {A} (hA : IsCompact A) {f : ℋ TenF} (hf : Ev (Test A f))
    {G : Gauge} {k : ℕ∞} {r : ℋ ℝ} (h : ∀ x : ℋ Pt, G.Sym k f x 1 r) (y : ℋ Pt) :
    G.Sym k (s.labForce f) y 1 r := by
  have hp := hs.chart_full
  exact on_support (hA.image hp.homeo.continuous) (hf.mono fun hf => (hs.lab_test hf).supp)
    fun _ _ cy => (h _).along_pull (CvJet.fixed (hp.psi_reg _) cy).sym.of_ordinary.drift le_top

variable {A : Set Pt} {G : Gauge} {f : ℋ TenF} {r : ℋ ℝ}

public theorem lab_pay (hA : IsCompact A) (hf : Ev (Test A f))
    (high : Bool)
    (h : ∀ x : ℋ Pt,
      G.Sym ↑(if high then forceReg c else c.r+1000) f x 1 1) :
    Payable c G high (s.labForce f) :=
  ⟨hf.mono (fun hf => (hs.lab_transient hf).toRetarded),
    cb_of_sym (hs.lab_sym hA hf h)⟩

theorem lab_est (hA : IsCompact A) (hf : Ev (Test A f))
    (h : ∀ x : ℋ Pt, G.Sym ↑(c.r+1000 : ℕ) f x 1 r) :
    G.Dom ((o).retU (s.labForce f)) r := by
  obtain ⟨a, b, dt⟩ := lab_times (s := s) hA
  obtain ⟨C, hC⟩ := hs.host.dynamics.retU_bound a b
  obtain ⟨M, hM, bd⟩ := cb_of_sym (hs.lab_sym hA hf h)
  have eb : Ev (‖(o).retU (s.labForce f)‖ ≤ C * M) := by
    evt [hf, bd]
    exact hC bd (dt _ hf)
  dominance only [eb, hM]

/-- Infinitesimal finite-order bounds (PBH use). -/
public theorem lab_tiny {A : Set (X 4)} (hA : IsCompact A) {K : Scale} {f : ℋ TenF}
    (hm : Ev (Weak.Test A f)) (hn : ∀ w (x : ℋ (X 4)), K.Negl (pds w f x)) :
    K.Negl (s.orbit.retU (s.labForce f)) := by
  intro b
  have h (x : ℋ Pt) : K.g.Sym ↑(c.r+1000 : ℕ) f x 1 (K.val ^ b) := by
    refine Sym.of_one_cost (.of_ev (hm.mono fun h =>
      (show CAt ⊤ _ _ from h.smooth.contDiffAt).lower le_top)) (fun w _ _ => ?_)
    dominance only [hn w x]
  have hd := hs.lab_est hA hm h
  dominance only [hd]

end Good

/-! ## The three receiver families -/

@[expose] public section
variable (s : Station c)

/-- Unstable output on an acceleration test. -/
def bass (f : TenF) := s.orbit.retU (s.labForce f)

/-- Voice output on an acceleration test. -/
def alto (q : Port) (f : TenF) := s.orbit.retReading (s.labForce f) q

/-- Late stable difference, scaled exponentially with spare decay. -/
def treble (η : ℝ) (n : ℤ) (q : Port) (f : TenF) :=
  Real.exp (η/2*(n*s.L)) * s.shade n q (s.labForce f)

/-- Family of late echoes. -/
def twilight (η : ℝ) (N : ℤ) := fun n : Ici N => s.treble η n
end

variable {R η : ℝ} {A : Set Pt} {D : Wedge.Drum}

public theorem treble_eq (n q f) :
    s.treble η n q f = Real.exp (η/2*(n*s.L)) *
      (s.alto (q.shift (n*s.L)) f - s.C (q.shift (n*s.L)) (s.bass f)) := rfl

theorem lab_add (f g) : s.labForce (f+g) = s.labForce f + s.labForce g := pullTen_add ..

theorem lab_smul (r : ℝ) (f) : s.labForce (r • f) = r • s.labForce f := pullTen_smul ..

/-! ### Distribution property -/

variable [c.Ready]

namespace Good
variable (hs : s.Good)
include hs

theorem bass_action : Action A s.bass := by
  refine action_cv (c.r+1000) ?_ (fun _ hA _ _ hf h => hs.lab_est hA hf h)
  constructor
  · intro f g hf hg
    simp only [bass, lab_add, hs.host.dynamics.retU_add (hs.lab_transient hf) (hs.lab_transient hg)]
  · intro f hf r
    simp only [bass, lab_smul, hs.host.dynamics.retU_smul (hs.lab_transient hf)]

theorem bass_test (e : s.U →L[ℝ] ℝ) : Action A (fun f => e (s.bass f)) := by
  have := hs.host.dynamics.finite
  exact hs.bass_action.post e

public theorem bass_param (e : s.U →L[ℝ] ℝ) {V : Set Port} :
    ParamAction V A (fun (_ : Unit) _ f => e (s.bass f)) :=
  (hs.bass_test e).constFamily

end Good

open Real

namespace Query
variable {q : Port} (h : s.Query R q)
include h

omit h [c.Ready] in
theorem alto_eq (q f) :
    s.alto q f = s.shade 0 q (s.labForce f) + s.C q (s.bass f) := by
  simp [alto, bass, shade, Port.shift]

theorem alto_linear : TestLinear A (s.alto q) := by
  constructor
  · intro f g hf hg
    simp only [alto, lab_add, h.ret_add (h.good.lab_transient hf).toRetarded
      (h.good.lab_transient hg).toRetarded]
  · intro f hf r
    simp only [alto, lab_smul, h.ret_smul (h.good.lab_transient hf).toRetarded]

theorem alto_action : Action A (s.alto q) := by
  obtain ⟨_, hd, _⟩ := h.good.exists_deck
  obtain ⟨η, _, hfad⟩ := hd.fading h.lobby
  refine action_cv (c.r+1000) h.alto_linear fun K hK _ f hf hb => ?_
  simp_rw [alto_eq]
  obtain ⟨a, b, dt⟩ := Good.lab_times (s := s) hK
  have hp := h.good.lab_pay hK hf false hb
  exact ((hfad.low hp a b (hf.mono (fun h => dt _ h)) h 0 q cv_const).trans (Dom.const _)).add
    ((h.good.lab_est hK hf hb).clm (s.C q))

theorem treble_action (n : ℤ) : Action A (s.treble η n q) :=
  ((h.echo n).alto_action.sub (h.good.bass_test _)).post
    (ContinuousLinearMap.lsmul ℝ ℝ (exp (η/2*(n*s.L))))

/-! ### Smoothness and uniformity in the receiver parameter -/

theorem shade_sym (hfad : s.Fading D R η) {f : TenF} (hf : Test A f)
    (n : ℋ ℤ) (p : ℋ Port) (hp : Cv p q) :
    ordinary.Sym ⊤ (fun z => s.shade n z (s.labForce f)) p 1 (exp (-η*(n*s.L))) := by
  obtain ⟨a, b, dt⟩ := Good.lab_short (s := s) hf
  refine hfad.high ?_ a b (.all dt) (.of_regular (fun x _ =>
    test_weight (A := A) (w := fun x => frostWeight η 0 (x 0)) ?_
      (by unfold frostWeight; fun_prop) (fun _ => exp_pos _) x)) h n p hp
  · obtain ⟨M, hM⟩ := (h.good.lab_test hf).cBd (forceReg c)
    exact ⟨.all (h.good.lab_transient hf).toRetarded, M, Dom.const M, .all hM⟩
  · apply hf.of_vanish
    · exact fun x _ => (h.good.lab_test hf).smooth.contDiffAt.comp _
        (h.good.chart_full.phi_reg x)
    · intro x hx
      exact pull_zero (by rw [h.good.chart_full.psi_phi]; exact hx)

theorem alto_smooth {f : TenF} (hf : Test A f) :
    CAt ⊤ (fun q => s.alto q f) q := by
  obtain ⟨_, hd, _⟩ := h.good.exists_deck
  obtain ⟨η, _, hfad⟩ := hd.fading h.lobby
  simp_rw [alto_eq]
  exact (h.shade_sym hfad hf 0 q cv_const).uc.cAt.add
    (h.C_smooth.clm_apply contDiffAt_const)

theorem treble_sym (hfad : s.Fading D R η) {f : TenF} (hf : Test A f)
    (n : ℋ ℤ) (p : ℋ Port) (hp : Cv p q) :
    ordinary.Sym ⊤ (fun z => s.treble η n z f) p 1 (exp (-η/2*(n*s.L))) := by
  unfold treble
  have e (n : ℤ) : exp (-η/2*(n*s.L)) = exp (η/2*(n*s.L)) * exp (-η*(n*s.L)) := by
    rw [← exp_add]; ring_nf
  simp_rw [e]
  exact (Sym.const Dom.refl).mul (h.shade_sym hfad hf n p hp)

end Query

public theorem alto_param {V : Set Port} (hv : ∀ q ∈ V, s.Query R q) :
    ParamAction V A (fun _ : Unit => s.alto) :=
  ⟨fun _ _ h => (hv _ h).alto_action, fun hf =>
    uniform_fixed (fun q h => (hv q h).alto_smooth hf)⟩

public theorem twilight_param {V : Set Port} (hv : ∀ q ∈ V, s.Query R q)
    (hfad : s.Fading D R η) (he : 0 < η) (N : ℤ) :
    ParamAction V A (s.twilight η N) := by
  constructor
  · exact fun n _ h => (hv _ h).treble_action n
  intro f hf
  refine uniform_cv fun n q h _ hp => ((hv q h).treble_sym hfad hf n _ hp).mono ?_
  apply Dom.of_const (C := exp (-η/2*(N*s.L)))
  evt []
  rw [abs_one, mul_one, norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show N ≤ n from n.2)) (hv q h).good.pos.le)
      (by linarith only [he]))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
