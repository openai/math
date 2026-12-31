module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.CrossAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cc.API
public import OAI.MathematicalPhysics.VacuumCollapse.IVDualFlux
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.TaylorFeedback
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.ModelProof
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Actor.ActorSources
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Focus
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Actor

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# From local crossing models to exact actors

Individual shifts only; no derivative of the model approximation is
asserted or needed. See also `ActorSources` for local interaction
algebra and transposition.

* The `Sound` stability principle lets us recognize singleton and pair
  slots, to all orders, using local wave model solutions.
* Triple slots need not themselves be calculated or approximated! The
  only place they still enter is in binary terms in the final actor. We
  eliminate them via Green's formula, testing the triple *source*
  against a matched adjoint wave from the singleton on the fourth leg.
  This is how the resonance is computed here.
* Smooth nonlocal feedbacks may not be ignored outright. We use weak
  smallness for proper-slot interactions. At full order there is also a
  nonlocal constraint source contribution; we transpose the feedback
  around it and so account for a second, lower order local interaction.
-/

set_option autoImplicit false

noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open Stabilization.Branching

open SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ Stabilization.Branching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

/-!
# Top Taylor tables for the clipped equations

In the safe region, the metric wave equation's Taylor coefficients of
total derivative degree two agree with the frozen table; higher degrees
vanish. For the (first-order) constraint even degree two vanishes. Both use
the same dilation argument, taking a second difference at dilations 0,1,2;
the wave case reuses `Cc` for the unclipped operator by local agreement.
-/

section
open SmoothBranching.Cc Stabilization.Branching.Cc
open Stabilization.Branching.EAlg.Reduced (Param)
open scoped ContDiff

local notation "Z" => (Param × Jet1 G)

/-- Minus Taylor coefficients for the constraint, as a table indexed by
derivatives through order two like the wave table. -/
def tayC (D : Doctrine) (z : Z) (n : ℕ) (i : Fin n → JetIx SymIx) : V 4 :=
  -(n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n D.C z
    (fun l => (0, (jetBasis ℝ (i l)).1))

variable [ClipAPI] {γ n : ℕ} {i : Fin n → JetIx SymIx}

section Wave
variable {z : Param × Jet2 G} (hz : Safe γ z.2.1.1)
include hz

theorem tayW_eq :
    taylor (clip γ).form z n i = taylor Reduced.form z n i := by
  unfold taylor
  rw [((ClipAPI.resid_eq hz).iteratedFDeriv ℝ n).eq_of_nhds]

variable [SymbolAPI]

theorem tayW_high (hi : 2 < jetDegree i) :
    taylor (clip γ).form z n i = 0 := by
  rw [tayW_eq hz]
  exact SymbolAPI.taylor_high (ClipAPI.safe_good hz) hi

theorem tayW_two (hi : jetDegree i = 2) :
    taylor (clip γ).form z n i = topTable Reduced.form z.2.1.1 n i := by
  rw [tayW_eq hz]
  exact SymbolAPI.taylor_two (z' := Cc.flat z.2.1.1) (ClipAPI.safe_good hz) rfl hi

end Wave

/-! ## Constraint -/

def dil (r : ℝ) : Jet2 G →L[ℝ] Z :=
  ((ContinuousLinearMap.fst ℝ Param _).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).comp (Shape.dil r)

omit [ClipAPI] in
theorem dil_basis (r : ℝ) (j : JetIx SymIx) :
    dil r (jetBasis ℝ j) = r ^ (order j.1) • ((0 : Param), (jetBasis ℝ j).1) := by
  rw [dil, ContinuousLinearMap.comp_apply, Shape.dil_jetBasis, map_smul]
  rfl

theorem second (γ : ℕ) (z : Z) (v : Fin n → Jet2 G) :
    let d := fun r => iteratedFDeriv ℝ n (clip γ).C z (fun l => dil r (v l))
    d 2 + d 0 = d 1 + d 1 := by
  let f := fun r x => (clip γ).C (z + dil r x)
  have hf : f 2 + f 0 = f 1 + f 1 := by
    funext x
    change f 2 x + f 0 x = f 1 x + f 1 x
    have hx (r) :
        f r x = (clip γ).C (z.1, z.2.1 + x.1.1, 0) +
          fderiv ℝ (clip γ).C (z.1, z.2.1 + x.1.1, 0) (0, 0, z.2.2 + r • x.1.2) := by
      rw [← ClipAPI.C_affine]
      change (clip γ).C (z.1 + 0, _, _) = _
      rw [add_zero]
      rfl
    rw [hx, hx, hx, add_add_add_comm, ← map_add]
    conv_rhs => rw [add_add_add_comm, ← map_add]
    simp only [Prod.mk_add_mk, two_smul ℝ, zero_smul, one_smul, add_zero]
    rw [show z.2.2 + (x.1.2 + x.1.2) + z.2.2 =
      z.2.2 + x.1.2 + (z.2.2 + x.1.2) by abel]
  have hc := ClipAPI.C_cd γ
  have hs (r) : ContDiffAt ℝ n (f r) 0 :=
    (hc.comp (contDiff_const.add (dil r).contDiff)).contDiffAt.of_le
      (by exact_mod_cast le_top (α := ℕ∞))
  have he : iteratedFDeriv ℝ n (f 2 + f 0) 0 = iteratedFDeriv ℝ n (f 1 + f 1) 0 :=
    congrArg (fun g => iteratedFDeriv ℝ n g 0) hf
  rw [iteratedFDeriv_add_apply (hs 2) (hs 0), iteratedFDeriv_add_apply (hs 1) (hs 1)] at he
  have hv := DFunLike.congr_fun he v
  simp only [add_apply, f, iterated_affine _ hc.contDiffAt] at hv
  exact hv

theorem tayC_high (γ : ℕ) (z : Z) (hi : 1 < jetDegree i) :
    tayC (clip γ) z n i = 0 := by
  have h := second γ z (fun l => jetBasis ℝ (i l))
  dsimp only at h
  simp_rw [dil_basis, ContinuousMultilinearMap.map_smul_univ,
    Finset.prod_pow_eq_pow_sum] at h
  unfold jetDegree at hi
  rw [zero_pow (by omega), zero_smul, add_zero, one_pow, one_smul, ← two_smul ℝ] at h
  have hd : 2 < (2 : ℝ) ^ jetDegree i :=
    calc
      _ = _ ^ (1 : ℕ) := (pow_one _).symm
      _ < _ := pow_lt_pow_right₀ (by norm_num) hi
  have hz := (smul_eq_zero.mp (sub_smul _ _ _ |>.trans (sub_eq_zero.mpr h))).resolve_left
    (sub_ne_zero.mpr hd.ne')
  rw [tayC, hz, smul_zero]

end

/-! # Exact test -/

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor Stabilization.Sweep Stabilization.Slots
open Finset (univ)
open Stabilization.Branching.EAlg.Reduced (Param)
open Stabilization.Beam (BackgroundE NullJet)
open SmoothBranching.Cc (jetDegree)
open Stabilization.Branching.Cc (SymbolAPI)
open Filter MeasureTheory
open scoped Stabilization.Fixed

/-! ## Basic smallness and exact pairings -/

variable [Zoom] {P : Hy ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u v : Hy (Ground E)}

theorem tinySlack [Early] (h : Tiny P u) : Slack P u := by
  have := h.powers 0
  simp only [pow_zero] at this
  exact Mild.slack this

theorem slack_congr (h : Slack P u) (e : Ev (u = v)) : Slack P v := by
  obtain ⟨a, r, h⟩ := h
  exact ⟨a, r, h.congr e⟩

theorem slack_add (h : Slack P u) (g : Slack P v) : Slack P (u + v) := by
  obtain ⟨_, a, h⟩ := h
  obtain ⟨_, c, g⟩ := g
  exact ⟨_, by ugrow [a, c], h.add_bound g⟩

theorem faint_of (hp : P ≲[poly] 1) (d : Tiny P (u - v)) (h : Faint P v) : Faint P u :=
  ((d.faint hp).add h).congr (.of_forall (sub_add_cancel ..))

theorem slabClass (h : Fast P u) : Ev (u.Class 2 (Set.Icc 0 P)) :=
  (h.class_ 2).mono fun a t _ => a t trivial

end

variable {J : Type} [Fintype J]

theorem pair_eq {u v : Hy (Ground (J → ℝ))} (h : Fast P u) (g : Fast P v) :
    Ev (brickPair 0 P u v = brickForm 0 P u v) :=
  filter_all _i => (brickForm_eq (¡(slabClass h)) (¡(slabClass g))).symm

/-! ## Cell analytics -/

def jetW : Jet2 G →L[ℝ] (Param × Jet2 G) := .inr ℝ _ _
def jetC : Jet2 G →L[ℝ] (Param × Jet1 G) :=
  (ContinuousLinearMap.inr ℝ _ _).comp (.fst ..)

def envW : Param →L[ℝ] (Param × Jet2 G) := .inl ℝ _ _

section
omit [Zoom]
variable (γ : ℕ) (h : Cell)

def sW : Series (Param × Jet2 G) SymIx :=
  series (clip γ).form.resid ((clip γ).state h.scene h.u)

def sC : Series (Param × Jet1 G) (Fin 4) :=
  series (clip γ).C (fun t x => (h.scene.envBase t x, h.u.j1 t x))

abbrev boardW := board (sW γ h) jetW
abbrev boardC := board (sC γ h) jetC

theorem forceW (v : Slot → U) (S : Slot) :
    force (sW γ h) (state (clip γ) h.scene h.u v) S = -wSrc (clip γ) h.scene h.u v S :=
  force_series ..

theorem forceC (v : Slot → U) (S : Slot) :
    force (sC γ h) (fun A => feed jetC (v A)) S = -cSrc (clip γ) h.scene h.u v S :=
  force_series ..

/-- Map from an environment variation back to the wave. -/
def route : Ground (Param →L[ℝ] G) := fun t x =>
  (fderiv ℝ (clip γ).form.resid ((clip γ).state h.scene h.u t x)).comp envW

theorem diff [ClipAPI] (v : U) :
    (clip γ).deval h.scene h.u v - LC.run (op γ h) v =
      fun t x => route γ h t x ((clip γ).denv h.scene h.u v t x) := by
  funext t x
  let z := (clip γ).state h.scene h.u t x
  let a := (clip γ).denv h.scene h.u v t x
  let j := v.j2 t x
  let f := fderiv ℝ (clip γ).form.resid z
  change f (a, j) - ((clip γ).form.lin z).resid j = f (a, 0)
  have : _ = f (0, j) := Form.smoothAt.lin_resid
    ⟨(ClipAPI.a_cd γ).contDiffAt, fun _ => (ClipAPI.rhs_cd γ).contDiffAt⟩ j
  rw [this, ← map_sub, Prod.mk_sub_mk, sub_zero, sub_self]

theorem symm_op [ClipAPI] (t x) : (op γ h t x).a.IsSymm :=
  (ClipAPI.good γ _).1.isSymm

end

/-- Cell properties used by the calculation. -/
structure CellFacts (γ : Hy ℕ) (P : Hy ℝ) (h : Hy Cell) : Prop where
  clips : ClipAPI
  fb : Feedback P (clip γ) h.scene h.u
  tameW : Tame P (sW γ h)
  tameC : Tame P (sC γ h)
  wave : WaveBoard P h (boardW γ h)
  constraint : MildBoard P (boardC γ h)
  low : ∀ i, jetDegree i = 2 → Ev (∀ t x, boardC γ h t x 2 i = 0)
  mild_route : Mild P (route γ h)
  mild_op : Mild P (op γ h)

variable {γ : Hy ℕ} {h : Hy Cell}

local notation "τ" => boardW γ h
local notation "κ" => boardC γ h
local notation "D₀" => clip γ
local notation "𝓛" => LC.run (op γ h)
local notation "δ" => Doctrine.deval D₀ h.scene h.u

theorem facts [ClipAPI] [SymbolAPI] [Early]
    (pt : Point γ P h) : CellFacts γ P h := by
  have w : Tame P (sW γ h) := .series pt.mild_iter_W
  have c : Tame P (sC γ h) := .series pt.mild_iter_C
  have firm := pt.firm _ le_rfl
  have low (n) (i) (hi : 1 < jetDegree i) : Ev (∀ t x, κ t x n i = 0) :=
    .of_forall fun _ _ => tayC_high γ _ hi
  refine ⟨inferInstance, ?_, w, c, ⟨⟨w.mild_board jetW, ?_⟩, ?_⟩,
    ⟨c.mild_board jetC, fun n i _ hi => low _ _ (by omega)⟩,
    fun i hi => low _ _ (by omega), ?_, pt.mild_lc⟩
  · refine Taylor.feedback ?_ pt.stdP pt.stdScene
      (firm.mono fun p => p.hub.period.scene) ?_ pt.mild_fderiv_C
    · intro x hx
      ugrow [hx.level_bound, mac_subp]
    · intro k
      exact (pt.firm (max _ k) (le_max_left ..)).mono fun p =>
        p.hub.shape.of_le (by exact_mod_cast le_max_right _ k)
  · exact fun n i _ hi => firm.mono fun p t x => tayW_high (p.ready t x trivial) hi
  · exact fun n i _ hi => firm.mono fun p t x => tayW_two (p.ready t x trivial) hi
  · exact pt.mild_fderiv_W.map ((ContinuousLinearMap.compL ℝ Param (Param × Jet2 G) G).flip envW)

namespace CellFacts

variable (p : CellFacts γ P h) {v : Hy U} {g : Hy (Ground (Fin 4 → ℝ))}
include p

theorem tiny_route {a : Hy (Ground Param)} (f : Tiny P a) :
    Tiny P (fun t x => route γ h t x (a t x)) :=
  f.bilinear p.mild_route.fast (.flip (.id ..))

theorem tiny_aw (f : Faint P g) : Tiny P (actW (clip γ) h.scene h.u g) :=
  p.tiny_route (p.fb.ctiny f)

theorem fast_aw (f : Fast P g) : Fast P (actW (clip γ) h.scene h.u g) :=
  p.mild_route.fast.bilinear_one (p.fb.csend f).fast (.id ..)

theorem tiny_diff (f : Faint P v) : Tiny P (δ v - 𝓛 v) := by
  let := p.clips
  simp only [diff]
  exact p.tiny_route (p.fb.tiny f)

theorem slack_diff (f : Fast P v) : Slack P (δ v - 𝓛 v) := by
  let := p.clips
  simp only [diff]
  exact p.mild_route.slack.bilinear (p.fb.denv f) (.id ..)

/-- Effective dual field testing the constraint source after passing
through feedback. -/
theorem dual {z : Hy U} (hz : Mild P z) :
    ∃ w : Hy (Ground (Fin 4 → ℝ)), Mild P w ∧
      ∀ g : Hy (Ground (Fin 4 → ℝ)), Fast P g →
        Ev (brickForm 0 P (actW (clip γ) h.scene h.u g) z = brickForm 0 P g w) := by
  let l : Hy (Ground (Param →L[ℝ] ℝ)) := fun t x =>
    (dot.flip (z t x)).comp (route γ h t x)
  have m : Mild P l := (hz.map (dot (J := SymIx)).flip).bilinear_one p.mild_route (.compL ℝ Param G ℝ)
  obtain ⟨w, b, e⟩ := p.fb.transpose m
  refine ⟨w, b, fun g hg => ?_⟩
  filter_upwards [e g hg, pair_eq (p.fast_aw hg) hz.fast, pair_eq b.fast hg] with i e a c
  exact a.symm.trans (e.trans (c.trans (brickForm_comm ..)))

theorem residual [Early] {n : ℕ} {c : Hy (Choir n)} {b : Hy BackgroundE}
    (qs : Sounding b P c) (fr : Ev ((op γ h).uncurry = b.L))
    (i : Fin 4) (a : Fin n) (x : Hy (V 4)) (hx : Ev (0.1275 ≤ torRadF (sp x))) :
    NullJet (δ (c.w i a)).uncurry x := by
  have w := qs.prepared i a
  intro k
  apply (((p.tiny_diff w.faint).powers k).jet x |>.add (w.residual hx k)).congr
  filter_upwards [fr] with l e
  have : (fun t z => b.L (tx t z)) = op γ h := by
    funext t z
    rw [← e, Ground.uncurry_tx]
  rw [this]
  exact .of_forall fun _ => (sub_add_cancel ..).symm

end CellFacts

/-! ## Proper slots -/

theorem Twin.jets {u v : Hy U} (h : Twin P u v) : Twin P u.j2 v.j2 := by
  refine ⟨h.left.j2, h.right.j2, h.tiny.j2.congr ?_⟩
  filter_upwards [h.left.class_ 2, h.right.class_ 2] with i a c
  exact funext fun t => a.j2_sub c (Set.mem_univ t)

section
omit [Zoom]

theorem one_single (w : Fin 4 → U) (i) : one w {i} = w i := by
  simp [one]

theorem one_zero (w : Fin 4 → U) {S : Slot} (hs : 2 ≤ S.card) : one w S = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right fun e => by rw [e, Finset.card_singleton] at hs; omega

omit [Fintype J] in
theorem interaction_single (t : Board J) (p : Slot → U) (i) : interaction t p {i} = 0 := by
  funext _ _ _
  simp only [interaction, Cc.mix, Finset.card_singleton, show Finset.Icc 2 1 = ∅ by rfl,
    Finset.sum_empty]
  rfl

end

variable {n d : ℕ}

omit [Fintype J] in
theorem little_sum {s : Finset J} {f : Hy (J → ℝ)} (h : ∀ i, f i ≺₀[poly] 1) :
    ∑ i ∈ s, f i ≺₀[poly] 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; ugrow []
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; ugrow [ih, h i]

theorem little_pi {f : Hy (J → ℝ)} (h : ∀ i, f i ≺₀[poly] 1) :
    ‖f‖ ≺₀[poly] 1 := by
  have g : ∑ i, ‖f i‖ ≺₀[poly] 1 := little_sum fun i => by ugrow [h i]
  have e : Ev (‖f‖ ≤ ∑ i, ‖f i‖) :=
    .of_forall ((pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr
      fun i => Finset.single_le_sum (fun j _ => norm_nonneg (f j)) (Finset.mem_univ i))
  ugrow [g, e]

theorem faint_small {j : Fin 4 → Fin n} {p : Hy (Slot → U)} {t : Hy (Board J)}
    (m : Contact P j p t) {S : Slot} (hne : S.Nonempty) (hs : S.card ≤ 3) :
    Faint P (interaction t p S) := by
  rcases Nat.eq_or_lt_of_le hne.card_pos with e | e
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp e.symm
    simp only [interaction_single]
    exact .zero
  exact m.faint S e hs

variable {b : Hy BackgroundE} {base : Hy Cell}
  {c : Hy (Choir n)} {Δ : Hy (V 4 → Mat 4 4)}
  {Z z : Hy (Fin d → U)} {j : Fin 4 → Fin n}
  {p v : Hy (Slot → U)} {y : Hy (Slot → V d)}

/-- One selected quartet of slots and its model. -/
structure Test (b : Hy BackgroundE) (γ : Hy ℕ) (P : Hy ℝ) (base h : Hy Cell)
    (c : Hy (Choir n)) (Δ : Hy (V 4 → Mat 4 4)) (Z z : Hy (Fin d → U))
    (j : Fin 4 → Fin n) (v : Hy (Slot → U)) (y : Hy (Slot → V d)) (p : Hy (Slot → U)) : Prop where
  qs : Sounding b P c
  tune : Tune b γ P base h Δ
  track (i : Fin d) : Tracks P (Z i) (z i)
  sound : Sound γ P base h (c.waves j) z v y
  m : Model b γ P base h c Δ j (boardW γ h) p
  before : CellFacts γ P base
  now : CellFacts γ P h
  hp : P ≲[poly] 1

namespace Test

variable (t : Test b γ P base h c Δ Z z j v y p) {S : Slot}
include t

theorem c_input (S) : Fast P (feed jetC (v S)) := (t.sound.fast S).j2.map jetC

theorem c_fast (S) : Fast P (cSrc D₀ h.scene h.u v S) := by
  have := (t.now.tameC.fast t.c_input S).neg
  simp only [forceC, neg_neg] at this
  exact this

theorem env_slack (S) : Slack P (env D₀ h.scene h.u v S) :=
  slack_add (t.now.fb.denv (t.sound.fast S)) (t.now.fb.csend (t.c_fast S))

theorem w_input (S) : Fast P (state D₀ h.scene h.u v S) :=
  (t.env_slack S).fast.prodMk (t.sound.fast S).j2

theorem w_fast (S) : Fast P (wSrc D₀ h.scene h.u v S) := by
  have := (t.now.tameW.fast t.w_input S).neg
  simp only [forceW, neg_neg] at this
  exact this

theorem src_fast (S) : Fast P (src D₀ h.scene h.u v S) :=
  (t.w_fast S).add (t.now.fast_aw (t.c_fast S))

theorem contactW : Contact P j p τ := t.m.contact t.now.wave.toMildBoard
theorem contactC : Contact P j p κ := t.m.contact t.now.constraint

theorem prepared (i) : Faint P (c.waves j i) := (t.qs.prepared i (j i)).faint

theorem one_faint (S) : Faint P (one (c.waves j) S) := by
  refine Faint.sum fun i _ => ?_
  by_cases e : S = {i}
  · simp only [ite_eq_left e]
    exact t.prepared i
  · simp only [ite_eq_right e]
    exact .zero

/-- Inductive claim on singles and pairs. -/
def Low (_ : Test b γ P base h c Δ Z z j v y p) (S : Slot) : Prop :=
  Twin P (state D₀ h.scene h.u v S) (feed jetW (p S)) ∧
  Twin P (feed jetC (v S)) (feed jetC (p S)) ∧
  ‖y S‖ ≺₀[poly] 1

/-- Approximate a source starting from lower-slot information. -/
theorem step_source (hne : S.Nonempty) (hs : S.card ≤ 3)
    (ih : ∀ A, A.Nonempty → A ⊂ S → t.Low A) :
    Tiny P (interaction τ p S + src D₀ h.scene h.u v S) ∧ Faint P (cSrc D₀ h.scene h.u v S) := by
  have dc : Tiny P (-cSrc D₀ h.scene h.u v S - interaction κ p S) := by
    simp only [← forceC, boardC, ← force_feed]
    exact (t.now.tameC.twin S (fun A ha hsub => (ih A ha hsub).2.1)).tiny
  have dw := (t.now.tameW.twin S (fun A ha hsub => (ih A ha hsub).1)).tiny
  simp only [forceW, force_feed] at dw
  have fc : Faint P (cSrc D₀ h.scene h.u v S) :=
    ((faint_of t.hp dc (faint_small t.contactC hne hs)).neg).congr (.of_forall (neg_neg ..))
  have tw : Tiny P (interaction τ p S + wSrc D₀ h.scene h.u v S) := by
    have := dw.symm
    simp only [sub_neg_eq_add] at this
    exact this
  exact ⟨(tw.add (t.now.tiny_aw fc)).congr (.of_forall (add_assoc ..)), fc⟩

theorem model_residual (hne : S.Nonempty) (hs : S.card ≤ 2) :
    Tiny P (δ (p S) - interaction τ p S - incoming γ base (c.waves j) S) := by
  rcases Nat.eq_or_lt_of_le hne.card_pos with e | e
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp e.symm
    simp only [interaction_single, sub_zero, incoming, one_single]
    exact (t.now.tiny_diff (t.m.faint _)).trans
      ((t.m.single i).trans (t.before.tiny_diff (t.prepared i)).symm)
  simp only [incoming, one_zero _ e, sub_zero]
  exact (t.now.tiny_diff (t.m.faint _)).trans (t.m.pair S (by omega))

omit t [Zoom] in
theorem bump (S) :
    Ev ((fun t x => envW (env D₀ h.scene h.u v S t x)) =
      state D₀ h.scene h.u v S - feed jetW (v S)) := by
  refine .of_forall ?_
  intro i
  funext t x
  exact Prod.ext (sub_zero _).symm (sub_self _).symm

/-- Match exact solutions to the model through pair order. -/
theorem low (S) (hne : S.Nonempty) (hs : S.card ≤ 2) : t.Low S := by
  induction S using Finset.strongInductionOn with | _ S ih =>
  obtain ⟨tw, fc⟩ := t.step_source hne (by omega) fun A ha hsub =>
    ih A hsub ha ((Finset.card_lt_card hsub).le.trans hs)
  have res : Tiny P (δ (p S) + src D₀ h.scene h.u v S - incoming γ base (c.waves j) S) := by
    apply ((t.model_residual hne hs).add tw).congr
    exact .of_forall (by intro i; rw [sub_add_eq_add_sub, ← add_assoc, sub_add_cancel])
  have f := t.m.faint S
  obtain ⟨vt, yt⟩ := t.sound.stability hne f.fast (t.m.safe S)
    (fun _ g => (f.sub (t.one_faint S)).pair g.slack) res
  have et : Tiny P (env D₀ h.scene h.u v S) :=
    (t.now.fb.tiny (faint_of t.hp vt f)).add (t.now.fb.ctiny fc)
  have vj := Twin.jets ⟨t.sound.fast S, f.fast, vt⟩
  have w := vj.map jetW
  refine ⟨⟨t.w_input S, w.right, ?_⟩, vj.map jetC, yt⟩
  exact ((et.map envW).congr (bump S)).trans w.tiny

theorem approx_source (hne : S.Nonempty) (hs : S.card ≤ 3) :
    Tiny P (interaction τ p S + src D₀ h.scene h.u v S) :=
  (t.step_source hne hs fun A ha hsub => t.low A ha
    (by have := Finset.card_lt_card hsub; omega)).1

theorem lower (hne : S.Nonempty) (hs : S.card ≤ 3) : ‖y S‖ ≺₀[poly] 1 := by
  by_cases hh : S.card ≤ 2
  · exact (t.low S hne hh).2.2
  have f : Faint P (src D₀ h.scene h.u v S) := by
    have g := faint_small t.contactW hne hs
    exact (((t.approx_source hne hs).faint t.hp).sub g).congr
      (.of_forall (add_sub_cancel_left ..))
  refine little_pi fun i => ?_
  have e : Ev (y S i = brickPair 0 P (src D₀ h.scene h.u v S) (z i)) :=
    (t.sound.test (S := S) (by omega)).mono fun a => a i
  ugrow [e, f.pair (t.track i).now.slack]

theorem triple_slack [Early] (hs : S.card = 3) : Slack P (interaction τ p S - 𝓛 (v S)) := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have e := t.sound.negligible (by omega) (t.lower hne hs.le)
  have d : Tiny P (interaction τ p S - δ (v S)) :=
    ((t.approx_source hne hs.le).sub e).congr (.of_forall (add_sub_add_right_eq_sub ..))
  exact slack_congr (slack_add (tinySlack d) (t.now.slack_diff (t.sound.fast S)))
    (.of_forall (sub_add_sub_cancel ..))

end Test

/-! ## Scalar identities modulo negligible errors -/

def Close (a b : Hy ℝ) : Prop := a - b ≺₀[poly] 1

namespace Close

variable {a b c d : Hy ℝ}

theorem trans (h : Close a b) (g : Close b c) : Close a c := by
  unfold Close at *
  have : a - b + (b - c) ≺₀[poly] 1 := by ugrow [h, g]
  simpa only [sub_add_sub_cancel] using this

theorem exact_ (e : Ev (a = b)) : Close a b :=
  .inl (e.mono fun h => sub_eq_zero.mpr h)

theorem add (h : Close a b) (g : Close c d) : Close (a + c) (b + d) := by
  unfold Close at *
  simp only [add_sub_add_comm]
  ugrow [h, g]

theorem scale [Early] (h : Close a b) : Close (r * a) (r * b) := by
  unfold Close at *
  simp only [← mul_sub]
  ugrow [Fixed.polynomial, h]

theorem sum {a b : Hy (J → ℝ)} (h : ∀ i, Close (a i) (b i)) :
    Close (∑ i, a i) (∑ i, b i) := by
  unfold Close
  simp only [← Finset.sum_sub_distrib]
  exact little_sum h

end Close

theorem Close.symm {a b : Hy ℝ} (h : Close a b) : Close b a := by
  unfold Close at *
  have : -(a - b) ≺₀[poly] 1 := by ugrow [h]
  simpa only [neg_sub] using this

theorem little_congr {a b : Hy ℝ} (h : a ≺₀[poly] 1) (e : Ev (a = b)) :
    b ≺₀[poly] 1 := by ugrow [h, e]

local notation "br" => brickForm 0 P

theorem weak {u v : Hy (Ground (J → ℝ))} (hu : Faint P u) (hv : Slack P v) :
    br u v ≺₀[poly] 1 :=
  little_congr (hu.pair hv) (pair_eq hu.fast hv.fast)

/-- Pointwise tiny on the other's support suffices. -/
theorem weak_on (hp : P ≲[poly] 1)
    {u v : Hy (Ground (J → ℝ))} (hu : Fast P u) (hv : Fast P v)
    (he : ∀ x : Hy (V 4), Ev (v.uncurry x ≠ 0) → ‖u.uncurry x‖ ≺₀[poly] 1) :
    br u v ≺₀[poly] 1 := by
  have a : Tiny P (fun t x => u t x ⬝ᵥ v t x) := by
    refine .of_fast (hu.bilinear_one hv dot) fun x => ?_
    change ‖u.uncurry x ⬝ᵥ v.uncurry x‖ ≺[poly] 1
    by_cases h : Ev (v.uncurry x ≠ 0)
    · have e : Ev (‖u.uncurry x ⬝ᵥ v.uncurry x‖ ≤
          Fintype.card J * (‖u.uncurry x‖ * ‖v.uncurry x‖)) :=
        .of_forall (dot_bound le_rfl le_rfl)
      ugrow [e, he x h, hv.bound x]
    · have e : Ev (‖u.uncurry x ⬝ᵥ v.uncurry x‖ = 0) := by
        filter_upwards [ev_not.mpr h] with i g
        rw [not_ne_iff.mp g, dotProduct_zero, norm_zero]
      ugrow [e]
  have g : Mild P (fun _ _ => ContinuousLinearMap.id ℝ ℝ) :=
    .const (by ugrow [])
  exact little_congr ((a.faint hp).test g.slack) (pair_eq hu hv)

/-! ## Green's formula at triple order -/

section

variable {l : Hy Op} {u v : Hy U}

theorem fast_run (h : Fast P l) (a : Fast P u) : Fast P (LC.run l u) :=
  h.bilinear_one a.j2 (LC.residL ..)

omit [Zoom] in
theorem end_eq {P : ℝ} {u : U} (g : Function.Periodic u P) : u.pair P = u.pair 0 := by
  refine Prod.ext g.eq (funext fun x => ?_)
  change deriv (fun t => u t x) P = deriv _ _
  conv_lhs => rw [← zero_add P, ← deriv_comp_add_const]
  simp_rw [g _]

theorem green [FluxAPI] (f : Fast P l) (a : Fast P u) (g : Fast P v)
    (pos : Ev (0 < P)) (symm : Ev (∀ t x, (l t x).a.IsSymm)) :
    Ev (br (LC.run (LC.formal l) u) v = br (LC.run l v) u) := by
  filter_upwards [pos, slabClass f, f.space, f.time, symm, slabClass a, a.space, a.time,
    slabClass g, g.space, g.time, pair_eq (fast_run f g) a,
    pair_eq g (fast_run f.formal a)] with i p lf ls lt s uf us ut vf vs vt e r
  have w := FluxAPI.wave p lf (fun t _ => ls t trivial) (fun t _ => s t)
    vf (fun t _ => vs t trivial) uf (fun t _ => us t trivial)
  rw [(FluxAPI.flux_periodic lt).eq, end_eq ut, end_eq vt, sub_self, add_zero, e, r] at w
  exact (brickForm_comm ..).trans w.symm

end

omit [Zoom] in
theorem emit_uncurry (d : Diff2) (u : U) : (emit d u).uncurry = apply2 d u.uncurry := by
  funext x
  change d.uncurry x (u.j2.uncurry x) = d.uncurry x (j2 u.uncurry x)
  rw [Ground.uncurry_j2]

namespace Test

variable (t : Test b γ P base h c Δ Z z j v y p)
include t

theorem outer (i : Fin 4) {x : Hy (V 4)} (hx : Ev ((v (triple i)).uncurry x ≠ 0)) :
    Ev (0.1275 ≤ torRadF (sp x)) := by
  filter_upwards [hx, t.sound.safe (triple i), t.tune.inner] with k g s e
  rw [one_zero _ (by rw [card_triple]; decide), sub_zero] at s
  refine le_of_not_gt fun hh => g (s (x 0) (sp x) ?_)
  rw [e]
  exact lt_trans hh (by norm_num)

variable [Early]

/-- Test an unknown triple solution against the emitter, eliminating
it in favor of the explicit triple source against the adjoint wave. -/
theorem triple_test [FluxAPI] {k : Fin d} {d : Hy Diff2} {q : Hy (Fin 4 → U)}
    (E : Emitter P h (z k) d)
    (Q : BackTest b γ P h c Δ (Z k) j τ p d q) (i : Fin 4) :
    Close (brickPair 0 P (interaction τ p (triple i)) (q i))
      (r * br (emit d (p {i})) (v (triple i))) := by
  have f := (t.contactW.faint (triple i) (by rw [card_triple]; decide) (card_triple i).le).fast
  have a := (Q.faint i).fast
  refine (Close.exact_ (pair_eq f a)).trans ?_
  have g := t.sound.fast (triple i)
  have l := t.now.mild_op.fast
  refine Close.trans (b := br (𝓛 (v (triple i))) (q i)) ?_ ?_
  · refine little_congr (weak (Q.faint i) (t.triple_slack (card_triple i))) (.of_forall ?_)
    intro ix
    rw [brickForm_comm, map_sub, LinearMap.sub_apply]
  let := t.now.clips
  refine (Close.exact_ ((green l a g t.qs.active.pos (.of_forall (symm_op γ h))).mono Eq.symm)).trans ?_
  have ef : Fast P (emit d (p {i})) :=
    E.mild.fast.bilinear_one (t.m.faint _).fast.j2 (.id ..)
  have ef' : Fast P (r • emit d (p {i})) :=
    (ef.const_smul (.refl _)).mono (by ugrow [Fixed.polynomial])
  have small : br (LC.run (LC.formal (op γ h)) (q i) - r • emit d (p {i})) (v (triple i)) ≺₀[poly] 1 := by
    refine weak_on t.hp ((fast_run l.formal a).sub ef') g (fun x hx => ?_)
    have := Q.adjoint i x (t.outer i hx)
    simp only [← emit_uncurry] at this
    exact this
  refine little_congr small (.of_forall ?_)
  intro ix
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]

/-! ## Calculation of the full actor -/

/-- Full source splitting, tested and rescaled. -/
theorem split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Hy (Series E J)} (h : Tame P L) (e : Jet2 G →L[ℝ] E)
    {a : Hy (Slot → Ground E)} (ha : ∀ A, Fast P (a A))
    (lo : ∀ A, A.Nonempty → A.card ≤ 2 → Twin P (a A) (feed e (p A)))
    (hi : ∀ i, Slack P (a (triple i) - feed e (v (triple i))))
    {w : Hy (Ground (J → ℝ))} (hw : Mild P w) :
    Close (r * br (force L a univ) w)
      (r * brickPair 0 P (interaction (board L e) p univ) w +
        ∑ i, r * br (duet (board L e) (p {i}) (v (triple i))) w) := by
  simp only [← Finset.mul_sum, ← mul_add]
  apply Close.scale
  have s := h.full t.hp e p v t.m.faint
    (fun i => t.m.zero _ (by rw [card_triple]; decide)) ha lo hi
  have f : Fast P (interaction (board L e) p univ) := by
    simp only [← force_feed]
    exact h.fast (fun A => (t.m.faint A).fast.j2.map e) univ
  refine little_congr (weak s hw.slack) ?_
  filter_upwards [pair_eq f hw.fast] with k h
  rw [h, map_sub, map_add, map_sum, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply]

theorem before_echo (k : Fin d) :
    ∃ w : Hy (Ground (Fin 4 → ℝ)), Mild P w ∧
      Close (-(r * y univ k))
        (r * brickPair 0 P (interaction τ p univ) (z k) + r * brickPair 0 P (interaction κ p univ) w +
          ∑ i, r * (br (duet τ (p {i}) (v (triple i))) (z k) +
            br (duet κ (p {i}) (v (triple i))) w)) := by
  have hz := (t.track k).now
  obtain ⟨w, hw, e⟩ := t.now.dual hz
  refine ⟨w, hw, ?_⟩
  have sw := t.split t.now.tameW jetW t.w_input
    (fun A ha hs => (t.low A ha hs).1)
    (fun i => slack_congr ((t.env_slack _).map envW) (bump _)) hz
  have sc := t.split t.now.tameC jetC t.c_input
    (fun A ha hs => (t.low A ha hs).2.1)
    (fun i => by simp only [sub_self]; exact Mild.slack .zero) hw
  refine (Close.exact_ ?_).trans ((sw.add sc).trans (Close.exact_ ?_))
  · -- Identify actor with the two tested sources
    filter_upwards [t.sound.test (S := univ) (by simp), pair_eq (t.src_fast univ) hz.fast,
      e _ (t.c_fast univ)] with ix ktest ep ed
    rw [forceW, forceC, map_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
      ktest, ep, src, map_add, LinearMap.add_apply, ed, ← mul_add, ← neg_add, mul_neg]
  · refine .of_forall ?_
    intro ix
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    simp only [← mul_add]

variable [FluxAPI]

/-- The fourth actor is the echo answer less contact terms. -/
theorem after_echo (k : Fin d) :
    ∃ (w : Hy (Ground (Fin 4 → ℝ))) (d : Hy Diff2) (q : Hy (Fin 4 → U)),
      Mild P w ∧ BackTest b γ P h c Δ (Z k) j τ p d q ∧
      Close (-(r * y univ k))
        (r * brickPair 0 P (interaction τ p univ) (z k) + r * brickPair 0 P (interaction κ p univ) w -
          tested P τ p q) := by
  obtain ⟨w, hw, s⟩ := t.before_echo k
  obtain ⟨d, E, f⟩ := Actor.emitter t.now.wave t.now.constraint t.now.low (t.track k).now hw
  obtain ⟨q, Q⟩ := t.m.echo (t.track k) E
  refine ⟨w, d, q, hw, Q, s.trans ?_⟩
  simp only [tested, sub_neg_eq_add]
  refine (Close.exact_ (.of_forall rfl)).add (.sum fun i => ?_)
  exact ((t.triple_test E Q i).trans (.exact_ ((f (t.m.faint _).fast (t.sound.fast _)).mono
    fun g => congrArg (r * ·) g))).symm

section
omit [FluxAPI] t
variable {x a b e g : Hy ℝ}

theorem off_bound (s : Close (-(r * x)) (a + b - e)) (ha : Ev (a = 0)) (hb : Ev (b = 0))
    (he : e ≺₀[poly] 1) : x ≺₀[poly] 1 := by
  unfold Close at s
  ugrow [s, ha, hb, he, Fixed.polynomial]

theorem diag_bound (s : Close (-(r * x)) (a + b - e)) (ha : a ≲[subp] r ^ (0.2 : ℝ))
    (hb : b ≲[subp] r ^ (0.2 : ℝ)) (he : e - g ≲[subp] r ^ (0.2 : ℝ)) :
    r * x - g ≲[subp] r ^ (0.2 : ℝ) := by
  unfold Close at s
  have eq : Ev (r * x - g = (e - g) - (a + b) - (-(r * x) - (a + b - e))) :=
    .of_forall (by intro; abel)
  ugrow [eq, s, ha, hb, he, subp_poly, Fixed.tick]

end

omit t [FluxAPI] [Zoom.Early] in
theorem zero_pair {u : Hy (Ground (J → ℝ))} (w : Hy (Ground (J → ℝ))) (e : Ev (u = 0)) :
    Ev (r * brickPair 0 P u w = 0) := by
  filter_upwards [e] with i h
  simp [h, brickPair, Ground.uncurry]

theorem reading : Reading b c Δ Z j y where
  lower {S} hne hs := by
    refine t.lower hne ?_
    have e : S.card < 4 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hs⟩)
    omega
  off h := little_pi fun k => by
    obtain ⟨_, _, _, _, Q, s⟩ := t.after_echo k
    exact off_bound s (zero_pair _ (t.contactW.off h)) (zero_pair _ (t.contactC.off h)) (Q.off h)
  diag a h k := by
    obtain ⟨_, _, _, hw, Q, s⟩ := t.after_echo k
    exact diag_bound s (t.contactW.full (t.track k).now) (t.contactC.full hw) (Q.diag a h)

end Test

omit [Zoom] in
public theorem makeAPI [Reduced.RateAPI] [Reduced.ReducedAPI]
    [ClipAPI] [SymbolAPI] [FluxAPI] :
    Cross.API where
  residual qs pt fr := (facts pt).residual qs fr
  gain hs := hs.gain
  compute := by
    intro _ _ n d b γ P c base h Δ Z z j v y qs tune tr sound
    have g := facts tune.now
    obtain ⟨p, m⟩ := makeModel j qs tune g.wave
    have hp : P ≲[poly] 1 := by ugrow [qs.active.time, mac_subp, subp_poly]
    exact Test.reading ⟨qs, tune, tr, sound, m, facts tune.before, g, hp⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Cross.Actor.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Actor
