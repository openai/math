module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Park.Goal
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Park

open Stabilization

/-!
# Realizing signed wires on scalar ports

Assemble scalar plants and prove openness of the prediction test.
`Planned.done`: if we have an ideal signed wire design with relay
templates (`Slate`) and appropriate endpoint clearances, successful
on full-power tests, the design goal follows for this period.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Stabilization.Branching

open Filter Set
open SmoothBranching.Stab Stabilization.Branching.Stab Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control.Design SmoothBranching.Stab.Pole
open scoped Topology

variable {n : ℕ}

/-!
## Point plants: equations and openness

The topology assertions take place with a fixed finite layout, with
fixed designation of some indices for probes. The only controls on
the *size* of plant coefficients are local at parameters relevant to
our limits. In particular, two successive diagonal rescalings later
handle the divergences near contact.

Work directly with open success (`Wins`). We track it from a singular
model by finite-dimensional compactness only. In particular this
formulation does not require holomorphic twists/tame estimates here,
or constructing families of inverses.
-/

section

variable [Rig]

/-- Transfer table for send/read pairs. `row i` acts on *initial*
state (`carry` of current state). -/
structure Plant (I : Type) (n : ℕ) where
  column : I → State
  row : I → State →L[ℂ] ℂ
  thru : I → I → ℂ
  g : I → ℂ
  read : Passive n → ℝ
  send : Passive n → ℝ

variable {I : Type} [Fintype I]

def Plant.signal (a : Plant I n) (P : ℕ) (t : Trial n)
    (s : State) (u : I → ℂ) (i : I) :=
  a.row i (carry P t.2 s) + ∑ j, a.thru j i * u j

structure Plugs (probe : Passive n → I) (P : ℕ) (b : Bool) (t : Trial n)
    (a : Plant I n) (s : State) (u : I → ℂ) (x y : Ports n) : Prop where
  state : s = carry P t.2 s + ∑ i, u i • a.column i
  feed (i) : i ∉ range probe → u i = a.g i * a.signal P t s u i
  passive (p) : u (probe p) = a.send p * emit x y p
  observe : Observe b x y (fun p => a.read p * a.signal P t s u (probe p))

def Wins (probe : Passive n → I) (P : ℕ) (η : ℝ) (b : Bool) (t : Trial n)
    (a : Plant I n) :=
  ∀ s u x y, Plugs probe P b t a s u x y →
    (s = 0 ∧ u = 0 ∧ x = 0 ∧ y = 0) ∨ Goal P η b t x y

variable {probe : Passive n → I} {P : ℕ} {η : ℝ} {b : Bool} {t : Trial n}
    {a : Plant I n} {s : State} {u : I → ℂ} {x y : Ports n}

/-! ### Unit test -/

section
variable {c : ℂ}

omit [Rig] in
lemma emit_smul (p : Passive n) :
    emit (c • x) (c • y) p = c * emit x y p := by
  rcases p with (_|_|_)
  · exact (mul_zero _).symm
  · rfl
  · rfl

lemma Plant.signal_smul (i : I) :
    a.signal P t (c • s) (c • u) i = c * a.signal P t s u i := by
  simp only [signal, map_smul, smul_eq_mul, Pi.smul_apply,
    mul_add, mul_left_comm _ c, Finset.mul_sum]

lemma Plugs.smul (h : Plugs probe P b t a s u x y) (c : ℂ) :
    Plugs probe P b t a (c • s) (c • u) (c • x) (c • y) where
  state := by
    simpa only [map_smul, smul_add, Finset.smul_sum, Pi.smul_apply, smul_assoc]
      using congrArg (c • ·) h.state
  feed i hi := by
    rw [Pi.smul_apply, smul_eq_mul, h.feed i hi, Plant.signal_smul, mul_left_comm]
  passive p := by
    rw [Pi.smul_apply, smul_eq_mul, h.passive, emit_smul, mul_left_comm]
  observe := by
    have e (p) : (a.read p : ℂ) * a.signal P t (c • s) (c • u) (probe p)
        = c * (a.read p * a.signal P t s u (probe p)) := by
      rw [Plant.signal_smul, mul_left_comm]
    exact {
      unbordered := fun f => by
        obtain ⟨hx,hy⟩ := h.observe.unbordered f
        rw [hx, smul_zero, Prod.smul_fst, hy, smul_zero]
        exact ⟨rfl, rfl⟩
      sensors := fun f i => (e _).trans (congrArg (c * ·) (h.observe.sensors f i))
      windows := fun p => (e _).trans (congrArg (c * ·) (h.observe.windows p))
    }

lemma Goal.of_smul (hc : c ≠ 0) (h : Goal P η b t (c • x) (c • y)) : Goal P η b t x y := by
  refine ⟨h.1, (mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hc)).mp ?_⟩
  simpa only [prediction_smul, ← smul_sub, norm_smul, mul_left_comm η] using h.2

private lemma wins_iff : Wins probe P η b t a ↔
    ∀ w : State × (I → ℂ) × Ports n × Ports n, w ∈ Metric.sphere 0 1 →
      Plugs probe P b t a w.1 w.2.1 w.2.2.1 w.2.2.2 → Goal P η b t w.2.2.1 w.2.2.2 := by
  constructor
  · rintro h ⟨s,u,x,y⟩ hm hp
    rcases h _ _ _ _ hp with ⟨rfl,rfl,rfl,rfl⟩ | goal
    · exact (zero_ne_one ((dist_self _).symm.trans hm)).elim
    · exact goal
  · intro h s u x y hp
    by_cases e : (s,u,x,y) = 0
    · exact .inl ⟨congrArg Prod.fst e, congrArg (·.2.1) e, congrArg (·.2.2.1) e, congrArg (·.2.2.2) e⟩
    let c : ℂ := (‖(s,u,x,y)‖ : ℂ)⁻¹
    have ne := norm_ne_zero_iff.mpr e
    have he : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr ne)
    refine .inr (Goal.of_smul he (h (c • (s,u,x,y)) ?_ (hp.smul c)))
    rw [Metric.mem_sphere, dist_zero_right, norm_smul]
    simpa only [c, norm_inv, Complex.norm_real, norm_norm] using inv_mul_cancel₀ ne

end

/-! ### Opening theorem -/

section

variable {Z : Type*} [TopologicalSpace Z] {z : Z} {test : Z → Trial n}
    {A : Z → Plant I n}

/-- Coefficient continuity sufficient for persistence. -/
structure RegularAt (A : Z → Plant I n) (z : Z) : Prop where
  column (i) : ContinuousAt (fun v => (A v).column i) z
  row (i s) : ContinuousAt (fun p : Z × State => (A p.1).row i p.2) (z,s)
  thru (j i) : ContinuousAt (fun v => (A v).thru j i) z
  g (i) : ContinuousAt (fun v => (A v).g i) z
  read (p) : ContinuousAt (fun v => (A v).read p) z
  send (p) : ContinuousAt (fun v => (A v).send p) z

omit [Rig] in
private lemma emit_ct {x y : Z → Ports n} (hx : ContinuousAt x z) (hy : ContinuousAt y z)
    (p : Passive n) : ContinuousAt (fun v => emit (x v) (y v) p) z := by
  rcases p with _ | (i | p)
  · exact continuousAt_const
  · exact continuousAt_pi.mp hy.fst i
  · exact continuousAt_pi.mp hx.snd p

theorem wins_near (win : Wins probe P η b (test z) (A z))
    (ne : b = true → (test z).2 ≠ 0) (ht : ContinuousAt test z) (h : RegularAt A z) :
    ∀ᶠ v in 𝓝 z, Wins probe P η b (test v) (A v) := by
  simp only [wins_iff] at win ⊢
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro w hw
  have c := continuous_fst.tendsto (z,w)
  have cx := continuous_snd.snd.snd.fst.tendsto (z,w)
  have cy := continuous_snd.snd.snd.snd.tendsto (z,w)
  by_cases hp : Plugs probe P b (test z) (A z) w.1 w.2.1 w.2.2.1 w.2.2.2
  · obtain ⟨hb,gap⟩ := win _ hw hp
    have lhs := (cy.sub (prediction_at (P := P) (z := (z,w)) (f := fun a => test a.1)
      (ht.tendsto.comp c) cx (ne hb)).tendsto).norm
    exact (lhs.eventually_lt (tendsto_const_nhds.mul cx.norm) gap).mono fun _ lt _ => ⟨hb,lt⟩
  apply (not_frequently.mp ?_).mono (fun _ hfail hplugs => (hfail hplugs).elim)
  intro hf
  apply hp
  have cs := continuous_snd.fst.tendsto (z,w)
  have cu := tendsto_pi_nhds.mp (continuous_snd.snd.fst.tendsto (z,w))
  have cc := (ht.snd.tendsto.comp c).smul (((act P).continuous.tendsto _).comp cs)
  have csig (i) := ((h.row i _).tendsto.comp (c.prodMk_nhds cc)).add <|
    tendsto_finsetSum Finset.univ fun j _ => ((h.thru j i).tendsto.comp c).mul (cu j)
  have cpass (p) := ((h.read p).tendsto.comp c).ofReal.mul (csig (probe p))
  exact {
    state := tendsto_nhds_unique_of_frequently_eq cs (cc.add (tendsto_finsetSum _ fun i _ =>
      (cu i).smul ((h.column i).tendsto.comp c))) (hf.mono fun _ p => p.state)
    feed := fun i hi => tendsto_nhds_unique_of_frequently_eq (cu i)
      (((h.g i).tendsto.comp c).mul (csig i)) (hf.mono fun _ p => p.feed i hi)
    passive := fun k => tendsto_nhds_unique_of_frequently_eq (cu _)
      (((h.send k).tendsto.comp c).ofReal.mul (emit_ct cx cy k).tendsto)
      (hf.mono fun _ p => p.passive k)
    observe := {
      unbordered := fun f => ⟨
        tendsto_nhds_unique_of_frequently_eq cx tendsto_const_nhds
          (hf.mono fun _ p => (p.observe.unbordered f).1),
        tendsto_nhds_unique_of_frequently_eq cy.fst_nhds tendsto_const_nhds
          (hf.mono fun _ p => (p.observe.unbordered f).2)⟩
      sensors := fun f i => tendsto_nhds_unique_of_frequently_eq (cpass _)
        (tendsto_pi_nhds.mp cx.fst_nhds i) (hf.mono fun _ p => p.observe.sensors f i)
      windows := fun k => tendsto_nhds_unique_of_frequently_eq (cpass _)
        (tendsto_pi_nhds.mp cy.snd_nhds k) (hf.mono fun _ p => p.observe.windows k)
    }
  }

end

/-! ### Diagonal rescaling -/

/-- One unit of sending in `model` corresponds to `σ` in
`raw`; one unit of reading in `raw` corresponds to `ρ` in
`model`. The probe scores are adjusted so all predictions and
borders agree. -/
structure Scales (probe : Passive n → I) (model raw : Plant I n)
    (σ ρ : I → ℝ) : Prop where
  nonzero (i) : σ i ≠ 0
  column (i) : model.column i = (σ i : ℂ) • raw.column i
  row (i) : model.row i = (ρ i : ℂ) • raw.row i
  thru (j i) : model.thru j i = σ j * ρ i * raw.thru j i
  g (i) : raw.g i = σ i * ρ i * model.g i
  read (p) : raw.read p = ρ (probe p) * model.read p
  send (p) : raw.send p = σ (probe p) * model.send p

omit [Rig] in
lemma Observe.copy {r r' : Passive n → ℂ} (h : Observe b x y r) (e : ∀ p, r' p = r p) :
    Observe b x y r' := (funext e).symm ▸ h

theorem Wins.of_scales (win : Wins probe P η b t a) {a' : Plant I n} {σ ρ}
    (h : Scales probe a a' σ ρ) : Wins probe P η b t a' := by
  intro s u x y sol
  have nes (i) : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.nonzero i)
  let v (i) : ℂ := u i / σ i
  have weight (i) : σ i * v i = u i := mul_div_cancel₀ _ (nes i)
  have recv (i) : a.signal P t s v i = ρ i * a'.signal P t s u i := by
    rw [Plant.signal, Plant.signal, h.row, mul_add, Finset.mul_sum]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [h.thru, ← weight]
    ac_rfl
  refine (win s v x y ?_).imp_left (fun ⟨es,ev,ex,ey⟩ => ⟨es,
    funext fun i => by rw [← weight, ev, Pi.zero_apply, mul_zero], ex, ey⟩)
  refine {
    state := sol.state.trans ?_
    feed := fun i hi => mul_left_cancel₀ (nes i) ?_
    passive := fun p => mul_left_cancel₀ (nes (probe p)) ?_
    observe := ?_
  }
  · refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [h.column, smul_comm, smul_smul, weight]
  · rw [weight, sol.feed i hi, h.g, recv]; ac_rfl
  · rw [weight, sol.passive, h.send, Complex.ofReal_mul, mul_assoc]
  · refine sol.observe.copy ?_
    intro p
    rw [recv, h.read, Complex.ofReal_mul]
    ac_rfl

end

/-!
## Wires on the rig

At a single wire index, the sending and receiving ends needn't
be at the same node. Mixed sky derivatives always tested at the two
ends, in the orientation supplied by the rig (shrinking chamber).
This abstraction applies just as well to probe wires: read at one
end, send at the other.

The physical configuration at the end of design will have **same**
nodes for both roles.
-/

section

variable {I : Type}

/-- Shared bounds for levels and probe scores at a knob setting.
Working internally, `I` can include the passive indices, in which case
the intensity and base at such indices are immaterial. -/
structure Knurl.Neat (k : Knurl I n) : Prop where
  intensity_le (i) : ‖k.intensity i‖ ≤ 1/6
  read_ne (p) : k.readScale p ≠ 0
  send_ne (p) : k.sendScale p ≠ 0

theorem Knurl.continuous_gain (k : Knurl I n) (i : I) :
    Continuous fun p => k.gain p i :=
  ((k.intensity i).continuous.pow 4).mul continuous_const

variable [Rig]

/-- Point plant on rig wires. `l` reads, `r` sends.
Disturbances `w` can be set at all indices (passive ones ignored). -/
def line (P : ℕ) (l r : I → Node) (k : Knurl I n) (t : Trial n) (w : I → ℂ) :
    Plant I n where
  column i := post (r i)
  row i := hear (l i)
  thru j i := pass P t.2 (r j) (l i)
  g i := w i * k.gain t.1 i
  read := k.readScale
  send := k.sendScale

variable {P : ℕ}

section Continuity

open Stabilization.Branching.Stab.Port.Control.Design.Rig

variable [OK] [Node.Theory] {Z : Type*} [TopologicalSpace Z] {z : Z} {l r : Z → I → Node}

lemma ct_pass (pos : 0 < P) {q : Z → ℂ} {a b : Z → Node}
    (ha : Admitted shell O (a z)) (hb : Admitted shell O (b z))
    (later : Later shell O P (a z).ray (b z).ray)
    (quiet : Quiet shell O (a z).ray (b z).ray ∨ ∀ v, b v = a v)
    (hq : Disk P (q z)) (cq : ContinuousAt q z) (ca : ContinuousAt a z) (cb : ContinuousAt b z) :
    ContinuousAt (fun v => pass P (q v) (a v) (b v)) z := by
  have c : ContinuousAt (fun v => direct (a v) (b v)) z := by
    rcases quiet with h|e
    · simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        (cd_direct ha hb h).continuousAt.comp_of_eq (ca.prodMk cb) rfl
    · simp_rw [e, direct_zero le_rfl]
      exact continuousAt_const
  simpa only [Function.comp_def, pass, ContinuousAt] using c.ofReal.add
    ((cd_ringBack pos ha hb later (hq.wide pos)).continuousAt.comp_of_eq
      (cq.prodMk (ca.prodMk cb)) rfl)

lemma ct_hear {a : Z → Node} (ha : Admitted shell O (a z)) (ca : ContinuousAt a z) (s : State) :
    ContinuousAt (fun p : Z × State => hear (a p.1) p.2) (z,s) := by
  have c : ContinuousAt (fun p : Z × State => (a p.1, p.2)) (z,s) :=
    (ca.comp continuousAt_fst).prodMk continuousAt_snd
  simpa only [Function.comp_def] using (cd_hear ha s).continuousAt.comp_of_eq c rfl

lemma regular_line {t : Z → Trial n} {w : Z → I → ℂ} (k : Knurl I n) (pos : 0 < P)
    (hq : Disk P (t z).2)
    (ml : ∀ i, Admitted shell O (l z i)) (mr : ∀ j, Admitted shell O (r z j))
    (later : ∀ j i, Later shell O P (r z j).ray (l z i).ray)
    (quiet : ∀ j i, Quiet shell O (r z j).ray (l z i).ray ∨ ∀ v, l v i = r v j)
    (ct : ContinuousAt t z) (cl : ∀ i, ContinuousAt (fun v => l v i) z)
    (cr : ∀ j, ContinuousAt (fun v => r v j) z) (cw : ContinuousAt w z) :
    RegularAt (fun v => line P (l v) (r v) k (t v) (w v)) z where
  column i := by
    simpa only [line, Function.comp_def] using
      (cd_post (mr i)).continuousAt.comp_of_eq (cr i) rfl
  row i := by simpa only [line] using ct_hear (a := fun v => l v i) (ml i) (cl i)
  thru j i := by
    simpa only [line] using
      ct_pass (a := fun v => r v j) (b := fun v => l v i) (q := fun v => (t v).2)
        pos (mr j) (ml i) (later j i) (quiet j i) hq ct.snd (cr j) (cl i)
  g i := by
    simpa only [line, Function.comp_def, ContinuousAt] using
      (continuousAt_pi.mp cw i).tendsto.mul
        ((k.continuous_gain i).continuousAt.comp ct.fst).ofReal
  read _ := continuousAt_const
  send _ := continuousAt_const

end Continuity

end

/-!
## Finishing from an inner design

Here we are already diagonal (same send and receive nodes), with
sign constraint, mildness, and disturbance radius. A compactness
step admits both outer tests and variations of all nodes, then we
renumber once.
-/

section

open Stabilization.Branching.Stab.Port.Control.Design.Rig

variable [Rig] {I : Type} [Fintype I] {P : ℕ}

structure Fortified (probe : Passive n → I) (P : ℕ) (η : ℝ)
    (z : I → Node) (k : Knurl I n) (ε : ℝ) : Prop where
  pos : 0 < P
  margin : 0 < ε
  le : ε ≤ 1
  injective : Function.Injective probe
  neat : k.Neat
  sign (i) : k.base i ≤ 0
  ready : GroupReady shell O P z
  mild (i) : ∀ᶠ a in 𝓝 (z i), Mild ε a (k.base i)
  inner {b} {t : Trial n} : t ∈ Inner P b → ∀ w ∈ Metric.closedBall (1 : I → ℂ) ε,
    Wins probe P η b t (line P z z k t w)

variable {probe : Passive n → I} {η ε : ℝ} {z : I → Node} {k : Knurl I n}

/-- Triangularity enters here. -/
lemma outer_zero [OK] {t : Trial n} (hz : t.2 = 0) (w : I → ℂ) :
    Wins probe P η false t (line P z z k t w) := by
  classical
  intro s u x y h
  obtain ⟨hx,hy⟩ := h.observe.unbordered rfl
  let d (i : I) := if i ∈ range probe then 0 else (line P z z k t w).g i
  have cz : carry P t.2 s = 0 := by rw [hz, carry_apply, zero_smul]
  have zu : u = 0 := by
    refine safe_zero (P := P) (a := z) d u ?_
    intro i
    by_cases hi : i ∈ range probe
    · rw [show d i = 0 from ite_eq_left hi, zero_mul]
      obtain ⟨p,rfl⟩ := hi
      have e : emit x y p = 0 := by
        rcases p with _ | (i|p)
        · rfl
        · exact congrFun hy i
        · rw [hx]; rfl
      rw [h.passive, e, mul_zero]
    · rw [show d i = (line P z z k t w).g i from ite_eq_right hi]
      simpa only [Plant.signal, line, readout, hz, carry_apply, zero_smul] using h.feed i hi
  refine .inl ⟨?_,zu,hx,Prod.ext hy (funext fun p => ?_)⟩
  · simpa [cz, zu] using h.state
  · simpa [Plant.signal, cz, zu] using (h.observe.windows p).symm

lemma Fortified.reach [OK] [Node.Theory] (h : Fortified probe P η z k ε) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ᶠ z' in 𝓝 z,
      ∀ b t, t ∈ Tests P r b → ∀ w ∈ Metric.closedBall (1 : I → ℂ) ε,
        Wins probe P η b t (line P z' z' k t w) := by
  let ball := Metric.closedBall (1 : I → ℂ) ε
  let cut (s : ℝ) (t : Trial n) := t.1.1 = 1 ∨ ‖t.2‖ ≤ s
  have near : ∀ᶠ p : ℝ × (I → Node) in 𝓝 (0,z), ∀ b,
      ∀ u ∈ Box P b ×ˢ ball, cut p.1 u.1 →
        Wins probe P η b u.1 (line P p.2 p.2 k u.1 u.2) := by
    apply eventually_all.mpr
    intro b
    apply (compact_box.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
    rintro ⟨t,w⟩ ⟨ht,hw⟩
    have ne (hb : b = true) : t.2 ≠ 0 := by subst b; exact reciprocal_ne ht
    by_cases hc : cut 0 t
    · have win : Wins probe P η b t (line P z z k t w) := by
        rcases hc with hc | hc
        · exact h.inner ⟨ht,hc⟩ w hw
        · have e : t.2 = 0 := norm_le_zero_iff.mp hc
          cases b
          · exact outer_zero e w
          · exact (ne rfl e).elim
      suffices ∀ᶠ v in 𝓝 (((0 : ℝ),z),(t,w)),
          Wins probe P η b v.2.1 (line P v.1.2 v.1.2 k v.2.1 v.2.2) from
        this.mono fun _ hv _ => hv
      refine wins_near win ne continuousAt_snd.fst ?_
      refine regular_line _ h.pos ht.1.2 (fun i => (h.ready.ready i).toAdmitted)
        (fun i => (h.ready.ready i).toAdmitted) h.ready.later ?_
        continuousAt_snd.fst (fun _ => ?_) (fun _ => ?_) continuousAt_snd.snd
      · intro i j
        rcases eq_or_ne i j with rfl | e
        · exact .inr fun _ => rfl
        · exact .inl (h.ready.quiet e)
      all_goals exact ((continuous_apply _).comp continuous_fst.snd).continuousAt
    · have closed : IsClosed {p : (ℝ × (I → Node)) × Trial n × (I → ℂ) | cut p.1.1 p.2.1} :=
        (isClosed_eq continuous_snd.fst.fst.fst continuous_const).union
          (isClosed_le continuous_snd.fst.snd.norm continuous_fst.fst)
      exact (closed.isOpen_compl.eventually_mem hc).mono fun _ hv he => (hv he).elim
  rw [nhds_prod_eq] at near
  have sel := (tendsto_inv_atTop_zero (𝕜 := ℝ))
  obtain ⟨V,hV,W,hW,go⟩ := Filter.mem_prod_iff.mp near
  obtain ⟨r,hr,hir⟩ := ((eventually_ge_atTop (1 : ℝ)).and (sel hV)).exists
  exact ⟨r,hr,mem_of_superset hW fun z' hz' b t ht w hw =>
    go (a := (r⁻¹,z')) ⟨hir,hz'⟩ b (t,w) ⟨ht.1,hw⟩ ht.2⟩

def Done (n P : ℕ) (η : ℝ) :=
  ∃ (m : ℕ) (a : Fin m ⊕ Passive n → Node), ∃ k r ε,
    ∀ᶠ z in 𝓝 a, Works P z k r ε η

theorem Fortified.done [OK] [Node.Theory] (h : Fortified probe P η z k ε) : Done n P η := by
  classical
  have split : ∃ (m : ℕ) (e : I ≃ Fin m ⊕ Passive n), ∀ p, e (probe p) = .inr p := by
    let d := Equiv.sumCompl (· ∈ range probe)
    let c := Equiv.sumCongr (Equiv.ofInjective probe h.injective)
      (Fintype.equivFin {i // i ∉ range probe}).symm
    refine ⟨_,((Equiv.sumComm ..).trans (c.trans d)).symm, ?_⟩
    intro p
    exact (Equiv.symm_apply_eq ..).mpr rfl
  obtain ⟨m,e,pe⟩ := split
  let k' : Knurl (Fin m) n :=
    ⟨fun j => k.base (e.symm (.inl j)), fun j => k.intensity (e.symm (.inl j)),
      k.readScale, k.sendScale⟩
  have tend : Tendsto (fun a => a ∘ e) (𝓝 (z ∘ e.symm)) (𝓝 z) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa [Function.comp_def] using (continuous_apply (e i)).tendsto (z ∘ e.symm)
  obtain ⟨r,hr,reach⟩ := h.reach
  refine ⟨m,z ∘ e.symm,k',r,ε, ?_⟩
  have small : ∀ᶠ a in 𝓝 (z ∘ e.symm), ∀ j : Fin m, Mild ε (a (.inl j)) (k'.base j) :=
    eventually_all.mpr fun j => ((continuous_apply (.inl j)).tendsto (z ∘ e.symm)).eventually
      (h.mild (e.symm (.inl j)))
  have rz : GroupReady shell O P (z ∘ e.symm) :=
    ⟨fun _ => h.ready.ready _, fun _ _ => h.ready.later _ _,
      fun ne => h.ready.quiet (e.symm.injective.ne ne)⟩
  filter_upwards [tend.eventually reach, OK.dance.group_nhds rz, small] with a reach ready mild
  refine ⟨h.pos,hr,h.margin,h.le,ready,fun _ => h.sign _, fun _ => h.neat.intensity_le _,
    h.neat.read_ne,h.neat.send_ne,mild, ?_⟩
  intro b t ht w hw s u x y sol
  let v := Sum.elim w (fun _ => (1:ℂ)) ∘ e
  have hv : v ∈ Metric.closedBall (1 : I → ℂ) ε := by
    apply (dist_pi_le_iff h.margin.le).mpr
    intro i
    rw [dist_eq_norm]
    simp only [v, Function.comp_apply, Pi.one_apply]
    rcases e i with j | p
    · exact hw j
    · simpa using h.margin.le
  refine (reach b t ht v hv s (u ∘ e) x y ?_).imp_left (fun ⟨es,eu,ex,ey⟩ =>
    ⟨es,funext fun j => by simpa using congrFun eu (e.symm j), ex, ey⟩)
  let pl := line P (a ∘ e) (a ∘ e) k t v
  have transfer (i : I) :
      pl.signal P t s (u ∘ e) i = level P t.2 a s u (e i) :=
    congrArg (_ + ·) (e.sum_comp (fun j => pass P t.2 (a j) (a (e i)) * u j))
  change Plugs _ _ _ _ pl _ _ _ _
  refine ⟨?_, ?_, ?_, sol.observe.copy ?_⟩
  · apply sub_eq_iff_eq_add'.mp
    exact (sub_eq_zero.mp sol.state).trans (e.sum_comp (fun j => u j • post (a j))).symm
  · intro i hi
    rw [transfer]
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    rcases j with j | p
    · simpa only [Function.comp_apply, pl, v, line, Equiv.apply_symm_apply, Sum.elim_inl,
        k', Knurl.gain]
        using sol.active j
    · exact (hi ⟨p, e.injective (by rw [pe, Equiv.apply_symm_apply])⟩).elim
  · intro p
    rw [Function.comp_apply, pe]
    exact sol.passive p
  · intro p
    rw [transfer, pe]
    rfl

end

/-!
## Two-contact relays

A path through three local devices virtualizes one wire of either sign.
This is IV.Hk4 with passive windows, in the small self-bias regime as
in SB's Relay. Here diagonal *unit changes* make both large contact
coefficients equal to one (after separating off all regular terms);
the wire limit can thus be read directly on the equations, without any
division by a possibly-zero gain.

Use the middle stage for passive windows. In such a path the middle is
not an active device; one can listen or send a test there. Its signal
is amplified in from the first stage, and its sends amplified out to
the third — this gives exactly passive access at a virtual wire.
-/

open Stabilization.Branching.Stab.Port.Control.Design.Rig Stabilization.Branching.Stab.Port.Control.Design.Peg

variable [Rig]
variable {I : Type} [Fintype I]

/-- Desired performance with *ideal* wires on the full period. -/
def Carries (probe : Passive n → I) (P : ℕ) (η : ℝ)
    (v : I → Trip) (k : Knurl I n) :=
  ∀ b, ∀ t ∈ Inner P b, Wins probe P η b t
    (line P (fun i => v i A) (fun i => v i C) k t 1)

/-- `Slate` means the ideal wires can be expanded into two-contact
relays, with their reading at A and send at C. In addition to
requirements *within* each triple, we impose separation across
these endpoints, allowing that reading endpoints coincide, likewise
sending endpoints. -/
structure Planned (probe : Passive n → I) (P : ℕ) (η : ℝ)
    (v : I → Trip) (k : Knurl I n) : Prop where
  pos : 0 < P
  injective : Function.Injective probe
  neat : k.Neat
  slate : Slate P v
  apart (j i) : Apart shell O P (v j C).ray (v i A).ray
  carries : Carries probe P η v k

namespace Lens

variable {probe : Passive n → I} {P : ℕ} {η : ℝ} {v : I → Trip} {k : Knurl I n}

lemma near [OK] [Node.Theory] (h : Planned probe P η v k) :
    ∀ᶠ v' in 𝓝 v, Carries probe P η v' k := by
  unfold Carries
  apply eventually_all.mpr
  intro b
  apply compact_inner.eventually_forall_of_forall_eventually
  intro t ht
  refine wins_near (h.carries b t ht) ?_ continuousAt_snd ?_
  · rintro rfl; exact reciprocal_ne ht.1
  refine regular_line _ h.pos ht.1.1.2
    (fun i => ((h.slate.each i).ready A).toAdmitted)
    (fun i => ((h.slate.each i).ready C).toAdmitted)
    (fun j i => (h.apart j i).next) (fun j i => .inl (h.apart j i).here)
    continuousAt_snd ?_ ?_ continuousAt_const
  · exact fun i => ((ct_nodes (i,A)).comp continuous_fst).continuousAt
  · exact fun i => ((ct_nodes (i,C)).comp continuous_fst).continuousAt

def sWeight (d : Knobs I) (i : JackID I) : ℝ :=
  match i.2 with
  | A => d.1
  | B => d.2.2 i.1
  | C => 1

def rWeight (d : Knobs I) (i : JackID I) : ℝ :=
  match i.2 with
  | A => 1
  | B => d.2.1 i.1
  | C => d.1

def probeB (probe : Passive n → I) (p : Passive n) : JackID I := (probe p,B)

/-- The physical knob setting. -/
def dial (probe : Passive n → I) (k : Knurl I n) (d : Knobs I) :
    Knurl (JackID I) n where
  base i := 6^4 * bare k.base d i
  intensity i := (1/6 : ℝ) •
    (match i.2 with
     | B => k.intensity i.1
     | _ => ContinuousLinearMap.fst ..)
  readScale p := rWeight d (probeB probe p) * k.readScale p
  sendScale p := sWeight d (probeB probe p) * k.sendScale p

open Classical in
def unitLink (j i : JackID I) : ℂ := if Designated j i then 1 else 0

/-- Diagonally rescaled lens plant; makes sense through contact,
interpreting `unitLink` instead of the scaled direct transfers. -/
def model (P : ℕ) (v : I → Trip) (k : Knurl I n) (d : Knobs I) (t : Trial n) (w : Bus I) :
    Plant (JackID I) n where
  column i := (sWeight d i : ℂ) • post (allNodes v i)
  row i := (rWeight d i : ℂ) • hear (allNodes v i)
  thru j i := sWeight d j * rWeight d i * incidental P t.2 v j i + unitLink j i
  g i := w i * (match i.2 with | B => ((k.gain t.1 i.1 : ℝ) : ℂ) | _ => 1)
  read := k.readScale
  send := k.sendScale

section Matched

variable {d : Knobs I}

omit [Fintype I] in
lemma weights (h : Matched v d) (i : JackID I) :
    sWeight d i ≠ 0 ∧ rWeight d i ≠ 0 := by
  obtain ⟨e,j⟩ := i
  have hn {x y z : ℝ} (eq : x * y * z = 1) : x ≠ 0 ∧ z ≠ 0 := by
    obtain ⟨h,hz⟩ := mul_ne_zero_iff.mp (eq ▸ one_ne_zero)
    exact ⟨(mul_ne_zero_iff.mp h).1,hz⟩
  cases j
  · exact ⟨(hn (h.ab e)).2, one_ne_zero⟩
  · exact ⟨(hn (h.bc e)).1,(hn (h.ab e)).1⟩
  · exact ⟨one_ne_zero,(hn (h.ab e)).2⟩

omit [Rig] in
lemma norm_power : ‖(ContinuousLinearMap.fst ℝ ℝ (Pole.Mat n))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ =>
    by rw [one_mul]; exact le_max_left ..

omit [Fintype I] in
lemma dial_neat (h : Matched v d) (neat : k.Neat) : (dial probe k d).Neat where
  intensity_le i := by
    rw [dial]
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)]
    refine (mul_le_of_le_one_right (by norm_num) ?_)
    rcases i with ⟨e,_|_|_⟩
    · exact norm_power
    · exact (neat.intensity_le e).trans (by norm_num)
    · exact norm_power
  read_ne p := mul_ne_zero (weights h _).2 (neat.read_ne p)
  send_ne p := mul_ne_zero (weights h _).1 (neat.send_ne p)

omit [Fintype I] in
lemma unit_match (h : Matched v d) (j i : JackID I) :
    unitLink j i = sWeight d j * rWeight d i * (cut v j i : ℂ) := by
  by_cases des : Designated j i
  · rw [unitLink, ite_eq_left des, cut, ite_eq_left des]
    have eq : sWeight d j * rWeight d i * direct (allNodes v j) (allNodes v i) = 1 := by
      obtain ⟨e,j⟩ := j; obtain ⟨f,i⟩ := i
      change e = f ∧ _ at des
      rcases des with ⟨rfl,hpeg⟩
      change (j = A ∧ i = B) ∨ (j = B ∧ i = C) at hpeg
      rcases hpeg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [mul_assoc, mul_comm]
        exact h.ab e
      · rw [mul_right_comm]
        exact h.bc e
    simpa only [Complex.ofReal_mul, Complex.ofReal_one] using congrArg Complex.ofReal eq.symm
  · simp [unitLink, cut, des]

omit [Fintype I] in
lemma scales (h : Matched v d) {t : Trial n} (power : t.1.1 = 1) (w : Bus I) :
    Scales (probeB probe) (model P v k d t w)
      (line P (allNodes v) (allNodes v) (dial probe k d) t w)
      (sWeight d) (rWeight d) where
  nonzero i := (weights h i).1
  column _ := rfl
  row _ := rfl
  read _ := rfl
  send _ := rfl
  thru j i := by
    simp only [model, line, incidental, unit_match h, mul_sub, sub_add_cancel]
  g i := by
    rcases i with ⟨e,_|_|_⟩ <;>
      simp only [model, line, Knurl.gain, dial, smul_apply, smul_eq_mul,
        ContinuousLinearMap.coe_fst', power, sWeight, rWeight, bare] <;>
      push_cast <;> ring

end Matched

section Corner

variable {b : Bool} {t : Trial n} {s : State} {u : Bus I} {x y : Ports n}

lemma signal_A (i : I) :
    (model P v k 0 t 1).signal P t s u (i,A) =
      (line P (fun j => v j A) (fun j => v j C) k t 1).signal P t s (fun j => u (j,C)) i := by
  rw [Plant.signal, sum_pegs]
  · simp [Plant.signal, model, line, sWeight, rWeight, unitLink, Designated,
      incidental, cut, allNodes]
  · simp [model, sWeight, unitLink, Designated]
  · simp [model, sWeight, unitLink, Designated]

lemma signal_link (j i : JackID I) (des : Designated j i) :
    (model P v k 0 t 1).signal P t s u i = u j := by
  have rz : rWeight 0 i = 0 := by
    rcases des.2 with ⟨_,ei⟩|⟨_,ei⟩ <;> simp [rWeight, ei]
  rw [Plant.signal, Finset.sum_eq_single j]
  · simp [model, unitLink, des, rz]
  · intro m _ ne
    have nd : ¬ Designated m i := by
      intro d
      refine ne (Prod.ext (d.1.trans des.1.symm) ?_)
      rcases d.2 with ⟨a,b⟩|⟨a,b⟩ <;> rcases des.2 with ⟨c,p⟩|⟨c,p⟩
        <;> rw [a,c] <;> cases p.symm.trans b
    simp [model, unitLink, nd, rz]
  · simp

lemma corner (win : Wins probe P η b t (line P (fun j => v j A) (fun j => v j C) k t 1)) :
    Wins (probeB probe) P η b t (model P v k 0 t 1) := by
  intro s u x y sol
  let old := line P (fun j => v j A) (fun j => v j C) k t 1
  let c (j : I) := u (j,C)
  have a (i) : u (i,A) = old.signal P t s c i := by
    rw [sol.feed (i,A) (by simp [probeB]), signal_A]
    simp [model, old, c]
  have sb (i) : (model P v k 0 t 1).signal P t s u (i,B) = old.signal P t s c i :=
    (signal_link (i,A) (i,B) ⟨rfl,.inl ⟨rfl,rfl⟩⟩).trans (a i)
  have ec (i) : c i = u (i,B) := by
    unfold c
    rw [sol.feed (i,C) (by simp [probeB]), signal_link (i,B) (i,C) ⟨rfl,.inr ⟨rfl,rfl⟩⟩]
    simp [model]
  have sm : Plugs probe P b t old s c x y := by
    refine ⟨sol.state.trans ?_, ?_, fun p => (ec _).trans (sol.passive p), sol.observe.copy ?_⟩
    · rw [sum_pegs]
      · simp [model, old, line, sWeight, allNodes, c]
      · simp [model, sWeight]
      · simp [model, sWeight]
    · intro i hi
      rw [ec, sol.feed, sb]; rfl
      rintro ⟨p,e⟩
      exact hi ⟨p,congrArg Prod.fst e⟩
    · intro p
      rw [probeB, sb]; rfl
  refine (win _ _ _ _ sm).imp_left ?_
  rintro ⟨es,zero,ex,ey⟩
  refine ⟨es,funext ?_,ex,ey⟩
  rintro ⟨i,_|_|_⟩
  · rw [a,es,zero]; simp [Plant.signal]
  · exact (ec i).symm.trans (congrFun zero i)
  · exact congrFun zero i

end Corner

omit [Rig] [Fintype I] in
lemma cs (i : JackID I) : Continuous (fun d => sWeight d i) := by
  rcases i with ⟨i,_|_|_⟩
  · exact continuous_fst
  · exact (continuous_apply i).comp continuous_snd.snd
  · exact continuous_const

omit [Rig] [Fintype I] in
lemma cr (i : JackID I) : Continuous (fun d => rWeight d i) := by
  rcases i with ⟨i,_|_|_⟩
  · exact continuous_const
  · exact (continuous_apply i).comp continuous_snd.fst
  · exact continuous_fst

variable [OK] [Node.Theory]

omit [Fintype I] in
lemma regular {Z : Type} [TopologicalSpace Z] {z : Z}
    {v : Z → I → Trip} {d : Z → Knobs I} {t : Z → Trial n} {w : Z → Bus I}
    (pos : 0 < P) (ch : Choreo P (v z)) (hq : Disk P (t z).2)
    (cv : Continuous v) (cd : Continuous d) (ct : Continuous t) (cw : Continuous w) :
    RegularAt (fun e => model P (v e) k (d e) (t e) (w e)) z := by
  have cn (i) := (ct_nodes i).comp cv
  have adm (i) := (ch.lineup.ready i).toAdmitted
  refine ⟨?_, ?_, ?_, ?_, fun _ => continuousAt_const, fun _ => continuousAt_const⟩
  · intro i
    simpa only [model, Function.comp_def, ContinuousAt] using
      (((cs i).comp cd).tendsto z).ofReal.smul
        ((cd_post (adm i)).continuousAt.comp_of_eq (cn i).continuousAt rfl).tendsto
  · intro i s
    have ch' := ct_hear (a := fun e => allNodes (v e) i) (adm i) (cn i).continuousAt s
    simpa only [model, Function.comp_def, smul_apply, smul_eq_mul, ContinuousAt] using
      ((((cr i).comp cd).comp continuous_fst).tendsto (z,s)).ofReal.mul ch'.tendsto
  · intro j i
    have ci := Choreo.ct_incidental (a := v) (x := z) (q := fun e => (t e).2)
      ch pos hq cv.continuousAt ct.snd.continuousAt j i
    simpa only [model, Function.comp_def, ContinuousAt] using
      (((((cs j).comp cd).tendsto z).ofReal.mul (((cr i).comp cd).tendsto z).ofReal).mul
        ci.tendsto).add (tendsto_const_nhds (x := unitLink j i))
  · intro i
    unfold model
    refine ((continuous_apply i).comp cw).continuousAt.mul ?_
    rcases i with ⟨i,_|_|_⟩
    · exact continuousAt_const
    · exact ((k.continuous_gain i).comp ct.fst).continuousAt.ofReal
    · exact continuousAt_const

lemma robust (pos : 0 < P) (ch : Choreo P v) (good : Carries probe P η v k) :
    ∀ᶠ p : ((I → Trip) × Knobs I) × Bus I in 𝓝 ((v,0),1), ∀ b, ∀ t ∈ Inner P b,
      Wins (probeB probe) P η b t (model P p.1.1 k p.1.2 t p.2) := by
  apply eventually_all.mpr
  intro b
  apply compact_inner.eventually_forall_of_forall_eventually
  intro t ht
  refine wins_near (corner (good b t ht)) ?_ continuousAt_snd ?_
  · rintro rfl; exact reciprocal_ne ht.1
  exact regular pos ch ht.1.1.2 continuous_fst.fst.fst continuous_fst.fst.snd
    continuous_snd continuous_fst.snd

omit [Node.Theory] in
lemma calm {ε} (he : 0 < ε) (ch : Choreo P v) :
    ∀ᶠ p in 𝓝 (v,0), ∀ i, ∀ᶠ a in 𝓝 (allNodes p.1 i), Mild ε a ((dial probe k p.2).base i) := by
  apply eventually_all.mpr
  intro i
  have m := eventually_eventually_nhds.mpr
    (mild_near (ch.lineup.ready i).toAdmitted he)
  have t : Tendsto (fun d => (dial probe k d).base i) (𝓝 0) (𝓝 0) := by
    simpa only [dial, bare_origin, mul_zero] using (tendsto_const_nhds (x := (6:ℝ)^4)).mul
      ((continuous_pi_iff.mp (continuous_bare k.base) i).tendsto 0)
  have ta := ((ct_nodes i).comp continuous_fst).tendsto (v,(0 : Knobs I))
  filter_upwards [(ta.prodMk_nhds (t.comp (continuous_snd.tendsto (v,0)))).eventually m]
    with p hp
  exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hp

end Lens

open Lens in
theorem Planned.done [OK] [Node.Theory]
    {probe : Passive n → I} {P : ℕ} {η : ℝ} {v : I → Trip} {k : Knurl I n}
    (plan : Planned probe P η v k) : Done n P η := by
  obtain ⟨v₁,ch,good⟩ := (plan.slate.split.and_eventually (near plan)).exists
  obtain ⟨U,hu,V,hv,go⟩ := mem_nhds_prod_iff.mp (robust plan.pos ch good)
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  have he : 0 < min r 1 := lt_min hr one_pos
  have small := calm (probe := probe) (k := k) he ch
  obtain ⟨p, ⟨tune,sign,ready⟩, mild, hp⟩ :=
    ((matched_frequently ch k.base).and_eventually (small.and hu)).exists
  refine Fortified.done (probe := probeB probe) (z := allNodes p.1) (k := dial probe k p.2)
    ⟨plan.pos, he, min_le_right .., ?_, dial_neat tune plan.neat, ?_, ready, mild, ?_⟩
  · exact fun _ _ e => plan.injective (congrArg Prod.fst e)
  · exact fun i => mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sign i)
  · intro b t ht w hw
    have wv := sub (Metric.closedBall_subset_closedBall (min_le_left ..) hw)
    exact (go (a := (p,w)) ⟨hp,wv⟩ b t ht).of_scales (scales tune ht.2 w)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Park
