module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Placement
public import OAI.MathematicalPhysics.NewtonianGravity.Three.GaugeBasic
import OAI.MathematicalPhysics.NewtonianGravity.Three.Form
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.Three.GermFlow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Dynamics of one slot

§CF. Work on ordinary leaves, i.e. at fixed parameters including λ ≠ 0.
On a Hamiltonian path turning interaction off at the input, the slot
output (its box component) is constant. This exact identity is used
only on the physical face.

* `cancel_velocity`: infinitesimal cancellation
* `Rig.transport`: pointwise transport identity
* `Rig.shadows_turn`: analytic shadow of a slot
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF
open Filter Topology Set Two Final CE Symp

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}

-- Allow synthesizing pending instances through nested scalar actions.
set_option maxSynthPendingDepth 3
open scoped FastNormed

theorem steady {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f 0 s) :
    ∀ s ∈ Icc (0 : ℝ) 1, f s = f 0 :=
  constant_of_has_deriv_right_zero
    (fun _ hs => (h _ hs).continuousAt.continuousWithinAt)
    (fun _ hs => (h _ (Ico_subset_Icc_self hs)).hasDerivWithinAt)

section Canon

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Canonical at a point. -/
structure Canon (Ω : Bil X) (σ : Bil Y) (f : X → Y) (x : X) : Prop where
  analytic : AnalyticAt ℝ f x
  preserves : Preserves Ω σ (fderiv ℝ f x)

variable {Ω : Bil X} {σ : Bil Y} {σ' : Bil Z} {f f' : X → Y} {g : Y → Z} {x : X}

theorem Canon.comp (hg : Canon σ σ' g (f x)) (hf : Canon Ω σ f x) :
    Canon Ω σ' (g ∘ f) x :=
  ⟨hg.analytic.comp hf.analytic, by
    rw [fderiv_comp _ hg.analytic.differentiableAt hf.analytic.differentiableAt]
    exact hg.preserves.comp hf.preserves⟩

theorem Canon.congr (hf : Canon Ω σ f x) (e : f =ᶠ[𝓝 x] f') : Canon Ω σ f' x :=
  ⟨hf.analytic.congr e, by rw [← e.fderiv_eq]; exact hf.preserves⟩

theorem Canon.leaf {h : Z × X → Y} {z : Z}
    (ha : AnalyticAt ℝ h (z, x))
    (hp : ∀ v w, σ (fderiv ℝ h (z, x) (0, v)) (fderiv ℝ h (z, x) (0, w)) = Ω v w) :
    Canon Ω σ (fun t => h (z, t)) x := by
  have he := (hasFDerivAt_const z x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  refine ⟨ha.comp (analyticAt_const.prod analyticAt_id), ?_⟩
  change Preserves _ _ (fderiv ℝ (h ∘ fun t => (z, t)) x)
  rw [(ha.differentiableAt.hasFDerivAt.comp x he).fderiv]
  exact (hp :)

end Canon

/-- The cancellation. On `b ↦ (p, N b)` we generate by `H b = c G(p, N b)`;
vary `p` with velocity `-c δ`. -/
private theorem cancel_velocity
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {Ω σ σ' : Bil Y} {N : Y → Y} {F : X × Y → Y} {G : X × Y → ℝ} {H : Y → ℝ}
    {p : ℝ → X} {b : ℝ → Y} {c t : ℝ} {δ : X}
    (hs : IsSymp Ω) (hN : Canon Ω σ N (b t))
    (hF : AnalyticAt ℝ F (p t, N (b t))) (hG : AnalyticAt ℝ G (p t, N (b t)))
    (hf : ∀ v w, σ' (fderiv ℝ F (p t, N (b t)) (0, v)) (fderiv ℝ F (p t, N (b t)) (0, w)) = σ v w)
    (hv : ∀ v, σ' (fderiv ℝ F (p t, N (b t)) (δ, 0)) (fderiv ℝ F (p t, N (b t)) (0, v)) =
      fderiv ℝ G (p t, N (b t)) (0, v))
    (hH : H =ᶠ[𝓝 (b t)] fun y => c * G (p t, N y))
    (hp : HasDerivAt p (-(c • δ)) t)
    (hb : HasDerivAt b (ham (fun _ => Ω) H (b t)) t) :
    HasDerivAt (fun s => F (p s, N (b s))) 0 t := by
  let A := fderiv ℝ F (p t, N (b t))
  let J := fderiv ℝ N (b t)
  let L := A.comp ((0 : Y →L[ℝ] X).prod J)
  let u := ham (fun _ => Ω) H (b t)
  have hL : Preserves Ω σ' L := fun v w => (hf (J v) (J w)).trans (hN.preserves v w)
  have dn := hN.analytic.differentiableAt.hasFDerivAt
  have dh := (hG.differentiableAt.hasFDerivAt.comp (b t)
    ((hasFDerivAt_const (p t) (b t)).prodMk dn)).const_smul c
  have eqn (v : Y) : Ω u v = c * fderiv ℝ G (p t, N (b t)) (0, J v) := by
    have e := dh.congr_of_eventuallyEq hH
    rw [hs.apply_ham_const, e.fderiv]
    rfl
  have k : L u = c • A (δ, 0) := by
    obtain ⟨w, hw⟩ := (hL.isInvertible hs).surjective (c • A (δ, 0))
    rw [← hw]
    refine congrArg L (hs.ext_right (fun v => ?_))
    rw [eqn, ← hL w, hw, map_smul, smul_apply, ← hv]
    rfl
  have z : A (-(c • δ), J u) = 0 := by
    rw [show (-(c • δ), J u) = (0, J u) - c • (δ, 0) from by simp, map_sub, map_smul, ← k]
    exact sub_self _
  rw [← z]
  exact hF.differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (hp.prodMk (dn.comp_hasDerivAt t hb))

open scoped FastBox FastCore

namespace Rig

variable (I : Rig E k) (i : Tick.Row D)

abbrev input (y : D.NPhase) := (I.nb i).inputs y.1

abbrev box := (I.nb i).box (I.M.sFun i)

abbrev pack (y : D.NPhase) := (I.nb i).boxPack (I.M.sFun i) ((I.nb i).par y.1)

abbrev PhaseOK (y : D.NPhase) := (I.nb i).PhaseGood (I.M.sFun i) y

/-- Placement from a standard leaf to a slot box. -/
def leaf (m : Arr D.d) (θ : D.Inputs) (b : D.Box) : D.Box :=
  fullLift I.setup.idx (I.extend i m) (I.lab.g i.1)
    (θ, fromStd I.setup.idx (I.prim i) (θ, b))

variable {I i} {m : Arr D.d} {y : D.NPhase}

private theorem from_box (h : I.PhaseOK i y) :
    fromStd I.setup.idx (I.prim i) (I.input i y, I.box i y) = (args (I.nb i) y).2 := by
  have es : √(fullScale I.setup.idx (I.prim i) (I.input i y, I.box i y)) =
      I.M.sFun i y.1 := by
    change √(((I.nb i).inputs y.1).sc (I.nb i).idx ((I.nb i).base y.1).1 *
      (I.prim i).scale (((I.nb i).inputs y.1).α (I.nb i).idx ((I.nb i).base y.1))) = _
    rw [h.good.alpha_raw, h.good.sc_inputs]
    rfl
  unfold fromStd
  rw [es]
  exact Prod.ext rfl (inv_smul_smul₀ h.ne _)

theorem place_box (h : I.PhaseOK i y) :
    I.place i m y = (I.input i y, I.leaf i m (I.input i y) (I.box i y)) := by
  unfold leaf
  rw [from_box h]
  rfl

theorem pack_tends (h : I.PhaseOK i y) :
    Tendsto (I.pack i y) (𝓝 (I.box i y)) (𝓝 y) := by
  have ht := h.analytic_boxPack.continuousAt.tendsto
  rw [h.boxPack_box] at ht
  exact ht

theorem place_pack (h : I.PhaseOK i y) :
    ∀ᶠ b in 𝓝 (I.box i y),
      I.place i m (I.pack i y b) = (I.input i y, I.leaf i m (I.input i y) b) := by
  filter_upwards [h.pack_nhds, (pack_tends h).eventually h.eventually] with b hb h
  have ep : I.input i (I.pack i y b) = I.input i y := congrArg (I.nb i).phys hb.1
  have eb : I.box i (I.pack i y b) = b := hb.2
  rw [place_box h, ep, eb]

theorem Ready.canon (hr : I.Ready i m y) (h : I.PhaseOK i y)
    (hl : (I.input i y).lam ≠ 0) :
    Canon (D.boxForm (I.input i y).lam)
      (fullForm I.setup.idx (I.lab.g i.1) (I.place i m y))
      (I.leaf i m (I.input i y)) (I.box i y) := by
  let a : D.Args := (I.input i y, I.box i y)
  have hg : a.1.Good I.setup.idx a.2.1 := h.good.inputs
  have ht : (I.prim i).Good (a.loc I.setup.idx).1 := hr.lift.reg.source
  have hf := Canon.leaf (z := I.input i y) (x := I.box i y) (analytic_fromStd hg ht)
      (fromStd_pull hg ht rfl)
  change Canon _
    (fullForm I.setup.idx (I.prim i)
      (a.1, fromStd I.setup.idx (I.prim i) (I.input i y, I.box i y))) _ _ at hf
  rw [from_box h] at hf
  let lift := fun b => fullLift I.setup.idx (I.extend i m) (I.lab.g i.1) (I.input i y, b)
  refine Canon.comp (g := lift) ?_ hf
  rw [from_box h]
  exact (Canon.leaf (z := I.input i y) (x := (args (I.nb i) y).2) hr.lift.analytic
    (fun v w => hr.lift.preserves_apply v w (fun hl' => (hl hl').elim)) :)

end Rig

/-- Change δ alone. The box part of the placement doesn't see δ.
Likewise for the full form on leaves. -/
def fade (θ : D.Inputs) (t : ℝ) : D.Inputs :=
  ((θ.lam, θ.1.2.1, (1 - t) * θ.lam), θ.2)

private theorem fade_deriv (θ : D.Inputs) (t : ℝ) :
    HasDerivAt (fade θ) (-(θ.lam • (Slot.delta D).1)) t := by
  let v := θ.lam • (Slot.delta D).1
  have e : fade θ = fun t => fade θ 0 - t • v := by
    funext t
    simp [fade, v, Slot.delta, sub_mul]
  rw [e]
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const v).const_sub (fade θ 0)

namespace Rig

variable (I : Rig E k) (i : Tick.Row D) (m : Arr D.d)

/-- Hamiltonian for any given slot realization; not in slow time. -/
def gen (r : Realization D) (t : ℝ) (y : D.NPhase) :=
  (I.input i y).lam * r.G (I.atSlot i m y t)

/-- Conditions along the flow turning interaction off. Here `m` is a
nominal prefix; `a` is the slot move and `W` the crossing. -/
structure OnPath (r : Realization D) (W : Crossing D) (a : Move D.d) (c : ℝ)
    (t : ℝ) (y : D.NPhase) : Prop where
  phase : I.PhaseOK i y
  ready_near : ∀ᶠ z in 𝓝 y, I.Ready i m z
  prim : W.prim = I.lab.g i.1
  at_point : Slot.At I.setup.idx c W W a r (I.atSlot i m y t)
  diff : DifferentiableAt ℝ (I.gen i m r t) y

abbrev fieldAt (r : Realization D) (t : ℝ) :=
  Sharp.ham (phaseTensor (I.nb i).tensor D.d (I.M.sFun i)) (I.gen i m r t)

/-- Input to the slot along the path, using a fixed leaf. -/
private def probeAt (θ : D.Inputs) (t : ℝ) (y : D.NPhase) : D.Args :=
  (fade θ t, I.leaf i m θ (I.box i y))

variable {I i m} {r : Realization D} {W : Crossing D} {a : Move D.d} {c t : ℝ} {y : D.NPhase}

theorem Ready.at_fade (h : I.Ready i m y) (t : ℝ) :
    I.atSlot i m y t = (fade (I.input i y) t, (I.place i m y).2) := by
  rw [← h.probe_eq]
  rfl

namespace OnPath

variable (h : I.OnPath i m r W a c t y)
include h

theorem ready : I.Ready i m y := h.ready_near.self_of_nhds

private theorem probe :
    I.probeAt i m (I.input i y) t y = I.atSlot i m y t := by
  rw [h.ready.at_fade, place_box h.phase]
  rfl

private theorem leaf_ham :
    I.gen i m r t ∘ I.pack i y =ᶠ[𝓝 (I.box i y)] fun b =>
      (I.input i y).lam * r.G (fade (I.input i y) t, I.leaf i m (I.input i y) b) := by
  filter_upwards [(pack_tends h.phase).eventually h.ready_near, place_pack (m := m) h.phase]
    with b hr hb
  have he : I.input i (I.pack i y b) = I.input i y := (congrArg Prod.fst hb :)
  rw [Function.comp_apply, gen, hr.at_fade, hb, he]

end OnPath

private theorem flat {p : ℝ → D.NPhase} (h : I.OnPath i m r W a c t (p t))
    (hl : (I.input i (p t)).lam ≠ 0) (hd : HasDerivAt p (I.fieldAt i m r t (p t)) t) :
    HasDerivAt (fun s => r.F (I.probeAt i m (I.input i (p t)) s (p s))) 0 t := by
  have hb := h.phase.analytic_box.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd
  unfold fieldAt at hb
  rw [h.phase.ham_box hl h.diff] at hb
  have ha := h.at_point
  rw [← h.probe] at ha
  have hn := h.ready.canon h.phase hl
  rw [place_box h.phase, ← h.prim] at hn
  let θ := I.input i (p t)
  have hn' : Canon (D.boxForm θ.lam) (fullForm I.setup.idx W.prim (I.probeAt i m θ t (p t)))
      (I.leaf i m θ) (I.box i (p t)) := hn -- δ not seen here
  have hx := cancel_velocity (b := I.box i ∘ p) (p := fade θ)
    (D.boxForm_isSymp hl) hn' ha.analytic_F ha.analytic_G (ha.preserves hl :)
    (ha.variation hl :) h.leaf_ham (fade_deriv θ t) hb
  exact hx

/-- Transport through one slot. Map under an interacting slot (starting
at a nominal placement) equals: evolve by the slot correction, take the
placement on the new data, apply the comparison lift of the slot. -/
theorem transport {p : ℝ → D.NPhase}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, I.OnPath i m r W a c s (p s))
    (hl : (I.input i (p 0)).lam ≠ 0)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt p (I.fieldAt i m r s (p s)) s) :
    r.out (I.place i m (p 0)) =
      push I.setup.idx a.iso (I.lab.g i.1) (I.place i m (p 1)) := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have he : ∀ s ∈ Icc (0 : ℝ) 1, (I.nb i).par (p s).1 = (I.nb i).par (p 0).1 := by
    refine steady (f := fun s => (I.nb i).par (p s).1) (fun s hs => ?_)
    have g := (h s hs).phase
    rw [← g.ham_par (I.gen i m r s)]
    exact (g.good.analytic_par.comp analyticAt_fst).differentiableAt.hasFDerivAt.comp_hasDerivAt _
      (hd _ hs)
  have hi (s) (hs : s ∈ Icc (0 : ℝ) 1) : I.input i (p s) = I.input i (p 0) :=
    congrArg (I.nb i).phys (he _ hs)
  have hder (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => r.F (I.probeAt i m (I.input i (p 0)) s (p s))) 0 t := by
    rw [← hi _ ht]
    exact flat (h t ht) (by rw [hi t ht]; exact hl) (hd _ ht)
  refine Prod.ext (hi _ ho).symm ?_
  change r.F _ = fullLift _ _ _ _
  have h₁ := h 1 ho
  have heq := (steady hder _ ho).symm
  rw [(h _ hz).probe, (h _ hz).ready.at_zero, ← hi _ ho, h₁.probe] at heq
  have hh : (I.atSlot i m (p 1) 1).1.delta = 0 := by
    rw [h₁.ready.at_fade]
    change (1 - 1) * _ = (0 : ℝ)
    rw [sub_self, zero_mul]
  rw [heq, h₁.at_point.cmp hh, h₁.prim, h₁.ready.at_fade]
  rfl

end Rig
end OAI.MathematicalPhysics.NewtonianGravity.Three.CF

/-!
## Transport and shadowing

§CF. Apply transport on the germ flow, patch each defect, obtain
actual slot trips and a shadowing statement.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF
open Filter Topology Set Two Final CE Mech

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}

open scoped FastCore
set_option maxSynthPendingDepth 3

/-! ### A slow-time germ flow -/

namespace Drive

variable {ι : Type} {l : Filter ι} {M : Cal.Model D l} {d : Drive D ι}
  {N c r : ι → ℝ}

private theorem time_eq {q : ℝ → ℝ} {k : ℝ} (hz : q 0 = 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt q k t) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    q t = t * k := by
  have hh (s) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun t => q t - t * k) 0 s := by
    simpa only [one_mul, sub_self] using! (h s hs).sub ((hasDerivAt_id' s).mul_const k)
  simpa only [hz, zero_mul, sub_self, sub_eq_zero] using steady hh t ht

private theorem paths (hg : d.Good M N c r)
    {P : ι → ℝ → D.NPhase → Prop}
    (hP : ∀ᶠ z in (ADom.local l (BCH.slow D.phaseDom)).filter, P z.1 z.2.1 z.2.2) :
    ∀ᶠ z in (ADom.local l D.phaseDom).filter, ∃ p : ℝ → D.NPhase,
      p 0 = z.2 ∧ p 1 = (d.flow M).rep z.1 z.2 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, P z.1 (t * τ M z.1) (p t) ∧
          HasDerivAt p (d.rawField M z.1 (t * τ M z.1, p t)) t := by
  have hc := (extended_small hg.field).complete
  let Q i x t := hc.path.rep i (t, 0, x)
  have he : (d.flow M).Rep (fun i x => (Q i x 1).2) :=
    (LMap.snd_rep.comp ((hc.path_one hc.path.rep_ok).comp start_rep) :)
  have hs := (start_rep (D := D) (l := l)).tendsto
  have hk : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  filter_upwards [he.eventually (d.flow M).rep_ok,
    hs.eventually (hc.traj hc.path.rep_ok (extended_rep hg.field) hk),
    hs.eventually (hc.along hc.path.rep_ok hk hP)] with z he hv hp
  refine ⟨fun t => (Q z.1 z.2 t).2, (congrArg Prod.snd hv.init :), he, fun t ht => ?_⟩
  have eq := time_eq (q := fun t => (Q z.1 z.2 t).1) (k := τ M z.1)
    (congrArg Prod.fst hv.init :) (fun _ hs => (hv.deriv hs).fst) t ht
  rw [← eq]
  exact ⟨hp t ht, (hv.deriv ht).snd⟩

end Drive

namespace Rig

variable (I : Rig E k)

abbrev bench (i : Tick.Row D) :=
  (I.nb i).bench (k.qPhys i.1)

theorem lam_physical {i : Tick.Row D} {y : D.NPhase}
    (h : (I.bench i).phys y) :
    (I.input i y).lam = (scaleL i.1)⁻¹ := by
  change (I.nb i).dq * y.1.q = _
  rw [show y.1.q = k.qPhys i.1 from h]
  exact I.setup.dq_mul_qPhys I.lab.j k i.1 i.2

theorem slot_phys {i : Tick.Row D} {y : D.NPhase}
    (h : (I.bench i).phys y) : Slot.Phys (I.input i y) :=
  ⟨by rw [I.lam_physical h]; exact inv_pos.mpr (scaleL.pos _), rfl⟩

theorem phys_of_input {i : Tick.Row D} {x y : D.NPhase}
    (hx : (I.bench i).phys x) (e : I.input i y = I.input i x) :
    (I.bench i).phys y :=
  (q_inj (I.nb_pos _) e).trans hx

abbrev rowOf (s : I.Step) := s.1.1
abbrev move (s : I.Step) := I.lab.move true (I.tag s) s.1.1.1
abbrev cross (s : I.Step) := I.phys.W s.1.1.1
abbrev realizer (s : I.Step) := I.realized s.1.1 (I.tag s)
abbrev source (s : I.Step) := I.place s.1.1 (I.before s)
abbrev fee (s : I.Step) := I.toll s.1.1.1 (I.tag s)

private abbrev dom := (ADom.local I.steps D.phaseDom).filter
private abbrev slowDom := (ADom.local I.steps (BCH.slow D.phaseDom)).filter
private abbrev twins := (ADom.local I.steps (D.phaseDom ×ˢ D.phaseDom)).filter

private abbrev At (s : I.Step) :=
  Slot.At I.setup.idx (I.fee s) (I.cross s) (I.cross s) (I.move s) (I.realizer s)

private abbrev ValidOn (s : I.Step) :=
  I.OnPath (I.rowOf s) (I.before s) (I.realizer s) (I.cross s) (I.move s) (I.fee s)

private abbrev unscale (s : I.Step) (u : ℝ) := u / τ I.Ms s

private abbrev stepTest {X : Type} (x : X) : Test I I.Step X :=
  ⟨I.steps, x, I.rowOf, I.steps_row⟩

private theorem source_ready :
    ∀ᶠ z in I.dom, I.Ready (I.rowOf z.1) (I.before z.1) z.2 :=
  eventually_ready I.steps_row (I.carries.mono fun _ h => h.1)

private theorem slow_at :
    ∀ᶠ z in I.slowDom,
      I.At z.1 (I.atSlot (I.rowOf z.1) (I.before z.1) z.2.2 (I.unscale z.1 z.2.1)) := by
  have := I.strong
  refine ADom.eventually_local.mpr fun x hx => ?_
  let T := I.stepTest x
  have hs := est_id (l := T.l) x
  have hy : T.Input (fun _ w => w.2) :=
    ⟨hs.snd, Lands.of_tendsto tendsto_const_nhds hx.2⟩
  have hu : T.Est (T.w 0.001) (fun i x => I.unscale i x.1) := by
    simp only [unscale, div_eq_mul_inv]
    change T.Est _ (fun i x => x.1 * (T.w (-0.0005) i)⁻¹)
    exact (hs.fst.mul (est_index _)).mono (by rates T.large)
  have h := (hy.query hu I.carries).admits.point
  rw [Test.tube_eq] at h
  exact h

private theorem valid_on (hg : I.SlotGood) :
    ∀ᶠ z in I.slowDom, I.ValidOn z.1 (I.unscale z.1 z.2.1) z.2.2 := by
  have hr : Tendsto (fun z => (z.1, z.2.2)) I.slowDom I.dom := ADom.tendsto_right
  have ha := (Drive.germ_rep hg.each_h).analytic
  filter_upwards [I.slow_at, hr.eventually I.Ms.phaseGood,
    hr.eventually ((ADom.local I.steps D.phaseDom).thick I.source_ready),
    ha] with z h hp hr ha
  refine ⟨hp, hr, rfl, h, ?_⟩
  exact ((ha.comp (f := fun y => (z.2.1, y)) (x := z.2.2)
    (analyticAt_const.prod analyticAt_id)).differentiableAt :)

abbrev turn := I.slot.flow I.Ms

private theorem through (hg : I.SlotGood) :
    ∀ᶠ z in I.dom, (I.bench (I.rowOf z.1)).phys z.2 →
      (I.realizer z.1).out (I.source z.1 z.2) =
        push I.setup.idx (I.move z.1).iso (I.cross z.1).prim
          (I.source z.1 (I.turn.rep z.1 z.2)) := by
  have paths := Drive.paths hg
    (P := fun s u => I.ValidOn s (I.unscale s u)) (I.valid_on hg)
  filter_upwards [paths] with ⟨s, x⟩ h hx
  dsimp only at h hx ⊢
  obtain ⟨p, h0, h1, hp⟩ := h
  change p 1 = I.turn.rep s x at h1
  change ∀ t ∈ Icc (0 : ℝ) 1,
    I.ValidOn s (I.unscale s (t * τ I.Ms s)) (p t) ∧
      HasDerivAt p (I.fieldAt (I.rowOf s) (I.before s) (I.realizer s)
        (I.unscale s (t * τ I.Ms s)) (p t)) t at hp
  simp only [unscale, mul_div_cancel_right₀ _ (τ_pos _ s).ne'] at hp
  rw [← h1, ← h0]
  exact (transport (fun t ht => (hp t ht).1)
    (by rw [h0]; exact (I.slot_phys hx).1.ne') (fun t ht => (hp t ht).2) :)

/-! ### Connecting the trips -/

theorem eventually_at {ι : Type} {l : Filter ι} {row : ι → Tick.Row D}
    (ht : Tendsto row l I.l)
    {m : ι → Arr D.d} {fwd : Bool} {tag : ι → Lab.Tag E}
    (hc : ∀ᶠ i in l, I.Carries (row i) fwd (tag i) (m i)) :
    ∀ᶠ z in (ADom.local l D.phaseDom).filter,
      let n := (row z.1).1
      let t := tag z.1
      Slot.At I.setup.idx (I.toll n t) (I.phys.W n) (I.phys.W n)
        (I.lab.move fwd t n) (I.phys.realize fwd t n)
        (I.place (row z.1) (m z.1) z.2) := by
  refine ADom.eventually_local.mpr fun x hx => ?_
  let T : Test I ι D.NPhase := ⟨l, x, row, ht⟩
  have h := ((T.inputs_id hx).place_query hc).admits.point
  rw [Test.tube_eq] at h
  exact h

private theorem source_at : ∀ᶠ z in I.dom, I.At z.1 (I.source z.1 z.2) :=
  I.eventually_at I.steps_row I.carries

private abbrev NaturalOut (s : I.Step) (x y : D.NPhase) :=
  ∀ g : D.Symmetry, g.vargs (I.source s x) = I.source s y →
    g.vargs ((I.realizer s).out (I.source s x)) = (I.realizer s).out (I.source s y)

private theorem out_rel {g : D.Symmetry} {x y : D.Args} {r : Realization D}
    (e : g.vargs x = y) (h : r.F y = g.vbox (r.F x)) :
    g.vargs (r.out x) = r.out y := by
  have eval (z : D.Args) : g.vargs z = (g.inputs z.1, g.vbox z.2) := rfl
  rw [eval] at e ⊢
  exact Prod.ext (congrArg Prod.fst e :) h.symm

private theorem out_symm :
    ∀ᶠ z in I.twins, I.NaturalOut z.1 z.2.1 z.2.2 := by
  refine ADom.eventually_local.mpr fun x hx => ?_
  let T := I.stepTest x
  have he := est_id (l := T.l) x
  have hu : T.Input (fun _ y => y.1) := ⟨he.fst, .of_tendsto tendsto_const_nhds hx.1⟩
  have hv : T.Input (fun _ y => y.2) := ⟨he.snd, .of_tendsto tendsto_const_nhds hx.2⟩
  have h := (hu.place_query I.carries).admits.equivariant (hv.place_query I.carries).admits
  rw [Test.tube_eq] at h
  exact h.mono fun z h g e => out_rel e (h g e).1

private abbrev extendBy (s : I.Step) := (I.move s).iso * I.before s

def after (s : I.Step) := (I.trail s.1).loc (I.index s + 1)

private theorem after_ok :
    ∀ᶠ s in I.steps, I.Controls (I.rowOf s) (I.after s) :=
  I.step_good.mono fun _ h => h.1.on.control _ h.2

private theorem after_close :
    ∀ᶠ s in I.steps, I.Close (I.rowOf s) (I.extendBy s) (I.after s) :=
  I.step_good.mono fun _ h => (h.1.on.step _ h.2).error

private abbrev target (s : I.Step) := I.place (I.rowOf s) (I.after s)

private structure Crosses (s : I.Step) (x y : D.NPhase) : Prop where
  source : I.Ready (I.rowOf s) (I.before s) x
  target : I.Ready (I.rowOf s) (I.after s) y
  slot : I.At s (I.source s x)
  out : (I.bench (I.rowOf s)).phys x →
    (I.realizer s).out (I.source s x) = I.target s y

private theorem trip_of_crosses {s : I.Step} {x y u v : D.NPhase}
    (hc : I.Crosses s x u) (hc' : I.Crosses s y v) (hn : I.NaturalOut s x y) :
    Trip (I.bench (I.rowOf s)) true (I.fee s)
      (I.frame (I.rowOf s) (I.before s)) (I.frame (I.rowOf s) (I.after s)) (x, y) (u, v) := by
  constructor
  · intro hx hy
    have e : I.input (I.rowOf s) u = I.input (I.rowOf s) x :=
      (congrArg Prod.fst (hc.out hx).symm :)
    have e' : I.input (I.rowOf s) v = I.input (I.rowOf s) y :=
      (congrArg Prod.fst (hc'.out hy).symm :)
    refine ⟨I.phys_of_input hx e, I.phys_of_input hy e', e, e', fun g hg h => ?_⟩
    have h' := hn g ((hc.source.rel hc'.source hg).mpr h)
    rw [hc.out hx, hc'.out hy] at h'
    exact (hc.target.rel hc'.target hg).mp h'
  · intro _ hx _
    have hp := hc.slot.pass (I.slot_phys hx)
    rw [hc.out hx] at hp
    exact .inl hp

/-- Each slot flow has a physical realization, to patch tolerance.

Use `transport` on the path of `turn`. Thus we get a trip for `turn` between
the nominal prefix placement and the one extended by the slot's comparison lift.
It remains to connect the latter to the next placement: we use a patch to
make up for the tiny nominal defect. For equivariance we also test on
twins, using reflection of the symmetry relation by placements. -/
theorem shadows_turn (hg : I.SlotGood) :
    Shadows (fun s => I.bench (I.rowOf s)) (fun _ => true) I.fee
      (fun s => I.frame (I.rowOf s) (I.before s))
      (fun s => I.frame (I.rowOf s) (I.after s))
      (fun s => scaleL (I.rowOf s).1 ^ (-k.hi 27700))
      I.turn := by
  obtain ⟨f, hf, he⟩ := patch_defect I.steps_row I.after_ok I.after_close
  refine ⟨f * I.turn, ?_, ?_⟩
  · simpa only [one_mul] using! hf.mul (.refl _ I.turn)
  have hr := f.rep_ok.mul I.turn.rep_ok
  have hc : ∀ᶠ z in I.dom,
      I.Crosses z.1 z.2 (f.rep z.1 (I.turn.rep z.1 z.2)) := by
    have hs := I.source_ready.and I.source_at
    filter_upwards [hs, I.turn.rep_ok.tendsto.eventually (hs.and he), I.through hg,
      hr.tendsto.eventually (eventually_ready I.steps_row I.after_ok)]
      with z hs hv h ht
    refine ⟨hs.1, ht, hs.2, fun hx => ?_⟩
    have hm := hv.1.1.mul hv.1.2.cmp_valid
    exact (h hx).trans (hm.2.symm.trans (hv.2 hm.1))
  apply (Tracks.rep_iff hr).mpr
  filter_upwards [ADom.tendsto_left.eventually hc, ADom.tendsto_right.eventually hc, I.out_symm]
    with z hx hy h
  exact I.trip_of_crosses hx hy h

end Rig
end OAI.MathematicalPhysics.NewtonianGravity.Three.CF
