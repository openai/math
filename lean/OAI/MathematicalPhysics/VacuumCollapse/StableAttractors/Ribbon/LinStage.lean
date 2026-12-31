module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Para.LinEllipse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Para.LinHarmonic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW

/-!
# Axial families and fundamental propagation

`Stage` organizes the contexts for testing propagation: label, endpoint
(the parameter cap clock), transport direction and weight. On such a
stage one can sample at any time paying for its parameter costs.

* Verify hypotheses for `Ellipse`.
* `Stage.mass`: weight including m-th power of axial shutter; compatible
  with transport. `feed`, `readout` use transverse decay to match the
  carrier localization factors.
* `Place`: parameters and label moving inside costs.
* `Site`: parameters and tube point.
* `Input`: data with estimates even as site varies.
* `emit`: quadratic propagation on an input, combined with transport.
  Includes propagation of each scalar/vector component used in the solver.
* Replay for `chief`, using circularity. See `Lin.Chief` for the
  dispersive estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public noncomputable section

open scoped Dominance

open Filter Topology Set

variable {P ι E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T : Test ι} {p : ℋ P} {A : ℋ (X 4 → ℝ)}

namespace Test

/-! ## Fixed linear images -/

variable {f : ℋ (P → ℝ × ℝ → E)} {g : ℋ (P → ℝ × ℝ → F)}

theorem RayJet.clm (h : T.RayJet p f) (L : E →L[ℝ] F) :
    T.RayJet p (fun a z ↦ L (f a z)) where
  val z hz := (h.val z hz).clm L
  drift z hz := (h.drift z hz).clm L

theorem RayJet.pair (h : T.RayJet p f) (k : T.RayJet p g) :
    T.RayJet p (fun a z ↦ (f a z, g a z)) where
  val z hz := by dominance only [h.val z hz, k.val z hz]
  drift z hz := (h.drift z hz).prodMk (k.drift z hz)

private def tracer : Mat 2 →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap {
    toFun m := (m.tr / 2) • ContinuousLinearMap.id ℝ E
    map_add' m n := by simp [Mat.tr, Finset.sum_add_distrib, add_div, add_smul]
    map_smul' a m := by simp [Mat.tr, ← Finset.mul_sum, mul_div_assoc, mul_smul] }

variable {H : ℋ (P → Lead E)}

theorem Ready.ham (h : T.Ready p H) : T.RayJet p (fun q ↦ (H q).ham) :=
  (h.L.pair (h.M.pair h.N)).clm Quad.hamL

theorem Ready.gen (h : T.Ready p H) : T.RayJet p (fun q ↦ (H q).transGen) :=
  (h.D.pair (h.L.clm (tracer (E := E)))).clm
    (-ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _)

end Test

namespace LImpl.Para

theorem block_symm {q : Quad} {h u t : ℝ} (hm : (q.M (u, t)).Symm) (hn : (q.N (u, t)).Symm) :
    (blocks q h u t).Symm := by
  constructor
  · ext i j
    simp [blocks, cm_apply, hm i j]
  · ext i j
    simp [blocks, cm_apply, hn i j]

theorem ray_slice {f : ℋ (P → ℝ × ℝ → E)} (h : T.RayJet p f)
    {u t : ℋ ℝ} (ht : T.In (axisPt (u, t))) :
    Ev (∀ᶠ v in 𝓝 t, CAt 0 (fun y ↦ f p (u, y)) v) := by
  evt [(h.drift _ ht).uc 0 le_top] with hf
  exact hf.right.right.eventually (by simp)

theorem goodRay (v : T.Valid) {H : ℋ (P → Lead E)} (h : T.Ready p H)
    {u r t : ℋ ℝ} (hr : T.In (axisPt (u, r))) (ht : T.In (axisPt (u, t))) :
    Ev (GoodRay (H p).toQuad T.s.B u r t) := by
  suffices hs : Ev (∀ s ∈ uIcc r t, ∀ᶠ y in 𝓝 s,
      RegularPoint (H p).toQuad T.s.B u y) by
    evt [v.B_pos, hs] with b hs
    exact ⟨b.ne', hs⟩
  refine Ev.forall_iff.mpr fun s ↦ Ev.imp_iff.mpr fun hs ↦ ?_
  have k := v.axisPt_in hr.label (hr.time.seg ht.time hs)
  evt [h.symm _ k, ray_slice h.L k, ray_slice h.M k, ray_slice h.ham k] with h a b c
  have g : ContinuousAt (fun y ↦ (p, u, y)) s := by fun_prop
  filter_upwards [g.eventually h, a, b, c] with y h a b c
  exact ⟨block_symm h.1 h.2, a, b, c⟩

def magnify (s : Span) (x : X 4) : X 2 :=
  s.ℓ⁻¹ • xx x

theorem magnify_waist {s : Span} (h : s.ℓ ≠ 0) (u t : ℝ) (Y : X 2) :
    magnify s (waist s u t Y) = Y := by
  rw [magnify, waist, xx_ixt, inv_smul_smul₀ h]

theorem evolve_waist {s : Span} (hℓ : s.ℓ ≠ 0) (q : Quad) (h r : ℝ)
    (b : X 3 → ℂ) (u t : ℝ) (Y : X 2) :
    evolveTube q s h r b (waist s u t Y) =
      evolve q s.B h u r t (fun y ↦ b (cross s u y)) Y := by
  unfold evolveTube
  rw [← magnify, magnify_waist hℓ]; rfl

theorem chief_waist {s : Span} (h : s.ℓ ≠ 0) (H : Lead ℂ) (r : ℝ)
    (b : X 3 → ℂ) (u t : ℝ) (Y : X 2) :
    chief H s r b (waist s u t Y) =
      H.trans u r t 1 * evolve H.toQuad s.B s.B u r t (fun y ↦ b (cross s u y)) Y := by
  rw [chief, evolve_waist h]; rfl

/-! ## Stages -/

open Box hiding br

/-- Setup-independent assumptions. -/
structure Kit (T : Test ι) (p : ℋ P) (H : ℋ (P → Lead E)) (A : ℋ (X 4 → ℝ)) :
    Prop where
  v : T.Valid
  ready : T.Ready p H
  axial : Axial A
  fw : T.Forward (H p) A

/-- Setup for testing at a single label and parameter cost clock.
`m` selects the desired shutter exponent. -/
structure Stage (T : Test ι) (p : ℋ P) (H : ℋ (P → Lead E)) (A : ℋ (X 4 → ℝ))
    extends Kit T p H A where
  label : ℋ ℝ
  loc : InLabel T.s label
  clock : ℋ ℝ
  at_clock : T.At clock
  m : ℕ

/-- Axis-shutter weight. -/
def hood (s : Span) (u : ℝ) : ℝ :=
  s.rc (axisPt (u, 0))

section
open scoped EvRW
variable {H : ℋ (P → Lead E)}

namespace Stage
variable (C : Stage T p H A)

/-- Times for which the parameter costs are payable at `clock`. -/
def ok (t : ℋ ℝ) : Prop :=
  T.At t ∧ ∀ i, T.K.g.Dom (T.w t i) (T.w C.clock i)

abbrev base (_C : Stage T p H A) (t : ℋ ℝ) [Fintype ι] : Box T.K ι :=
  Box.base T.K p (T.w t)

def mass : ℋ (ℝ → ℝ) :=
  fun t ↦ A (axisPt (C.label, t)) * hood T.s C.label ^ C.m

/-- Transport possible. -/
def Before (_C : Stage T p H A) (r t : ℋ ℝ) : Prop :=
  Ev (r ≤ t) ∨ T.BothWays (H p) A

theorem ok_clock : C.ok C.clock := ⟨C.at_clock, fun _ ↦ .refl⟩

theorem ok_lo : C.ok T.s.lo :=
  ⟨C.v.lo, fun i ↦ (C.v.env i).past C.at_clock.lo_le⟩

variable {r t : ℋ ℝ}

theorem ok_seg (hr : C.ok r) (ht : C.ok t)
    {y : ℋ ℝ} (hy : Ev (y ∈ uIcc r t)) : C.ok y := by
  refine ⟨hr.1.seg ht.1 hy, fun i ↦ ?_⟩
  by_cases h : Ev (y ≤ r)
  · exact ((C.v.env i).past h).trans (hr.2 i)
  · refine ((C.v.env i).past ?_).trans (ht.2 i)
    evt [Ev.not_iff.mpr h, hy] with h hy
    exact (le_max_iff.mp hy.2).resolve_left h

theorem start (hr : T.At r)
    (h : Ev (r = T.s.lo) ∨ (T.UniformCosts ∧ T.BothWays (H p) A)) :
    C.ok r ∧ C.Before r C.clock := by
  rcases h with h|⟨hu, hw⟩
  · have e : Ev (r ≤ C.clock) := by evt [h, C.at_clock.lo_le] with h hl; rwa [h]
    exact ⟨⟨hr, fun i ↦ (C.v.env i).past e⟩, .inl e⟩
  · exact ⟨⟨hr, hu hr C.at_clock⟩, .inr hw⟩

theorem lo_before (ht : C.ok t) : C.Before T.s.lo t := .inl ht.1.lo_le

theorem axis (ht : C.ok t) : T.In (axisPt (C.label, t)) :=
  C.v.axisPt_in C.loc ht.1

theorem positive : Ev (∀ t, 0 < C.mass t) := by
  evt [C.axial, C.v.R0_pos] with ha hp
  intro t
  refine mul_pos (ha _).1 (pow_pos ?_ _)
  unfold hood Span.rc
  positivity

theorem transfer (hr : C.ok r) (ht : C.ok t) (ho : C.Before r t) :
    T.K.g.Dom ((H p).trans C.label r t) (C.mass t / C.mass r) := by
  have h : T.K.g.Dom ((H p).trans C.label r t)
      (A (axisPt (C.label, t)) / A (axisPt (C.label, r))) := by
    rcases ho with ho|ho
    · exact C.fw (C.axis hr) (C.axis ht) ho
    · exact ho (C.axis hr) (C.axis ht)
  have k := C.positive.mono fun h ↦ h t
  unfold mass at k ⊢
  dominance only [k, h]

abbrev ScaleOK (T : Test ι) (h : ℋ ℝ) : Prop :=
  T.K.g.Dom (1 : ℋ ℝ) h ∧ T.K.g.Dom h T.s.B

abbrev W : Scene T.K T.s.B where
  wide := C.v.B_wide
  pos := C.v.B_pos
  moderate := C.v.B_modt
  g := T.s.R0
  δ := T.R ^ (-0.1 : ℝ)
  R := T.R
  gmod := by dominance only [C.v.sep]
  glo := by dominance only [C.v.sep]
  gain := by dominance only [C.v.sep]
  rate := by dominance only [C.v.sep]
  ok := C.ok
  seg hr ht := C.ok_seg hr ht
  length hr ht := by dominance only [C.v.time_bd hr.1, C.v.time_bd ht.1]

include C in
theorem big : ScaleOK T T.s.B := ⟨by dominance only [C.v.sep], .refl⟩

abbrev Time (D : Box T.K ι) (t : ℋ (D.E → ℝ)) := C.W.Time D t

variable {x : ℋ (X 4)}

def br (s : Span) (x : X 4) : ℝ :=
  1 + ‖magnify s x‖ / s.B

theorem mass_eq (hx : Ev (x 0 = C.label)) :
    Ev (C.mass (x 3) = A x * hood T.s (x 0) ^ C.m) := by
  evt [C.axial, hx] with ha hx
  rw [mass, (ha x).2, axisKey, hx]

omit C in
theorem shutter (v : T.Valid) (x : ℋ (X 4)) :
    T.K.g.Dom (T.s.rc x) (hood T.s (x 0)) ∧
      T.K.g.Dom (hood T.s (x 0) * T.s.rh x) (T.s.rc x) := by
  simp only [hood, Span.rc, Span.rh, axisPt, ixt_zero, xx_ixt, norm_zero, add_zero]
  constructor <;> dominance +defeq only [v.sep]

omit C in
theorem radial (v : T.Valid) (x : ℋ (X 4)) :
    T.K.g.Dom (T.s.rh x) (br T.s x)⁻¹ ∧ T.K.g.Dom (1 : ℋ ℝ) (T.s.rh x * br T.s x) := by
  unfold Span.rh br magnify
  constructor <;> dominance only [v.sep]

omit C in
theorem br_lo (v : T.Valid) (x : ℋ (X 4)) :
    T.K.g.Dom (1 : ℋ ℝ) (br T.s x) := by
  unfold br
  dominance only [v.B_pos]

end Stage
open Stage

/-- Visitable point. -/
structure Here (C : Stage T p H A) (x : ℋ (X 4)) : Prop where
  inside : T.In x
  ok : C.ok (x 3)
  label : Ev (x 0 = C.label)

def Kit.here (k : Kit T p H A) {x : ℋ (X 4)} (hx : T.In x) (n : ℕ) :
    Stage T p H A :=
  ⟨k, x 0, hx.label, x 3, hx.time, n⟩

theorem Kit.has (k : Kit T p H A) {x : ℋ (X 4)} (hx : T.In x) (n : ℕ) :
    Here (k.here hx n) x :=
  ⟨hx, (k.here hx n).ok_clock, Ev.all rfl⟩

theorem boundary_in {r : ℋ ℝ} (hr : T.At r) {y : ℋ (X 3)}
    (hy : Ev (T.s.Cross (Fin.snoc y r))) : T.In (Fin.snoc y r) :=
  ⟨hy, hr⟩

namespace Here
variable {C : Stage T p H A} {x : ℋ (X 4)} (S : Here C x)
include S

theorem feed (n : ℕ) :
    T.K.g.Dom (A x * (T.s.rc x * T.s.rh x)^(C.m+n))
      (C.mass (x 3) / (br T.s x)^n) := by
  dominance only [C.mass_eq S.label, shutter C.v x, radial C.v x, C.v.rc S.inside, C.v.rh S.inside]

theorem readout :
    T.K.g.Dom (C.mass (x 3) / (br T.s x)^(2*C.m))
      (A x * (T.s.rc x * T.s.rh x)^C.m) := by
  dominance only [C.mass_eq S.label, shutter C.v x, radial C.v x, C.v.rh S.inside]

variable {D : Box T.K ι}

theorem negl {g : ℋ (D.E → F)}
    (h : D.Tiny g (C.mass (x 3))) (n : ℕ) :
    D.S g (A x * T.K.val ^ (-(n : ℤ)) * (T.s.rc x * T.s.rh x)^C.m) := by
  obtain ⟨δ, hδ, h⟩ := h.extract
  have b : T.K.Modt (br T.s x) :=
    by dominance only [radial C.v x, C.v.rh S.inside, C.v.sep]
  exact h.mono (by dominance only [S.readout, br_lo C.v x, b, hδ])

end Here

/-! ## Axial sampling -/

variable [Fintype ι]

/-- A testing family of parameters and labels. -/
structure Place (C : Stage T p H A) (D : Box T.K ι) (π : ℋ (D.E → P)) (u : ℋ (D.E → ℝ)) :
    Prop where
  map : Map D (C.base C.clock) π
  same : Ev (u D.x = C.label)
  drift : D.D u T.R⁻¹

variable {C : Stage T p H A} {D D' : Box T.K ι} {π : ℋ (D.E → P)} {φ : ℋ (D'.E → D.E)}
  {u t r : ℋ (D.E → ℝ)}

namespace Place
variable (S : Place C D π u)
include S

theorem point : Ev (π D.x = p) := S.map.pt

theorem pull (k : Map D' D φ) :
    Place C D' (fun z ↦ π (φ z)) (fun z ↦ u (φ z)) where
  map := k.thenMap S.map
  same := by evt [k.pt, S.same] with hk h; rwa [hk]
  drift := k.pullD S.drift

theorem at_map {v : ℋ ℝ} (hv : C.ok v) :
    Map D (C.base v) π :=
  S.map.thenMap ((C.base v).pay (T.w C.clock) hv.2)

theorem loc : InLabel T.s (u D.x) := by
  evt [S.same, C.loc] with e h; rwa [e]

theorem axis_map (ht : C.Time D t) :
    Map D ((C.base (t D.x)).more ((u D.x, t D.x) : ℋ (ℝ × ℝ)) (fun _ ↦ T.R))
      (fun z ↦ (π z, u z, t z)) :=
  (S.at_map ht.ok).pair (Ev.all rfl) ((S.drift.prodMk ht.d).fits (by intro; dominance only))

variable {h : ℋ ℝ}

theorem jet (ht : C.Time D t)
    {f : ℋ (P → ℝ × ℝ → F)} (hf : T.RayJet p f) :
    C.W.At D (fun z ↦ f (π z) (u z, t z)) := by
  have hi := C.v.axisPt_in S.loc ht.ok.1
  refine ⟨?_, (S.axis_map ht).pullD (hf.drift _ hi)⟩
  evrw [S.point]
  exact hf.val _ hi

theorem gen {f : ℋ (P → ℝ × ℝ → F)} (hf : T.RayJet p f) :
    C.W.Gen D (fun z t ↦ f (π z) (u z, t)) :=
  fun y hy ↦ (S.pull (D.drop y _)).jet (C.W.fresh _ hy) hf

theorem back (hh : ScaleOK T h) :
    Back C.W D (fun z ↦ (H (π z)).toQuad) u h where
  hlo := hh.1
  hhi := hh.2
  L := S.gen C.ready.L
  M := S.gen C.ready.M
  ham := S.gen C.ready.ham
  symm y hy := by
    have g := C.ready.symm _ (C.v.axisPt_in S.loc hy.1)
    have m := (S.pull (D.drop y _)).axis_map (C.W.fresh _ hy)
    exact (m.pullNear g).imp (.all fun _ hz ↦ block_symm hz.1 hz.2)
  prop y v hy hv := by
    evrw [S.point, S.same]
    exact C.ready.ray (C.axis hy) (C.axis hv)

theorem a_sym (ht : C.Time D t) :
    D.S (fun z ↦ (H (π z)).a (u z, t z)) T.s.R0 :=
  (S.jet ht C.ready.a).still.sym

theorem lower (ht : C.Time D t) :
    T.K.g.Dom (1 : ℋ ℝ) ((H (π D.x)).a (u D.x, t D.x)) := by
  evrw [S.point, S.same]
  exact C.ready.lower _ (C.axis ht.ok)

theorem ne (ht : C.Time D t) :
    D.Near (fun z ↦ (H (π z)).a (u z, t z) ≠ 0) := by
  have h : Ev ((H (π D.x)).a (u D.x, t D.x) ≠ 0) := by dominance only [S.lower ht]
  evt [(S.a_sym ht).uc.continuous, h] with c h
  exact c.eventually_ne h

theorem inv (ht : C.Time D t) :
    D.S (fun z ↦ ((H (π z)).a (u z, t z))⁻¹) 1 := by
  have a := S.lower ht
  have d : D.D (fun z ↦ (H (π z)).a (u z, t z)) ‖(H (π D.x)).a (u D.x, t D.x)‖ :=
    (S.jet ht C.ready.a).drift.mono (by dominance only [a, C.W.small])
  exact ((d.sym .self_norm).inv .refl (S.ne ht).pt).mono (by dominance only [a])

theorem trans_coeff (hr : C.Time D r) (ht : C.Time D t) :
    D.Near (fun z ↦ Ode.Coeff (fun y ↦ (H (π z)).transGen (u z, y)) (r z) (t z)) := by
  unfold Ode.Coeff
  refine D.near_interval (fun _ ↦ T.R) hr.d.uc.continuous ht.d.uc.continuous fun y hy ↦ ?_
  have h := D.near_slice 0 (fun _ ↦ T.R)
    (S.gen C.ready.gen y (C.ok_seg hr.ok ht.ok hy)).drift.uc
  exact h

theorem trans_sym [CompleteSpace E] (hr : C.Time D r) (ht : C.Time D t)
    (ho : C.Before (r D.x) (t D.x)) :
    D.S (fun z ↦ (H (π z)).trans (u z) (r z) (t z))
      (C.mass (t D.x) / C.mass (r D.x)) := by
  refine ((S.gen C.ready.gen).prop hr ht C.mass
    (C.positive.mono fun h t ↦ (h t).ne') (fun y hy s hs ↦ ?_)).sym
  evrw [S.point, S.same]
  have ok := C.ok_seg hr.ok ht.ok hy
  refine C.transfer (C.ok_seg hr.ok ok hs) ok ?_
  rcases ho with ho|ho
  · left
    evt [ho, hy, hs]
    rw [uIcc_of_le ho] at hy
    rw [uIcc_of_le hy.1] at hs
    exact hs.2
  · exact .inr ho

end Place

/-! ## Space-time sampling -/

/-- Sampling a family of parameters and spacetime points. -/
structure Site (C : Stage T p H A) (D : Box T.K ι) (π : ℋ (D.E → P)) (x : ℋ (D.E → X 4)) :
    Prop extends Here C (x D.x) where
  map : Map D (C.base C.clock) π
  fits : D.Fits x (T.s.core T.R)

variable {x : ℋ (D.E → X 4)}

namespace Site
variable (S : Site C D π x)
include S

theorem d (i : Fin 4) : D.D (fun z ↦ x z i) (T.s.core T.R i)⁻¹ :=
  (Gauge.Drift.coord_self i (by dominance only [C.v.core i])).comp S.fits

theorem place : Place C D π (fun z ↦ x z 0) :=
  ⟨S.map, S.label, S.d 0⟩

theorem time : C.Time D (fun z ↦ x z 3) :=
  ⟨S.ok, S.d 3⟩

theorem mag : D.D (fun z ↦ magnify T.s (x z)) 1 := by
  have d : D.D (fun z ↦ xx (x z)) T.s.ℓ := by
    refine .pi fun i ↦ ?_
    simpa only [xx, Span.core, ixt_tx, inv_inv] using S.d (tx i)
  exact drift_smul d (by dominance only)

theorem withTime (y : ℋ ℝ) :
    Site C (D.more y (fun _ ↦ T.R)) (fun z ↦ π z.1) (fun z ↦ x z.1) where
  toHere := S.toHere
  map := (D.drop y _).thenMap S.map
  fits := (D.drop y _).pullFits S.fits

theorem init_fits : D.Fits (fun z ↦ Fin.init (x z)) (Fin.init (T.s.core T.R)) :=
  .of_inv fun i ↦ S.d i.castSucc

end Site

theorem Place.site (S : Place C D π u) (ht : C.Time D t)
    {Y : ℋ (D.E → X 2)} (dy : D.D Y 1)
    (hy : T.K.g.Dom (Y D.x) (T.s.B^2)) :
    Site C D π (fun z ↦ waist T.s (u z) (t z) (Y z)) where
  inside := C.v.core_in S.loc hy ht.ok.1
  ok := ht.ok
  label := S.same
  map := S.map
  fits := .of_inv fun i ↦ by
    cases i using tx_cases
    · exact S.drift
    · rename_i j
      have d' : D.D (fun z ↦ T.s.ℓ • Y z) T.s.ℓ := drift_smul dy (by dominance only)
      simp only [Axes.coord_pi, waist, Span.core, ixt_tx, inv_inv]
      exact d'.apply j
    · exact ht.d

theorem Here.fresh {x : ℋ (X 4)} (h : Here C x) (k : Map D (C.base C.clock) π) :
    Site C (D.more x (T.s.core T.R)) (fun z ↦ π z.1) (fun z ↦ z.2) where
  toHere := h
  map := (D.drop x _).thenMap k
  fits := D.fresh x _

theorem Here.boundary {y : ℋ (D.E → X 3)} {r : ℋ ℝ} (h : Here C (Fin.snoc (y D.x) r))
    (k : Map D (C.base C.clock) π) (hy : D.Fits y (Fin.init (T.s.core T.R))) :
    Site C D π (fun z ↦ Fin.snoc (y z) r) where
  toHere := h
  map := k
  fits := .of_inv fun i ↦ by
    simp only [Axes.coord_pi]
    cases i using Fin.lastCases
    · simp only [Fin.snoc_last]
      exact .const _
    · rename_i i
      simp only [Fin.snoc_castSucc]
      exact (Gauge.Drift.coord_self i (by
        simp only [Fin.init]; dominance only [C.v.core i.castSucc])).comp hy

/-! ## Boundary data -/

theorem init_waist (s : Span) (u t : ℝ) (Y : X 2) :
    Fin.init (waist s u t Y) = cross s u Y := by
  ext i
  fin_cases i <;> rfl

theorem snoc_cross (s : Span) (u t : ℝ) (Y : X 2) :
    Fin.snoc (cross s u Y) t = waist s u t Y := by
  ext i
  fin_cases i <;> rfl

theorem cross_mag {s : Span} (h : s.ℓ ≠ 0) (x : X 4) :
    cross s (x 0) (magnify s x) = Fin.init x := by
  rw [← init_waist _ _ (x 3), magnify, waist_inv h]

theorem snoc_init (x : X 4) : Fin.snoc (Fin.init x) (x 3) = x :=
  Fin.snoc_init_self x

/-- Carrier profiles that can be sampled at any visited point on
the slice at time r. Bounded by the stage mass there times `d`,
with transverse decay at scale h in magnified units.
Also allow reparameterization by any box map: we want to vary the
point while keeping independent variables for differentiating. -/
structure Input (C : Stage T p H A) (D : Box T.K ι) (π : ℋ (D.E → P))
    (r : ℋ (D.E → ℝ)) (b : ℋ (D.E → X 3 → ℂ)) (h d : ℋ ℝ) : Prop where
  hh : ScaleOK T h
  time : C.Time D r
  get {D' : Box T.K ι} {φ : ℋ (D'.E → D.E)} (k : Map D' D φ)
    {x : ℋ (D'.E → X 4)} (S : Site C D' (fun z ↦ π (φ z)) x)
    (he : Ev (∀ z, x z 3 = r (φ z))) (n : ℕ) :
    D'.S (fun z ↦ b (φ z) (Fin.init (x z)))
      (C.mass (x D'.x 3) * d / (1 + ‖magnify T.s (x D'.x)‖/|h|)^n)

namespace Input
variable {b : ℋ (D.E → X 3 → ℂ)} {h d : ℋ ℝ} (a : Input C D π r b h d)
include a

theorem pull (k : Map D' D φ) :
    Input C D' (fun z ↦ π (φ z)) (fun z ↦ r (φ z)) (fun z ↦ b (φ z)) h d where
  hh := a.hh
  time := a.time.pull k
  get m := a.get (m.thenMap k)

theorem seed (S : Place C D π u) :
    Seed D T.s.B h (fun z Y ↦ b z (cross T.s (u z) Y)) (C.mass (r D.x)*d) := by
  intro y hy n
  have k := D.drop y (fun _ ↦ 1)
  have hy' : T.K.g.Dom y (T.s.B^2) := by dominance only [C.v.sep, hy]
  have site := (S.pull k).site (a.time.pull k) (D.wide_d y) hy'
  have g := a.get k site (.all fun _ ↦ rfl) n
  dsimp only [more] at g
  simp only [init_waist] at g
  have e := C.v.ℓ_pos.mono fun h ↦ magnify_waist h.ne' (u D.x) (r D.x) y
  refine g.mono ?_
  evrw [e]
  exact .refl

theorem sym (S : Site C D π x) (n : ℕ) :
    D.S (fun z ↦ evolveTube (H (π z)).toQuad T.s h (r z) (b z) (x z))
      (C.mass (r D.x)*d*T.s.B^6 / (br T.s (x D.x))^n) :=
  (S.place.back a.hh).evolve_sym (a.seed S.place) a.time S.time S.mag n

theorem initial (S : Site C D π x) (he : Ev (∀ z, x z 3 = r z)) :
    D.Tiny (fun z ↦ evolveTube (H (π z)).toQuad T.s h (r z) (b z) (x z) -
      b z (Fin.init (x z))) (C.mass (x D.x 3)*d) := by
  have eq := he.mono fun h ↦ h D.x
  have ic (n : ℕ) :
      D.S (fun z ↦ b z (cross T.s (x z 0) (magnify T.s (x z))))
        (C.mass (r D.x)*d / (1 + ‖magnify T.s (x D.x)‖/T.s.B)^n) := by
    refine ((a.get D.refl S he n).mono ?_).congr ?_
    · evrw [eq]
      dominance only [C.v.sep, a.hh]
    · evt [C.v.ℓ_pos] with h
      filter_upwards with z
      rw [cross_mag h.ne']
  have err := (S.place.back a.hh).initial (a.seed S.place) a.time S.mag ic
  refine (err.mono ?_).congr ?_
  · evrw [eq]; exact .refl
  · evt [C.v.ℓ_pos, he] with h he
    filter_upwards with z
    rw [cross_mag h.ne', evolveTube, he]
    rfl

end Input

/-! ## Polarized beams -/

def prep (μ : Pol E) : (E →L[ℝ] E) →L[ℝ] Pol E :=
  (ContinuousLinearMap.compL ℝ _ _ _).flip μ

open Duhamel

theorem emit_mode [CompleteSpace E] {μ : Pol E} {H : Lead E} {s : Span}
    {j h r : ℝ} {b : X 3 → ℂ} {x : X 4}
    (hl : s.ℓ ≠ 0) (hb : s.B ≠ 0) (hj : j ≠ 0) (he : s.B/j = h)
    (hw : Ode.Coeff (fun t ↦ H.transGen (x 0, t)) r (x 3))
    (hreg : CAt 2 (emit μ H s h r b) x)
    (hg : let f := fun y ↦ b (cross s (x 0) y)
          let w := fun v : ST ↦ evolve H.toQuad s.B h (x 0) r v.1 f v.2
          CAt 2 w (x 3, magnify s x) ∧
            (blocks H.toQuad h (x 0) (x 3)).op w (x 3, magnify s x) = 0)
    (ψ : ℝ) :
    H.apply s (harm j (emit μ H s h r b)) (x, ψ) = 0 := by
  let w := fun v : ST ↦ evolve H.toQuad s.B h (x 0) r v.1 (fun y ↦ b (cross s (x 0) y)) v.2
  have eq : waist s (x 0) (x 3) (magnify s x) = x := waist_inv hl _
  have m : Mode s (x 0) j (fun t ↦ prep μ (H.trans (x 0) r t)) w
      (harm j (emit μ H s h r b)) (x 3) (magnify s x) ψ := by
    refine ⟨?_, ?_, hg.1⟩
    · intro t Y ψ
      dsimp only [harm, emit]
      rw [evolve_waist hl, mul_comm (w _)]
      rfl
    · rw [eq]
      exact harm_c j hreg
  have d := (prep μ).hasFDerivAt.comp_hasDerivAt _ hw.hasDerivAt
  have k := m.apply H hl hb hj d
  have op : (blocks H.toQuad h (x 0) (x 3)).op w (x 3, magnify s x) = 0 := hg.2
  rwa [eq, he, op, zero_mul, map_zero] at k

namespace Input
variable [CompleteSpace E] {b : ℋ (D.E → X 3 → ℂ)} {h d : ℋ ℝ} (a : Input C D π r b h d)
include a
variable (S : Site C D π x)
include S

section
variable (ho : C.Before (r D.x) (x D.x 3)) (μ : Pol E)
include ho

theorem emit_sym (n : ℕ) :
    D.S (fun z ↦ emit μ (H (π z)) T.s h (r z) (b z) (x z))
      (C.mass (x D.x 3)*d*T.s.B^6 / (br T.s (x D.x))^n) := by
  have w := (S.place.trans_sym a.time S.time ho).clm (prep μ)
  exact ((a.sym S n).bilinear w twistL).mono (by dominance only)

theorem emit_reg :
    D.Near (fun z ↦ CAt 2 (emit μ (H (π z)) T.s h (r z) (b z)) (x z)) := by
  have s := S.toHere.fresh S.map
  have c := ((a.pull (D.drop _ _)).emit_sym s ho μ 0).uc
  exact (D.refl.pair (Ev.all rfl) S.fits).pullNear (D.near_slice 2 _ c)

theorem emit_apply {j : ℋ ℝ} (hj : Ev (j ≠ 0)) (he : Ev (T.s.B/j = h)) :
    D.Near (fun z ↦ ∀ ψ,
      (H (π z)).apply T.s (harm j (emit μ (H (π z)) T.s h (r z) (b z))) (x z, ψ) = 0) := by
  have g := (S.place.back a.hh).equation (a.seed S.place) a.time S.time S.mag
  evt [S.place.trans_coeff a.time S.time, a.emit_reg S ho μ, g,
    C.v.ℓ_pos, C.v.B_pos, hj, he] with hw hr g hl hb hj he
  filter_upwards [hw, hr, g] with z hw hr g
  exact emit_mode hl.ne' hb.ne' hj he hw hr g

end

omit [CompleteSpace E] in
theorem emit_at (he : Ev (∀ z, x z 3 = r z)) (μ : Pol E) :
    D.Tiny (fun z ↦ emit μ (H (π z)) T.s h (r z) (b z) (x z) -
      twist μ (b z (Fin.init (x z)))) (C.mass (x D.x 3)*d) := by
  intro ε hε
  refine ((a.initial S he ε hε).clm (twist μ)).congr ?_
  evt [he]
  filter_upwards with z
  rw [emit, he, Lead.trans, Ode.prop_self, map_sub]
  rfl

end Input

theorem Site.bdry (S : Site C D π x) {r : ℋ ℝ} (he : Ev (x D.x 3 = r))
    {b : ℋ (P → X 3 → ℂ)} (hb : T.Bdry p b r A) (n : ℕ) :
    D.S (fun z ↦ b (π z) (Fin.init (x z)))
      (C.mass (x D.x 3) / br T.s (x D.x)^n) := by
  have k := hb (Fin.init (x D.x))
  unfold Test.J at k
  evrw [← he] at k
  simp only [snoc_init] at k
  have m := (S.place.at_map S.ok).pair (Ev.all rfl) S.init_fits
  exact (m.pull (k S.inside.1 (C.m+n))).mono (S.toHere.feed n)

theorem bdry_input (C : Stage T p H A) (D : Box T.K ι) (π : ℋ (D.E → P))
    {r : ℋ ℝ} (hr : C.ok r)
    {b : ℋ (P → X 3 → ℂ)} (hb : T.Bdry p b r A) :
    Input C D π (fun _ ↦ r) (fun z ↦ b (π z)) T.s.B 1 where
  hh := C.big
  time := C.W.fixed D hr
  get _ := fun S he n ↦ (S.bdry (he.mono fun h ↦ h _) hb n).mono (by
    unfold Stage.br; dominance only [C.v.B_pos])

end

open Stage Duhamel

/-! ## Chief harmonic -/

def Rotates (L : ℂ →L[ℝ] ℂ) : Prop :=
  ∀ z, L z = L 1 * z

theorem rotates_gen {H : Lead ℂ} {z : ℝ × ℝ} (h : Rotates (H.D z)) :
    Rotates (H.transGen z) := by
  intro c
  simp [Lead.transGen, Complex.real_smul]
  rw [h c]
  ring

theorem rotates_prop {G : ℝ → (ℂ →L[ℝ] ℂ)} {r t : ℝ} (h : Ode.Coeff G r t)
    (hg : ∀ y ∈ uIcc r t, Rotates (G y)) :
    Rotates (Ode.prop G r t) := by
  intro c
  have k : Ode.prop G r t 1 * c =
      Ode.prop G r t (Ode.prop G r r 1 * c) := by
    apply h.eq_prop_apply (f := fun v ↦ Ode.prop G r v 1 * c)
    intro v hv
    rw [hg v hv, ← mul_assoc, ← hg v hv]
    exact (((h.mono left_mem_uIcc hv).hasDerivAt_apply 1).mul_const c).hasDerivWithinAt
  simpa using k.symm

theorem chief_twice {s : Span} (h : s.ℓ ≠ 0) (H : Lead ℂ) (r l : ℝ)
    (b : X 3 → ℂ) (x : X 4)
    (hr : Ode.Coeff (fun y ↦ H.transGen (x 0, y)) r l)
    (ht : Ode.Coeff (fun y ↦ H.transGen (x 0, y)) l (x 3))
    (g : Rotates (H.trans (x 0) l (x 3))) :
    chief H s l (fun z ↦ chief H s r b (Fin.snoc z l)) x =
      H.trans (x 0) r (x 3) 1 *
        evolve H.toQuad s.B s.B (x 0) l (x 3)
          (evolve H.toQuad s.B s.B (x 0) r l (fun Y ↦ b (cross s (x 0) Y)))
          (magnify s x) := by
  rw [chief, evolveTube]
  simp only [snoc_cross, chief_waist h]
  have k : H.trans (x 0) l (x 3) (H.trans (x 0) r l 1) =
      H.trans (x 0) r (x 3) 1 :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) (hr.prop_trans ht)
  rw [evolve_mul, ← mul_assoc, ← g, k]
  rfl

variable [Fintype ι] {H : ℋ (P → Lead ℂ)}
  {C : Stage T p H A} {D : Box T.K ι} {π : ℋ (D.E → P)}
  {u r t : ℋ (D.E → ℝ)} {x : ℋ (D.E → X 4)}

theorem Place.rotates (S : Place C D π u) (ht : C.Time D t) (hc : T.Circular p H) :
    D.Near (fun z ↦ Rotates ((H (π z)).transGen (u z, t z))) :=
  ((S.axis_map ht).pullNear (hc _ (C.v.axisPt_in S.loc ht.ok.1))).imp
    (.all fun _ hz ↦ rotates_gen hz)

theorem Place.trans_rotates (S : Place C D π u) (hr : C.Time D r) (ht : C.Time D t)
    (hc : T.Circular p H) :
    D.Near (fun z ↦ Rotates ((H (π z)).trans (u z) (r z) (t z))) := by
  refine (((S.trans_coeff hr ht).and (D.near_interval (fun _ ↦ T.R)
    (p := fun z y ↦ Rotates ((H (π z)).transGen (u z, y)))
    hr.d.uc.continuous ht.d.uc.continuous (fun y hy ↦ ?_))).imp ?_)
  · exact (S.pull (D.drop y _)).rotates (C.W.fresh D (C.ok_seg hr.ok ht.ok hy)) hc
  · exact .all fun _ hz ↦ rotates_prop hz.1 hz.2

namespace Input
variable {b : ℋ (D.E → X 3 → ℂ)} (a : Input C D π r b T.s.B 1)
include a

theorem chief_sym (S : Site C D π x) (ho : C.Before (r D.x) (x D.x 3)) :
    D.S (fun z ↦ chief (H (π z)) T.s (r z) (b z) (x z))
      (A (x D.x)*T.R^100 * (T.s.rc (x D.x) * T.s.rh (x D.x))^C.m) :=
  (((S.place.trans_sym a.time S.time ho).eval (.fixed 1)).mul
    (a.sym S (2*C.m))).mono (by dominance only [S.toHere.readout, C.v.sep])

theorem chief_initial (S : Site C D π x) (he : Ev (∀ z, x z 3 = r z)) :
    D.Tiny (fun z ↦ chief (H (π z)) T.s (r z) (b z) (x z) -
      b z (Fin.init (x z))) (C.mass (x D.x 3)) := by
  refine ((a.initial S he).mono (by dominance only)).congr ?_
  evt [he]
  filter_upwards with z
  rw [chief, he, Lead.trans, Ode.prop_self]
  simp

theorem replay (S : Site C D π x) (ho : C.Before (r D.x) (x D.x 3))
    (hc : T.Circular p H) :
    D.Tiny (fun z ↦ chief (H (π z)) T.s T.s.lo
        (fun y ↦ chief (H (π z)) T.s (r z) (b z) (Fin.snoc y T.s.lo)) (x z) -
      chief (H (π z)) T.s (r z) (b z) (x z)) (C.mass (x D.x 3)) := by
  have hl := C.W.fixed D C.ok_lo
  have err := (S.place.back C.big).restart (a.seed S.place) a.time hl S.time S.mag
  have w := (S.place.trans_sym a.time S.time ho).eval (.fixed 1)
  intro ε hε
  refine ((w.mul (err ε hε)).mono (by dominance only)).congr ?_
  evt [C.v.ℓ_pos, S.place.trans_coeff a.time hl, S.place.trans_coeff hl S.time,
    S.place.trans_rotates hl S.time hc] with h g k rot
  filter_upwards [g, k, rot] with z g k rot
  rw [chief_twice h.ne' _ _ _ _ _ g k rot, mul_sub]
  rfl

end Input

/-- On a slice where polarization transport is complex-linear, the first
harmonic equation specializes to a pure complex mode equation on chief. -/
lemma chief_harm {H : Lead ℂ} {s : Span} {r : ℝ} {b : X 3 → ℂ} {x : X 4}
    (hg : ∀ᶠ y in 𝓝 x, Rotates (H.trans (y 0) r (y 3)))
    (he : ∀ ψ, H.apply s (harm 1 (emit (.id ℝ ℂ) H s s.B r b)) (x, ψ) = 0)
    (ψ : ℝ) :
    H.apply s (fun v ↦ Complex.exp (Complex.I*v.2) * chief H s r b v.1) (x, ψ) = 0 := by
  refine (H.apply_congr s ?_).trans (he ψ)
  filter_upwards [continuousAt_fst.eventually hg] with z hz
  simp only [harm, Complex.ofReal_one, mul_one]
  change _ = H.trans _ _ _ (_ * _)
  rw [hz, chief, mul_left_comm]

end LImpl.Para

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
