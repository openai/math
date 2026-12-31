module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.ShortMid
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketReadoutReading
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Steer
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Zone
import OAI.Analysis.AsymptoticField.MVT
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Short-stage stability

Control variations along layer paths during focusing through emission
in Paper II A16. This is for the auxiliary solver on the closed rail:
it reads the cylinder solution in the middle, and an end solution on
the ends.

* Before emission, and on the ends, the drift glides close enough to
  axial cruise to pay only bounded linear amplification — even across
  many time scales in focusing.
* On mid-cylinder through emission this may no longer hold, but the
  emitting wave solver left us a brake (good approximate labels).
  For the braking argument see `HarmonicTransfer.PacketReadoutReading`.
* Paths in this last window move so little axially that they stay in
  the middle (resp., ends) if starting there.

For this we don't need particle maps glued across the seam.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-! ## Moving on the full tile -/

namespace HarmonicTransfer.ThroughLayer

open Set Function Analysis.AsymptoticField ChamberSolution FiberEquations Segment Motion
open scoped FastPack FastEnds FastScroll
set_option autoImplicit false

namespace Steering

variable [Scale]

abbrev Flight := full.tile.dom
abbrev Focus := Flight ∩ {t | Early t}
abbrev Last := timeTile.dom

theorem left_sub : Flight ∩ Iic Time.start ⊆ Focus :=
  fun _ h => ⟨h.1, early_start.mono h.2⟩

theorem right_sub : Flight ∩ Ici Time.start ⊆ Last := by
  rintro t ⟨ht, h⟩
  by_cases he : Early t
  · exact Time.ordConnected.out Time.start_mem Time.zero_mem ⟨h, he.neg.le⟩
  · exact mem_last ht he

variable [Params] [FarApart]

theorem window {I} (o : IsOpen I) (h : I.OrdConnected) (s : I ⊆ Flight) :
    Steer.Window full.flimsy I where
  op := o
  ord := h
  span _ ht := (Segment.norm_le (s ht)).trans (by tfast)
  dom _ ht := full.flimsy_mem.mpr (s ht)
  wide hx ha :=
    have w : Steer.width ≤ ‖physK‖⁻¹ := by tfast
    ⟨⟨full.flimsyTime.zero_mem_cap, ⟨hx.trans w⟩⟩, ⟨ha.trans w⟩⟩
  radius := by change _ ≤ ‖ns (-0.002)‖; tfast

theorem flight : Steer.Window full.flimsy Flight :=
  window full.tile.isOpen full.win.ordConnected .rfl

theorem focus : Steer.Window full.flimsy Focus :=
  window (flight.op.inter isOpen_early)
    (flight.ord.inter ⟨fun _ _ _ ht _ h => Early.mono ht h.2⟩) inter_subset_left

theorem last : Steer.Window full.flimsy Last :=
  window timeTile.isOpen Time.ordConnected last_sub_full

/-! ## Pulling the velocity through the neck -/

variable [EmissionCurve]

abbrev lift (y : 𝓡) (q : 𝓡 × AsymptoticVector3) := Short.up (Site.ofVec q.1 y q.2)

section

variable {τ : Tile 𝓡} [FrameCap (τ.prod zTile)] [CellCap (τ.prod zTile)]

structure Boost (l : Motion τ.physS.qSlab) (t y : 𝓡) (x d : AsymptoticVector3) : Prop where
  axial : cre (l.u (lift y (t, x))) = EmissionCurve.g (x 0) * d 0 + U
  angle : cre (l.v (lift y (t, x))) = d 1
  speed : cre (l.w (lift y (t, x))) = d 2

omit [FarApart] in
theorem boost [EmissionCurve.Props] {p : Scroll full.flimsy}
    {z : ContinuationToEmission.State τ} {b i t y x}
    (h : Short.Reads (s := .full) p.story z b i (Site.ofVec t y x)) :
    Boost (z.motion b i) t y x (p.drift b i y t x) where
  angle := congrArg cre h.v.symm
  speed := congrArg cre h.w.symm
  axial := by
    have ne : (EmissionCurve.g (x 0) : 𝓒) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_algebraMap', EmissionCurve.norm_g]
      exact one_ne_zero
    have e : (z.motion b i).u (lift y (t, x)) - U =
        EmissionCurve.g (x 0) • p.story.film.u b i (Site.ofVec t y x) := by
      rw [Algebra.smul_def, mul_comm]
      exact (eq_div_iff ne |>.mp h.u).symm
    rw [sub_eq_iff_eq_add.mp e, map_add, map_smul, cre_ofReal]
    rfl

end

section

variable [EmissionCurve.Props] {q : 𝓡 × AsymptoticVector3}
omit [FarApart]

theorem slope (y) (h : Mid (q.2 0)) (t : 𝓡) (d : AsymptoticVector3) :
    HasRegularDerivAlongAt q (t, d) (lift y)
      (((((t, EmissionCurve.g (q.2 0) * d 0 + U * t), d 1), 0), 0), d 2) := by
  have v := HasRegularDerivAlongAt.id (x := q) (v := (t, d))
  have site : HasRegularDerivAlongAt q (t, d) (fun q => Site.ofVec q.1 y q.2) (Site.ofVec t 0 d) :=
    (((v.fst.prod (v.snd.apply 0)).prod (v.snd.apply 1)).prod (.const y)).prod (v.snd.apply 2)
  have e : dirDerivWithin univ (d 0) EmissionCurve.z (q.2 0) = EmissionCurve.g (q.2 0) * d 0 := by
    rw [← Neck.jac_eq h.core, Neck.jac_eq_dirDerivWithin h.core,
      dirDerivWithin_as_smul_deriv, deriv_as_dirDerivWithin,
      smul_eq_mul, mul_comm]
  rw [← e]
  exact (Short.cdat_up _ _).comp site

abbrev factor (q : 𝓡 × AsymptoticVector3) (j : Fin 3) :=
  if j = 0 then EmissionCurve.g (q.2 0) else 1

theorem column (y) (h : Mid (q.2 0)) (j) :
    HasRegularDerivAlongAt q (0, asymptoticUnitVec j) (lift y) (factor q j • advanceDir j) := by
  refine (slope y h 0 (asymptoticUnitVec j)).of_eq ?_
  fin_cases j <;> simp [asymptoticUnitVec, factor, Brake.axis, Prod.smul_mk]

end

/-! ## Joining stability estimates -/

variable [Layout]

/-- Everything needed from the regional solvers about this scroll, on block
`b` strip `i` and at fixed `y`. -/
structure Joins (p : Scroll full.flimsy)
    (c : ContinuationToEmission.State pre.tile) (k : ContinuationToEmission.State timeTile)
    (b : Block) (i : Strip) (y : 𝓡) : Prop where
  slim : p.Slim
  mem : y ∈ yBand.dom
  ends : ∃ tale, full.EndBounds tale ∧ full.Seq (full.zone Ends) p.story tale
  before : c.Before
  focus : ∀ t ∈ Focus, ∀ x ∈ qBand.space, Mid (x 0) →
    Boost (c.motion b i) t y x (p.drift b i y t x)
  ok : k.LayerOK
  brake : k.Brake
  last : ∀ t ∈ Last, ∀ x ∈ qBand.space, Mid (x 0) →
    Boost (k.motion b i) t y x (p.drift b i y t x)

variable [LayoutBounds] [EmissionCurve.Props]

namespace Joins

variable {p : Scroll full.flimsy} {c k b i y} (h : Joins p c k b i y)
variable {t : 𝓡} {x : AsymptoticVector3}
include h

local notation "drift" => p.drift b i y
local notation "cruise" => Memory.Atlas.v (Itin.lab b i)

/-- On the ends, the solver gives stronger estimates than needed for
gliding. -/
theorem glide_end (ht : t ∈ Flight) (hx : x ∈ qBand.space) (he : Ends (x 0)) :
    Steer.Glides (drift t x) (cruise (x 2)) t := by
  obtain ⟨r, g, e⟩ := h.ends
  let n := Site.ofVec t y x
  have hn := flight.mem h.mem ht hx
  have zone : n.1.1 ∈ full.zone Ends := ⟨hn.1.1, he⟩
  have eq {f g} (l : full.page.Layer (full.zone Ends) f g) :
      f b i n = g b i n := l _ zone b i y h.mem (x 2) hx
  have ta : Steer.tail t = Real.exp (-11) / tide n.1.1 := by
    rw [Steer.tail, max_comm]
    rfl
  have le : cost (-0.4) / tide n.1.1 ≤ Steer.tail t :=
    ta.symm ▸ div_le_div_of_nonneg_right (by tfast) (le_max_of_le_left (norm_nonneg _))
  constructor
  · have d := (g.u n.1.1 zone.1 b i y h.mem (x 2) hx).norm
    rw [Pi.sub_apply, Pi.sub_apply, TrigonometricField.sub_apply,
      cruise_apply _ _ _ (x := ((n.1.1, y), x 2)) hn] at d
    change ‖cre (p.story.film.u b i n) - _‖ ≤ _
    rw [eq e.film.u, ← cre_ofReal (cruise _), ← map_sub]
    exact (norm_cre_le _).trans (d.trans le)
  · change ‖cre (p.story.film.v b i n)‖ ≤ _
    rw [eq e.film.v]
    have nonneg : 0 ≤ cost (-0.4) / tide n.1.1 :=
      div_nonneg (Real.exp_nonneg _) (le_max_of_le_left (norm_nonneg _))
    exact (norm_cre_le _).trans ((g.v n.1.1 zone.1 b i y h.mem (x 2) hx).norm.trans
      ((div_le_self nonneg (EmissionCurve.one_le_r _)).trans le))
  · change cre (p.story.film.w b i n) = 0
    rw [eq e.film.w, g.w]
    exact map_zero _

theorem glide (ht : t ∈ Focus) (hx : x ∈ qBand.space) :
    Steer.Glides (drift t x) (cruise (x 2)) t := by
  rcases mid_or_ends (x 0) with hm | he
  swap; exact h.glide_end ht.1 hx he
  let a := lift y (t, x)
  have boost := h.focus t ht x hx hm
  have ha : a ∈ pre.tile.physS.qSlab.dom :=
    Short.up_mem (flight.mem h.mem ht.1 hx) (mem_pre ht.1 ht.2)
  have e : Early t := ht.2
  have ta : Steer.tail t = Real.exp (-11) / ‖t‖ := by
    rw [Steer.tail, max_eq_right e.norm_le]
  obtain ⟨hu, hv⟩ := h.before.glide b i a ha
  constructor
  · -- In unboosting we pick up an error from the small metric variation.
    let g := EmissionCurve.g (x 0)
    have eq : g * (drift t x 0 - cruise (x 2)) =
        cre ((c.motion b i).u a - design b i (x 2)) + (1 - g) * cruise (x 2) := by
      unfold a g
      rw [Itin.lab_v, map_sub, boost.axial, cre_ofReal]
      ring
    rw [← one_mul ‖_ - _‖, ← EmissionCurve.norm_g (x 0), ← norm_mul, eq, ta]
    refine um_add ((norm_cre_le _).trans hu.norm) ?_
    have dg : ‖1 - g‖ ≤ scalePowerNorm (-0.65) := by
      rw [norm_sub_rev, show g = _ from (Neck.jac_eq hm.core).symm]
      exact (Neck.jac_diff _).norm
    rw [norm_mul]
    trop [e.norm_le, Segment.norm_le ht.1, dg, (Itin.lab b i).speed _ hx]
  · rw [← boost.angle, ta]
    exact (norm_cre_le _).trans hv.norm
  · rw [← boost.speed, h.before.w, TrigonometricField.zero_apply, map_zero]

/-- Short axial travel will keep the emission paths in the region. -/
theorem speed (ht : t ∈ Last) (hx : x ∈ qBand.space) :
    ‖drift t x 0‖ ≤ scalePowerNorm 0.01 := by
  rcases mid_or_ends (x 0) with hm | he
  · rw [← one_mul ‖_‖, ← EmissionCurve.norm_g (x 0), ← norm_mul,
      ← sub_eq_iff_eq_add.mpr (h.last t ht x hx hm).axial]
    refine um_sub ?_ (by tfast)
    exact (norm_cre_le _).trans (((k.motion b i).u.norm_apply_le _).trans
      ((h.ok.size .u b i).trans (by tfast)))
  · exact um_stay (((Itin.lab b i).speed _ hx).trans (by tfast))
      ((h.glide_end (last_sub_full ht) hx he).axial.trans (by trop []))

abbrev middle := (Last ×ˢ qBand.space) ∩ {q | Mid (q.2 0)}

omit [LayoutBounds] in
theorem links : Brake.Links (k.motion b i) middle drift (lift y) factor where
  u := h.ok.real .u b i
  v_real := h.ok.real .v b i
  w := h.ok.real .w b i
  maps _ hq := Short.up_mem (Steering.last.mem h.mem hq.1.1 hq.1.2) hq.1.1
  reg := Short.regular_up.after (reg_ofVec y middle)
  drives q hq := by
    have e := h.last _ hq.1.1 _ hq.1.2 hq.2
    refine (slope y hq.2 1 (drift q.1 q.2)).of_eq ?_
    rcases q with ⟨t, x⟩
    rw [direction, mul_one, e.axial, e.angle, e.speed]
  column _ hq := column y hq.2
  unit _ _ j := by rw [factor]; split; exact EmissionCurve.norm_g _; exact norm_one

theorem emission : qBand.Ferries Last drift Steer.price := by
  have win := Steering.last
  refine .mk win.ord win.op (win.reg h.mem) (fun s hs t ht a ha hm => ?_)
  have si := win.ord.uIcc_subset hs ht
  have span {r} (hr : r ∈ Last) := um_sub (Time.norm_le hr) (Time.norm_le hs)
  have travel (r) (hr : r ∈ uIcc s t) : ‖a r 0 - a s 0‖ ≤ buffer := by
    have sub := uIcc_subset_uIcc_left hr
    refine ((ha.ni.apply 0).mono sub |>.norm_sub_le' (f' := fun u => drift u (a u) 0)
      (fun _ hu => (hasDerivWithinAt_pi.mp (ha.deriv _ (sub hu)) 0).mono sub)
      (fun _ hu => h.speed (si (sub hu)) (hm (sub hu)))).trans ?_
    exact (mul_le_mul_of_nonneg_right (span (si hr)) (Real.exp_nonneg _)).trans (by tfast)
  rcases mid_or_ends (a s 0) with md | en
  · have op : IsOpen middle := (win.op.prod qBand.open_space).inter
      (broad_mid.isOpen.preimage (by fun_prop : Continuous fun q : 𝓡 × AsymptoticVector3 => q.2 0))
    obtain ⟨_, _, back, real, size, err⟩ := h.brake b i
    have test := h.links.test ⟨back, real, size, err⟩ op
      ((win.reg h.mem).mono inter_subset_left)
      ha (fun _ hr => ⟨⟨si hr, hm hr⟩, broad_mid (travel _ hr) md⟩) (span ht)
    exact fun _ hz => (test _ hz).trans (mul_le_mul_of_nonneg_right (by tfast) (norm_nonneg _))
  · refine win.test h.mem h.slim cruise ha si hm (fun r hr x hx he => ?_)
    have d : ‖x 0 - a r 0‖ ≤ buffer :=
      (norm_le_pi_norm (x - a r) 0).trans (he.trans (by tfast))
    exact h.glide_end (last_sub_full (si hr)) hx
      (broad_ends d (broad_ends (travel _ hr) en))

theorem stable : qBand.Ferries Flight drift fare :=
  have n : 1 ≤ Steer.price := by tfast
  have pre := Steering.focus.ferries h.mem h.slim cruise (fun _ ht _ hx => h.glide ht hx)
  ((pre.mono left_sub le_rfl).glue (h.emission.mono right_sub le_rfl)
    flight.ord flight.op (flight.reg h.mem) n n).mono .rfl (by tfast)

end Joins
end Steering

public theorem stepShortFerries :
    WStep (FarApart ShortOK ShortMid HarpOK ContinuationToEmission.BridgeOK
      LayoutBounds EmissionCurve.Props)
      (: ShortFerries) := by
  filter_upwards
  intros
  constructor
  intro r hr b i y hy
  have g := hr.good full
  have h := ContinuationToEmission.BridgeOK.solves _ hr.call
  exact Steering.Joins.stable {
    slim := g.slim
    mem := hy
    ends := g.ends
    before := h.before
    focus := fun _ ht _ hx hm =>
      Steering.boost (ShortMid.early hr b i _ (Steering.focus.mem hy ht hx) hm ht.2)
    ok := h.last.layer
    brake := h.last.brake
    last := fun _ ht _ hx hm =>
      Steering.boost (ShortMid.emission hr b i _ (Steering.last.mem hy ht hx) hm ht)
  }

end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
