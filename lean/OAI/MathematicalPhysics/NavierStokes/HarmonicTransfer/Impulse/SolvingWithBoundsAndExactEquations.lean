module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.Dock.FittingJumpOperatorToNarrowTile
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.Premise
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Column.Realize
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.Compass
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Resize
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Vacuum
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-! # Solving with bounds and exact equations -/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Impulse
open Analysis.AsymptoticField Set Filter Topology TrigonometricField FiberEquations
open scoped FastPack

/-! ## The full Box of estimates -/

namespace Dock

open EmissionCurve.Shoal (et ex ea)

variable [Scale]

lemma cap_rate {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X}
    {r : ℝ} (hr : 0 < r) {v : X}
    (d : ∀ s : 𝓡, ‖s‖ ≤ r⁻¹ → s • v ∈ a.cap) (f : TrigonometricField a) :
    ‖pd v f‖ ≤ r * ‖f‖ := by
  let s := cpowN (Real.log (r⁻¹))
  have n : ‖s‖ = r⁻¹ := (norm_cpowN _).trans (Real.exp_log (inv_pos.mpr hr))
  have h := pd_bound (d s n.le) f
  rw [pd_smul_dir, norm_smul, n, inv_mul_le_iff₀ hr] at h
  exact h

variable [Params]

abbrev Slab := TrigonometricField tile.qSlab

lemma face_cap (i : Bool) (s : 𝓡) (hs : ‖s‖ ≤ raw⁻¹) : s • lane i ∈ tile.cap := by
  exact lane_dir clock.zero_mem_cap i (hs.trans (show raw⁻¹ ≤ ‖physK‖⁻¹ by tfast))

lemma slab_cap (v : Node) {s : 𝓡} (h : s • v ∈ tile.cap) :
    s • ((v, 0), 0) ∈ tile.qSlab.cap := by
  rw [show s • ((v, (0 : 𝓡)), (0 : 𝓡)) = ((s • v, 0), 0) by simp]
  exact ⟨⟨h, yBand.tile.zero_mem_cap⟩, tile.qBand.tile.zero_mem_cap⟩

lemma slab_raw (i : Bool) (f : Slab) :
    ‖pd ((lane i, 0), 0) f‖ ≤ raw * ‖f‖ :=
  cap_rate (by tfast) (fun _ hs => slab_cap _ (face_cap i _ hs)) f

lemma slab_q (f : Slab) : ‖pd (0, 1) f‖ ≤ raw * ‖f‖ := by
  apply cap_rate (by tfast)
  intro s hs
  rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  exact ⟨tile.ySlab.zero_mem_cap, hs.trans (show raw⁻¹ ≤ ‖ns (-0.002)‖ by tfast)⟩

variable [FarApart]

lemma ground_cap (s : 𝓡) (hs : ‖s‖ ≤ ceiling⁻¹) : s • et ∈ tile.cap := by
  rw [show s • et = ((s, 0), 0) by simp [et]]
  exact ⟨⟨hs.trans (show ceiling⁻¹ ≤ timeWidth by rw [timeWidth_eq]; tfast),
    physAxis.zero_mem_cap⟩, physAxis.zero_mem_cap⟩

lemma sky_cap (s : 𝓡) (hs : ‖s‖ ≤ ceiling⁻¹) : s • (et, 0) ∈ tile.sky.cap := by
  rw [Prod.smul_mk, smul_zero]
  exact ⟨ground_cap s hs, Column.heightTile.zero_mem_cap⟩

variable [EmissionCurve]

lemma height : Jet float (fun _ => col.H) 1 low := by
  have hz : col.dt col.H = 0 := col.D_H .time
  have h : highLoom.major.Fits col.H := by
    refine ⟨Cloth.Mild.of_zero ?_, ?_, ?_, Rate.of_pd_eq_zero (fun _ _ => (rate_pos _).le) hz⟩
    · rintro (_ | _)
      · exact col.D_H .space
      · exact col.D_H .angle
    · intro i q hq hq'
      rw [Column.fld_H _ _ _ hq', Column.fld_H _ _ _ hq]
      exact congrArg _ (add_zero q.2)
    · exact TrigonometricField.ext fun _ hx => by rw [star_apply, Column.fld_H _ _ _ hx]; simp
  refine ⟨h.good (TrigonometricField.norm_le (fun x hx => ?_)), ?_⟩
  · rw [Column.fld_H _ _ _ hx]
    simpa using (show ‖x.2‖ ≤ 1 from (le_of_lt hx.2).trans Column.reach_lt_one.le)
  · simp only [hz]
    exact Good.zero.mono (by tfast)

lemma cloud_dh : Works float.m float.m col.dh Column.reach⁻¹ :=
  highLoom.major.pd_works _ (by tfast) (fun f _ => col.norm_dh f)

lemma gust : Gust walk.m float.m col.toTube :=
  ⟨Weave.slice_works loom _, cloud_dh⟩

variable [PagesTheory] (S : Spine loom)

lemma gust_layer :
    Gust (swim S).m float.m (col.layer page) :=
  ⟨(lift S).toWorks.cheap_comp gust.tr, cloud_dh⟩

omit [PagesTheory] in
lemma dt_back (f : Layer) : page.dtL (platform.retL f) = f := by
  funext b i
  rw [fld_dtL]
  change pd _ (Spine.back loom f b i) = _
  rw [Spine.back, stripMap_apply]
  exact loom.q.time.pd_prim (loom.q.span.symm ▸ start_mem) _

variable [EmissionCurve.Props]

/-- Concrete estimate interface on these three algebras with given micro class. -/
abbrev ferry : Box platform where
  b := walk
  l := swim S
  c := float

  base := base_metric
  sky := cloud_metric
  layer := layer_metric S

  dx := ⟨Weave.horizontal loom false, pd_comm et ex⟩
  da := ⟨Weave.horizontal loom true, pd_comm et ea⟩
  dxL := ⟨S.derivative (by tfast) _ (slab_raw false), page.dtL_dxL⟩
  daL := ⟨S.derivative (by tfast) _ (slab_raw true), page.dtL_daL⟩
  dq := ⟨S.derivative (by tfast) _ slab_q, fun _ => (page.dq_dtL _).symm⟩
  dh := cloud_dh

  lift := lift S
  dx_lift := page.dxL_lift
  da_lift := page.daL_lift

  mount := ⟨S.mount, page.dtL_mount⟩
  total := ⟨S.total, page.dt_total⟩
  norm_mount f := (Stack.cost_norm f).1
  norm_total f := (Stack.cost_norm f).2
  tame f hf i D hD := by
    have h := ((Spine.pair (s := S) hf).fits i).member
    rcases hD with rfl | rfl
    · exact h.tame false (slab_raw false)
    · exact h.tame true (slab_raw true)

  height := height
  tr := gust.tr
  eval := gust.eval
  evalL := (gust_layer S).eval
  prim := gust.prim
  evalJet := Gust.evalJet (w := walk) (v := float) gust (col.pair_dt page)
  dtPrim := Gust.dt_prim (w := walk) (v := float) gust (col.pair_dt page)

  ret := loom.major.ret
  retL := S.back_works
  dt_ret := axis.pd_prim start_mem
  dt_retL := dt_back

  jump := jump_jet

lemma lapel : Lapel (ferry S) where
  fresh h := Weave.fresh (A := loom.major) h
  freshL h := S.fresh h
  ret := (Spine.back loom).opNorm_le_bound (by tfast) (Spine.back_le loom)
  jump_zero := jump_zero

lemma budget : Budget (ferry S) where
  dt := loom.major.pd_works _ (by tfast)
    (fun f _ => cap_rate (by tfast) ground_cap f)
  dtL := S.derivative (by tfast) _ (cap_rate (by tfast)
    (fun _ hs => slab_cap _ (ground_cap _ hs)))
  dtC := highLoom.major.pd_works _ (by tfast)
    (fun f _ => cap_rate (by tfast) sky_cap f)
  R := (layer_R S).mono (by tfast)

end Dock

/-! ## Jump relations on the narrow tile -/

section

namespace Dock

open EmissionCurve.Shoal (et ex ea)

open EmissionCurve

variable [Scale] [Params]

lemma wide_tile : SameArea tile.dom wide tile :=
  ⟨tile.isOpen, Subset.rfl, Subset.rfl⟩

lemma sees [FarApart] [EmissionCurve] : platform.Sees :=
  fun h => TrigonometricField.ext fun _ hx => h _ hx.1 _ hx.2

variable [EmissionCurve] (j x a : Ground) (s : Side)

lemma same_jump : SameAir tile.dom (EmissionCurve.solve s (pair j x a)) (jump j x a s) := by
  have h f : SameSky tile.dom f (narrowC f) :=
    fun p hp y hy => (narrowC_apply f (x := (p, y)) ⟨hp, hy⟩).symm
  exact ⟨h _, h _, h _, h _⟩

lemma trace_jump : narrowB ((columnF wide).tr (EmissionCurve.solve s (pair j x a)).φ) =
    col.tr (jump j x a s).φ :=
  TrigonometricField.ext fun _ hx => (narrowB_apply _ hx).trans ((wide_tile.flatPass et ex ea).tr
    (f := (EmissionCurve.solve s (pair j x a)).φ) (g := (jump j x a s).φ)
    (same_jump j x a s).φ _ hx)

variable [FarApart] [Props]

lemma flux_jump : narrowB ((columnF wide).N (surface wide) (EmissionCurve.solve s (pair j x a)).v) =
    col.N (surface tile) (jump j x a s).v := by
  have f := wide_tile.flatPass et ex ea
  exact TrigonometricField.ext fun _ hx => (narrowB_apply _ hx).trans (f.tr (f.fluxH
    (same_surface wide_tile.left wide_tile.right)
    (same_jump j x a s)) _ hx)

lemma jump_clear : platform.Clear (jump j x a s) :=
  wide_tile.vacuum (same_surface wide_tile.left wide_tile.right) (same_jump j x a s)
    (JumpSolver.vacuum ..)

namespace ClearPair
variable {j x a} (h : ClearPair j x a)
include h

lemma trace :
    col.tr (jump j x a .outer).φ - col.tr (jump j x a .inner).φ = j := by
  rw [← trace_jump, ← trace_jump, ← map_sub,
    JumpSolver.potential_jump (f := pair j x a) h.rounds.1]
  exact narrow_widen h.j

lemma flux :
    col.N (surface tile) (jump j x a .outer).v -
      col.N (surface tile) (jump j x a .inner).v = swept x a := by
  rw [← flux_jump, ← flux_jump, ← map_sub,
    JumpSolver.flux_jump (f := pair j x a) h.rounds.2]
  exact h.narrow_snd

end ClearPair

end Dock

variable [Scale]

lemma Scene.jumped {p : Setup} (z : Scene p) (i : Air p.C) (d : State p)
    (j x a : p.B)
    (hj : p.c.tr (p.jump j x a .outer).φ - p.c.tr (p.jump j x a .inner).φ = j)
    (hN : p.ri * (p.c.N p.w (p.jump j x a .outer).v -
      p.c.N p.w (p.jump j x a .inner).v) = p.base.div x a)
    (ej : p.ret (d .j) = j) (ex : p.ret (d .lx) = x) (ea : p.ret (d .la) = a) :
    z.Jumped (z.adjust i d) d := by
  subst j x a
  constructor
  · simp only [j, ref, adjust, Air.φ, Prod.fst_add, map_add]
    rw [add_sub_add_comm, hj]
  · rw [mul_sub] at hN
    rw [← hN]
    simp only [N, adjust, Air.v, Prod.snd_add, Column.N_map, map_add, mul_add]
    exact add_sub_add_comm ..

namespace Dock

variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]

lemma jumped (z : Scene platform) (i) (d : State platform)
    (h : ClearPair (platform.ret (d .j)) (platform.ret (d .lx)) (platform.ret (d .la))) :
    z.Jumped (z.adjust i d) d := by
  refine z.jumped i d _ _ _ h.trace ?_ rfl rfl rfl
  rw [right.div_eq]
  exact congrArg _ h.flux

end Dock

end

/-!
## Launching the kick response

Combining the exact system, the small-time estimates, and a final
sharpness gain on the jump.
-/

/-! ### Sharpness via an auxiliary analytic disc -/

def fleck := scalePowerNorm (-1.60)

section

variable [Scale] {A : Space} {m : Mood A} {f : Probe → A}

private def dot : 𝓡 := ns (-1.60)

private lemma dot_norm : ‖dot‖ = fleck := norm_cpowN _

private lemma dot_ne : dot ≠ 0 := (cpowN_pos _).ne'

private lemma amplify (h : Good m f fleck) {x : 𝓡} (hx : ‖x‖ < 1) :
    Good m (fun p => (p.1 * dot⁻¹) • f (x, p.2)) pocket where
  disc b := (Disc.id.mul (Disc.const _)).smul (Disc.const (f (x, b)))
  mem {z} _ := m.alg.toSubmodule.smul_mem (z * dot⁻¹) (h.mem hx)
  norm hz b := by
    rw [norm_smul, norm_mul, norm_inv, dot_norm]
    exact (mul_le_mul (mul_le_of_le_one_left (by tfast) hz.le) (h.norm hx b)
      (norm_nonneg _) (by tfast)).trans (by tfast)

variable {s : Setup} {X : Box s} {z : Probe → Scene s} {i : Probe → Air s.C}

lemma Safe.tight (h : Safe X z) (l : Lapel X)
    (h₀ : ∀ p, Live p → (z p).inc = 0)
    (hi : Trio X.c.m (fun p => (i p).v) fleck) (r : Reg) :
    Good (X.mood r) (fun p => solve (z p) (i p) r) (fleck * cap r) := by
  refine ((h.solve_within (hi.mono (by tfast))).1 r).cost ?_
  rintro ⟨x, b⟩ hx
  let g (p : Probe) := (p.1 * dot⁻¹) • i (x, p.2)
  have hg : Trio X.c.m (fun p => (g p).v) pocket :=
    ⟨amplify hi.r hx, amplify hi.z hx, amplify hi.a hx⟩
  have k := ((h.reparam ⟨.const x, fun _ _ => hx⟩).solve_within hg).1 r
  have hy := (k.disc b).norm_sub_zero_le (fun y hy => k.norm hy b)
    (z := dot) (dot_norm.trans_lt (by tfast))
  have e : g (0, b) = (z (x, b)).inc := by simp [g, h₀ (x, b) hx]
  have e' : g (dot, b) = i (x, b) := by simp [g, dot_ne]
  dsimp only at hy
  rwa [e, e', solve_idle _ l.jump_zero, Pi.zero_apply, sub_zero, dot_norm] at hy

end

namespace Dock
variable [Scale] [Params] [FarApart] [EmissionCurve]

/-- Input of the impulse solve. -/
structure Kit where
  draft : Draft platform
  wind : Air Cloud

namespace Kit

variable (k : Kit)

def rates := solve k.draft.raw k.wind
/-- Corrected scene. -/
def finish := play k.draft.raw k.wind

def lip : Ground := platform.ret (k.rates .j)
def drift : Ground := platform.ret (k.rates .lx)
def sway : Ground := platform.ret (k.rates .la)
/-- Jump correction, via integrated increments for j, lx, la (lip, drift, sway). -/
def mark := pair k.lip k.drift k.sway

lemma rest (h : k.wind = 0) : k.finish = k.draft.raw := by
  rw [finish, h]
  exact play_idle _ jump_zero

lemma rates_rest (h : k.wind = 0) : k.rates = 0 := by
  rw [rates, h]
  exact solve_idle _ jump_zero

lemma mark_rest (h : k.wind = 0) : k.mark = 0 := by
  rw [mark, lip, drift, sway, k.rates_rest h]
  simp only [Pi.zero_apply, map_zero, pair_zero]

end Kit

structure Puff (i : Probe → Air Cloud) : Prop where
  speed : Trio float.m (fun p => (i p).v) fleck
  pot : Good highLoom.major.mood (fun p => (i p).φ) purse
  clear : ∀ p, Live p → platform.Clear (i p)
  rest : ∀ z : 𝓡, ‖z‖ < 1 → i (z, false) = 0

variable [EmissionCurve.Props] [PagesTheory] (S : Spine loom)

/-- Criterion for a disc pair of inputs. -/
structure Launch (k : Probe → Kit) : Prop where
  deck : Ready (ferry S) (fun p => (k p).draft)
  puff : Puff (fun p => (k p).wind)
  clear : ∀ p, Live p → ∀ s, platform.Clear ((k p).draft.air s)
  sync : ∀ z : 𝓡, ‖z‖ < 1 → (k (z, false)).draft = (k (z, true)).draft

namespace Launch
variable {S} {k : Probe → Kit} (h : Launch S k)
include h

lemma wind : Trio (ferry S).c.m (fun p => (k p).wind.v) pocket :=
  h.puff.speed.mono (by tfast)

lemma before : Seal (ferry S) (fun p => (k p).draft.raw) :=
  h.deck.sealed (budget S)

lemma after : Seal (ferry S) (fun p => (k p).finish) :=
  h.before.play h.wind h.puff.pot

lemma rates (r : Reg) :
    Good ((ferry S).mood r) (fun p => (k p).rates r) (fleck * cap r) :=
  h.before.tight (lapel S) (fun _ _ => rfl) h.puff.speed r

abbrev Edge (f : Probe → Ground) := Jet walk f (scalePowerNorm (-2.45)) (fleck * jumpCap)

lemma lip : Edge (fun p => (k p).lip) :=
  ((ferry S).retMap (h.rates .j)).mono (by tfast) le_rfl

lemma drift : Edge (fun p => (k p).drift) :=
  ((ferry S).retMap (h.rates .lx)).mono (by tfast) le_rfl

lemma sway : Edge (fun p => (k p).sway) :=
  ((ferry S).retMap (h.rates .la)).mono (by tfast) le_rfl

lemma marked {p} (hp : Live p) :
    ClearPair (k p).lip (k p).drift (k p).sway :=
  Dock.clear h.lip.val h.drift.val h.sway.val hp p.2

lemma mark_disc (b) : Disc (fun z => (k (z, b)).mark) :=
  disc_pair (h.lip.val.disc b) (h.drift.val.disc b) (h.sway.val.disc b)
    (fun _ hz => h.marked hz)

lemma charge {p} (hp : Live p) :
    ∃ F g, ∀ t ∈ clock.dom,
      EmissionCurve.Shoal.Budget (k p).mark 0 F g t (steps t) ‖K‖⁻¹ ‖K‖⁻¹ (scalePowerNorm (-2.45)) :=
  ⟨_, _, (h.marked hp).budget (h.lip.val.norm hp p.2) (h.drift.val.norm hp p.2)
    (h.sway.val.norm hp p.2)⟩

lemma mark_derivative {p} (hp : Live p) :
    ‖EmissionCurve.Shoal.derivative (k p).mark‖ ≤ scalePowerNorm (-0.2) := by
  rw [Kit.mark, (h.marked hp).derivative]
  exact ((Dock.clear h.lip.dt h.drift.dt h.sway.dt hp p.2).norm (h.lip.dt.norm hp p.2)
    (h.drift.dt.norm hp p.2) (h.sway.dt.norm hp p.2)).trans (by tfast)

lemma blank {z : 𝓡} (hz : ‖z‖ < 1)
    {p} (hp : p ∈ tile.dom) (he : p.1.1 ≤ start) :
    (k (z, true)).mark.1 p = 0 ∧ (k (z, true)).mark.2 p = 0 := by
  have e := pair_meets (Weave.pair (h.lip.val.mem hz)) (Weave.pair (h.drift.val.mem hz))
    (Weave.pair (h.sway.val.mem hz)) hp he
  change (k (z, false)).mark.1 p = _ ∧ (k (z, false)).mark.2 p = _ at e
  rw [Kit.mark_rest _ (h.puff.rest _ hz)] at e
  exact ⟨e.1.symm, e.2.symm⟩

lemma clear_after {p} (hp : Live p) (s) : platform.Clear ((k p).finish.air s) :=
  (h.clear _ hp s).add (jump_clear ..)

lemma clear_wind {p} (hp : Live p) : platform.Clear (k p).finish.inc :=
  h.puff.clear _ hp

omit h in
private lemma desk (y : Scene platform) (s : y.Small) (i : platform.Clear y.inc)
    (a : ∀ v, platform.Clear (y.air v)) : y.Desk := y.desk s i sees a

lemma before_exact {p} (hp : Live p) :
    let d := (k p).draft
    d.raw.Rates ∧ d.raw.Constraints ∧ d.raw.story = d.story := by
  intro d
  have v := h.deck.valid _ hp
  have sm := h.before.small hp
  exact baseline.exact_rates d.story d.coeff d.air
    (desk d.raw sm (by change platform.Clear 0; exact Column.Vacuum.zero)
      (h.clear _ hp))
    sm v.quiet v.laws v.traces

lemma false_end {z : 𝓡} (hz : ‖z‖ < 1) :
    (k (z, false)).finish = (k (z, true)).draft.raw := by
  rw [Kit.rest _ (h.puff.rest _ hz), h.sync _ hz]

lemma story_false {z : 𝓡} (hz : ‖z‖ < 1) :
    (k (z, false)).finish.story = (k (z, true)).draft.story := by
  rw [h.false_end hz]
  exact (h.before_exact (p := (z, true)) hz).2.2

lemma after_exact {z : 𝓡} (hz : ‖z‖ < 1) :
    let y := (k (z, true)).finish
    y.Rates ∧ y.Constraints := by
  have b := h.before_exact (p := (z, true)) hz
  exact (lapel S).play_exact h.before.toSafe h.wind z hz
    (congrArg Draft.raw (h.sync _ hz)) (h.puff.rest z hz) b.1 b.2.1
    (jumped _ _ _ (h.marked (p := (z, true)) hz))

lemma chronicles {z : 𝓡} (hz : ‖z‖ < 1) :
    let y := (k (z, true)).finish
    y.Chronicles y.story := by
  intro y
  have sm : y.Small := h.after.small hz
  have d := desk y sm (h.clear_wind hz) (h.clear_after hz)
  exact y.chronicles d sm (h.deck.valid (z, true) hz).quiet
    (h.after_exact hz).1 (h.after_exact hz).2

end Launch
end Dock

end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes
