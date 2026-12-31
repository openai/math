module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransport.Forge.HorizontalSolver
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.AxisymmetricTransport.Forge

open Analysis.AsymptoticField Packet Memory
open scoped FastPack

variable [Scale] [Challenge]
  {w : Span} [CellCap w.slab]

abbrev oneFee : Clock → ℝ := fun _ => 1

theorem Moment.base {m : w.slab.Vol} (hm : Moment m) : Load m Clock.depth := by
  have h := hm oneFee oneFee (fun _ => zero_le_one) (fun _ => zero_le_one)
    1 (fun _ _ _ => Price.one) (fun _ _ => Price.one)
  rw [mul_one] at h
  exact h.mono fun _ => by cost_le

theorem Price.lift {f : Packet w.slab} {p} (hf : Price f p) (b i) :
    Price (liftV f b i) p := by rw [liftV_apply]; exact hf.liftY.liftQ

/-! ## Low vacuum -/

-- Leverage slow axial vacuum bounds: in particular the outer trace
-- potential is smaller than the inner flux scale, while the inner
-- trace potential returns the leading -2 times the inner flux.
structure Gate (s : Side) (y f : Packet w.slab) : Prop where
  height : Price (y - ExteriorPotential.half) (fun _ => thin)
  flux : Price f oneFee
  inner : s = .inner → Price f Clock.flux

namespace Gate

variable {s : Side} {y f : Packet w.slab} (h : Gate s y f)

def rate (s : Side) : Clock → ℝ :=
  match s with
  | .inner => Clock.flux
  | .outer => Clock.k

variable [Scope w]

theorem space (w : Span) [CellCap w.slab] [Scope w] : ExteriorPotential.SpaceOK w.tile rateZ :=
  ⟨(square w).z, fun {_} _ {_ _} _ => le_rfl⟩

include h

omit [CellCap w.slab] [Scope w] in
theorem valid : ExteriorPotential.Valid y := h.height.valid fun _ => le_rfl

omit [CellCap w.slab] [Scope w] in
theorem price : Price y oneFee := h.height.center fun _ => by tfast

variable [Vacuum] [ExRad] [ExteriorPotential.LowSize]

theorem slice {t} (ht : t ∈ w.tile.dom) :
    ExteriorPotential.ThinBounds s t (tick t).k thin (rate s (tick t)) y f := by
  have hy := h.price.horizontal
  have hf := h.flux.horizontal
  refine ExteriorPotential.thin ⟨ht, space w, fun _ => le_rfl, by cost_le⟩ h.valid ⟨hy.low, hy.z⟩
    ⟨hf.low, hf.z⟩ (fun i z => h.height.apply (w.slab_mem.mpr ht) i) ?_
  intro i z
  have hz : (t, z) ∈ w.slab.dom := w.slab_mem.mpr ht
  cases s with
  | inner =>
    rw [ite_eq_right (by simp)]
    exact (h.inner rfl).apply hz i
  | outer =>
    split
    · exact (h.flux.apply hz i).trans (by unfold rate; cost_le)
    · rename_i hi
      rw [h.flux.single.sole i (by rintro rfl; simp at hi)]
      simpa [rate] using (tick t).k_pos.le

variable [ExteriorPotential.Global] [ExteriorPotential.LowQual]

omit [ExRad] [ExteriorPotential.LowSize] in
theorem carry {g : Packet w.slab → Packet w.slab → Packet w.slab}
    (use : ∀ P, ExteriorPotential.Outputs P → P g) :
    Single (g y f) ∧ Horizontal rateT rateZ (g y f) :=
  ⟨use _ (ExteriorPotential.all_single h.valid h.price.single h.flux.single),
    use _ (ExteriorPotential.all_horizontal (k := fun t => (tick t).σ) (square w).t (space w) h.valid
      h.price.horizontal h.flux.horizontal)⟩

theorem vel (j) : Price (ExteriorPotential.vel s y f j) Clock.σ := by
  obtain ⟨hs, hh⟩ := h.carry (fun _ a => a.vel s j)
  refine .promote hs hh fun x hx => ((h.slice hx.1).vel j 0 x.2).trans ?_
  cases s <;> unfold rate <;> cost_le

theorem pot_outer (ho : s = .outer) :
    Price (ExteriorPotential.pot s y f) (fun c => ‖theta‖ * c.flux) := by
  subst s
  obtain ⟨hs, hh⟩ := h.carry (fun _ a => a.pot .outer)
  exact .promote hs hh fun x hx =>
    ((h.slice hx.1).pot_mean_outer rfl (map_zero _) x.2).trans (by unfold rate; cost_le)

theorem pot : Price (ExteriorPotential.pot s y f) Clock.flux := by
  cases s with
  | inner =>
    obtain ⟨hs, hh⟩ := h.carry (fun _ a => a.pot .inner)
    exact .promote hs hh fun x hx => (h.slice hx.1).pot 0 x.2
  | outer => exact (h.pot_outer rfl).mono fun _ => by cost_le

theorem core (hi : s = .inner) :
    Price (ExteriorPotential.pot s y f + 2 * f) (fun c => ‖theta‖ * c.flux) := by
  subst s
  have he := (h.pot.add (Price.two.mul h.flux)).mono (q := oneFee) fun _ => by cost_le
  refine .promote he.single he.horizontal fun x hx => ?_
  have hl := (h.slice hx.1).pot_lead 0 x.2
  simp only [map_zero, ExteriorPotential.lead, ↓reduceIte, neg_mul, sub_neg_eq_add,
    ExteriorPotential.leadRate, Prod.mk.eta] at hl
  rw [two_mul, Pack.add_apply, Pack.add_apply,
    TrigonometricField.add_apply, TrigonometricField.add_apply, ← two_mul]
  exact hl.trans (by unfold rate; cost_le)

theorem bern : Price (ExteriorPotential.bern s y f) (fun c => c.σ ^ 2) := by
  have ht := h.price.dt.add (h.price.dz.csmul U)
  have hz := Price.one.half.mul ((h.vel .z).pow 2)
  have ha := h.price.mul (((h.vel .a).pow 2).add ((h.vel .w).pow 2))
  exact ((((h.vel .w).mul ht).sub hz).sub ha).mono fun _ => by cost_le

theorem pressure : Price (ExteriorPotential.pressure s y f) Clock.pressure := by
  rw [ExteriorPotential.pressure_eq]
  exact ((h.pot.dt.add (h.pot.dz.csmul U)).neg.add h.bern.red).mono fun _ => by cost_le

end Gate

/-! ## Geometry and emission through pressure -/

def drift (v : 𝓡) (c : Clock) := max c.σ (‖v‖ * c.k)
def push (v : 𝓡) (c : Clock) := (drift v c) ^ 2

variable [Layout] [KPop] [DPop] [PadPop] [Vacuum] {a : Basis w} {r : Fleet a} {d : Sheet w.tile}

namespace Trial

variable (h : Trial r d)

include h

theorem N : Price d.N Clock.depth := h.moment.base.all

theorem depth : Price (d.oY - ExteriorPotential.half) Clock.depth := by
  rw [h.oY_eq, add_sub_right_comm]
  exact (h.height.mono fun _ => by cost_le).add_same h.N

theorem outer : Price d.oF Clock.depth := by
  have hJ : Price d.J Clock.depth :=
    (h.moment _ _ (fun _ => zero_le_one) (fun _ => norm_nonneg P)
      _ h.slow h.u).all.mono fun _ => by cost_le
  rw [h.oF_eq]
  exact (h.flux.sub (hJ.sub (h.N.csmul U))).mono fun _ => by cost_le

theorem level (b i) : Price (d.Y b i - (2⁻¹ : 𝓒) • 1) Clock.depth := by
  have h0 := ((h.height.lift b i).mono (fun _ => by cost_le)).add_same
    (h.moment.base.col b i)
  simpa only [h.Y_eq, Pi.add_apply, add_sub_right_comm, map_sub, Pi.sub_apply, ExteriorPotential.half,
    map_smul, liftV_one, Pi.smul_apply, Pi.one_apply] using h0

theorem Y (b i) : Price (d.Y b i) oneFee :=
  (h.level b i).center fun _ => by cost_le

theorem invY (b i) : Price (Ring.inverse (2 * d.Y b i)) oneFee :=
  ((Price.two.mul (h.Y b i)).mono fun _ => le_of_eq (one_mul _)).inverse
    (h.level b i).small

variable {b : Block} {i : Strip} {v : 𝓡}

theorem material (hu : Price (d.u b i) (fun _ => ‖v‖)) :
    Price (d.D b i (d.Y b i)) (drift v) :=
  let hy := h.Y b i
  (hy.dt.add (hu.mul hy.dz)).mono fun _ => by cost_le

theorem W (hu : Price (d.u b i) (fun _ => ‖v‖)) :
    Price (d.W b i) (drift v) :=
  ((h.material hu).mul (h.invY b i)).mono fun _ => le_of_eq (mul_one _)

theorem rr (hu : Price (d.u b i) (fun _ => ‖v‖)) :
    Price (d.rr b i) (push v) := by
  have hy := h.material hu
  have hd := (hy.dt.add (hu.mul hy.dz)).mul (h.invY b i)
  exact (hd.sub ((h.W hu).pow 2)).mono fun _ => by cost_le

theorem slow' (hb : banked b i) : Price (d.u b i) (fun _ => ‖(1 : 𝓡)‖) := by
  simpa only [norm_one] using h.slow b i hb

theorem load : Load (d.m * d.W) Clock.σ :=
  (h.moment (drift 1) (drift P) (fun _ => by cost_le) (fun _ => by cost_le)
    d.W (fun _ _ hb => h.W (h.slow' hb)) (fun b i => h.W (h.u b i))).mono fun _ => by cost_le

theorem rise : Load d.g (fun c => ‖S‖ * c.σ ^ 2) := by
  rw [show d.g = d.m * -d.rr from (mul_neg ..).symm]
  exact (h.moment (push 1) (push P) (fun _ => by cost_le) (fun _ => by cost_le)
    _ (fun _ _ hb => (h.rr (h.slow' hb)).neg) (fun b i => (h.rr (h.u b i)).neg)).mono
      fun _ => by cost_le

theorem innerGate : Gate .inner d.iY d.iF :=
  ⟨h.height.mono fun _ => by cost_le, h.flux.mono fun _ => by cost_le, fun _ => h.flux⟩

theorem outerGate : Gate .outer d.oY d.oF :=
  ⟨h.depth.mono fun _ => by cost_le, h.outer.mono fun _ => by cost_le, by simp⟩

theorem deviation (b i) : Price (d.u b i - r.vc b i) Clock.slip := by
  rw [← sub_add_sub_cancel (d.u b i) (d.v0 b i) (r.vc b i)]
  exact ((h.vel b i).mono (fun _ => by cost_le)).add_same (by rw [h.v0_eq]; exact r.slip b i)

/-! ## Strict trial image -/

def stricter (p : Clock → ℝ) (c : Clock) := ‖theta‖ * p c

theorem first : Price (update r d).1 (stricter Clock.height) :=
  r.wall.price (Price.zero.mono fun _ => by cost_le)
    (h.flux.red.mono fun _ => by cost_le)
    (fun _ _ hh => by cost_le [hh])

theorem fourth (b i) :
    Price ((update r d).2.2.2 b i) (stricter Clock.offset) := by
  refine (r.lane b i).price (Price.zero.mono fun _ => by cost_le)
    ?_ (fun _ _ hh => by cost_le [hh])
  have hu := (h.vel b i).neg.sub ((h.deviation b i).mul (h.offset b i).dz)
  exact (hu.add ((a.cost.mul (h.u b i)).mul (h.dz_v0 b i))).mono fun _ => by cost_le

variable [Scope w] [ExRad] [ExteriorPotential.Global]
  [ExteriorPotential.LowQual] [ExteriorPotential.LowSize]

theorem ip : Price d.ip Clock.pressure := by rw [h.ip_eq]; exact h.innerGate.pressure

theorem pressure (b i) : Price (d.p b i) Clock.pressure := by
  rw [h.p_eq]
  exact (h.ip.lift b i).add_same ((h.rise.col b i).red.mono fun _ => by cost_le)

theorem jump : Price d.jump Clock.jump := by
  rw [h.jump_eq]
  exact r.wall.price (h.load.all.mono fun _ => by cost_le)
    (((h.outerGate.bern.sub h.innerGate.bern).sub h.rise.all).mono fun _ => by cost_le)
    (fun _ _ hh => by cost_le [hh])

theorem prices : Prices a d where
  toPrimed := h.toPrimed
  depth := h.depth
  level := h.level
  outer := h.outer
  ip := h.ip
  op := by rw [h.op_eq]; exact h.outerGate.pressure
  pressure := h.pressure
  jump := h.jump

theorem second : Price (update r d).2.1 (stricter Clock.flux) :=
  ((h.jump.red.add (h.innerGate.core rfl)).sub
    (h.outerGate.pot_outer rfl)).half.mono fun _ => by cost_le

theorem third (b i) :
    Price ((update r d).2.2.1 b i) (stricter Clock.vel) := by
  refine (r.lane b i).price ?_ ?_ (fun _ _ hh => by cost_le [hh])
  · -- propagated initial impulse
    have hL := (h.innerGate.pot.lift b i).add (h.load.col b i).dz
    exact (hL.sub ((h.W (h.u b i)).mul (h.Y b i).dz)).mono fun _ => by cost_le
  · have hp := (h.pressure b i).neg.sub ((h.rr (h.u b i)).mul (h.Y b i).dz)
    have he := (h.deviation b i).mul (h.vel b i).dz
    exact ((hp.sub he).sub ((h.u b i).mul (h.dz_v0 b i))).mono fun _ => by cost_le

end Trial

/-! ## Box -/

section

omit [Layout] [KPop] [DPop] [PadPop] [Vacuum]
open Metric

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Frame X] [Fabric X]

theorem priceBox (b : Tile X) (p : Clock → ℝ) (hp : ∀ c, 0 ≤ p c ∧ p c ≤ 1) :
    IsBox {f : Packet b | Price f p} where
  zero := Price.zero.mono fun c => (hp c).1
  add _ _ := Price.add_same
  smul _ _ hs hf := (Price.smul hf _).mono fun c => mul_le_of_le_one_left (hp c).1 hs
  isClosed := Price.closed b p
  isBounded := (isBounded_closedBall (x := 0) (r := 1)).subset fun _ hf =>
    mem_closedBall_zero_iff.mpr (Price.norm hf fun _ _ => (hp _).2)

theorem volBox (w : Span) [CellCap w.slab] (p) (hp : ∀ c, 0 ≤ p c ∧ p c ≤ 1) :
    IsBox {f : w.slab.Vol | Each f p} :=
  IsBox.pi' fun _ => IsBox.pi' fun _ => priceBox w.slab.qSlab p hp

theorem trial_box (w : Span) [CellCap w.slab] : IsBox (trialBox w) := by
  refine (priceBox w.slab Clock.height ?_).prod ((priceBox w.slab Clock.flux ?_).prod
    ((volBox w Clock.vel ?_).prod (volBox w Clock.offset ?_)))
  all_goals intro; constructor <;> cost_le

theorem Price.relax {b : Tile X} {p} {f : Packet b} (hf : Price f (Trial.stricter p)) :
    Price (theta⁻¹ • f) p :=
  (hf.smul _).mono fun _ => by
    have hp : 0 < ‖theta‖ := by tfast
    rw [norm_inv, Trial.stricter, inv_mul_cancel_left₀ hp.ne']

end

variable [Scope w] [ExRad] [ExteriorPotential.Global]
  [ExteriorPotential.LowQual] [ExteriorPotential.LowSize]

open scoped Pointwise

theorem Trial.strict (h : Trial r d) : update r d ∈ theta • trialBox w := by
  refine ⟨theta⁻¹ • update r d,
    ⟨h.first.relax, h.second.relax, fun b i => (h.third b i).relax,
      fun b i => (h.fourth b i).relax⟩, ?_⟩
  exact smul_inv_smul₀ (cpowN_pos _).ne' _

/-! ## Rigidity -/

-- Work over the whole analytic disc: all bounds uniform by the trial images above.
structure Path (r : Fleet a) (D : 𝓡 → Sheet w.tile) : Prop where
  trial (t) : ‖t‖ < 1 → Trial r (D t)
  iY : Disc (fun t => (D t).iY)
  iF : Disc (fun t => (D t).iF)
  u : Disc (fun t => (D t).u)
  del : Disc (fun t => (D t).del)
  m : Disc (fun t => (D t).m)

namespace Path

variable {D : 𝓡 → Sheet w.tile} (h : Path r D)
include h
omit [Scope w] [ExRad] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize]

section
omit [ExteriorPotential.Global]

theorem v0 (b i) : Disc (fun t => (D t).v0 b i) :=
  (Disc.const (a.v b i)).congr fun t ht => by rw [(h.trial t ht).v0_eq]

theorem Y : Disc (fun t => (D t).Y) :=
  ((h.iY.cmap liftV).add (h.m.cmap column)).congr fun t ht => (h.trial t ht).Y_eq.symm

theorem oY : Disc (fun t => (D t).oY) :=
  (h.iY.add (h.m.cmap total)).congr fun t ht => (h.trial t ht).oY_eq.symm

theorem oF : Disc (fun t => (D t).oF) :=
  (h.iF.sub (((h.m.mul h.u).cmap total).sub
    ((Disc.const (U : 𝓒)).smul (h.m.cmap total)))).congr fun t ht =>
      (h.trial t ht).oF_eq.symm

theorem material (b i) {f} (hf : Disc f) : Disc (fun t => (D t).D b i (f t)) :=
  (hf.cmap dt).add ((h.u.apply₂ b i).mul (hf.cmap dz))

theorem invY (b i) : Disc (fun t => Ring.inverse (2 * (D t).Y b i)) :=
  ((Disc.const 2).mul (h.Y.apply₂ b i)).inverse fun t ht => ((h.trial t ht).level b i).small

theorem W : Disc (fun t => (D t).W) :=
  Disc.pi₂ fun b i => (h.material b i (h.Y.apply₂ b i)).mul (h.invY b i)

theorem rr (b i) : Disc (fun t => (D t).rr b i) :=
  let hd := h.material b i (h.material b i (h.Y.apply₂ b i))
  (hd.mul (h.invY b i)).sub ((h.W.apply₂ b i).pow 2)

theorem g : Disc (fun t => (D t).g) :=
  Disc.pi₂ fun b i => ((h.m.apply₂ b i).mul (h.rr b i)).neg

end

theorem inside : ExteriorPotential.Outputs (fun f => Disc (fun t => f (D t).iY (D t).iF)) :=
  ExteriorPotential.all_disc h.iY h.iF fun t ht => (h.trial t ht).valid_i

theorem outside : ExteriorPotential.Outputs (fun f => Disc (fun t => f (D t).oY (D t).oF)) :=
  ExteriorPotential.all_disc h.oY h.oF fun t ht => (h.trial t ht).outerGate.valid

theorem ip : Disc (fun t => (D t).ip) :=
  (h.inside.pressure .inner).congr fun t ht => (h.trial t ht).ip_eq.symm

theorem pressure (b i) : Disc (fun t => (D t).p b i) :=
  (((h.ip.cmap liftV).apply₂ b i).add
    (((h.g.cmap column).apply₂ b i).cmap red)).congr fun t ht =>
      ((h.trial t ht).p_eq b i).symm

theorem jump : Disc (fun t => (D t).jump) := by
  have hf := ((h.outside.bern .outer).sub (h.inside.bern .inner)).sub (h.g.cmap total)
  exact (r.wall.disc ((h.m.mul h.W).cmap total) hf).congr fun t ht =>
    (h.trial t ht).jump_eq.symm

theorem impulse_disc (b i) : Disc (fun t => impulse (D t) b i) := by
  have h1 := ((h.inside.pot .inner).cmap liftV).apply₂ b i
  have h2 := (((h.m.mul h.W).cmap column).apply₂ b i).cmap dz
  exact (h1.add h2).sub ((h.W.apply₂ b i).mul ((h.Y.apply₂ b i).cmap dz))

theorem velocity (b i) : Disc (fun t => velocitySource r (D t) b i) := by
  have hu := h.u.apply₂ b i
  have h1 := (h.pressure b i).neg.sub ((h.rr b i).mul ((h.Y.apply₂ b i).cmap dz))
  have h2 := (hu.sub (Disc.const (r.vc b i))).mul ((hu.sub (h.v0 b i)).cmap dz)
  exact (h1.sub h2).sub (hu.mul ((h.v0 b i).cmap dz))

omit [ExteriorPotential.Global] in
theorem label (b i) : Disc (fun t => labelSource r (D t) b i) := by
  have hu := h.u.apply₂ b i
  have h2 := (hu.sub (Disc.const (r.vc b i))).mul ((h.del.apply₂ b i).cmap dz)
  exact ((hu.sub (h.v0 b i)).neg.sub h2).add
    (((Disc.const a.age).mul hu).mul ((h.v0 b i).cmap dz))

theorem flux : Disc (fun t => fluxUpdate (D t)) :=
  (Disc.const (2⁻¹ : 𝓒)).smul
    (((h.jump.cmap red).add ((h.inside.pot .inner).add ((Disc.const 2).mul h.iF))).sub
      (h.outside.pot .outer))

theorem disc : Disc (fun t => update r (D t)) :=
  (r.wall.disc (Disc.const 0) (h.iF.cmap red)).prodMk (h.flux.prodMk
    (Disc.prodMk
      (Disc.pi₂ fun b i =>
        (r.lane b i).disc (h.impulse_disc b i) (h.velocity b i))
      (Disc.pi₂ fun b i =>
        (r.lane b i).disc (Disc.const 0) (h.label b i))))

end Path

variable (r) (k : Dye a)

omit [Scope w] [ExRad] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
theorem rigid : RigOn (fun x => update r (assemble r k x)) (trialBox w) := by
  intro x hx hb
  apply Path.disc
  exact
    { trial := fun t ht => assemble_trial r k (hb t ht)
      iY := hx.fst.add (Disc.const ExteriorPotential.half)
      iF := hx.snd.fst
      u := hx.snd.snd.fst.add (Disc.const a.v)
      del := hx.snd.snd.snd
      m := k.disc hx.snd.snd.snd (fun t ht => (hb t ht).2.2.2) }

include r k in
/-- Solve on the chosen slab, given the reference data and estimates for
retarded transport and for moments. -/
public theorem forge : ∃ d, Forged a d := by
  have ht : ‖theta‖ < 1 := by tfast
  obtain ⟨x, hx, e, -⟩ := (trial_box w).fixed_strict (rigid r k) ht
    (fun _ hx => (assemble_trial r k hx).strict)
  have hd := assemble_trial r k hx
  exact ⟨_, hd.forged (e.trans (input_assemble ..).symm) hd.prices⟩

end HarmonicTransfer.AxisymmetricTransport.Forge

end

end OAI.MathematicalPhysics.NavierStokes
