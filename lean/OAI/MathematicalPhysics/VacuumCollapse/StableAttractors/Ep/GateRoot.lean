module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTuneInterfaceSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistBlend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEventAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarWelcome

/-!
# Cell version of a sill interface

In an interaction cell at a gate. Matching the physical clocks,
labels, carrier phases and their row combinations to the ideal
ones in gate-chart width coordinates, on the whole view of the
cell. In particular see the phase error lemma `mismatch`.
Used by twist propagation and the beam-scattering computation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive

open Fifth Scale Cell

variable [Epoch]

/-- `c` is the root (interaction) cell at gate `g`. -/
structure GateRoot (c : ℋ Cell) (g : ℋ Gate) : Prop where
  board : OnBoard g
  vertex : Ev (c.vertex = .gate g.addr)
  leg : Ev (c.leg = none)

namespace GateRoot
set_option linter.unusedSectionVars false -- uniform BeamOK argument in this API

variable [BeamOK] {c : ℋ Cell} {g : ℋ Gate} (h : GateRoot c g)
  {i j : ℋ Addr} {r : ℋ Far.Row} {x : ℋ (X 4)}

theorem cell (hg : OnBoard g) (n : ℋ ℤ) : GateRoot (.gate g n) g :=
  ⟨hg, Ev.all rfl, Ev.all rfl⟩

include h

theorem eq_gate : Ev (c = .gate g c.ep) := by
  evt [h.vertex, h.leg] with hv hl
  exact Cell.ext hv hl rfl

theorem valid : GateValid g := h.board.valid

theorem ok : Ev c.Ok := by
  evt [h.eq_gate, h.board, cellNet] with he hg net
  rw [he]; exact Cell.gate_ok hg _

theorem slots : Ev (c.slots = g.ports) := by
  evt [h.eq_gate, h.board, cellNet] with he hg net
  rw [he]; exact Cell.slots_gate hg _

local notation "S" => (sillAt g.addr c.ep)

section
open scoped EvRW VDom
local notation "P" => (c.port i)
local notation "D" => (c.tube P)

theorem loc : Ev (c.loc = (S).x) := by
  evt [h.vertex] with hv
  rw [Cell.loc, hv, event_gate]

theorem center : Ev (c.center = (S).time) := by
  evt [h.vertex] with hv
  rw [Cell.center, hv, vertexTime_eq, event_gate]
  rfl

theorem halo (hx : (view c).has x) : H.Bd (-0.998) (x - (S).x) := by
  vdom [Cell.view_loc h.leg hx, h.loc]

theorem slot (hi : Ev (i ∈ g.ports)) : Ev (i ∈ c.slots) := by
  evt [hi, h.slots] with hi he; rwa [he]

theorem has (hi : Ev (i ∈ g.ports)) : Ev (c.Has P) := by
  evt [cellNet, h.ok, h.slot hi] with net hc hs; exact hc.has hs

theorem reg (hi : Ev (i ∈ g.ports)) : Label.Reg K (g.label i) :=
  h.valid.clear.label hi

theorem step (hi : Ev (i ∈ g.ports)) (hj : Ev (j ∈ g.ports)) (he : Ev (i ≠ j)) :
    Far.Step.Reg K ⟨g.label i, g.label j⟩ :=
  ⟨h.reg hi, h.reg hj, h.valid.clear.sep _ _ (hi.and (hj.and he))⟩

/-! ### Specializing the chart and duct -/

theorem patch [GatePatches] : Sill.Patch S (ER.tensor g0) :=
  GatePatches.patch c.ep (h.board.mono Layout.addr_mem)

theorem port (hi : Ev (i ∈ g.ports)) : Ev (Ep.board.HasPort (g.port i)) := by
  evt [h.board, design_ok.wired, hi] with hg w hi
  exact (w.hasPort hg).mpr hi

theorem optics (i : ℋ Addr) :
    Ev (optic.label (g.port i) = g.label i ∧ optic.chirp (g.port i) = g.chirp i) := by
  evt [h.board, design_ok.wired] with hg w
  exact ⟨w.label hg, w.chirp hg⟩

theorem ready [GatePatches] (hi : Ev (i ∈ g.ports)) :
    Sill.Ready S (ER.tensor g0) (g.label i) (g.chirp i) := by
  have r := GatePatches.ready c.ep (h.port hi)
  obtain ⟨hl, hc⟩ := Ev.and_iff.mp (h.optics i)
  exact r.port_congr hl hc

private theorem visits (hi : Ev (i ∈ g.ports)) :
    Ev (Kit.Visits P (c.birthEp P) (.gate g.addr) c.ep) := by
  evt [h.vertex, h.has hi] with hv hp
  rw [← hv]
  exact ⟨hp.vertex, rfl⟩

theorem gated [GoodDucts] (hi : Ev (i ∈ g.ports)) : Gated D S :=
  Kit.visit_gated (h.visits hi)

theorem localPort (hi : Ev (i ∈ g.ports)) :
    Ev (Ep.board.localPort g.addr P = g.port i) := by
  evt [cellNet, h.vertex, h.ok, h.slot hi] with net hv hc hi
  have ha := (hc.has hi).vertex
  have he := hc.slot hi
  rw [Cell.slot, hv] at he
  rw [hv] at ha
  exact Port.ext ha.localPort_gate he

local notation "T" => (fun Y => toLocal P c.vertex (H.val⁻¹ • Y))

theorem interface [GateInterfaces] (hi : Ev (i ∈ g.ports)) :
    Sill.Interface S (g.label i) (g.chirp i) D T := by
  obtain ⟨hl, hc⟩ := Ev.and_iff.mp (h.optics i)
  evrw [← hl, ← hc, ← h.localPort hi, h.vertex]
  exact interface_visit (h.visits hi)

/-! ### Clock, projections, width coordinates -/

local notation "A" => (Mat.inv (Sill.coframe S))
local notation "L" => (g.label i)

section
open scoped Dominance
variable [GatePatches]

theorem rate (hi : Ev (i ∈ g.ports)) :
    K.Mag 0 ((A).mv (L).ray 0) ∧ Ev (0 < (A).mv (L).ray 0) :=
  (h.ready hi).rate

theorem coframe : K.Bd 0 (A) := by dominance only [h.patch.coframe_inv]

/-- (Clock time, projected label) controls all four components. -/
theorem inverse (hi : Ev (i ∈ g.ports)) {b : ℝ}
    (ht : K.Bd b ((A).mv x 0)) (hy : K.Bd b ((L).proj.mv x)) : K.Bd b x := by
  have r := h.reg hi
  have hb := ht.sub ((h.coframe.mv₀ (r.lift.mv₀ hy)).coord 0)
  have hu : K.Bd b ((x 0 / (L).freq) * (A).mv (L).ray 0) := hb.congr (by
    evt [r.ok] with ho
    have he := congrArg (fun z => (A).mv z 0) (ho.rayAt_proj x)
    simpa [Label.rayAt, Mat.mv_add, Mat.mv_smul, ← sub_eq_iff_eq_add'] using he.symm)
  exact (r.rayAt hy (t := x 0 / (L).freq)
    (by dominance only [hu, (h.rate hi).1])).congr (r.ok.mono fun ho => ho.rayAt_proj x)

end

theorem clock (hi : Ev (i ∈ g.ports)) (hx : (view c).has x) :
    Ev ((A).mv (H.val • (S).coords x) 0 = H.val * ((D).time x - (S).time)) := by
  evt [h.vertex, Cell.view_clock h.leg hx (h.has hi)] with hv he
  simp [he, Cell.clock, hv, vertexClock_gate, Sill.clock, Mat.mv_smul]

variable [GateInterfaces]

theorem label (hi : Ev (i ∈ g.ports)) (hx : (view c).has x) :
    K.Bd (-0.99)
      (toLocal P c.vertex ((D).labels x) - (L).proj.mv (H.val • (S).coords x)) :=
  (bd_iff_dom.mpr ((h.interface hi).labels ((h.halo hx).mono (by norm_num))).val).congr
    (by evt []; simp [inv_smul_smul₀ H.pos.ne', Mat.mv_smul, Sill.plane])

theorem clock_near [GatePatches] (hi : Ev (i ∈ g.ports)) (hx : (view c).has x)
    {b : ℝ} (hb : -0.99 ≤ b) {w : ℋ (X 4)}
    (ht : K.Bd b (H.val * ((D).time x - (S).time) - (A).mv w 0))
    (hy : K.Bd b (toLocal P c.vertex ((D).labels x) - (L).proj.mv w)) :
    K.Bd b (H.val • (S).coords x - w) :=
  h.inverse hi (ht.congr (by
    evt [h.clock hi hx] with he
    rw [Mat.mv_sub, ← he]; rfl)) <|
    (hy.sub ((h.label hi hx).mono hb)).congr (by evt []; rw [Mat.mv_sub]; abel)

end

open Far
open Fifth.Gate (RowAt chirpAt ideal_blend)

/-! ### Mismatch phase -/

/-- Actual mismatch (including K) evaluated on spacetime. -/
def actual [Cur] (c : Cell) (r : Row) (x : X 4) : ℝ :=
  K.val * ((∑ i, Far.sign i * (c.tube (c.port (r.leaf i))).phase x) -
    (c.tube (c.port r.out)).phase x)

omit h [BeamOK] in
theorem actual_blend [Cur] (c : Cell) (r : Row) (x : X 4) :
    actual c r x = r.blend (fun i => K.val * (c.tube (c.port i)).phase x) := by
  rw [Row.blend_mul]
  simp only [actual, Row.blend, zsmul_eq_mul]

omit h [Epoch] [BeamOK] in
private theorem blend_plane {r : Row} {lab : Addr → Label}
    (hr : r.Resonant lab) (s : Sill) (x : X 4) :
    r.blend (fun i => s.plane (lab i) x 2) = 0 := by
  let l : X 4 →+ ℝ :=
    ⟨⟨fun y => y ⬝ᵥ s.coords x, zero_dotProduct _⟩, fun y z => add_dotProduct y z (s.coords x)⟩
  have he : r.blend (fun i => (lab i).cov) = 0 := sub_eq_zero.mpr hr
  change r.blend (fun i => l (lab i).cov) = 0
  rw [← Row.map_blend, he, map_zero]

open Filter in
/-- Actual versus ideal mismatch: discrepancy is a multiple of
the full circle plus a small error controlled with all derivatives. -/
theorem mismatch [GateInterfaces] (hr : RowAt g r) :
    ∃ n : ℋ ℤ, ∀ x : ℋ (X 4), (view c).has x →
      K.Sym a (-0.99) (fun x => actual c r x -
        r.mismatch g.label g.chirp (H.val • (S).coords x) - n * (2 * Real.pi)) x := by
  let P (f : ℋ (X 4 → ℝ)) :=
    ∃ n : ℋ ℤ, ∀ x : ℋ (X 4), (view c).has x →
      K.Sym a (-0.99) (fun x => f x - n * (2 * Real.pi)) x
  have cong {f f' : ℋ (X 4 → ℝ)} (hp : P f) (he : Ev (f = f')) : P f' :=
    let ⟨n, hn⟩ := hp
    ⟨n, fun x hx => (hn x hx).congr (by evt [he]; rw [he])⟩
  have sub {f f' : ℋ (X 4 → ℝ)} (hp : P f) (hq : P f') : P (f - f') :=
    let ⟨n, hn⟩ := hp
    let ⟨m, hm⟩ := hq
    ⟨n - m, fun x hx => ((hn x hx).sub (hm x hx)).congr (by
      evt []; apply Eventually.of_forall; intro; simp only [Pi.sub_apply, Int.cast_sub]; ring)⟩
  let f : ℋ (Addr → X 4 → ℝ) := fun i x =>
    (K.val * (c.tube (c.port i)).phase x - K.val * (S).plane (g.label i) x 2)
      - chirpAt g i (H.val • (S).coords x)
  apply cong (h.valid.on_blend (f := f) hr cong sub ?_)
  · evt [h.valid.resonantRow hr] with hr
    funext x
    simp [Row.blend_apply, actual_blend, ideal_blend, f, Row.blend_sub,
      Row.blend_mul, blend_plane hr]
  · intro i hi
    obtain ⟨n, hn⟩ := (h.interface hi).phase
    exact ⟨n, fun x hx => (hn ((h.halo hx).mono (by norm_num))).congr (by
      evt []; apply Eventually.of_forall; intro
      simp only [f, chirpAt, mul_sub, Mat.mv_smul, Sill.plane])⟩

variable {b : ℝ} {y : ℋ (X 4)}

theorem mismatch_near (hr : RowAt g r)
    (hx : K.Bd 0 x) (hb : b ≤ 0) (he : K.Bd b (y - x)) :
    K.Bd (b + χ) (r.mismatch g.label g.chirp y - r.mismatch g.label g.chirp x) :=
  width_lip (fun hz => (h.valid.mismatch_sym hr h.valid.chirp hz).drift) hx hb he

end GateRoot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
