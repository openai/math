module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDKStatement
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TilePassenger
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ShieldStatement

/-! # Lighting a sleeved tile

Proof of `Sleeve.Kit`. Apply Shield to the warehouse of berth passengers.
We spend some of the slack in `Spring` for their feedback bias. This gives
a *single* biased solo experiment working under that bias; we read everything
from that experiment. In particular on the berth passengers themselves we
use the stored packet estimate **in that experiment's wind**. Bus tests take
care of the rest; e.g., there is no need here for an estimate that a passenger
is small on the other outlets.
-/

open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open Set
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Sleeve

open Shield Tile
open scoped Finance

variable {c : Caps} {E : ℝ} {A B : Set R3} {e e' : Env}

theorem biased [c.Funds]
    {S : MotionSchedule} (hE : c.Allows E) (he : c.Cool E S.I e) (hn : BadgeBias c S e B e') :
    c.Spring B E S.I e' :=
  ((he.enlarge (empty_subset _)).bias hn).weaken (by pay [hE]) (by pay [hE]) (by pay [hE])

variable {ι κ σ τ : Type}

/-- Solver hypotheses plus a successful attachment to the biased
solo trajectory under a single bias, at the weaker attachment price
common to both the dark and the visible cases. -/
structure Pairing (c : Caps) (E : ℝ) (T : Tile ι κ σ) (A : Set R3)
    (C : Board τ) (B : Set R3) (e e' : Env) (x : ι ⊕ τ → VF) (α : σ ⊕ τ → ℂ) : Prop
    extends Aboard c E T A C, Ticket c E T C B e x α where
  biasedEnv : c.Spring B E T.score.I e'
  ν : e'.ν = e.ν
  attach : Attachment c T.score e e' (T.inp c (x ∘ Sum.inl) (α ∘ Sum.inl))
    (C.load c (α ∘ Sum.inr) (x ∘ Sum.inr))
    (c.V ^ (-0.72 : ℝ)) (c.V ^ (-1.41 : ℝ)) (c.V ^ (-1.41 : ℝ))

variable {T : Tile ι κ σ} {C : Board τ} {x : ι ⊕ τ → VF} {α : σ ⊕ τ → ℂ}

theorem split [Finite ι] [Finite τ] :
    (T.sleeve C).inp c x α =
      T.inp c (x ∘ Sum.inl) (α ∘ Sum.inl) + C.load c (α ∘ Sum.inr) (x ∘ Sum.inr) :=
  Board.load_sum T.A c C (α ∘ (T.sleeve C).src) x

theorem busy [Finite ι] [c.Funds]
    (a : Aboard c E T A C) (k : Ticket c E T C B e x α)
    (he : c.Spring B E T.score.I e') :
    Busy c T.score A e' (T.inp c (x ∘ Sum.inl) (α ∘ Sum.inl)) :=
  ((k.fires he).light a.allows).busy a.ready a.allows (he.breeze a.allows)
    (Board.has_sum.mp k.has).1 a.within

theorem pair [Finite ι] [Finite τ] [c.Funds]
    (kit : Shield.Kit c) (a : Aboard c E T A C) (k : Ticket c E T C B e x α) :
    ∃ e', Pairing c E T A C B e e' x α := by
  have has := (Board.has_sum.mp k.has).2
  have biased' {e'} := biased (B := B) (e' := e') a.allows k.cool
  rcases k.safe with dark | ⟨apart, band, cap⟩
  · let δ := c.V ^ (-2 : ℝ)
    have env {e'} (hn : e.Nudge c.toRoom T.score.I δ e') : c.Spring B E T.score.I e' :=
      biased' ((hn.enlarge (empty_subset _)).weaken (by pay []) (by pay []))
    have store : Warehouse c A C (α ∘ Sum.inr) (x ∘ Sum.inr) (δ * c.V ^ (-100 : ℝ)) :=
      ⟨a.ok, a.clear, has, fun j => (dark j).mono (by pay [])⟩
    obtain ⟨e', hn, att⟩ := kit.attach_dark a.stage k.cool.toRegular (by pay []) store
      (fun _ h => busy a k (env h))
    exact ⟨e', a, k, env hn, hn.ν, { att with
      through t ht := (att.through t ht).mono (by pay []) (by pay []) (by pay []) }⟩
  · have store : Warehouse c A C (α ∘ Sum.inr) (x ∘ Sum.inr) (c.V ^ (-0.7556 : ℝ)) :=
      ⟨a.ok, a.clear, has, cap⟩
    obtain ⟨e', hn, att⟩ := kit.attach_badge a.stage k.cool.toRegular store apart band
      (fun _ h => busy a k (biased' h))
    exact ⟨e', a, k, biased' hn, hn.ν, att⟩

namespace Pairing

variable (h : Pairing c E T A C B e e' x α)
include h

theorem firing : T.Fires c e' (x ∘ Sum.inl) (α ∘ Sum.inl) E :=
  h.fires h.biasedEnv

theorem end_mem [c.Funds] : T.score.b ∈ T.score.I :=
  right_mem_Icc.mpr h.ready.grade.lt.le

theorem packet (j) : IsPacket (C.rad j) (x (.inr j)) :=
  h.has (.inr j)

variable [Finite ι] [Finite τ]

theorem windy :
    EqOn ((T.sleeve C).velocity c e x α)
      (T.velocity c e' (x ∘ Sum.inl) (α ∘ Sum.inl)) T.score.I := by
  rw [velocity, split]
  exact h.attach.eq

theorem unchanged (hz : ∀ j, α (.inr j) = 0) :
    e' = e ∧ (T.sleeve C).emit c e x α = T.emit c e (x ∘ Sum.inl) (α ∘ Sum.inl) := by
  have hh : C.load c (α ∘ Sum.inr) (x ∘ Sum.inr) = 0 := by
    rw [show α ∘ Sum.inr = 0 from funext hz, Board.load_zero_mark]
  refine ⟨h.attach.eq_of_zero hh, ?_⟩
  rw [emit, split, hh, add_zero]
  rfl

variable [c.Funds]

theorem endpoint (b) : (T.sleeve C).test c e x α b T.score.b =
    probe c.toRoom T.score e' (T.inp c (x ∘ Sum.inl) (α ∘ Sum.inl))
      ((T.A.sum C).load c (select (Sum.map T.src id) b) x) T.score.b :=
  vorts_congr (fun t _ => congrFun h.ν.symm t) h.windy (fun _ _ => rfl) h.end_mem

/-! ## The solo passengers -/

theorem endpoint_active (b) :
    (T.sleeve C).test c e x α (.inl b) T.score.b =
      T.test c e' (x ∘ Sum.inl) (α ∘ Sum.inl) b T.score.b := by
  rw [h.endpoint, Board.load_inl]

theorem active (i) :
    (T.sleeve C).out c e x α (.inl i) = T.out c e' (x ∘ Sum.inl) (α ∘ Sum.inl) i := by
  rw [Tile.out, Tile.out]
  exact Board.extract_congr rfl rfl rfl (h.endpoint_active _)

theorem close_active [Finite κ] (b) : SupLe
    ((T.sleeve C).test c e x α (.inl b) T.score.b -
      (T.B.sum (C.grow 4)).load c (select (Sum.map T.dst id) (.inl b)) ((T.sleeve C).out c e x α))
    (c.j 8300)⁻¹ := by
  rw [h.endpoint_active, Board.load_inl,
    show (T.sleeve C).out c e x α ∘ Sum.inl = _ from funext h.active]
  exact h.firing.close _

/-! ## The berths -/

abbrev arrival (_ : Pairing c E T A C B e e' x α) (j : τ) :=
  probe c.toRoom T.score e' (T.inp c (x ∘ Sum.inl) (α ∘ Sum.inl))
    ((C.port j).packet c.toRoom (x (.inr j))) T.score.b

omit [Finite ι] [Finite τ] in
theorem pre : RunPrefix c.toRoom T.score e' (T.inp c (x ∘ Sum.inl) (α ∘ Sum.inl)) T.score.b :=
  Scene.prefix (c := c) ⟨h.ready.grade, h.biasedEnv.calm h.allows, h.firing.plays⟩

variable [KernelTheory] [Chamber.ViscousTheory]

theorem endpoint_berth (j) :
    (T.sleeve C).test c e x α (.inr j) T.score.b = (C.fee j : ℂ) • h.arrival j := by
  rw [h.endpoint, Board.load_inr, Board.load_single]
  exact h.pre.probe_smul (h.ok.loose.well_isPacket _ (h.packet j)) _ h.end_mem

theorem berth (j) :
    (T.sleeve C).out c e x α (.inr j) = (C.port j).extract (4 * C.rad j) (h.arrival j) := by
  have eq : (T.sleeve C).out c e x α (.inr j) = C.extract 4 ((C.fee j : ℂ) • h.arrival j) j := by
    rw [Tile.out]
    exact Board.extract_congr rfl rfl (one_mul _) (h.endpoint_berth j)
  have hc : Continuous (h.arrival j) :=
    (h.pre.probe_well (h.ok.loose.well_isPacket _ (h.packet j)) h.end_mem).cont
  rw [eq, Board.extract, Port.extract_smul _ (by pay [h.ok.rad j]) hc,
    Complex.coe_smul, inv_smul_smul₀ (h.ok.loose.fee_pos j).ne']

theorem stored (kit : Shield.Kit c) {j M} (hm : SupLe (x (.inr j)) M) :
    Stored c T.score A e' (T.inp c (x ∘ Sum.inl) (α ∘ Sum.inl)) (C.port j) (C.rad j) (x (.inr j)) M
      (Y := (T.sleeve C).out c e x α (.inr j)) := by
  rw [h.berth]
  exact kit.stored h.stage (busy h.toAboard h.toTicket h.biasedEnv)
    ⟨h.ok.shape _, h.clear _⟩ (h.packet _) hm

theorem close_berth [Finite κ] (kit : Shield.Kit c) (j) : SupLe
    ((T.sleeve C).test c e x α (.inr j) T.score.b -
      (T.B.sum (C.grow 4)).load c (select (Sum.map T.dst id) (.inr j)) ((T.sleeve C).out c e x α))
    (c.j 8300)⁻¹ := by
  rw [h.endpoint_berth, Board.load_inr, Board.load_single,
    show (C.grow 4).fee = C.fee from rfl, show (C.grow 4).port = C.port from rfl, ← smul_sub]
  refine ((h.stored kit (h.cap j)).reassemble.smul _).mono ?_
  rw [Complex.norm_of_nonneg (h.ok.loose.fee_pos j).le]
  finance [h.ok.fee j, tiny_le c]

/-! ## Through price and conclusion -/

theorem through (t) (ht : t ∈ T.score.I) : c.Light E ((T.sleeve C).emit c e x α t) := by
  change c.Light E (run c.toRoom T.score e ((T.sleeve C).inp c x α) t)
  rw [split, h.attach.add t ht]
  have cf := (h.firing.plays.slice ht).cont
  have cw := h.ok.loose.well (Board.has_sum.mp h.has).2 (α ∘ Sum.inr)
  have cg := (h.pre.probe_well cw ht).cont
  exact ((h.firing.through t ht).add (h.attach.through t ht) (by pay []) cf cg).mono
    (by pay [h.allows]) (by pay [h.allows]) (by pay [h.allows])

theorem travel [Finite κ] (kit : Shield.Kit c) : Travel c E T A C e e' x α where
  fired := {
    plays := by
      rw [split]
      exact h.attach.plays
    through := h.through
    gain := h.firing.gain.congr_Ico (fun t _ => congrFun h.ν.symm t)
      (h.windy.mono Ico_subset_Icc_self)
    close := by
      rintro (b | j)
      · exact h.close_active b
      · exact h.close_berth kit j
  }
  active := h.active
  breeze := h.biasedEnv.breeze h.allows
  proxy := (kit.proxy.busy (busy h.toAboard h.toTicket h.biasedEnv)).wide
  bound hm := (h.stored kit hm).sup
  near hm := by
    rw [Tile.emit]
    exact (h.stored kit hm).near
  unchanged := h.unchanged

end Pairing

public theorem sleeve [KernelTheory] [Chamber.ViscousTheory] [c.Funds]
    (k : Shield.Kit c) : Kit c where
  travel a t := by
    obtain ⟨e', h⟩ := pair k a t
    exact ⟨e', h.biasedEnv, h.travel k⟩

end VorticityPreparation.LocalizedVorticity.Sleeve

end

end OAI.MathematicalPhysics.NavierStokes
