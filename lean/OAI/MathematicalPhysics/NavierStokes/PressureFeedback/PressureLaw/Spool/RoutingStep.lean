module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.RouterAndNodalStability
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Network
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.SpacetimeVolumeAndDivergence
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Beams
import Mathlib.Analysis.Calculus.TangentCone.Prod


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.PressureLaw.Spool

open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

namespace Route
open Drum.Gives

open Loom Scatter Job Test
open scoped QuickWeave

variable [Scale] [Params] [Loom]
abbrev space (k) := (plain k).spatial Ω
abbrev field (k) := (plain k).box b

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

section
variable [HarmonicTransfer.FarApart]

omit [Scale] [Loom] in
lemma old_cost {k : ℕ} (hk : k ≤ 5) :
    fabricPrice ^ k * fabricPrice ≤ cost 671 :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_cost _) hk) (Real.exp_pos _).le).trans
    (by trop)

lemma space_old {f : AsymptoticVector3 → E} (h : Tab fabBox f fabricPrice) {k} (hk : k ≤ 5) :
    Tab (space k) f (cost 671) := by
  have hb := h.spatial_body (d := fabSpec) k (one_le_cost 670) (by trop) (fun _ => hor_ball)
  exact (hb.restrict (body_plain le_rfl).spatial).mono (old_cost hk)

lemma field_old {f : FieldOn E} (h : Tab (fabSpec.box b) f fabricPrice) {k} (hk : k ≤ 5) :
    Tab (field k) f (cost 671) := by
  have hb := h.to_body board span_wide k (one_le_cost 670) (by trop) (fun _ => hor_ball)
  exact (hb.restrict (body_plain le_rfl).box).mono (old_cost hk)

lemma geo_field (k) : Tab (field k) g.L (cost 545) :=
  day.rate.L.restrict (sunny_plain (k := k)).box

lemma cmd_price {z} (hz : Tab (fabSpec.box b) z fabricPrice)
    {t} (ht : t ∈ span) (w : Station) {k} (hk : k ≤ 5) :
    Tab (field k) (g.L.cmd t (fun _ => fixed w) z) (cost 674) :=
  (Performs.cmd.tab board (venue.plain k) ht (one_le_cost _)
    ((day.basic w).restrict (sunny_plain (k := k)).box) (field_old hz hk)).mono (by trop)

end

variable [Job]

/-!
## Positive paths: deliveries and spool

Their entrance sends are exactly sourced from the actual memory.
So the ideal returns (on that memory) are close to actual, without
requiring size bounds on memory or displacement. We can pass from
actual spindle to the spool in the fabric specification, and likewise
(later) for the stress. This is a small-error comparison in level *4*
for the spool, *5* for stress: the exit level matters.

We also track *size*, assuming size bounds on memory. For this with
positive paths again we do not need to know the displacement.
-/

section
variable [Test]

abbrev size := c.size ⊔ e

lemma size_nonneg : 0 ≤ size := run.nonneg.trans le_sup_right

lemma error_le (q) : e ≤ cost q * size :=
  le_trans le_sup_right (le_mul_of_one_le_left size_nonneg (one_le_cost q))

abbrev ideal (i : Plus) := (play i).emit i.1 (memory i.1)

lemma ideal_store [Projection] : Store Ω ideal :=
  fabric.play.emitStore (memory_store.pull Change.id.fst)

variable [HarmonicTransfer.FarApart]

lemma plus_error (i : Plus) :
    Tab (space (play i).tip.level) (forward i - ideal i) (cost 674.15 * e) :=
  run.tracks (.inl i) le_rfl
    ((fabric.play.source.store.dot3 (memory_store.pull Change.id.fst)).slice i)
    ((Tab.zero.congr op (fun _ hx => sub_eq_zero.mpr (send_plus i hx))).mono run.nonneg)

lemma positive_send {k} (hm : ∀ i, Tab (space 4) (memory i) k) (i : Plus) :
    Tab (space 4) (sent (.inl i)) (cost 671 * k) :=
  ((space_old (fabric.play.source.tab i) (by decide)).dot (hm _)).congr op (send_plus i)

lemma positive_return [Projection] {k} (hk : e ≤ k)
    (hm : ∀ i, Tab (space 4) (memory i) k) (i : Plus) :
    Tab (space (play i).tip.level) (forward i) (cost 674.16 * k) := by
  have nn := run.nonneg.trans hk
  have h : Tab (space (play i).tip.level)
      (forward i - (play i).path.run (g.shot (time i.1)) Ω 0) (cost 674.15 * (cost 671 * k)) :=
    run.tracks (.inl i) (hk.trans (le_mul_of_one_le_left nn (one_le_cost _)))
      (show RegularOn 0 _ from RegularOn.const _)
      (by rw [sub_zero]; exact positive_send hm i)
  have s := fabric.play.path.source venue.law QΩ i
  refine (h.congr op ?_).mono ?_
  · intro x hx
    rw [Pi.sub_apply, (s.act (vie.shot (time_mem i.1)) openΩ).zero hx, Pi.zero_apply, sub_zero]
  · trop [nn]

/-! ## Tally returns against a program supported at a given exit level -/

/-- Flat total (as used with actual returns). -/
def tally (w : Plus → FieldOn E) (r : Plus → AsymptoticVector3 → 𝓡) (p : Event) : E :=
  total (fun i => r i p.2 • w i p)

/-- Nested total with ideal returns (for the fabric). -/
def nested (w : Plus → FieldOn E) (p : Event) : E :=
  total (fun i => total (fun j => ideal (i, j) p.2 • w (i, j) p))

/-- Program coefficients, blank except on paths exiting at level k. -/
structure Payload (k : ℕ) (w : Plus → FieldOn E) : Prop where
  bill : Bill (field k) w (cost 674)
  mode : ∀ i, (play i).tip.level = k ∨ EqOn (w i) 0 b.dom

namespace Payload
variable {k : ℕ} {w : Plus → FieldOn E}

omit [Test] [HarmonicTransfer.FarApart] in
lemma tally_reg (hw : Payload k w) {z} (hz : Store Ω z) :
    RegularOn (tally w z) b.dom :=
  (hz.static.smul hw.bill.store).reg_total board.isOpen

omit [Test] in
lemma pay (hw : Payload k w) {z} (hz : Store Ω z)
    {K : ℝ} (hK : 0 ≤ K)
    (price : ∀ i, Tab (space (play i).tip.level) (z i) K) :
    Tab (field k) (tally w z) (cost 674.01 * K) := by
  have t (i) : Tab (field k) (fun p => z i p.2 • w i p) (K * cost 674) := by
    rcases hw.mode i with h | h
    · have hz' := price i
      rw [h] at hz'
      exact hz'.static.smul (hw.bill.tab i)
    · refine (Tab.zero.congr board.isOpen ?_).mono (mul_nonneg hK (Real.exp_pos _).le)
      intro p hp
      simp [h hp]
  exact (Tab.total board.isOpen (hz.static.smul hw.bill.store) t).mono (by trop [hK, size_plus])

variable [Projection]

lemma priced (hw : Payload k w) {K} (hk : e ≤ K)
    (hm : ∀ i, Tab (space 4) (memory i) K) :
    Tab (field k) (tally w forward) (cost 674.2 * K) := by
  have nn := run.nonneg.trans hk
  exact (hw.pay forward_store (by trop [nn]) (positive_return hk hm)).mono (by trop [nn])

lemma discrepancy (hw : Payload k w) :
    Tab (field k) (tally w forward - nested w) (cost 674.2 * e) := by
  have h := hw.pay (forward_store.sub ideal_store) (by trop [run.nonneg]) plus_error
  refine (h.congr board.isOpen ?_).mono ?_
  · intro p hp
    have i := (ideal_store.static.smul hw.bill.store).varies hp
    have u := (forward_store.static.smul hw.bill.store).varies hp
    dsimp [tally, nested]
    rw [← total_prod i, ← total_sub u i]; simp [sub_smul]
  · trop [run.nonneg]

end Payload

omit [Test] in
lemma spool_payload : Payload 4 (fun i => (play i).thread) where
  bill := ⟨show Store b.dom _ from fabric.play.thread.store, fun i =>
    (field_old (fabric.play.thread.tab i) (by decide)).mono (by trop)⟩
  mode i := by
    rcases fabric.play.mode i with h | h
    · exact .inl (congrArg Terminal.level h.1)
    · exact .inr (fun _ _ => congrFun h.2 _)

variable [Projection]

lemma actual_priced {K} (hk : e ≤ K) (hm : ∀ i, Tab (space 4) (memory i) K) :
    Tab (field 4) actual (cost 674.2 * K) :=
  spool_payload.priced hk hm

lemma spool_error :
    Tab (field 4) (actual - F.spool memory) (cost 674.2 * e) :=
  spool_payload.discrepancy

lemma fabric_spool (hm : ∀ i, Tab (space 4) (memory i) (cost 674.6 * size)) :
    Tab (field 4) (F.spool memory) (cost 674.7 * size) := by
  refine (((actual_priced (error_le _) hm).sub spool_error).congr board.isOpen ?_).mono ?_
  · intro p _
    simp
  · trop [run.nonneg]

end

/-! ## Stress and response -/

section
variable [Test]

lemma vo_reg [Projection] : RegularOn (g.vo Ω s.Q z₀) b.dom :=
  trial.reg.add ((vie.tr_vie board).reg
    ⟨run.reg, v.R, venue.inner, venue.core.trans QΩ, run.support⟩)

lemma response_reg [Projection] : RegularOn y b.dom :=
  (Performs.bay.natural board start_mem vie.regL).reg vo_reg

lemma initial (x) (hx : x ∈ Ω) : z₀ (start, x) = 0 := by
  obtain ⟨_, _, _, eq⟩ := run.momentum
  rw [eq (show (start, x) ∈ b.slab span from ⟨start_span, hx⟩), Lantern.passive_init]

lemma differentiate {f} (hf : RegularOn f b.dom)
    (eq : EqOn z₀ (g.L.passive start f) (b.slab span)) {p} (hp : p ∈ b.slab span) :
    dot z₀ p + g.Av p *ᵥ z₀ p = f p := by
  have hm : p ∈ b.dom := ⟨venue.span hp.1, hp.2⟩
  have hu : UniqueDiffOn 𝓡 (b.slab span) :=
    (col_uniqueDiffOn_Icc start_lt_finish).prod op.uniqueDiffOn
  have db := (run.reg.regAt (board.isOpen.mem_nhds hm)).cdr
  have h := vie.passive board start_mem hf hm
  have d : dot z₀ p = dirDerivWithin univ (1, 0) (g.L.passive start f) p :=
    calc
      _ = _ := (db.cds_of_subset hu (subset_univ _) hp [(1, 0)]).symm
      _ = _ := cds_congr eq hp _
      _ = _ := h.reg.cdr.cds_of_subset hu (subset_univ _) hp _
  rw [d, h.eqn, eq hp]; abel

end

section
variable [HarmonicTransfer.FarApart]
abbrev push (i : Plus) := (play i).command start

lemma push_payload : Payload 5 push where
  bill := ⟨fabric.play.commandStore start_mem,
    fun i => cmd_price (fabric.play.profile.tab i) start_span _ le_rfl⟩
  mode i := by
    rcases fabric.play.mode i with h | h
    · right
      unfold push play Shuttle.command
      rw [h.2]
      exact (station_natural day start_mem _).zero
    · exact .inl h.1

variable [Test]

abbrev sentStress := net.stress ret
abbrev wanted := F.stress memory
abbrev flaw := sentStress - wanted

lemma sentStress_reg : RegularOn sentStress b.dom :=
  push_payload.tally_reg forward_store

lemma flaw_price [Projection] : Tab (field 5) flaw (cost 674.2 * e) :=
  push_payload.discrepancy

omit [HarmonicTransfer.FarApart] in
lemma flaw_holds : b.Holds v.R flaw := fun t ht =>
  have h (i) := fabric.play.commandHolds start_mem i t ht
  (Inside.total (fun i => (h i).smul (forward i))).sub
    (Inside.total fun i => Inside.total fun j => (h (i, j)).smul (ideal (i, j)))

end

/-!
## Memory error on listening

Reply to a spool chosen within tolerance: use exact negative paths
and the direct read. They give the actual memory (less signal)
within the prescribed price. For this step the readouts on the
displacement just need to constitute a regular family.
-/

section
variable [Test]

abbrev heard (j : Minus) :=
  g.readout start finish (fun _ => fixed (hear j).tip.station) (hear j).profile y

/-- Exact returns given a spool. -/
def echo (z) (j : Minus) :=
  (hear j).path.turn.run (g.shot (time j.1)) Ω (input y z j)

/-- Exact memory response, less the external signal. -/
def recall (z) := back z (echo z)

lemma natural_watch [Projection] : Natural b start (fun W => g.watch W y) := by
  refine ⟨vie.duct_watch_left board response_reg, board, start_mem, fun _ _ e => ?_⟩
  simp only [Vie.watch, Shot.watch, slice, e _ right_mem_uIcc]

theorem read_store [Projection] : Store Ω heard :=
  (natural_watch.store (fabric.hear.commandStore finish_mem)).interval
    board start_mem finish_mem

variable {z : FieldOn Spindle}

lemma input_store [Projection] (hz : RegularOn z b.dom) :
    Store Ω (input y z) :=
  read_store.add ((fabric.hear.thread.store.plait (.const hz)).interval board start_mem finish_mem)

lemma echo_store [Projection] (hz : RegularOn z b.dom) :
    Store Ω (echo z) :=
  fabric.hear.path.turn.run_store Change.id.fst (input_store hz)

omit [Test] in
/-- Negative paths start at level at most four, so we can accept a
level-four error in the spool. -/
lemma lower_le (j : Minus) : (net.src (.inr j)).level ≤ 4 := by
  change 8 - (F.hear j).tip.level ≤ 4
  rcases fabric.hear.mode j with h | h <;> rw [h.1] <;> decide

variable [HarmonicTransfer.FarApart]

omit [Test] in
lemma snag_price {K} (h : Tab (field 4) z K) (j : Minus) :
    Tab (RoutingCircuit.port (net.src (.inr j))) (snag (hear j).thread z) (cost 671 * K) := by
  have t := ((field_old (fabric.hear.thread.tab j) (by decide)).plait h).interval
    board (venue.plain 4) start_span finish_span
  exact t.restrict (Box.Gives.level (lower_le j))

/-- Given readout prices, price the sends on negative paths. -/
lemma negative_send [Projection]
    (hm : ∀ i, Tab (space 4) (memory i) (cost 674.8 * size)) (j : Minus)
    (price : Tab (RoutingCircuit.port (net.src (.inr j))) (heard j) (cost 674.9 * size)) :
    Tab (RoutingCircuit.port (net.src (.inr j))) (sent (.inr j)) (cost 674.9 * size) := by
  have h := actual_priced (error_le _) hm
  refine ((price.add (snag_price h j)).congr op (send_minus j)).mono ?_
  trop [run.nonneg]

def Nearby (z) := Tab (field 4) (actual - z) (cost 674.4 * e)

lemma nearby [Projection] (h : Tab (field 4) (z - F.spool memory) (cost 674.4 * e)) :
    Nearby z := by
  refine ((spool_error.sub h).congr board.isOpen ?_).mono ?_
  · intro p _
    simp
  · trop [run.nonneg]

namespace Nearby

omit [HarmonicTransfer.FarApart] in
theorem reg (h : Nearby z) : RegularOn z b.dom :=
  (actual_reg.sub (Tab.reg h)).congr (by intro p _; simp)

lemma input_close (h : Nearby z) (j : Minus) :
    Tab (RoutingCircuit.port (net.src (.inr j))) (sent (.inr j) - input y z j) (cost 674.41 * e) := by
  refine ((snag_price h j).congr op ?_).mono ?_
  · intro x hx
    rw [Pi.sub_apply, send_minus j hx, input, input, Pi.add_apply, Pi.add_apply,
      add_sub_add_left_eq_sub]
    exact ((natural_snag (fabric.hear.thread.store.slice j)).sub
      actual_reg h.reg (show (finish, x) ∈ b.dom from ⟨finish_mem, hx⟩)).symm
  · trop [run.nonneg]

lemma echo_close [Projection] (h : Nearby z) (j : Minus) :
    Tab (space 4) (reverse j - echo z j) (cost 674.42 * e) := by
  have le := le_mul_of_one_le_left run.nonneg (one_le_cost 674.41)
  have t := run.tracks (.inr j) le ((input_store h.reg).slice j) (h.input_close j)
  exact t.mono (by trop [run.nonneg])

theorem recall_error [Projection] (h : Nearby z) (i) :
    Tab (space 4) (memory i - beta c i - recall z i) (cost 674.5 * e) := by
  have back_err := Tab.total op
    (((reverse_store.sub (echo_store h.reg)).smul fabric.hear.source.store).pull
      ((Change.const i).prod Change.id))
    (fun j => (h.echo_close (i, j)).smul
      (space_old (fabric.hear.source.tab (i, j)) (by decide)))
  have drag_err := ((field_old (fabric.read.tab i) (by decide)).hook h).interval
    board (venue.plain 4) start_span finish_span
  refine ((drag_err.add back_err).congr op ?_).mono ?_
  · intro x hx
    have f := ((reverse_store.smul fabric.hear.source.store).pull
      ((Change.const i).prod Change.id)).varies hx
    have g := (((echo_store h.reg).smul fabric.hear.source.store).pull
      ((Change.const i).prod Change.id)).varies hx
    dsimp [memory, back, recall]
    rw [add_sub_cancel_left, add_sub_add_comm, ← total_sub f g]
    simp only [sub_smul]
    congr 1
    exact ((natural_drag (fabric.read.store.slice i)).sub
      actual_reg h.reg (show (finish, x) ∈ b.dom from ⟨finish_mem, hx⟩)).symm
  · trop [run.nonneg, fabric.hear.size]

end Nearby

omit [HarmonicTransfer.FarApart] in
lemma recall_inside (z i) : Inside Ω r.pen (memory i - beta c i - recall z i) := by
  rw [memory, Pi.add_apply, add_sub_cancel_left]
  exact (back_inside _ _ _).sub (back_inside _ _ _)

end

/-!
## Adjoint charge identity

For the exact negative network integrated against a test, expose a
common direct part and one term per path in both charges. Everything
before applying volume is a pointwise identity, using natural column
operations. For each path separately the terms give equal contributions
to the volume integrals by path adjointness.
-/

namespace Charge

section

abbrev vol (i) := (pic i).vol Ω (E := 𝓡)

lemma sum_vol (i) {w d} {r : MinusType → AsymptoticVector3 → 𝓡}
    (hd : Source Ω d) (hr : Store Ω r) (hs : ∀ j, Inside Ω v.Q (r j))
    (e : EqOn w (fun x => d x + total (fun j => r j x)) Ω) :
    vol i w = vol i d + total (fun j => vol i (r j)) := by
  have h := vie.shot (time_mem i)
  refine ((pic i).vol_congr e).trans ((h.vol_add openΩ hd
    ⟨hr.reg_total op, v.Q, venue.law, QΩ, .total hs⟩).trans ?_)
  exact congrArg (_ + ·) (h.vol_total openΩ venue.law QΩ hr hs)

lemma fix_left (i) : Change (fun j => ((i, j) : Minus)) :=
  (Change.const i).prod Change.id

variable {z : FieldOn Spindle} {f : AsymptoticVector3 → AsymptoticVector3}

def direct (z) (i) (f : AsymptoticVector3 → AsymptoticVector3) (x) := f x ⬝ᵥ drag (reed i) z x

lemma direct_source (hz : RegularOn z b.dom) (hf : RegularOn f Ω) (i) :
    Source Ω (direct z i f) where
  reg := hf.dot (((fabric.read.store.hook (.const hz)).interval
    board start_mem finish_mem).slice i)
  tucked := ⟨_, venue.law, QΩ, .of_zero fun x hx hn => by
    simp [direct, ((drag_inside z i).mono (penR.trans venue.core)).zero_at hx hn]⟩

lemma direct_ci (hz : RegularOn z b.dom) (i) {x} (hx : x ∈ Ω)
    (f : AsymptoticVector3 → AsymptoticVector3) :
    interval start finish (fun p => f p.2 ⬝ᵥ hook (reed i p) (z p)) x = direct z i f x := by
  let L := dotProductBilin 𝓡 𝓡 (f x)
  exact intervalIntegral_clm ((reg_column ((fabric.read.store.hook (.const hz)).slice i) hx).ni.mono
    (board.interval.uIcc_subset start_mem finish_mem)) L.toContinuousLinearMap

abbrev emit (i f) (j : MinusType) := (hear (i, j)).emit i f

end

variable {z : FieldOn Spindle} {f : AsymptoticVector3 → AsymptoticVector3}

variable [Test]

lemma input_inside [Projection] (hz : RegularOn z b.dom) (j) : Inside Ω v.Q (input y z j) :=
  have h := natural_integrate board start_mem (E := 𝓡)
  (((h.comp natural_watch).holds (fabric.hear.commandHolds finish_mem j) finish finish_mem).mono
    venue.core).add
    ((h.comp (natural_plait_left hz)).holds (fabric.hear.belt j) finish finish_mem)

variable [Projection]

omit [Test] in
lemma emit_family (hf : RegularOn f Ω) (i) : Store Ω (emit i f) :=
  (fabric.hear.emitStore (.const hf)).pull (fix_left i)


lemma charge_eq (hz : RegularOn z b.dom) (i) (hf : RegularOn f Ω) :
    F.charge i f y z = vol i (direct z i f) + total
      (fun j => vol i (fun x => emit i f j x * input y z (i, j) x)) := by
  have he := emit_family hf i
  refine sum_vol i (direct_source hz hf i)
    (he.mul ((input_store hz).pull (fix_left i)))
    (fun j => (input_inside hz _).smul (emit i f j)) ?_
  have ht := (fabric.hear.commandStore finish_mem).pull (fix_left i)
  have hr := fabric.hear.thread.store.pull (fix_left i)
  let w := g.watch (F.hear.stress finish i f) y
  let r p := plait (F.hear.thread i f p) (z p)
  let d (p : Event) := f p.2 ⬝ᵥ hook (reed i p) (z p)
  have hp := natural_plait_left hz
  have rw' : RegularOn w b.dom :=
    natural_watch.reg ((he.static.smul ht).reg_total board.isOpen)
  have rr : RegularOn r b.dom :=
    hp.reg ((he.static.smul hr).reg_total board.isOpen)
  have rd : RegularOn d b.dom :=
    (hf.comp RegularOn.id.snd (fun _ h => h.2)).dot ((fabric.read.store.hook (.const hz)).slice i)

  intro x hx
  have q : (finish, x) ∈ b.dom := ⟨finish_mem, hx⟩
  have h := natural_integrate board start_mem (E := 𝓡)
  trans integrate start (d + (w + r)) (finish, x)
  · apply intervalIntegral_congr
    intro t _
    change w (t, x) + _ = d (t, x) + (w (t, x) + r (t, x))
    simp only [Fabric.spindle, d, r, dot_hook, reed, plait, Pi.add_apply, add_dotProduct,
      Finset.sum_add_distrib]
    abel
  refine (h.add rd (rw'.add rr) q).trans (congrArg₂ (· + ·) (direct_ci hz i hx f)
    ((h.add rw' rr q).trans ?_))
  have j := h.comp natural_watch
  have k := h.comp hp
  refine (congrArg₂ (· + ·) (scatter j he ht q) (scatter k he hr q)).trans
    ((total_add ((he.static.smul (j.store ht)).varies q)
      ((he.static.smul (k.store hr)).varies q)).symm.trans ?_)
  exact congrArg total (funext fun _ => (mul_add _ _ _).symm)

theorem pair (hz : RegularOn z b.dom) (i) (hf : RegularOn f Ω) :
    (pic i).pairs Ω f (recall z i) = F.charge i f y z := by
  have hs := fabric.hear.source.store
  have he := echo_store hz
  have hm := ((hs.dot3 (.const hf)).mul he).pull (fix_left i)
  refine (sum_vol i (direct_source hz hf i) hm ?_ ?_).trans ?_
  · exact fun j => .of_zero fun x hx hn => by
      rw [((fabric.hear.start _).mono (penR.trans venue.core)).zero_at hx hn]
      simp
  · intro x hx
    dsimp [recall, back]
    rw [dotProduct_add,
      dot_total (((he.smul hs).pull (fix_left i)).varies hx)]
    refine congrArg (_ + ·) (congrArg total (funext fun j => ?_))
    rw [dotProduct_smul, smul_eq_mul, mul_comm, dotProduct_comm]
  · rw [charge_eq hz i hf]
    refine congrArg (_ + ·) (congrArg total (funext fun j => ?_))
    exact ((fabric.hear.path.source venue.law QΩ (i, j)).adjoint
      (vie.shot (time_mem i)) openΩ ((hs.slice (i, j)).dot hf)
      ((input_store hz).slice (i, j))).symm

end Charge

/-! ## Conclude -/

section
variable [Test] [Projection]
variable [HarmonicTransfer.FarApart]

/-- The reconstructed memory makes us a candidate for fabric stability,
*before* any size estimates on the response. In particular:

* The stress discrepancy and the error in recalled memory are both
  controlled, by error estimates on positive then negative paths.
* The charge identities give the weak description of memory. -/
lemma candidate : F.Candidate c s memory z₀ e where
  nonneg := run.nonneg
  store := memory_store
  inside := memory_inside
  state := run.reg
  support := run.support
  initial := initial
  momentum := by
    obtain ⟨err, t, supp, eq⟩ := run.momentum
    have d := vie.duct_divT board
    have df := flaw_price.divT board.isOpen (Drum.Bid.plain (k := 4)) (geo_field 5)
      (day.rate.density.restrict (sunny_plain (k := 5)).box)
      (day.rate.inverse.restrict (sunny_plain (k := 5)).box)
    refine ⟨err - g.divT flaw, (t.sub df).mono (by trop [run.nonneg]),
      supp.sub (d.holds venue.inner.isClosed flaw_holds), ?_⟩
    intro p hp
    have hf : RegularOn (g.force (g.vo Ω s.Q z₀) sentStress + err) b.dom :=
      ((vie.regB.mulVec vo_reg).sub (d.reg sentStress_reg)).add t.reg
    have hm : p ∈ b.dom := ⟨venue.span hp.1, hp.2⟩
    have hw : g.divT wanted p = g.divT sentStress p - g.divT flaw p := by
      have z := d.sub sentStress_reg flaw_price.reg hm
      rw [show sentStress - flaw = wanted from sub_sub_cancel _ _] at z
      exact z
    rw [differentiate hf eq hp]
    change _ = g.force _ wanted p + _
    simp only [Vie.force, Pi.sub_apply, Pi.add_apply, hw]
    abel
  recall z hz i := by
    have h := nearby hz
    refine ⟨_, h.recall_error i, recall_inside _ _, ?_⟩
    intro f hf
    rw [sub_sub_cancel]
    exact Charge.pair h.reg i hf
  spool := fabric_spool

omit [Projection] in
lemma price_heard (hy : Tab (field 4) y (cost 674.8 * size)) (j : Minus) :
    Tab (RoutingCircuit.port (net.src (.inr j))) (heard j) (cost 674.9 * size) := by
  rcases fabric.hear.mode j with h | h
  · apply (Tab.zero.congr op _).mono (mul_nonneg (Real.exp_pos _).le size_nonneg)
    unfold heard hear
    rw [h.2]
    exact silent _ _
  · have src : (net.src (.inr j)).level = 3 := by
      change 8 - (F.hear j).tip.level = _
      rw [h.1]
    have t := cmd_price (fabric.hear.profile.tab j) finish_span (hear j).tip.station
      (k := 3) (by decide)
    have hw := hy.watch board.isOpen (Drum.Bid.plain (k := 3)) t (geo_field 3)
    rw [RoutingCircuit.port, src]
    refine (hw.interval board (venue.plain 3) start_span finish_span).mono ?_
    trop [run.nonneg]

lemma estimate (stable : F.Stable c s) :
    net.Estimate c s z₀ ret e := by
  obtain ⟨hm, hb, hy, win⟩ := stable _ _ _ candidate
  refine ⟨hb.mono (by trop [run.nonneg]), ?_, ?_⟩
  · rintro (i | j)
    · exact (positive_send hm i).mono (by trop [run.nonneg])
    · exact negative_send hm j (price_heard hy j)
  · exact le_trans win (max_le_max le_rfl (by trop [run.nonneg]))

end

lemma result [HarmonicTransfer.FarApart] [Projection] [GateTheory]
    (h : ∀ c s d, Trial v g a c s d → F.Stable c s) :
    Result v g a := by
  refine valid.result ?_
  intro c s d trial z₀ ret e run
  let : Test := ⟨c, s, d, trial, z₀, ret, e, run⟩
  exact estimate (h _ _ _ trial)

end Route

public theorem makeRouter [Projection] :
    WStep (HarmonicTransfer.FarApart GateTheory) (: Router) := by
  filter_upwards with p
  intros
  constructor
  intro loom μ ν ip im F fabric h
  let : Route.Job := ⟨μ, ν, F, fabric⟩
  exact Route.result h

end PressureFeedback.PressureLaw.Spool

end

end OAI.MathematicalPhysics.NavierStokes
