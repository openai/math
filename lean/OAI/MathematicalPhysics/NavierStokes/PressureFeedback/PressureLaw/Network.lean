module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.ShortPathRouting

/-!
# Connect the racks

The plus paths produce the stress and spool; negative paths listen
to both the physical response and the spool, to produce memory.
We explicitly expand the spool and memory (assuming the *returns*
on each rack given), to write the sends as combinations of returns.

The bus checks that every required connection respects levels,
stations, and causality. At the same node we can connect directly
from minus to plus. Every other connection requires meeting of two
time profiles; by early/late timing, such meetings link strictly
from earlier to later nodes.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

/-! ## Pairing on the spool

Thread-thread pairing (snag) and application of transposed local
read (drag). We use the naturality of these operations to split
totals into one path at a time.
-/

variable [Scale]

section
open scoped Spool.Loom.QuickWeave

namespace Spool.Route

/-- Transpose of the local read map. -/
def hook (r : Reed) (z : Spindle) : AsymptoticVector3 :=
  ∑ k, (r k)ᵀ *ᵥ z k

theorem dot_hook (f : AsymptoticVector3) (r : Reed) (z : Spindle) :
    f ⬝ᵥ hook r z = plait (weave r f) z := by
  simp [hook, plait, weave, dotProduct_sum, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem hook_zero (z : Spindle) : hook 0 z = 0 := by simp [hook]

theorem zero_plait (z : Spindle) : plait 0 z = 0 := by simp [plait]

variable [Params]

def snag (u z : FieldOn Spindle) :=
  slice (integrate start fun p => plait (u p) (z p)) finish

def drag (J : FieldOn Reed) (z : FieldOn Spindle) :=
  slice (integrate start fun p => hook (J p) (z p)) finish

end Spool.Route

open Spool Spool.Route

variable {ι : Type} [Index ι] {A B : ℝ}

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {U : Set X} {b : Box X}

theorem reg_plait {u z : X → Spindle} (hu : RegularOn u U) (hz : RegularOn z U) :
    RegularOn (fun x => plait (u x) (z x)) U :=
  .sum fun k _ => (hu.apply k).dot (hz.apply k)

theorem reg_hook {J : X → Reed} {z : X → Spindle} (hJ : RegularOn J U) (hz : RegularOn z U) :
    RegularOn (fun x => hook (J x) (z x)) U :=
  .sum fun k _ => (hJ.apply k).transpose.mulVec (hz.apply k)

theorem Store.plait {u z : ι → X → Spindle} (hu : Store U u) (hz : Store U z) :
    Store U (fun i x => plait (u i x) (z i x)) :=
  reg_plait hu.joint hz.joint

theorem Store.hook {J : ι → X → Reed} {z : ι → X → Spindle} (hJ : Store U J) (hz : Store U z) :
    Store U (fun i x => hook (J i x) (z i x)) :=
  reg_hook hJ.joint hz.joint

theorem Tab.plait {u z : X → Spindle} (hu : Tab b u A) (hz : Tab b z B) :
    Tab b (fun x => plait (u x) (z x)) (A * B) :=
  .sum (mul_nonneg hu.nonneg hz.nonneg) fun k _ => (hu.apply k).dot (hz.apply k)

theorem Tab.hook {J : X → Reed} {z : X → Spindle} (hJ : Tab b J A) (hz : Tab b z B) :
    Tab b (fun x => hook (J x) (z x)) (A * B) :=
  .sum (mul_nonneg hJ.nonneg hz.nonneg) fun k _ => (hJ.apply k).transpose.mulVec (hz.apply k)

theorem Bill.plait {u z : ι → X → Spindle} (hu : Bill b u A) (hz : Bill b z B) :
    Bill b (fun i x => plait (u i x) (z i x)) (A * B) :=
  ⟨hu.store.plait hz.store, fun i => (hu.tab i).plait (hz.tab i)⟩

theorem Bill.hook {J : ι → X → Reed} {z : ι → X → Spindle} (hJ : Bill b J A) (hz : Bill b z B) :
    Bill b (fun i x => hook (J i x) (z i x)) (A * B) :=
  ⟨hJ.store.hook hz.store, fun i => (hJ.tab i).hook (hz.tab i)⟩

end

namespace Spool.Route

open Loom
variable [Params] [Loom]

/-- A natural column pairing consumes totals with static weights. -/
theorem scatter
    {E E' : Type} {E₀ E₀' : ℕ → Type}
    [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    [Model E' E₀'] [NormedAddCommGroup E'] [NormedSpace 𝓡 E'] [ModelVectorSpace E' E₀']
    {T : FieldOn E → FieldOn E'} (h : Natural b start T)
    {r : ι → AsymptoticVector3 → 𝓡} {z : ι → FieldOn E}
    (hr : Store Ω r) (hz : Store b.dom z)
    {p} (hp : p ∈ b.dom) :
    T (fun q => total fun i => r i q.2 • z i q) p =
      total fun i => r i p.2 • T (z i) p :=
  (h.total (hr.static.smul hz) hp).trans
    (congrArg total (funext fun i => h.scale (hz.slice i) (r i) hp))

theorem natural_plait {u} (hu : RegularOn u b.dom) :
    Natural b start (fun z p => plait (u p) (z p)) := by
  refine .pointwise board start_mem (L := fun p => plait (u p)) ?_ ?_
    (reg_plait (hu.comp RegularOn.id.fst (fun _ h => h.1)) RegularOn.id.snd)
  · simp [plait, dotProduct_add, Finset.sum_add_distrib]
  · simp [plait, dotProduct_smul, Finset.mul_sum]

theorem natural_drag {J} (hJ : RegularOn J b.dom) :
    Natural b start (fun z => integrate start (fun p => hook (J p) (z p))) := by
  refine (natural_integrate board start_mem).comp
    (.pointwise board start_mem (L := fun p => hook (J p)) ?_ ?_
      (reg_hook (hJ.comp RegularOn.id.fst (fun _ h => h.1)) RegularOn.id.snd))
  · simp [hook, Matrix.mulVec_add, Finset.sum_add_distrib]
  · simp [hook, Matrix.mulVec_smul, Finset.smul_sum]

omit [Params] [Loom] in
lemma plait_comm (z z' : Spindle) : plait z z' = plait z' z :=
  Finset.sum_congr rfl fun _ _ => dotProduct_comm _ _

theorem natural_plait_left {z} (hz : RegularOn z b.dom) :
    Natural b start (fun u p => plait (u p) (z p)) := by
  convert natural_plait hz using 1
  exact funext fun _ => funext fun _ => plait_comm ..

theorem natural_snag {u} (hu : RegularOn u b.dom) :
    Natural b start (fun z => integrate start (fun p => plait (u p) (z p))) :=
  (natural_integrate board start_mem).comp (natural_plait hu)

omit [Params] [Loom] in
theorem dot_total {ι : Type} [Index ι] {f : ι → AsymptoticVector3}
    (hf : Varies f) (u : AsymptoticVector3) :
    u ⬝ᵥ total f = total fun i => u ⬝ᵥ f i :=
  (total_linear hf (dotProductBilin 𝓡 𝓡 u)).symm

end Spool.Route
end

namespace Spool.Rack.OK
open Loom Scatter
variable [Params] [Loom] {ι : Type} [Index ι] {r : Rack ι} {K τ}
  (h : r.OK K τ) {i : Node × ι} {p : Event}
include h

lemma level (hp : (r i).profile p ≠ 0) : (r i).tip.level = 5 := by
  rcases h.mode i with m | m
  · exact (hp (congrFun m.2 p)).elim
  · exact m.1

lemma home (hp : (r i).thread p ≠ 0) : (r i).tip = hub := by
  rcases h.mode i with m | m
  · exact m.1
  · exact (hp (congrFun m.2 p)).elim

end Spool.Rack.OK

namespace Spool.Route
open Loom Scatter
open scoped QuickWeave

/-! ## Wiring design -/

variable [Params] [Loom]

/-- Fix the fabric in a given Loom. -/
class Job where
  PlusType : Type
  MinusType : Type
  [ip : Index PlusType]
  [im : Index MinusType]
  F : Fabric PlusType MinusType
  fabric : F.OK

attribute [implicit_reducible] Job.ip Job.im
attribute [instance] Job.ip Job.im

open Job
variable [Job]

abbrev Plus := Node × PlusType
abbrev Minus := Node × MinusType
abbrev Cord := Plus ⊕ Minus

abbrev play := F.play
abbrev hear := F.hear
abbrev reed := F.localRead

open Classical in
/-- Same-node link to positive paths. -/
def junction {ι : Type} (w : Node × ι → AsymptoticVector3 → AsymptoticVector3)
    (i : Plus) (j : Node × ι) : AsymptoticVector3 → 𝓡 :=
  if i.1 = j.1 then fun x => (play i).source x ⬝ᵥ w j x else 0

def roundtrip (i j : Plus) (x : AsymptoticVector3) :=
  (play i).source x ⬝ᵥ drag (reed i.1) (play j).thread x

def turnback (i : Minus) (j : Plus) :=
  snag (hear i).thread (play j).thread

/-- Target bus, mixing between paths through all spool and memory terms. -/
def net : RoutingCircuit Cord Plus where
  node := Sum.elim Prod.fst Prod.fst
  phase := Sum.elim (fun _ => 1) (fun _ => 0)
  src := Sum.elim (fun _ => hub) (fun i => (hear i).tip.flip)
  dst := Sum.elim (fun i => (play i).tip) (fun _ => hub)
  path := Sum.elim (fun i => (play i).path) (fun i => (hear i).path.turn)
  sense := Sum.elim (fun _ => 0) (fun i => (hear i).profile)
  mix := Sum.elim
    (fun i => Sum.elim (roundtrip i) (junction (fun j => (hear j).source) i))
    (fun i => Sum.elim (turnback i) (fun _ => 0))
  pin := Sum.elim (junction a.cloak) (fun _ _ => 0)
  taps := .inl
  act i := (play i).profile

/-! ## Pricing the network -/

section
omit [Job]
variable {ι κ σ : Type} [Index ι] [Index κ] [Index σ]

private lemma splitBill {f : (ι ⊕ κ) × σ → AsymptoticVector3 → 𝓡}
    (hl : Bill RoutingCircuit.box (fun p : ι × σ => f (.inl p.1, p.2)) (cost 674))
    (hr : Bill RoutingCircuit.box (fun p : κ × σ => f (.inr p.1, p.2)) (cost 674)) :
    Bill RoutingCircuit.box f (cost 674) := by
  have h := (select_side.pull (Change.id (ι := (ι ⊕ κ) × σ)).fst).bill_ite
    (hl.pull (((change_left (Index.decode 0)).comp Change.id.fst).prod Change.id.snd))
    (hr.pull (((change_right (Index.decode 0)).comp Change.id.fst).prod Change.id.snd))
  apply h.congr op
  rintro ⟨i | j, k⟩ x _
  all_goals simp

private lemma splitBill' {f : σ × (ι ⊕ κ) → AsymptoticVector3 → 𝓡}
    (hl : Bill RoutingCircuit.box (fun p : σ × ι => f (p.1, .inl p.2)) (cost 674))
    (hr : Bill RoutingCircuit.box (fun p : σ × κ => f (p.1, .inr p.2)) (cost 674)) :
    Bill RoutingCircuit.box f (cost 674) := by
  have bill : Bill RoutingCircuit.box (fun p : (ι ⊕ κ) × σ => f (p.2, p.1)) (cost 674) :=
    splitBill (hl.pull (Change.id.snd.prod Change.id.fst))
      (hr.pull (Change.id.snd.prod Change.id.fst))
  exact bill.pull (Change.id.snd.prod Change.id.fst)

end

section
variable [HarmonicTransfer.FarApart]

lemma size_plus : ‖Index.size Plus‖ ≤ cost 671 := by
  rw [Index.size_prod]
  trop [norm_size_node, fabric.play.size]

omit [Loom] [Job] [Scale] in
private lemma fee : fabricPrice ≤ cost 674 := by trop

omit [Loom] [Job] in
private lemma relax : fabSpec.Gives Channel.spec :=
  .design (by trop) fun _ => Subset.rfl

omit [Job] in
private lemma spatial_relax : fabBox.Gives RoutingCircuit.box := relax.spatial

omit [Job] in
lemma cloak_bill : Bill fabBox a.cloak fabricPrice := by
  have gr : (spaceOld v).Gives fabBox :=
    ⟨Subset.rfl, Subset.rfl, fun _ => ball_subset (by trop), .inr (.inl rfl)⟩
  exact (game.budget.restrict gr).mono (by trop)

private lemma junction_bill {ι : Type} [Index ι]
    {w : Node × ι → AsymptoticVector3 → AsymptoticVector3}
    (h : Bill fabBox w fabricPrice) :
    Bill RoutingCircuit.box (Function.uncurry (junction w)) (cost 674) := by
  classical
  have s := fabric.play.source.pull (Change.id (ι := Plus × (Node × ι))).fst
  exact (Change.id.fst.fst.select_eq Change.id.snd.fst).bill_ite
    (((s.dot (h.pull Change.id.snd)).restrict spatial_relax).mono (by trop))
    (Bill.zero.mono (by trop))

private lemma bill_mix : Bill RoutingCircuit.box (Function.uncurry net.mix) (cost 674) := by
  refine splitBill (splitBill' ?_ (junction_bill fabric.hear.source))
    (splitBill' ?_ (Bill.zero.mono (by trop)))
  · have hi := Change.id (ι := Plus × Plus)
    have t := (fabric.read.pull hi.fst.fst).hook (fabric.play.thread.pull hi.snd)
    have h := (fabric.play.source.pull hi.fst).dot
      (t.interval board venue.design start_wide finish_wide)
    exact (h.restrict spatial_relax).mono (by trop)
  · have hi := Change.id (ι := Minus × Plus)
    have h := ((fabric.hear.thread.pull hi.fst).plait
      (fabric.play.thread.pull hi.snd)).interval board venue.design start_wide finish_wide
    exact (h.restrict spatial_relax).mono (by trop)

-- A received coefficient, against weights on the paths.
private lemma junction_eval {ι : Type} [Index ι]
    {w : Node × ι → AsymptoticVector3 → AsymptoticVector3}
    (h : Bill fabBox w fabricPrice) (i) {x} (hx : x ∈ Ω)
    {t : Node × ι → 𝓡} (ht : Varies t) :
    total (fun j => junction w i j x * t j) =
      (play i).source x ⬝ᵥ total (fun j => t (i.1, j) • w (i.1, j) x) := by
  have m : Varies (fun j => junction w i j x) :=
    ((junction_bill h).store.varies hx).pull ((Change.const i).prod Change.id)
  have d := (ht.smul (h.store.varies hx)).pull ((Change.const i.1).prod Change.id)
  rw [total_prod (m.mul ht), total_single i.1, dot_total d]
  · congr 1; funext j
    simp [junction, dotProduct_smul, mul_comm]
  · exact fun k ne => by simp [junction, Ne.symm ne, total_zero]

end

/-! ## Connections and causality -/

omit [Job] in
private lemma meeting {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] {f : FieldOn E} {x}
    (hx : x ∈ Ω) (hn : interval start finish f x ≠ 0) :
    ∃ p ∈ b.slab wide, f p ≠ 0 := by
  by_contra! bad
  apply hn
  have e : EqOn (fun t => f (t, x)) (fun _ => 0) (uIcc start finish) :=
    fun t ht => bad _ ⟨span_wide (by rwa [uIcc_of_le start_lt_finish.le] at ht), hx⟩
  unfold interval
  simp [intervalIntegral_congr e]

omit [Loom] [Job] in
private lemma earlier {i j t} (hj : Late j t) (hi : Early i t) : time j < time i :=
  ((lt_add_of_pos_right _ (cpowN_pos _)).trans (hj.trans hi)).trans (sub_lt_self _ (cpowN_pos _))

private lemma connect {i j} {x} (hx : x ∈ Ω) (hn : net.mix i j x ≠ 0) :
    net.dst j = net.src i ∧ net.Before j i := by
  rcases i with i | i <;> rcases j with j | j
  · have hd : drag (reed i.1) (play j).thread x ≠ 0 :=
      fun z => hn (by change roundtrip i j x = 0; simp [roundtrip, z])
    unfold drag slice integrate at hd
    obtain ⟨p, hp, h⟩ := meeting hx hd
    have n : hook (reed i.1 p) ((play j).thread p) ≠ 0 := h
    have hi : reed i.1 p ≠ 0 := fun z => n (by rw [z, hook_zero])
    have hj : (play j).thread p ≠ 0 := fun z => n (by simp [z, hook])
    have late := fabric.play.clock j _ hp hj
    exact ⟨fabric.play.home hj, Or.inl (earlier late (fabric.clock _ _ hp hi))⟩
  · change junction (fun j => (hear j).source) i j x ≠ 0 at hn
    have same : i.1 = j.1 := Classical.byContradiction fun ne => hn (by simp [junction, ne])
    exact ⟨rfl, Or.inr ⟨congrArg time same.symm, show (0 : Fin 2) < 1 by decide⟩⟩
  · have hd : snag (hear i).thread (play j).thread x ≠ 0 := hn
    unfold snag slice integrate at hd
    obtain ⟨p, hp, h⟩ := meeting hx hd
    have n : plait ((hear i).thread p) ((play j).thread p) ≠ 0 := h
    have hi : (hear i).thread p ≠ 0 := fun z => n (by rw [z, zero_plait])
    have hj : (play j).thread p ≠ 0 := fun z => n (by simp [z, plait])
    have late := fabric.play.clock j _ hp hj
    exact ⟨(fabric.play.home hj).trans (congrArg Terminal.flip (fabric.hear.home hi).symm),
      Or.inl (earlier late (fabric.hear.clock i _ hp hi))⟩
  · exact (hn rfl).elim

/-! ## Compile the checks -/

theorem valid [HarmonicTransfer.FarApart] : net.OK where
  size := by
    rw [Index.size_sum, Index.size_prod (ι := Node) (κ := MinusType)]
    trop [size_plus, norm_size_node, fabric.hear.size]
  delivery_size := by trop [size_plus]
  index := Change.id.fst.sum_elim Change.id.fst
  phase := .sum_cases (.const _) (.const _)
  paths := Strand.sum (fabric.play.path.relax spatial_relax fee)
    (fabric.hear.path.turn.relax spatial_relax fee)
  taps := Change.id.inl
  sense := .sum_cases (Bill.zero.mono (Real.exp_pos _).le)
    ((fabric.hear.profile.restrict relax.box).mono fee)
  act := (fabric.play.profile.restrict relax.box).mono fee
  mix := bill_mix
  pin := splitBill (junction_bill cloak_bill) (Bill.zero.mono (by trop))
  sense_support := fun
    | .inl _ => fun _ _ _ _ hn => (hn rfl).elim
    | .inr i => fun t ht x hx hn => venue.core (fabric.hear.support i t ht x hx hn)
  act_support := fabric.play.support
  connect _ _ _ := connect
  reads i p hp hn := by
    rcases i with i | i
    · exact (hn rfl).elim
    refine ⟨?_, fabric.hear.guard i p hp hn⟩
    change 8 - (F.hear i).tip.level ≤ 3
    rw [fabric.hear.level hn]
  plays i p hp hn := ⟨ge_of_eq (fabric.play.level hn), fabric.play.guard i p hp hn⟩

/-!
## Recover the virtual circuit

In a bus run, the memory and spindle need not be known beforehand.
Define the actual spindle z from the positive returns; and then the
actual memory from signal, negative returns and direct read on z.
Show these are exactly what is needed for computing the sends,
by the expansion underlying the mix and pin coefficients.
-/

/-- Memory readback from a spool and negative returns. -/
def back (z : FieldOn Spindle) (m : Minus → AsymptoticVector3 → 𝓡)
    (i : Node) (x : AsymptoticVector3) :=
  drag (reed i) z x + total (fun j => m (i, j) x • (hear (i, j)).source x)

/-- A negative-path input, listening to the displacement and spool. -/
def input (y : FieldOn AsymptoticVector3) (z : FieldOn Spindle) (j : Minus) :=
  g.readout start finish (fun _ => fixed (hear j).tip.station) (hear j).profile y +
  snag (hear j).thread z

lemma back_store {z m} (hz : RegularOn z b.dom) (hm : Store Ω m) :
    Store Ω (back z m) :=
  ((fabric.read.store.hook (.const hz)).interval board start_mem finish_mem).add
    ((hm.smul fabric.hear.source.store).total op)

lemma drag_inside (z i) : Inside Ω r.pen (drag (reed i) z) :=
  (natural_integrate board start_mem).holds
    (show b.Holds r.pen (fun p => hook (reed i p) (z p)) from
      fun t ht x hx hn => fabric.support i t ht x hx
        fun e => hn ((congrArg (hook · _) e).trans (hook_zero _)))
    _ finish_mem

lemma back_inside (z m i) : Inside Ω r.pen (back z m i) :=
  (drag_inside _ _).add (.total fun j => (fabric.hear.start (i, j)).smul _)

/-- Fix a trial and a run on the bus. -/
class Test where
  c : Contest (Pin n)
  s : Team
  d : ℝ
  trial : Trial v g a c s d
  z₀ : FieldOn AsymptoticVector3
  ret : Cord → AsymptoticVector3 → 𝓡
  e : ℝ
  run : net.Candidate c s z₀ ret e

open Test
variable [Test]

abbrev forward (i : Plus) := ret (.inl i)
abbrev reverse (j : Minus) := ret (.inr j)
abbrev y := g.response Ω start s.Q z₀
abbrev sent := net.send c s z₀ ret

/-- Spool from actual positive returns. -/
def actual (p : Event) : Spindle :=
  total (fun i => forward i p.2 • (play i).thread p)

/-- Memory. -/
def memory := beta c + back actual reverse

lemma forward_store : Store Ω forward := run.store.pull Change.id.inl
lemma reverse_store : Store Ω reverse := run.store.pull Change.id.inr

lemma actual_reg : RegularOn actual b.dom :=
  (forward_store.static.smul fabric.play.thread.store).reg_total board.isOpen

lemma memory_store : Store Ω memory := by
  apply Store.add _ (back_store actual_reg reverse_store)
  have w := trial.contest.varies.store.smul game.budget.store
  exact Store.sum (fun j _ => w.pull (Change.id.prod (Change.const j)))

lemma memory_inside (i) : Inside Ω r.pen (memory i) := by
  apply Inside.add _ (back_inside _ _ _)
  refine Inside.of_zero fun x hx h => ?_
  have z (j) := ((game.outer j).mono room.base.subset).zero_at hx h
  simp [beta, z]

variable [HarmonicTransfer.FarApart]

/-! ### Expansion identities -/

private lemma split_send (i) {x} (hx : x ∈ Ω) :
    total (fun j => net.mix i j x * ret j x) =
    total (fun j => net.mix i (.inl j) x * forward j x) +
    total (fun j => net.mix i (.inr j) x * reverse j x) :=
  total_sum (((valid.mix.store.pull ((Change.const i).prod Change.id)).mul run.store).varies hx)

lemma send_minus (j) : EqOn (sent (.inr j)) (input y actual j) Ω := by
  intro x hx
  have z := scatter (natural_snag (fabric.hear.thread.store.slice j))
    forward_store fabric.play.thread.store (show (finish, x) ∈ b.dom from ⟨finish_mem, hx⟩)
  have link : snag (hear j).thread actual x =
      total (fun i => net.mix (.inr j) (.inl i) x * forward i x) :=
    z.trans (congrArg total (funext fun i => mul_comm _ _))
  rw [sent, RoutingCircuit.send, split_send _ hx, input, Pi.add_apply, link]
  simp only [net, RoutingCircuit.external, Sum.elim_inr, Pi.zero_apply, zero_mul, total_zero, add_zero]
  rfl

private lemma from_signal (i : Plus) {x} (hx : x ∈ Ω) :
    net.external c (.inl i) x = (play i).source x ⬝ᵥ beta c i.1 x :=
  (junction_eval cloak_bill i hx trial.contest.varies).trans
    (congrArg (_ ⬝ᵥ ·) (total_fintype _))

private lemma from_negative (i : Plus) {x} (hx : x ∈ Ω) :
    total (fun j => net.mix (.inl i) (.inr j) x * reverse j x) =
      (play i).source x ⬝ᵥ total (fun j => reverse (i.1, j) x • (hear (i.1, j)).source x) :=
  junction_eval fabric.hear.source i hx (reverse_store.varies hx)

omit [HarmonicTransfer.FarApart] in
private lemma from_positive (i : Plus) {x} (hx : x ∈ Ω) :
    total (fun j => net.mix (.inl i) (.inl j) x * forward j x) =
      (play i).source x ⬝ᵥ drag (reed i.1) actual x := by
  have nz := natural_drag (fabric.read.store.slice i.1)
  have hp : (finish, x) ∈ b.dom := ⟨finish_mem, hx⟩
  have z : drag (reed i.1) actual x =
      total (fun j => forward j x • drag (reed i.1) (play j).thread x) :=
    scatter nz forward_store fabric.play.thread.store hp
  have hv : Varies (fun j => forward j x • drag (reed i.1) (play j).thread x) :=
    (forward_store.static.smul (nz.store fabric.play.thread.store)).varies hp
  rw [z, dot_total hv]
  congr 1
  funext j
  rw [dotProduct_smul, smul_eq_mul, mul_comm]
  rfl

lemma send_plus (i) :
    EqOn (sent (.inl i)) (fun x => (play i).source x ⬝ᵥ memory i.1 x) Ω := by
  intro x hx
  have ns := silent (net.src (.inl i)).station y hx
  rw [sent, RoutingCircuit.send, split_send _ hx, from_signal i hx, from_negative i hx, from_positive i hx]
  simp only [memory, Pi.add_apply, back, dotProduct_add]
  exact congrArg (· + _) ((congrArg (· + _) ns).trans (zero_add _))

end Spool.Route
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
