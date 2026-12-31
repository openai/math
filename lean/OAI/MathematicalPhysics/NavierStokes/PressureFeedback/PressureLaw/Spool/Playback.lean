module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Restore
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.RouterAndNodalStability
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Coil
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.StressCutoff
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.Synthesis
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pairing

/-!
# Playback

Build a fabric with exact reading (`Decode`) and exact delivery (`Encode`).
Use them together to prove fault-tolerance: any candidate for this
fabric reconstructs a run of the latch. Thus:

`stable latch  →  stable fabric  →  stable channels`.

The last implication is routing (outside this file). The ingredients
`Plays` and `Listens` are constructed in `Synthesis`. Here we show why
they work.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

namespace Spool.Loom
open scoped QuickWeave

variable [Scale] [Params] [Loom]

section

/-!
## Reduction cartridge

For a single admissible unreduced stress on either leg, package the
reduction identities used for both emission and sensing.

-/

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]

/-- Admissible payload (at the core support). -/
structure Pack (x : FieldOn E) : Prop where
  reg : RegularOn x b.dom
  holds : b.Holds v.R x

variable {x : FieldOn E}

theorem Pack.payload (h : Pack x) : b.Payload x :=
  Loom.payload h.reg h.holds

theorem Pack.apply {T : FieldOn E → FieldOn F} (h : Pack x) (t : Duct b T) : Pack (T x) :=
  ⟨t.reg h.reg, t.holds room.core.closed.isClosed h.holds⟩

/-- One unreduced stress. Leg records choice of anchor: start time
for play, finish time for hear. -/
structure Cartridge (σ : Leg) where
  S : FieldOn AsymptoticMatrix3
  packed : Pack S

namespace Cartridge
variable {σ : Leg} (c : Cartridge σ)

-- Reduced stress and reduction potentials.
def W := g.reduce σ.anchor c.S
def K := g.reduceK σ.anchor c.S
def d := g.reduceD σ.anchor c.S
/-- State shift when un-reducing. -/
def δ := g.restore c.K c.d
/-- Velocity shift (local formula). -/
def q := deltaV σ c.S

theorem packedW : Pack c.W := c.packed.apply (reduce_nat σ).duct

theorem packedK : Pack c.K := c.packed.apply (reduceK_nat σ).duct

theorem packedd : Pack c.d := c.packed.apply (reduceD_nat σ).duct

theorem packedδ : Pack c.δ :=
  ⟨vie.reg_restore board c.packedK.reg c.packedd.reg, vie.holds_restore board
    room.core.closed.isClosed c.packedK.holds c.packedd.holds⟩

theorem initial (x) (hx : x ∈ Ω) : c.δ (σ.anchor, x) = 0 := by
  exact ((vie.shot (anchor_mem σ)).restore_zero openΩ hx
    (K := slice c.K σ.anchor) (d := slice c.d σ.anchor)
    (.of_forall fun _ => ⟨g.reduceK_init .., g.reduceD_init ..⟩)).2

variable {p : Event} {t : 𝓡}

theorem skew (hp : p ∈ b.dom) : (c.K p)ᵀ = -c.K p :=
  g.reduceK_skew board (anchor_mem σ) c.packed.reg hp

theorem horizontal (hp : p ∈ b.dom) : g.div c.W p = g.divT c.W p :=
  (vie.shot hp.1).div_eq_divT openΩ (W := slice c.W p.1)
    (fun x hx => (vie.spot (p.1, x) ⟨hp.1, hx⟩).reduce_mul_N σ.anchor c.S) hp.2

variable [NearlyInternal.ColKernelTheory]

/-- The state shift changes output velocity locally too. -/
theorem leray (ht : t ∈ b.U) :
    NearlyInternal.cLeray ((g.shot t).push Ω (slice c.δ t)) =
      (g.shot t).push Ω (slice (g.div c.K) t) :=
  (vie.shot ht).restore_output openΩ (K := slice c.K t) (d := slice c.d t)
    (c.packedK.payload.source ht) (c.packedd.payload.source ht)
    fun x hx => c.skew (p := (t, x)) ⟨ht, hx⟩

open Matrix

/-- The corresponding change in transferred velocity… -/
theorem transfer (hp : p ∈ b.dom) :
    tr c.δ p = g.div c.K p - (g.L p).proj *ᵥ c.δ p := by
  unfold tr Vie.tr Shot.tr Shot.leray
  rw [c.leray hp.1, (vie.shot hp.1).push_apply openΩ _ hp.2]
  rfl

/-- …is given by the local formula. -/
theorem q_eq (hp : p ∈ b.dom) : c.q p = tr c.δ p := by
  rw [c.transfer hp]
  change shift c.K c.d p = _
  rw [shift, vie.div_isotropic board hp (c.packedd.reg.regAt (board.isOpen.mem_nhds hp))]
  change _ = _ - (g.L p).proj *ᵥ (g.div c.K p - g.grad c.d p)
  rw [mulVec_sub, Lamp.proj, sub_mulVec (x := g.div c.K p), one_mulVec]
  abel

/-- Kinetic identity for this shift. -/
theorem div (hp : p ∈ b.dom) :
    g.divT c.W p = g.div c.S p + adj c.δ p := by
  have dec : (g.A p)ᵀ = g.Av p + g.B p * (g.L p).proj :=
    (sub_eq_iff_eq_add'.mp (vie.spot p hp).vac_diff)
  rw [← c.horizontal hp]
  have h := vie.restore_div board c.packed.reg c.packedK.reg c.packedd.reg
    (fun _ hp => c.skew hp) _ hp.1 (W := c.W)
    (fun x hx => vie.reduce_identity board (anchor_mem σ) c.packed.reg (p := (p.1, x)) ⟨hp.1, hx⟩)
    _ hp.2
  change g.div c.W p = g.div c.S p +
    (dot c.δ p + (g.A p)ᵀ *ᵥ c.δ p - g.B p *ᵥ g.div c.K p) at h
  rw [h, adj, Pi.add_apply, action, c.transfer hp, mulVec_sub, mulVec_mulVec, dec, add_mulVec]
  abel

omit [NearlyInternal.ColKernelTheory] in
theorem harmonic (s : Story) :
    Ticket (fun p => c.δ p ⬝ᵥ s.team.Q p) 0 := by
  refine .vanishes (c.packedδ.payload.dot_right s.trial.reg) ?_
  intro t ht
  have tm := venue.span ht
  exact (vie.shot tm).restore_harmonic openΩ
    (K := slice c.K t) (d := slice c.d t) (Q := slice s.team.Q t)
    (c.packedK.payload.source tm) (c.packedd.payload.source tm)
    (fun x hx => c.skew (p := (t, x)) ⟨tm, hx⟩)
    (reg_slice s.trial.reg tm)
    (fun x hx => s.trial.harmonic (t, x) ⟨ht, hx⟩)

end Cartridge

end

section

/-!
## Decoding the negative leg

Given the listening construction, decoding is exact on every story,
including runs with faults (provided we use the story's true spool).
Crucially the cartridge used to sense on the reduced side is a
*terminal* one; its gauge shift can be tested against displacement
without paying temporal boundaries.

-/

open Matrix

/-- Divergence against displacement pairs up with the currency `watch`. -/
theorem Ticket.ibp {W : FieldOn AsymptoticMatrix3} {Y : FieldOn AsymptoticVector3}
    (hw : Pack W) (hy : RegularOn Y b.dom) :
    Ticket (fun p => g.watch W Y p + g.divT W p ⬝ᵥ Y p) 0 := by
  have w := (hw.apply (vie.duct_watch_left board hy)).payload
  have d := (hw.apply (vie.duct_divT board)).payload.dot_right hy
  refine vanishes (w.add d) ?_
  intro t ht
  have tm := venue.span ht
  have m := vie.shot tm
  refine (m.vol_add openΩ (w.source tm) (d.source tm)).trans (neg_eq_iff_add_eq_zero.mp ?_)
  exact neg_eq_iff_eq_neg.mpr (m.watch_ibp openΩ (W := slice W t) (z := slice Y t)
    (hw.payload.source tm) (reg_slice hy tm))

variable [NearlyInternal.ColKernelTheory] [Projection]

/-- In tests against the displacement, reduction costs a thread. -/
theorem Cartridge.backward (c : Cartridge .minus) (s : Story) :
    Ticket (fun p => (-g.div c.S p) ⬝ᵥ s.Y p -
      (g.watch c.W s.Y p + plait (coil .minus c.S p) (s.spool p))) 0 := by
  -- Three zero tickets combine for this. Horizontal divergence of W matches watch;
  -- the difference of divergences tests δ's momentum operator, hence (adjoint)
  -- gives an incident term (null by harmonicity) and an auxiliary-forcing term.
  have ibp := Ticket.ibp c.packedW s.response
  have adj := s.adjoint c.packedδ.payload c.initial
  have z := ibp.add (c.harmonic s)
  rw [add_zero] at z
  refine adj.cancel z ?_
  intro p hp
  have h : plait (coil .minus c.S p) (s.spool p) = -(tr c.δ p ⬝ᵥ s.e p) := by
    rw [← c.q_eq (sub hp)]
    change plait (![ -(c.q p), 0, 0]) (![s.e p, s.Δ p, s.hold p]) = _
    simp [plait, Fin.sum_univ_succ]
  beta_reduce
  rw [c.div (sub hp), add_dotProduct, neg_dotProduct, h]
  abel

variable {ι κ : Type} [Index ι] [Index κ] [Latched]

/-- Exact reading on every story and test. -/
structure Decode (F : Fabric ι κ) : Prop where
  source : ∀ s : Story, ∀ i, Source Ω (s.goal i)
  charge : ∀ s : Story, ∀ i f, RegularOn f Ω →
    F.charge i f s.Y s.spool = pay i f (s.goal i)

/-- Build `hear` by rendering the listening wires. The charge
uses the rendered (reduced) stress; the backward ticket converts
this to a listening ticket for the unreduced stress. -/
theorem Listens.decode (h : Listens) {play : Rack ι} (hp : play.OK v.R Late) :
    ∃ (κ : Type) (_ : Index κ) (F : Fabric ι κ), F.OK ∧ F.play = play ∧ Decode F := by
  obtain ⟨src, G, Z, ⟨S, hs, force⟩, ticket⟩ := h
  obtain ⟨κ, idx, rack, ok, J, hr, e⟩ := hs.emits
  let F : Fabric ι κ := ⟨play, rack, J⟩
  refine ⟨κ, idx, F, ⟨hp, ok, hr.bill, hr.support, hr.clock⟩, rfl, src, ?_⟩
  intro s i f hf
  have test : Leg.minus.Test f := ⟨hf, by simp⟩
  let c : Cartridge .minus := ⟨S i f, hs.reg i test, hs.holds i f test⟩
  apply Ticket.redeem _ i
  refine (ticket s i f hf).cancel (c.backward s) ?_
  intro p hp
  have stress : EqOn (F.hear.stress finish i f) c.W b.dom := (e i f test).1
  have spindle : F.spindle i f p = coil .minus c.S p + Z i f p := (e i f test).2 (sub hp)
  beta_reduce
  have watch : g.watch (F.hear.stress finish i f) s.Y p = g.watch c.W s.Y p :=
    (vie.duct_watch_left board s.response).congr stress (sub hp)
  have kick : -(g.div c.S p) = G i f p := force i f test hp
  rw [watch, spindle, plait_add, kick]
  abel

omit [NearlyInternal.ColKernelTheory] [Projection]

omit [Latched] in
theorem reg_beta (c : Contest (Pin n)) (i) : RegularOn (beta c i) Ω :=
  .sum fun j _ => (RegularOn.const _).smul (game.budget.store.slice (i, j))

/-- If a story matches the candidate (same displacement, nearby spool),
it determines the candidate's memory up to small error. Indeed the recall
law still applies with this spool. Testing the memory identifies the error
exactly (`detect_eq`). -/
theorem Decode.record {F : Fabric ι κ} (t : Decode F)
    (s : Story) {m z ε} (h : F.Candidate s.c s.team m z ε)
    (y : g.response Ω start s.team.Q z = s.Y)
    (approx : Tab ((plain 4).box b) (s.spool - F.spool m) (cost 674.4 * ε)) (i) :
    Tab ((plain 4).spatial Ω) (m i - l.record s.c s.team (s.Y + s.Δ) s.hold i)
      (cost 674.5 * ε) := by
  obtain ⟨d, hd, _, e⟩ := h.recall _ approx i
  change ∀ f, RegularOn f Ω → _ = F.charge i f (g.response Ω start s.team.Q z) s.spool at e
  rw [y] at e
  have w := (shot i).detect_eq openΩ (((h.store.slice i).sub (reg_beta s.c i)).sub hd.reg)
    (t.source s i).reg fun f hf => by
      simpa only [Pi.sub_apply, Shot.pairs, pay, dotProduct_comm] using
        (e f hf.reg).trans (t.charge s i f hf.reg)
  refine hd.congr openΩ.isOpen ?_
  intro x hx
  have q := w hx
  simp only [Story.goal, Pi.sub_apply] at q ⊢
  rw [sub_right_comm] at q
  exact sub_eq_of_eq_add' (sub_eq_iff_eq_add.mp (sub_left_inj.mp q))

end

section

/-!
## Encoding the positive leg

In contrast to decoding (one test at one node), we must take a
total over nodes to get actual delivered force. Do this on unreduced
stresses; total commutes with differentiation and winding thanks
to the duct property. The third thread keeps the retained projection,
so also track its regularity in this sum.

-/

open Matrix

/-- Input to the play mechanism. -/
structure Loaded (m : Memory) : Prop where
  store : Store Ω m
  inside : ∀ i, Inside Ω r.pen (m i)

variable {m : Memory}

theorem Loaded.plus (h : Loaded m) (i) : Leg.plus.Test (m i) :=
  ⟨h.store.slice i, fun _ => h.inside i⟩

variable [Latched]

theorem Loaded.retain (h : Loaded m) :
    Store b.dom (fun i => l.retain i (m i)) := by
  let u i := l.transport i (m i)
  have mvt : Store Ω u := latch.movement.store.mulVec h.store
  have v0 := (vie.shot start_mem).varies_vol openΩ room.pen.closed (penR.trans RΩ) mvt
    fun i => .of_zero fun _ hx hn => by
      unfold u; rw [Latch.transport, (h.inside i).zero_at hx hn, mulVec_zero]
  have vol : Varies (fun i => (pic (l.next i)).vol Ω (u i)) := by
    have e : (fun i => (pic (l.next i)).vol Ω (u i)) =
        (fun i => (g.shot start).vol Ω (u i)) :=
      funext fun i => vie.vol_eq board (time_mem _) start_mem _
    exact e.symm ▸ v0
  have lift : Store b.dom (fun i p => a.P (time (l.next i), p.2)) :=
    (Store.const game.price.reg).comp
      ((time_varies.pull latch.next).store.prod (.const RegularOn.id.snd))
      fun _ _ hp => ⟨time_mem _, hp.2⟩
  exact (latch.pause.store.comp (.const RegularOn.id.fst) (fun _ _ hp => hp.1)).smul
    (lift.mulVec vol.store)

theorem Loaded.reg_held (h : Loaded m) :
    RegularOn (l.held m) b.dom :=
  h.retain.reg_total board.isOpen

theorem held_inside (m) : b.Holds r.base (l.held m) := by
  refine .total fun i => .of_zero fun p hp hn => ?_
  rw [Latch.retain, Latch.project,
    game.lift.zero_at (p := (time (l.next i), p.2)) ⟨time_mem _, hp.2⟩ hn, zero_mulVec, smul_zero]

namespace Cartridge
variable (c : Cartridge .plus)

/-- Spool entry for tracking reduced momentum dynamics. -/
def u := g.L.passive start (-g.div c.W)
/-- Spool entry for tracking displacement shift. -/
def Δ := g.L.bay start c.q

end Cartridge

omit [Latched] in
theorem tail_duct : Duct b (bundle 0 0) := by
  refine Canal.pointwise board.isOpen (L := fun _ x => ![0, 0, x]) ?_ ?_ ?_
  · intros; funext i; fin_cases i <;> simp
  · intros; funext i; fin_cases i <;> simp
  · refine RegularOn.pi ?_
    intro i; fin_cases i
    · exact RegularOn.const _
    · exact RegularOn.const _
    · exact RegularOn.id.snd

variable {ι κ : Type} [Index ι]

/-- Unreduced cartridge delivering exactly the required latch kick.
Matches the fabric's reduced stress and spool. -/
structure Delivers (F : Fabric ι κ) (m : Memory) (c : Cartridge .plus) : Prop where
  kick : EqOn (-g.div c.S) (l.kicks m) (b.slab span)
  stress : EqOn (F.stress m) c.W b.dom
  spool : EqOn (F.spool m) (bundle c.u c.Δ (l.held m)) b.dom

/-- Exact delivery on every loaded input. -/
def Encode (F : Fabric ι κ) : Prop :=
  ∀ m, Loaded m → ∃ c, Delivers F m c

variable {F : Fabric ι κ}

/-- Deliver by a total sum of rendered stresses. -/
theorem encode {S : Map AsymptoticMatrix3}
    (hs : Makes .plus S (fun i f => bundle 0 0 (l.retain i f)))
    (force : ∀ i f, Leg.plus.Test f →
      EqOn (-g.div (S i f)) (l.toss i f) (b.slab span))
    (deliver : ∀ i f, Leg.plus.Test f →
      EqOn (F.play.stress start i f) (g.reduce start (S i f)) b.dom ∧
      EqOn (F.play.thread i f)
        (coil .plus (S i f) + bundle 0 0 (l.retain i f)) b.dom) :
    Encode F := by
  intro m h
  have st := hs.store _ h.store
  let c : Cartridge .plus :=
    ⟨_, st.reg_total board.isOpen, .total fun i => hs.holds i _ (h.plus i)⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · intro p hp
    have d := vie.div board
    refine (congrArg Neg.neg (d.total st (sub hp))).trans ?_
    refine (total_neg ((d.store st).varies (sub hp))).symm.trans ?_
    exact congrArg total (funext fun i => force _ _ (h.plus i) hp)
  · intro p hp
    exact (congrArg total (funext fun i => (deliver _ _ (h.plus i)).1 hp)).trans
      ((reduce_nat .plus).duct.total st hp).symm
  · intro p hp
    have cd := coil_duct .plus
    refine (congrArg total (funext fun i => (deliver _ _ (h.plus i)).2 hp)).trans ?_
    refine (total_add ((cd.store st).varies hp)
      ((tail_duct.store h.retain).varies hp)).trans ?_
    refine (congrArg₂ _ (cd.total st hp).symm (tail_duct.total h.retain hp).symm).trans ?_
    change bundle c.u c.Δ 0 p + bundle 0 0 (l.held m) p = _
    funext i; fin_cases i <;> simp [bundle]

/-- Positive and negative assemblies are independent; put them together. -/
theorem fabric [NearlyInternal.ColKernelTheory] [Projection] (hp : Plays) (hl : Listens) :
    ∃ (ι κ : Type) (_ : Index ι) (_ : Index κ) (F : Fabric ι κ),
      F.OK ∧ Decode F ∧ Encode F := by
  obtain ⟨S, hs, force⟩ := hp
  obtain ⟨ι, ii, play, ok, J, j, e⟩ := hs.emits
  obtain ⟨κ, ik, F, h, rfl, d⟩ := hl.decode ok
  refine ⟨ι, κ, ii, ik, F, h, d, encode hs force ?_⟩
  intro i f hf
  refine ⟨(e i f hf).1, EqOn.trans ?_ (e i f hf).2⟩
  intro p _
  rw [j.silent rfl]
  funext k; simp [weave]

end

section

/-!
## Reconstruction run

Fix a fabric with exact delivery and reading, and an arbitrary trial
and candidate. We unreduce the positive stress *in the actual equations*
and get the equations of a latch run. The register memory is more
delicate: the recall hypothesis needs a spool approximate to what was
delivered. That spool is built using the candidate's actual state and
its displacement.

-/

variable [Latched]

abbrev book := (plain 4).box b
abbrev page := (plain 4).spatial Ω

/-- Fixed data. Choose also the witnesses of delivery and of the
candidate's momentum equation. -/
class Playback where
  ι : Type
  κ : Type
  [posIndex : Index ι]
  [negIndex : Index κ]
  F : Fabric ι κ
  decode : Decode F
  c : Contest (Pin n)
  s : Team
  d : ℝ
  trial : Trial v g a c s d
  m : Memory
  z : FieldOn AsymptoticVector3
  ε : ℝ
  run : F.Candidate c s m z ε

  p : Cartridge .plus
  delivery : Delivers F m p
  err : FieldOn AsymptoticVector3
  paid : Tab book err (cost 674.3 * ε)
  compact : b.Holds v.R err
  momentum : ∀ q ∈ b.slab span,
    dot z q + g.Av q *ᵥ z q = g.force (g.vo Ω s.Q z) (F.stress m) q + err q

attribute [implicit_reducible, instance] Playback.posIndex Playback.negIndex

namespace Playback
open Matrix
variable [Playback]

/-- Reduced velocity. -/
def V := g.vo Ω s.Q z
/-- Reduced displacement. -/
def Y := g.response Ω start s.Q z
/-- Reduced auxiliary state (momentum less eddy feedback). -/
def e := z - g.eddy Y

theorem loaded : Loaded m := ⟨run.store, run.inside⟩

variable {q : Event}

theorem state : Pack z := ⟨run.state, run.support⟩

theorem reduced (hq : q ∈ b.slab span) :
    dot z q + g.Av q *ᵥ z q = g.B q *ᵥ V q - g.divT p.W q + err q := by
  rw [momentum q hq, Vie.force, (vie.duct_divT board).congr delivery.stress (sub hq)]
  rfl

theorem initial (x) : Y (start, x) = 0 := g.L.bay_init _ V _

theorem inner : b.Holds v.R e := state.holds.sub (day.support.eddy _)

variable [Projection]

theorem regV : RegularOn V b.dom :=
  trial.reg.add (transfer.reg state.payload)

theorem reg_Y : RegularOn Y b.dom := (bay_nat .plus).duct.reg regV
theorem reg_e : RegularOn e b.dom := state.reg.sub (vie.reg_eddy reg_Y)

/-- Eddy subtraction eliminates velocity input. -/
theorem aux (hq : q ∈ b.slab span) :
    dot e q = -(g.Av q *ᵥ e q) + (-(g.div p.W q) + err q) := by
  have h : dot e q = dot z q - (-(g.Av q *ᵥ g.eddy Y q) + g.B q *ᵥ V q) :=
    ((board.dot_at state.reg (sub hq)).sub
      (vie.twist board (sub hq) (vie.bay board start_mem regV (sub hq)))).eqn
  rw [h, eq_sub_iff_add_eq.mpr (reduced hq), e, Pi.sub_apply, mulVec_sub, p.horizontal (sub hq)]
  abel

/-- Auxiliary discrepancy depends only on channel error. -/
theorem gap_aux (hq : q ∈ b.slab span) :
    e q - p.u q = g.L.passive start err q := by
  have h : e q = g.L.passive start (-g.div p.W + err) q := by
    refine vie.eq_passive board start_mem (sub hq) reg_e ?_ ?_
    · exact fun t ht => aux (q := (t, q.2))
        ⟨ordConnected_Icc.uIcc_subset ⟨le_rfl, start_lt_finish.le⟩ hq.1 ht, hq.2⟩
    · rw [e, Pi.sub_apply, Vie.eddy, run.initial _ hq.2, initial, mulVec_zero, sub_zero]
  refine sub_eq_iff_eq_add'.mpr (h.trans ?_)
  exact (passive_nat .plus).duct.add ((vie.div board).reg p.packedW.reg).neg paid.reg (sub hq)

variable [NearlyInternal.ColKernelTheory]

theorem regQ : RegularOn p.q b.dom :=
  (transfer.reg p.packedδ.payload).congr fun _ hq => p.q_eq hq

/-- Story using reduced motion with spool trued-up: first bundle
entry replaced by actual auxiliary. -/
def story : Story where
  c := c
  team := s
  d := d
  Y := Y
  e := e
  Δ := p.Δ
  hold := l.held m
  trial := trial
  response := reg_Y
  aux := reg_e
  initial x _ := initial x
  ode := by
    rw [e, sub_add_cancel]
    exact fun _ hq => (vie.bay board start_mem regV (sub hq)).eqn
  inner := inner
  shift := (bay_nat .plus).duct.reg regQ
  hold_reg := loaded.reg_held
  base := held_inside _

omit [NearlyInternal.ColKernelTheory] in
theorem velocity (hq : q ∈ b.dom) :
    g.vo Ω s.Q (z + p.δ) q = V q + tr p.δ q := by
  change s.Q q + tr (z + p.δ) q = _
  rw [transfer.add state.payload p.packedδ.payload hq, Pi.add_apply, ← add_assoc]
  rfl

theorem kinematics (hq : q ∈ b.dom) :
    dot (Y + p.Δ) q = g.Av q *ᵥ (Y + p.Δ) q + g.vo Ω s.Q (z + p.δ) q := by
  rw [velocity hq, Pi.add_apply, mulVec_add, ← p.q_eq hq, add_add_add_comm]
  exact ((vie.bay board start_mem regV hq).add (vie.bay board start_mem regQ hq)).eqn

/-- Restored momentum satisfies the desired kicked equation with
the same fault. -/
theorem restored (hq : q ∈ b.slab span) :
    dot (z + p.δ) q + g.Av q *ᵥ (z + p.δ) q =
      g.B q *ᵥ g.vo Ω s.Q (z + p.δ) q + l.kicks m q + err q := by
  have j := sub hq
  have add : dot (z + p.δ) q = _ :=
    ((board.dot_at state.reg j).add (board.dot_at p.packedδ.reg j)).eqn
  rw [add, Pi.add_apply, mulVec_add, add_add_add_comm, reduced hq,
      velocity j, mulVec_add, p.div j, ← delivery.kick hq, Pi.neg_apply, adj, Pi.add_apply, action]
  abel

variable [HarmonicTransfer.FarApart]

omit [NearlyInternal.ColKernelTheory] in
/-- Priced auxiliary discrepancy. The identity only holds on the slab;
the slice-only nature of `plain` transfers that to a bill. -/
theorem gap_tab : Tab book (e - p.u) (cost 674.4 * ε) := by
  have low := Performs.passive.tab board (venue.plain 4)
    (a := start) ⟨le_rfl, start_lt_finish.le⟩ (by tfast)
    (day.rate.L.restrict Drum.Gives.sunny_plain.box) paid
  have ru : RegularOn p.u b.dom := (passive_nat .plus).duct.reg
    ((vie.div board).reg p.packedW.reg).neg
  refine Tab.mono ?_ ((mul_assoc (cost 545 ^ 3) (cost 674.3) ε).symm.le.trans
    (mul_le_mul_of_nonneg_right ?_ run.nonneg))
  · refine .of_slice board (reg_e.sub ru) low.nonneg (fun _ _ => rfl) ?_
    exact fun _ ht hu => (low.slice hu ht).congr openΩ.isOpen fun _ hx => gap_aux ⟨ht, hx⟩
  · tfast

/-- Thus story spool really is close to delivered spool. -/
theorem gap : Tab book (story.spool - F.spool m) (cost 674.4 * ε) := by
  have h : Tab book (bundle (e - p.u) 0 0) (cost 674.4 * ε) := by
    refine .pi gap_tab.nonneg ?_
    intro i; fin_cases i
    · exact gap_tab
    · exact Tab.zero.mono gap_tab.nonneg
    · exact Tab.zero.mono gap_tab.nonneg
  refine h.congr board.isOpen ?_
  intro q hq
  rw [Pi.sub_apply, delivery.spool hq]
  change bundle e p.Δ (l.held m) q - _ = _
  funext i; fin_cases i <;> simp [bundle]

abbrev fault := cost 674.5 * ε

/-- Any actual play gives a run of the latch. -/
theorem reconstruction : l.Run c s m (z + p.δ) (Y + p.Δ) fault where
  nonneg := mul_nonneg (Real.exp_pos _).le run.nonneg
  store := run.store
  inside i := (run.inside i).mono penR
  state := state.reg.add p.packedδ.reg
  support := state.holds.add p.packedδ.holds
  displacement := reg_Y.add story.shift
  initial x hx := by
    have h : p.δ (start, x) = 0 := p.initial x hx
    rw [Pi.add_apply, Pi.add_apply, run.initial x hx, h, initial, Cartridge.Δ, Lantern.bay_init]
    simp
  kinematics _ hq := kinematics (sub hq)
  momentum := ⟨err, paid.mono (mul_le_mul_of_nonneg_right (by tfast) run.nonneg),
    compact, fun _ hq => restored hq⟩
  memory := decode.record story run rfl gap

omit [HarmonicTransfer.FarApart] [Projection] in
/-- Restoration doesn't affect score (same exterior velocity). -/
theorem score : c.score v s (z + p.δ) = c.score v s z := by
  have ht := venue.span trial.contest.instant
  have h : Source Ω (slice z c.instant) := state.payload.source ht
  have sum : Source Ω (slice z c.instant + slice p.δ c.instant) :=
    h.add (p.packedδ.payload.source ht)
  refine trial.exterior (slice z c.instant + slice p.δ c.instant) (slice z c.instant) sum h ?_
  intro x hx
  rw [← sub_eq_zero, ← Pi.sub_apply, ← (vie.shot ht).output_sub openΩ sum h,
    add_sub_cancel_left, Shot.output, p.leray ht]
  exact indicator_of_notMem hx _

abbrev bulk := c.size ⊔ ε

omit [Projection] [NearlyInternal.ColKernelTheory] [HarmonicTransfer.FarApart] in
theorem nonneg : 0 ≤ bulk := run.nonneg.trans le_sup_right

/-- Transfer victory and size bounds to the reduced candidate.
Key bootstrap: reconstructed memory bound gives delivered spool
bound by candidate hypothesis; hence even story spool is bounded
(by closeness). Its entries give control of the reduced state. -/
theorem close (h : Latch.Bounds c s m (z + p.δ) (Y + p.Δ) fault) :
    (∀ i, Tab page (m i) (cost 674.8 * bulk)) ∧
    Tab book z (cost 674.8 * bulk) ∧
    Tab book Y (cost 674.8 * bulk) ∧
    c.Win v s z (cost 674.8 * ε) := by
  have win : c.Win v s z (cost 674.8 * ε) := by
    unfold Contest.Win
    rw [← score]
    refine h.score.trans (sup_le_sup_left ?_ _)
    rw [fault, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by tfast) run.nonneg
  have r : cost 666 * (c.size ⊔ fault) ≤ cost 674.6 * bulk := by
    have w : c.size ⊔ fault ≤ cost 674.5 * bulk :=
      sup_le (le_sup_left.trans (le_mul_of_one_le_left nonneg (by tfast)))
        (mul_le_mul_of_nonneg_left le_sup_right (Real.exp_pos _).le)
    refine (mul_le_mul_of_nonneg_left w (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by tfast) nonneg
  have t : cost 674.6 * bulk ≤ cost 674.7 * bulk :=
    mul_le_mul_of_nonneg_right (by tfast) nonneg
  have w : cost 674.7 * bulk ≤ cost 674.8 * bulk :=
    mul_le_mul_of_nonneg_right (by tfast) nonneg

  -- So the true spool is bounded.
  have em := run.spool fun i => (h.memory i).mono r
  have real : Tab book story.spool (cost 674.7 * bulk) := by
    refine ((gap.add em).mono (max_le ?_ le_rfl)).congr board.isOpen ?_
    · exact mul_le_mul (by tfast) le_sup_right run.nonneg (Real.exp_pos _).le
    · exact fun _ _ => (sub_add_cancel ..).symm
  have de : Tab book p.Δ (cost 674.7 * bulk) := real.apply 1
  have ee : Tab book e (cost 674.7 * bulk) := real.apply 0

  -- Recover the reduced displacement, then reduced state.
  have y : Tab book Y (cost 674.7 * bulk) :=
    ((h.displacement.sub de).mono (max_le (r.trans t) le_rfl)).congr board.isOpen
      fun _ _ => (add_sub_cancel_right ..).symm
  refine ⟨fun i => (h.memory i).mono (r.trans (t.trans w)), ?_, y.mono w, win⟩
  have curl := curl_sunny.restrict (Drum.Gives.sunny_plain (k := 4)).box
  have turn : Tab book (g.eddy Y) (cost 674.8 * bulk) := by
    refine (curl.mulVec y).mono ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by tfast) nonneg
  exact ((ee.add turn).mono (max_le w le_rfl)).congr board.isOpen
    fun _ _ => (sub_add_cancel ..).symm

end Playback

variable [Projection] [NearlyInternal.ColKernelTheory] [HarmonicTransfer.FarApart]

theorem stable {ι κ : Type} [Index ι] [Index κ] {F : Fabric ι κ}
    (he : Encode F) (hd : Decode F) {c s d} (ht : Trial v g a c s d)
    (h : ∀ m z y e, l.Run c s m z y e → Latch.Bounds c s m z y e) :
    F.Stable c s := by
  intro m z ε run
  obtain ⟨p, delivery⟩ := he m ⟨run.store, run.inside⟩
  obtain ⟨err, u, x, j⟩ := run.momentum
  let : Playback := ⟨ι, κ, F, hd, c, s, d, ht, m, z, ε, run, p, delivery, err, u, x, j⟩
  exact Playback.close (h _ _ _ _ Playback.reconstruction)

end

end Spool.Loom

namespace Spool

public theorem makeSpools [Projection] [NearlyInternal.ColKernelTheory] :
    WStep (HarmonicTransfer.FarApart Latches Router ScatterTheory) (: Spools) := by

  filter_upwards with p
  intro _ _ _ _ _
  constructor
  intro v g day n hn a r game
  let : Loom := ⟨v, g, day, n, r, a, game⟩
  obtain ⟨l, latch, h⟩ := Latches.stability
  let : Latched := ⟨l, latch⟩
  have := Loom.rules
  obtain ⟨ι, κ, i, j, F, hF, d, e⟩ := Loom.fabric Loom.Send.plays Loom.Sensor.listens
  exact Router.route F hF
    fun c s x t => Loom.stable e d t (h c s x t)

end Spool

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
