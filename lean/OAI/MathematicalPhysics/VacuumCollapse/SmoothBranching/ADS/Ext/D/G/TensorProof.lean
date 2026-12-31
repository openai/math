module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.TensorTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Octave.TensorSpectral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pulse.Proof.Flight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bands

/-!
# Tensor step: proof

We work backwards through the packet stack using grammars of scalar
fields. This is for the packet of transition waves. The geometry
will enter via credentials already, and single-color activations (at
hand as hypotheses here). Compare ADS bchirp (movement in effective
kernels), dann (pocket transition), F.C.

The first half:

* From activations in one color make grammar for many (`Mixer`).
* Also do it with movement tickets and insert the packet, including
  the earlier edges and width reach argument (`Inserter`).
* Separate: we can use a localized twist to add an extra clock in
  the pale criterion (for engagement with axial reduction).

The second half is the pulse argument; this is what makes it
possible to handle the earlier waves.

The name "tensor": take products of the fields on disjoint sets
of colors, sharing a ground grammar, and form the closed linear
hull. Keep track of degrees and the return to ground by taking the
mean on our axis of oscillation. Pure outputs (single-color secular
sectors) can be passed back to single-color without loss!

See `Theory` for the interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Octave

open DSL ZoomCalc Hull

variable [Request] [Design] [Forecast] [Zoom] [E.Size]
variable {m : Menu} {σ α β ρ : Type} {ι : α → Type}

section

omit [Request] [Design] [Forecast] [Zoom] [E.Size]

theorem both {D : Set (MI σ)} {d e} (w : MI.Down D) (h : d + e ∈ D) :
    d ∈ D ∧ e ∈ D :=
  ⟨w.mem h (fun _ => Nat.le_add_right ..), w.mem h (fun _ => Nat.le_add_left ..)⟩

end

variable [LinearOrder α]

namespace Console

/-! ## A generation lemma

To use twice (mixing; insertion with tickets). An atom
grammar A is closed under many of the operations. Its hull by
degree will be a warm grammar.

For mask operations (only applicable when there are no knot
frequencies in that color), we prepare to act on atoms by first
projecting. We also prepare channels for pure outputs, with
alternate spaces already closed under transport.
-/

abbrev heat (A : Grammar σ β ι ρ) : Grammar σ β ι ρ :=
  fun d => Hull (A d)

variable (c : Console m β ρ) (u : Stop m ι)

abbrev blankOut (h : Hue m) : Sheet β ι ρ → Sheet β ι ρ :=
  u.tune (pegs {h}) 0

structure Channel (h : Hue m) (A : FieldSpace β ι ρ) : Prop where
  knot {f} : A f → ∀ ξ, A (u.turn (strip (pegs {h}) ξ) f)
  mask {op} : u.Knob c.band h op → ∀ {f}, A f → A (op (blankOut u h f))
  route : ∃ s, h ∉ s ∧ ∃ V, Stable V ∧ (∀ f, V f → A f) ∧
    c.Stream u 0 h V ∧ ∀ f, A f → V (u.osc (u.tune (rows s) 0 f))

structure Ember (l : Sleeve β ι ρ) (D : Set (MI σ))
    (s : Set (Hue m)) (T A : Grammar σ β ι ρ) : Prop where
  inc : Includes D A T
  mul {d e f g} : d + e ∈ D → A d f → A e g → A (d + e) (f * g)
  dx {d f} : d ∈ D → A d f → ∀ i, heat A d (Sheet.dx i f)
  mild {d f} : d ∈ D → A d f → c.Mild l f
  free {d f} : d ∈ D → A d f → Sheet.Free l.pre f
  uses {d f} : d ∈ D → A d f → u.Uses s f
  mean {d f} : d ∈ D → A d f → T d (u.mean f)
  channel {d} : d ∈ D → ∀ h ∈ s, c.Channel u h (A d)

variable {c u} {l : Sleeve β ι ρ} {D : Set (MI σ)} {s : Set (Hue m)}
variable {T A J : Grammar σ β ι ρ} {d : MI σ} {f g : Sheet β ι ρ}

-- Through the internal lemmas, work in a common world.

set_option linter.unusedSectionVars false

theorem Mild.good (a : c.Mild l f) : Good f :=
  fun b => (a.uniform b).lifts

theorem Mild.hol (a : c.Mild l f) (b z) : HolAt (f b) z :=
  ⟨_, (a.uniform b).hol z⟩

theorem Mild.mul (a : c.Mild l f) (b : c.Mild l g) (w : c.Calm u l) :
    c.Mild l (f * g) where
  breeze := w.coeffs.mul a.breeze b.breeze
  wide _ _ h := (a.wide _ _ h).mul (b.wide _ _ h)
  uniform t := ⟨(a.good t).mul (b.good t), fun z =>
    ((a.uniform t).hol z).mul ((b.uniform t).hol z)⟩

namespace Ember

variable (a : c.Ember u l D s T A)
include a

theorem mem (hd : d ∈ D) (hf : A d f) : heat A d f :=
  Hull.mem hf (a.mild hd hf).good

variable [Finite α] [∀ i, Finite (ι i)] [Finite ρ] [HullTheory]

theorem heat_mild (w : c.Calm u l) (hd : d ∈ D) (hf : heat A d f) :
    c.Mild l f where
  breeze := hf.elim w.coeffs.toStable (fun _ hz _ => (a.mild hd hz).breeze)
  uniform := hf.elim (stable_uniform _) (fun _ hz _ => (a.mild hd hz).uniform)
  wide b z h _ hx hy := (hf.elim (stable_arc b hx)
    fun _ hz good => ⟨good, (a.mild hd hz).wide b z h hx hy⟩).2

variable [IntegrationTheory] [FourierTheory]

theorem warm (w : c.Calm u l) (t : c.Cold u l D T) :
    c.Warm u l D s T (heat A) where
  inc hd hf := a.mem hd (a.inc hd hf)
  mild hd hf := a.heat_mild w hd hf
  uses hd hf := (hf.elim (u.stable_skip stable_good _)
    fun _ hz good => ⟨good, a.uses hd hz⟩).2
  mean hd hf := hf.mapElim (t.sound.stable hd) (u.normal_mean β ρ)
    (fun _ hz _ => a.mean hd hz)
  sound := {
    down := t.sound.down
    stable _ := stable
    one := a.mem t.sound.down.zero (a.inc t.sound.down.zero t.sound.one)
    mul hd hf hg := hf.mul hg fun _ _ p q _ _ => a.mem hd (a.mul hd p q)
    cut := t.sound.cut
    free hd hf := (hf.elim (Sheet.stable_free _) fun _ hz good => ⟨good, a.free hd hz⟩).2
    dx hd hf i := hf.mapOn
      (Sheet.normalOn_dx stable (fun _ hz => (a.heat_mild w hd hz).uniform) i)
      (fun _ hz _ => a.dx hd hz i) }
  panel hd h hh := {
    knot hf ξ := hf.map (u.normal_turn β ρ _)
      (fun _ hz _ => a.mem hd ((a.channel hd h hh).knot hz ξ))
    mask := by
      intro op k y hy b
      rw [← b.tune]
      exact hy.mapOn ((k.normal l.bulk).comp ((u.normal_tune β ρ _ _).on stable)
        (fun _ hz => u.wide_tune (a.heat_mild w hd hz).uniform _ _))
        (fun _ hz _ => a.mem hd ((a.channel hd h hh).mask k hz)) }
  stream := by
    intro d hd h hh k hk e p r y hy sec o
    subst h
    obtain ⟨t', hn, V, st, inc, carries, sends⟩ := (a.channel hd _ hh).route
    have coat := w.coat (a.heat_mild w hd hy).breeze
    have sk := (coat.uses hy.good sec p e).mono (rows_disjoint
      (Set.disjoint_singleton_right.mpr hn))
    have hv := hy.mapElim st (u.normal_osc.seq (u.normal_tune β ρ (rows t') 0))
      (fun _ hz _ => sends _ hz)
    rw [sk.tune, Stop.osc, coat.active_iff.mp (coat.active sec p.plays), sub_zero] at hv
    obtain ⟨z, hz, ok⟩ := carries k hk e p rfl y hv sec o
    exact ⟨z, a.mem hd (inc _ hz), ok⟩

end Ember

variable [Finite α] [∀ i, Finite (ι i)] [Finite ρ]
variable [HullTheory] [IntegrationTheory] [FourierTheory]

theorem Warm.do_mask (j : c.Warm u l D s T J) (w : c.Calm u l)
    (hd : d ∈ D) (hf : J d f)
    {h op} (k : u.Knob c.band h op) :
    J d (op (blankOut u h f)) :=
  (j.panel_any hd h).mask k
    (u.mem_tune _ _ (j.sound.stable hd) ((j.panel_any hd h).knot hf))
    (Stop.skip_tune _ (j.mild hd hf).good (j.coat w hd hf).loop)

theorem mean_tune (hf : Good f) (pf : u.Loop f) (z) :
    u.mean (u.tune z 0 f) = u.mean f := by
  simp only [Stop.mean, u.coeff_tune z hf pf .zero .zero, strip_zero, ite_true]

theorem tune_uses (hf : Good f) (pf : u.Loop f) (p : u.Uses s f) :
    u.tune (rows s) 0 f = u.mean f := by
  -- In this tune one can simply rotate all keys.
  apply u.ext_coeff ((u.normal_tune β ρ _ _).good hf) (pf.tune _ _)
    ((u.normal_mean β ρ).good hf) (u.still_mean f).loop
  intro k hk
  rw [u.coeff_tune _ hf pf .zero hk, u.coeff_mean f hk]
  by_cases e : u.coeff f k = 0
  · simp only [e, ite_self]
  have sk := (strip_eq_zero _).mp ((u.skip_iff hf pf _).mp p k hk e)
  refine if_congr ⟨fun z => ?_, by rintro rfl; exact (strip_zero _).symm⟩ rfl rfl
  funext i
  by_cases hi : i ∈ rows s
  · exact (strip_eq_zero _).mp z.symm i hi
  · exact sk i hi

variable [ArcTheory]

theorem dx_mul (hf : c.Mild l f) (hg : c.Mild l g) (i) :
    Sheet.dx i (f * g) = f.dx i * g + f * g.dx i := by
  rw [Sheet.dx_joint, Sheet.dx_joint, Sheet.dx_joint]
  funext b z
  exact (((hf.hol b z).hasDifZ _).mul ((hg.hol b z).hasDifZ _)).difZ

/-! ## Binary mixing -/

def pairs (D : Set (MI σ)) (I J : Grammar σ β ι ρ) : Grammar σ β ι ρ :=
  fun n f => ∃ d ∈ D, ∃ e ∈ D, n = d + e ∧ ∃ y z, I d y ∧ J e z ∧ f = y * z

structure Pair (c : Console m β ρ) (u : Stop m ι) (l)
    (D : Set (MI σ)) (s t : Set (Hue m)) (T I J : Grammar σ β ι ρ) : Prop where
  left : c.Warm u l D s T I
  right : c.Warm u l D t T J
  dis : Disjoint s t
  calm : c.Calm u l

namespace Pair

variable {t : Set (Hue m)} {I : Grammar σ β ι ρ} {e : MI σ}

theorem swap : pairs D I J = pairs D J I := by
  suffices h : ∀ (P Q : Grammar σ β ι ρ) d f, pairs D P Q d f → pairs D Q P d f from
    funext fun _ => funext fun _ => propext ⟨h _ _ _ _, h _ _ _ _⟩
  rintro _ _ _ _ ⟨_, hd, _, he, rfl, _, _, hf, hg, rfl⟩
  exact ⟨_, he, _, hd, add_comm .., _, _, hg, hf, mul_comm ..⟩

variable (p : c.Pair u l D s t T I J)
include p

theorem symm : c.Pair u l D t s T J I :=
  ⟨p.right, p.left, p.dis.symm, p.calm⟩

theorem inl : Includes D (pairs D I J) I :=
  fun _ hd _ hf => ⟨_, hd, _, p.right.sound.down.zero, (add_zero _).symm,
    _, _, hf, p.right.sound.one, (mul_one _).symm⟩

theorem inr : Includes D (pairs D I J) J := by
  rw [swap]; exact p.symm.inl

theorem join (h : d + e ∈ D) (hf : I d f) (hg : J e g) :
    pairs D I J (d + e) (f * g) :=
  let de := both p.left.sound.down h
  ⟨_, de.1, _, de.2, rfl, _, _, hf, hg, rfl⟩

theorem mild (hf : pairs D I J d f) : c.Mild l f := by
  obtain ⟨_, hd, _, he, rfl, _, _, hy, hz, rfl⟩ := hf
  exact (p.left.mild hd hy).mul (p.right.mild he hz) p.calm

theorem fire (hf : pairs D I J d f) : heat (pairs D I J) d f :=
  Hull.mem hf (p.mild hf).good

/-- By disjointness, tuning to zero on the second group of colors
returns to the first grammar. -/
theorem return_left (h : d ∈ D) (hf : pairs D I J d f) :
    I d (u.tune (rows t) 0 f) := by
  obtain ⟨_, hd, _, he, rfl, y, z, hy, hz, rfl⟩ := hf
  have sk := (p.left.uses hd hy).mono (rows_disjoint p.dis.symm)
  rw [mul_comm, sk.tune_mul,
    tune_uses (p.right.mild he hz).good (p.right.coat p.calm he hz).loop (p.right.uses he hz),
    mul_comm]
  exact p.left.sound.mul h hy (p.left.inc he (p.right.mean he hz))

theorem channel (hn : d ∈ D) {h} (hh : h ∈ s) :
    c.Channel u h (pairs D I J d) where
  knot := by
    rintro _ ⟨_, hd, _, he, rfl, _, _, hy, hz, rfl⟩ ξ
    exact p.join hn ((p.left.panel_any hd h).knot hy ξ) ((p.right.panel_any he h).knot hz ξ)
  mask := by
    rintro op k _ ⟨_, hd, _, he, rfl, y, z, hy, hz, rfl⟩
    have sk := (p.right.uses he hz).skips (Set.disjoint_left.mp p.dis hh)
    unfold blankOut
    rw [sk.blank.tune_mul]
    have a : I _ (blankOut u h y) :=
      u.mem_tune _ _ (p.left.sound.stable hd) ((p.left.panel_any hd h).knot hy)
    have key : op (blankOut u h y * z) = op (blankOut u h y) * z := by
      funext b t
      apply k.factor ((p.left.mild hd a).hol b t)
      intro r
      exact congrArg₂ (· * ·) rfl (congrFun (congrFun (sk.mask r) b) t)
    rw [key]
    exact p.join hn (p.left.do_mask p.calm hd hy k) hz
  route :=
    ⟨t, Set.disjoint_left.mp p.dis hh, I d, p.left.sound.stable hn, fun _ h => p.inl hn h,
      p.left.stream hn h hh, fun _ hf => p.left.osc hn (p.return_left hn hf)⟩

theorem ember : c.Ember u l D (s ∪ t) T (pairs D I J) where
  mild _ hf := p.mild hf
  inc _ hd _ hf := p.inl hd (p.left.inc hd hf)
  mul := by
    rintro _ _ _ _ hd
      ⟨a, _, b, _, rfl, y, z, hy, hz, rfl⟩
      ⟨a', _, b', _, rfl, y', z', hy', hz', rfl⟩
    rw [add_add_add_comm a b a' b'] at hd ⊢
    rw [mul_mul_mul_comm]
    obtain ⟨l', r⟩ := both p.left.sound.down hd
    exact p.join hd (p.left.sound.mul l' hy hy') (p.right.sound.mul r hz hz')
  dx := by
    rintro _ _ h ⟨_, hd, _, he, rfl, _, _, hy, hz, rfl⟩ i
    rw [dx_mul (p.left.mild hd hy) (p.right.mild he hz)]
    exact (p.fire (p.join h (p.left.sound.dx hd hy i) hz)).add
      (p.fire (p.join h hy (p.right.sound.dx he hz i)))
  free := by
    rintro _ _ _ ⟨_, hd, _, he, rfl, _, _, hy, hz, rfl⟩ b
    exact (p.left.sound.free hd hy b).mul (p.right.sound.free he hz b)
  uses := by
    rintro _ _ _ ⟨_, hd, _, he, rfl, _, _, hy, hz, rfl⟩
    exact ((p.left.uses hd hy).more Set.subset_union_left).mul
      ((p.right.uses he hz).more Set.subset_union_right)
  mean hd hf := by
    rw [← mean_tune (p.mild hf).good (p.calm.coat (p.mild hf).breeze).loop (rows t)]
    exact p.left.mean hd (p.return_left hd hf)
  channel hd _ hh := by
    rcases hh with a | b
    · exact p.channel hd a
    · rw [swap]; exact p.symm.channel hd b

end Pair

set_option linter.unusedSectionVars true in
/-- Assemble from single colors. -/
theorem Calm.mixer (w : c.Calm u l) (D : Set (MI σ)) :
    c.Mixer u l D := by
  intro s T J cold lamp
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => exact ⟨_, cold.empty, fun _ h => h.elim, fun _ _ h _ => h⟩
  | @insert h t hn _ ih =>
    obtain ⟨I, r⟩ := ih (fun _ ht => lamp _ (Set.mem_insert_of_mem _ ht))
    have p : c.Pair u l D {h} t T (J h) I :=
      ⟨lamp h (Set.mem_insert ..), r.warm, Set.disjoint_singleton_left.mpr hn, w⟩
    refine ⟨_, p.ember.warm w cold, ?_, ?_⟩
    · rintro _ (rfl | a) _ hd _ hf
      · exact p.fire (p.inl hd hf)
      · exact p.fire (p.inr hd (r.includes _ a hd hf))
    · intro R alg inc sub d hd f hf
      have old := r.least R alg inc (fun _ ht => sub _ (Set.mem_insert_of_mem _ ht))
      apply hf.elim (alg.stable hd)
      rintro _ ⟨_, ha, _, hb, rfl, _, _, hy, hz, rfl⟩ _
      exact alg.mul hd (sub h (Set.mem_insert ..) ha hy) (old hb hz)

end Console

/-! ## Inserting the packet

We will recharge a suffix of movement-ticket entries according to
degree. This doesn't affect payment for earlier packets. It allows
single-color insertion when the corresponding count is positive:
we draw from an activation with one move paid from that entry.
This accounts for **all** the free operations we want (after
paying one move, we can use a theory with essentially unlimited
movement in that one color).

Compare also the simpler Pivot calculation with *disjoint* supports
in the grammar language. Here we must subsequently mix simultaneous
activations. -/

namespace Station

open Console DSL.Ticket Score Set

variable {t : Tune} (s : Station m t β ρ) (B : Board t σ β ρ)

abbrev pay (h : Hue m) (d : MI σ) := 0 < B.count d (s.color h)

abbrev debit (h : Hue m) (q : Cards B) (d : MI σ) :=
  (s.cool B q d).step (s.color h)

/-- Hypotheses together. -/
structure Start (T : B.Page) (J : Hue m → B.Page) : Prop where
  prepared : s.Prepared B
  ready : s.console.Ready s.stop
  later : s.Later B T
  bank (h) : h ∈ s.live → s.Bank B T h (J h)

/-- Grammar atoms for inserting a single color. -/
def row (T : B.Page) (J : Hue m → B.Page) (q : Cards B) (h : Hue m) :
    Grammar σ β t.key ρ := fun d f =>
  s.cooled B T q d f ∨ (s.pay B h d ∧ J h (s.debit B h q d) d f)

def Mix (T : B.Page) (J : Hue m → B.Page) (G : B.Page) : Prop :=
  ∀ q, s.console.Mixture s.stop s.sleeve B.D s.live (s.cooled B T q)
    (fun h => heat (s.row B T J q h)) (G q)

variable {s B} {T : B.Page} {J : Hue m → B.Page}
variable {d e : MI σ} {q q' : Cards B} {h : Hue m}
variable {f g : Sheet β t.key ρ}

namespace Start

variable (a : s.Start B T J)
include a

theorem down : MI.Down B.D := (a.later.cold 0).sound.down
theorem counts : Counts B.D B.cap B.count := a.prepared.ok.counts

theorem cold (q) : s.console.Cold s.stop s.sleeve B.D (s.cooled B T q) where
  sound := {
    cut := (a.later.cold q).sound.cut
    down := a.down
    stable hd := (a.later.cold _).sound.stable hd
    one := (a.later.cold _).sound.one
    mul hde hf hg :=
      let de := both a.down hde
      (a.later.cold _).sound.mul hde
        (a.later.at_post.theory.mono (refill_mono le_rfl (a.counts.left hde)) de.1 hf)
        (a.later.at_post.theory.mono (refill_mono le_rfl (a.counts.right hde)) de.2 hg)
    free hd := (a.later.cold _).sound.free hd
    dx hd := (a.later.cold _).sound.dx hd }
  base := (a.later.cold _).base
  mild hd := (a.later.cold _).mild hd
  still hd := (a.later.cold _).still hd

theorem colder (le : q ≤ q') :
    B.sub (s.cooled B T q) (s.cooled B T q') :=
  fun _ hd _ hf => a.later.at_post.theory.mono (refill_mono le le_rfl) hd hf

theorem cold_edge {i op} (en : q.Enabled i) (ho : op ∈ B.earlier (Iio s.p) i)
    (hd : d ∈ B.D) (hf : s.cooled B T (q.step i) d f) :
    s.cooled B T q d (op f) := by
  have hi : i ∉ {j : t.Color | s.p ≤ j.packet} := (show i.packet < s.p from ho.1).not_ge
  exact a.later.at_post.theory.edge (refill_enabled_of_notMem hi en)
    ⟨Iio_subset_Iic_self ho.1, ho.2⟩ hd (by rw [cool, step_refill hi]; exact hf)

/-! ### Recharging -/

section

variable (hh : h ∈ s.live)
include hh

theorem active (hd : d ∈ B.D) (pos : s.pay B h d) (q) :
    (s.debit B h q d).Active (s.color h) :=
  a.prepared.here.active a.prepared.ok q hd hh pos

theorem bulb (hd : d ∈ B.D) (pos : s.pay B h d) (q) :
    s.console.Bulb s.stop s.sleeve B.D h
      (T (s.debit B h q d)) (J h (s.debit B h q d)) :=
  (a.bank h hh).bulb _ (a.active hh hd pos q)

theorem debits (hd : d ∈ B.D) (pos : s.pay B h d) (he : e ∈ B.D)
    (hq : q ≤ q') (hde : B.count d ≤ B.count e) :
    B.sub (J h (s.debit B h q d)) (J h (s.debit B h q' e)) :=
  (a.bank h hh).mono _ _ (a.active hh hd pos q)
    (a.active hh he (lt_of_lt_of_le pos (hde _)) q')
    (step_mono (refill_mono hq hde) _)

/-- Product with at least one paid atom. The cooled factor in the
other slot is affordable even *after* debiting at total degree. -/
theorem paid_mul (hde : d + e ∈ B.D) (pos : s.pay B h d)
    (hf : J h (s.debit B h q d) d f) (hg : s.row B T J q h e g) :
    s.row B T J q h (d + e) (f * g) := by
  obtain ⟨hd, he⟩ := both a.down hde
  have L := a.counts.left hde
  have R := a.counts.right hde
  have p : s.pay B h (d + e) := lt_of_lt_of_le pos (L _)
  have b := a.bulb hh hde p q
  refine .inr ⟨p, b.sound.mul hde ((a.debits hh hd pos hde le_rfl L) hd hf) ?_⟩
  rcases hg with g0 | ⟨pos', g1⟩
  · have lt : s.cool B q e < s.debit B h q (d + e) :=
      refill_lt_step (fun _ _ l r => le_trans r (Tune.Item.packet_le l))
        (a.prepared.here.color h hh) R (by
          rw [a.counts.add hde, Pi.add_apply]; exact Nat.lt_add_of_pos_left pos)
        (a.counts.bound hde _)
    exact b.inc he (a.later.at_post.theory.mono lt.le he g0)
  · exact a.debits hh he pos' hde le_rfl R he g1

theorem mul (hde : d + e ∈ B.D) (hf : s.row B T J q h d f)
    (hg : s.row B T J q h e g) :
    s.row B T J q h (d + e) (f * g) := by
  rcases hf with f0 | ⟨pos, f1⟩
  · rcases hg with g0 | ⟨pos, g1⟩
    · exact .inl ((a.cold q).sound.mul hde f0 g0)
    · rw [add_comm, mul_comm]
      exact a.paid_mul hh (by rwa [add_comm]) pos g1 (.inl f0)
  · exact a.paid_mul hh hde pos f1 hg

theorem row_mono (l : q ≤ q') :
    Includes B.D (heat (s.row B T J q' h)) (heat (s.row B T J q h)) :=
  fun _ hd _ hf => hf.mono fun _ g => g.imp (fun g => a.colder l hd g)
    (fun ⟨pos, g1⟩ => ⟨pos, a.debits hh hd pos hd l le_rfl hd g1⟩)

variable [FourierTheory]

omit hh in
theorem cold_bulb (q) :
    s.console.Bulb s.stop s.sleeve B.D h (s.cooled B T q) (s.cooled B T q) :=
  (a.cold q).empty.more (a.cold q) a.prepared.calm (empty_subset _)

/-- Each row atom came from a bulb. -/
theorem find (hd : d ∈ B.D) (hf : s.row B T J q h d f) :
    ∃ X Y, s.console.Bulb s.stop s.sleeve B.D h X Y ∧ Y d f ∧
      (∀ z, X d z → s.cooled B T q d z) ∧
      (∀ z, Y d z → s.row B T J q h d z) := by
  rcases hf with f0 | ⟨pos, f1⟩
  · exact ⟨_, _, a.cold_bulb (h := h) q, f0, fun _ hz => hz, fun _ hz => .inl hz⟩
  · exact ⟨_, _, a.bulb hh hd pos q, f1,
      fun _ => a.later.at_post.theory.mono (step_le _ _) hd,
      fun _ hz => .inr ⟨pos, hz⟩⟩

variable [Finite ρ] [HullTheory] [IntegrationTheory]

theorem channel (hd : d ∈ B.D) :
    s.console.Channel s.stop h (s.row B T J q h d) where
  knot := by
    intro _ hf ξ
    obtain ⟨_, _, v, hf, _, inc⟩ := a.find hh hd hf
    exact inc _ ((v.panel_any hd h).knot hf ξ)
  mask := by
    intro _ k _ hf
    obtain ⟨_, _, v, hf, _, inc⟩ := a.find hh hd hf
    exact inc _ (v.do_mask a.prepared.calm hd hf k)
  route := by
    -- No other colors to remove. Use the paid bulb if available.
    refine ⟨∅, notMem_empty h, ?_⟩
    have e (z : Sheet β t.key ρ) : s.stop.tune (rows ∅) 0 z = z := by
      apply Stop.Skip.tune
      intro ξ
      rw [(strip_eq_zero ξ).mpr, Stop.turn_zero]
      rintro _ ⟨_, hz, _⟩
      exact hz.elim
    simp only [e]
    by_cases pos : s.pay B h d
    · have v := a.bulb hh hd pos q
      refine ⟨_, v.sound.stable hd, fun _ hz => .inr ⟨pos, hz⟩, v.stream hd h rfl, ?_⟩
      rintro _ (f0 | ⟨_, f1⟩)
      · rw [Stop.osc, ((a.cold q).still hd f0).mean, sub_self]
        exact (v.sound.stable hd).zero
      · exact v.osc hd f1
    · have v := a.cold_bulb (h := h) q
      refine ⟨_, v.sound.stable hd, fun _ hz => .inl hz, v.stream hd h rfl, ?_⟩
      rintro _ (f0 | ⟨p, _⟩)
      · exact v.osc hd f0
      · exact absurd p pos

theorem ember (q) :
    s.console.Ember s.stop s.sleeve B.D {h} (s.cooled B T q) (s.row B T J q h) where
  inc _ _ _ hf := .inl hf
  mul := a.mul hh
  dx hd hf i := by
    obtain ⟨_, _, v, hf, _, inc⟩ := a.find hh hd hf
    have z := v.sound.dx hd hf i
    exact Hull.mem (inc _ z) ((v.sound.stable hd).good z)
  mild hd hf := by
    obtain ⟨_, _, v, hf, _⟩ := a.find hh hd hf
    exact v.mild hd hf
  free hd hf := by
    obtain ⟨_, _, v, hf, _⟩ := a.find hh hd hf
    exact v.sound.free hd hf
  uses hd hf := by
    obtain ⟨_, _, v, hf, _⟩ := a.find hh hd hf
    exact v.uses hd hf
  mean hd hf := by
    obtain ⟨_, _, v, hf, inc, _⟩ := a.find hh hd hf
    exact inc _ (v.mean hd hf)
  channel hd _ e := by
    rw [mem_singleton_iff.mp e]
    exact a.channel hh hd

end

theorem mix [Finite ρ] [FourierTheory] [HullTheory] [IntegrationTheory] [ArcTheory] :
    ∃ G, s.Mix B T J G := by
  exact Classical.axiomOfChoice fun q =>
    a.prepared.calm.mixer B.D _ _ _ (a.cold q)
      (fun _ hh => (a.ember hh q).warm a.prepared.calm (a.cold q))

end Start

/-! ### Achievements from the mixture -/

namespace Mix

variable {G : B.Page}
variable (r : s.Mix B T J G) (a : s.Start B T J)
include r a

theorem mono (l : q ≤ q') : B.sub (G q) (G q') :=
  (r q).least _ (r q').warm.sound.toAlg
    (fun _ hd _ hf => (r q').warm.inc hd (a.colder l hd hf))
    (fun _ hh _ hd _ hf => (r q').includes _ hh hd (a.row_mono hh l hd hf))

theorem sound (q) : Sound B.D s.p.pre (G q) :=
  a.prepared.here.cut ▸ (r q).warm.sound

omit r in
theorem post : s.p.post = insert s.stop.note s.p.pre := by
  rw [a.prepared.here.post, a.prepared.here.pre, Iio_insert]

theorem before (hd : d ∈ B.D) (hf : G q d f) :
    Sheet.before s.p.post f = s.stop.mean f := by
  rw [post a, Sheet.before_insert f (le_of_eq a.prepared.here.pre),
    Sheet.before_eq_iff.mpr ((r.sound a _).free hd hf)]
  exact (funext (s.stop.mean_clock f)).symm

theorem link : Link B.D s.p.pre s.p.post (B.read G) (B.read T) where
  sub := s.p.pre_post
  lift hd hf := (r _).warm.inc hd (by rw [cooled, cool_read]; exact hf)
  lower hd hf := by
    rw [r.before a hd hf]
    have y := (r _).warm.mean hd hf
    rw [cooled, cool_read] at y
    exact y
  before := by
    intro u d f _ lo hi hd hf
    by_cases hn : s.stop.note ∈ u
    · rw [hi.antisymm (by rw [post a]; exact insert_subset hn lo), r.before a hd hf]
      exact (r _).warm.keeps_mean hd hf
    · have hu : u ⊆ s.p.pre := by
        intro i h
        have h' := hi h
        rw [post a] at h'
        exact h'.resolve_left (fun e => hn (e ▸ h))
      rw [hu.antisymm lo, Sheet.before_eq_iff.mpr ((r.sound a _).free hd hf)]
      exact hf

variable [FourierTheory]

theorem step : B.Step s.p s.room G T where
  link := r.link a
  lift := fun _ hd _ hf => (r 0).warm.inc hd
    (a.later.at_post.theory.mono (fun _ => Fin.zero_le _) hd hf)
  spill := by
    intro d hd f hf
    have v := (r ⊤).warm
    have calm := a.prepared.calm
    have osc := v.osc hd hf
    have active := v.active_osc calm hd hf
    have mild := v.mild hd osc
    refine ⟨_, a.later.at_post.theory.mono le_top hd (v.mean hd hf), ?_, ?_⟩
    · intro b
      have w := mild.fee calm active b
      exact ⟨w.lifts, fun z => (w.hol z).mono (disc_anti a.prepared.here.fee)⟩
    · intro b θ x hx
      by_contra h
      have ne : s.stop.osc f b.1 (θ, b.2, x) ≠ 0 := sub_ne_zero.mpr h
      exact hx (a.prepared.here.shutter b
        (shutter ((v.coat calm hd osc).area mild.good active ne)))

theorem blue (q) (hd : d ∈ B.D) : s.console.Blue s.stop 0 (G q d) :=
  (r q).warm.blue (a.cold q) a.prepared.calm hd

variable [Finite ρ] [ChartTheory]

theorem theory : B.Theory (Iio s.p) G where
  sound := r.sound a
  mono le hd hf := r.mono a le hd hf
  edge := by
    intro q i op d f en ho hd hf
    -- Mean through later theory; oscillatory part by transmission.
    obtain ⟨e, mate, eop⟩ := a.prepared.earlier i op ho
    obtain ⟨_, _, _, qual, _⟩ := mate.quality
    have v := (r (q.step i)).warm
    have stable := v.sound.stable hd
    rw [← s.stop.mean_add_osc f, ((qual.vision.normal_edge eop).on stable).map_add
      (v.keeps_mean hd hf) (v.osc hd hf) (by rwa [Stop.mean_add_osc])]
    apply ((r.sound a q).stable hd).add
    · exact (r q).warm.inc hd (a.cold_edge en ho hd (v.mean hd hf))
    · have trans := a.ready.pale (r.blue a (q.step i) hd).toPale
      exact r.mono a (step_le q i) hd (trans.pulse mate eop
        ⟨v.osc hd hf, v.active_osc a.prepared.calm hd hf⟩).1

theorem inserted [HullTheory] [IntegrationTheory] :
    s.Inserted B T J G where
  at_pre := (r.step a).faster a.prepared.room a.later.at_post (r.theory a)
  step := r.step a
  warm q := (r q).warm
  achieve q _ h hd hh pos _ hf :=
    (r q).includes h hh hd ((a.ember hh q).mem hd (.inr ⟨pos, hf⟩))
  blue q _ hd := r.blue a q hd

end Mix

/-- Insert the packet, assuming the operator-closure result. -/
theorem Prepared.insert [Finite ρ] [HullTheory] [IntegrationTheory]
    [FourierTheory] [ArcTheory] [ChartTheory] (a : s.Prepared B)
    (ready : s.console.Ready s.stop) :
    s.Inserter B := by
  intro T J later bank
  have start : s.Start B T J := ⟨a, ready, later, bank⟩
  obtain ⟨G, r⟩ := start.mix
  exact ⟨G, r.inserted start⟩

end Station

/-! ## Localized extra-clock twist

Orthogonal to the mixing argument. Multiply by a fixed carrier
on the extra clock (including a factor on spacetime). At whistle
zero there may be a non-active part; after twisting also, namely
the mode supported just on whistle, so no hue plays. Our use of
the pale criterion does not need any amplitude widths on this part.
Elsewhere we must inherit the crude widths. The admitted fields to
twist are those supported in a given zone on which the carrier is
unit. Its log derivatives there agree with ground coefficients.
The zone has open complement in each spacetime slice, to keep
support under differentiation.

For hull closure, use the turn-around by the conjugate multiplier:
we don't need a projection onto zone-supported fields. For panel,
work directly in clock space: the twist doesn't see the mask, and
we can tell whether a field is blank in a color even after twisting.
-/

namespace Dye

variable {d : Dye β ρ} {u : Stop m ι} {η : K}
variable {f g : Sheet β ι ρ}

-- Work internally with the same worlds.

set_option linter.unusedSectionVars false

namespace Admitted

theorem zero (a : d.Admitted f) {b z} (n : (b, z.2) ∉ d.zone) :
    f b z = 0 := not_not.mp (mt (a b z) n)

theorem mul (a : d.Admitted f) (g : Sheet β ι ρ) :
    d.Admitted (g * f) := fun _ _ h => a _ _ (right_ne_zero_of_mul h)

theorem add (a : d.Admitted f) (b : d.Admitted g) :
    d.Admitted (f + g) := by
  intro i z h
  by_contra n
  exact h (by rw [Pi.add_apply, Pi.add_apply, a.zero n, b.zero n, add_zero])

theorem turn (a : d.Admitted f) (ξ) : d.Admitted (u.turn ξ f) :=
  fun _ z h => a _ (z.1 + u.point ξ, z.2) h

theorem coeff (a : d.Admitted f) (k) : d.Admitted (u.coeff f k) := by
  intro b z h
  by_contra n
  have e : u.line f b z = fun _ => 0 := funext fun _ => a.zero n
  exact h (by rw [Stop.coeff, e, fourierCoeffZ_zero])

theorem knob [Finite α] [∀ i, Finite (ι i)] [Finite ρ] [ArcTheory]
    (a : d.Admitted f) (hf : ∀ b z, HolAt (f b) z) {w h T}
    (k : u.Knob w h T) : d.Admitted (T f) := by
  intro b z p
  by_contra n
  apply p
  rw [k.factor (hf b z) 0, mul_zero]
  intro _
  rw [mul_zero]
  exact (a.turn _).zero n

end Admitted

theorem stable_admitted [Finite α] [∀ i, Finite (ι i)] [Finite ρ] [HullTheory] :
    Stable (fun y : Sheet β ι ρ => Good y ∧ d.Admitted y) := by
  unfold Admitted
  simp only [not_imp_comm (a := (_ : KC) = 0)]
  exact stable_good.forall_of_and (fun b => stable_good.forall_of_and
    (fun z => stable_good.forall_of_and (fun _ => stable_zeroAt b z)))

end Dye

namespace Console

open Lyre

-- Continuing in the same worlds.

set_option linter.unusedSectionVars false

theorem score_shift (k : Tone m) (η) : score (k + rest m η) = score k := by
  have e (h) (p) : (k + rest m η) (pin h p) = k (pin h p) := by simp
  exact funext fun h => Prod.ext (Prod.ext
    (funext fun p => funext fun i => e h (.knot p i))
    (funext fun p => funext fun i => e h (.tick p i))) (e h .mask)

theorem whistle_shift (k : Tone m) (η) :
    whistle (k + rest m η) = whistle k + η :=
  congrArg (whistle k + ·) (whistle_rest η)

theorem other_shift (k : Tone m) (η) (j) :
    let i := dial m (.inr (some j))
    (k + rest m η) i = k i := by
  intro i
  rw [Pi.add_apply, rest, Pi.single_eq_of_ne (by simp [i, whistleKey]), add_zero]

theorem pair_rest (ξ : Tone m) (η) :
    pairZ (rest m η) ξ = η * ξ (whistleKey m) := by
  simp [rest, pairZ_pi, Pi.single_apply, pairZ_k]

variable {c : Console m β ρ} {u : Stop m ι} {d : Dye β ρ} {η : K}
variable {f : Sheet β ι ρ} {V : FieldSpace β ι ρ}

theorem color_skip (h) : u.Skip (rows {h}) (d.color u η) := by
  have n : whistleKey m ∉ rows {h} := by
    rintro ⟨g, _, p, e⟩
    simp [whistleKey, pin] at e
  intro ξ
  funext b z
  simp only [Stop.turn, Dye.color, Stop.dialAt_add_point, waveZ, pair_rest, Pi.add_apply,
    strip_of_notMem _ n, add_zero]

theorem coeff_dye (d : Dye β ρ) (u : Stop m ι) (η : K) (f : Sheet β ι ρ)
    (k b z) :
    u.coeff (d.color u η * f) (k + rest m η) b z =
      u.coeff f k b z * d.phase b z.2 := by
  rw [Stop.coeff, fourierCoeffZ_apply, Stop.coeff, fourierCoeffZ_apply, ← Stop.integral_mul]
  apply integralZ_congr; intro ξ _
  simp only [Stop.line, Stop.write, Pi.mul_apply, Dye.color, Stop.dialAt_set, smul_eq_mul]
  rw [mul_assoc (waveZ (rest m η) ξ), ← mul_assoc, ← waveZ_add_left,
    neg_add, add_assoc, neg_add_cancel, add_zero]
  exact (congrArg (_ * ·) (mul_comm _ _)).trans (mul_assoc ..).symm

theorem color_eq (u : Stop m ι) (b) :
    d.color u η b = fun t =>
      KC.wave (η * t.1 u.note (u.index.symm (whistleKey m))) * d.phase b t.2 :=
  funext fun _ => congrArg₂ (· * ·) (congrArg KC.wave (pair_rest _ _)) rfl

namespace CanDye

variable (a : c.CanDye η d)
include a

theorem int_rest : CartInt (rest m η) := by
  rw [cartInt_pi]
  intro i
  rw [rest, Pi.single_apply]
  split
  · exact cartInt_k.mpr a.int
  · exact .zero

theorem has_shift {k} (hk : c.Has k) (e : whistle k = 0) :
    c.Has (k + rest m η) := by
  refine ⟨hk.1.add a.int_rest, ?_⟩
  exact {
    range := by rw [score_shift]; exact hk.range
    play := by rw [score_shift]; exact hk.play
    enjoys := by rw [score_shift]; exact hk.legal.enjoys
    band := by rw [whistle_shift, e, zero_add]; exact a.band
    other := fun j => (other_shift ..).trans (hk.legal.other j) }

theorem color_inv (u : Stop m ι) (b z) (h : (b, z.2) ∈ d.zone) :
    d.color u η b z * star (d.color u η b z) = 1 := by
  rw [Dye.color, star_mul, mul_assoc, ← mul_assoc (d.phase b z.2), a.unit b _ h, one_mul,
    show star (waveZ _ _) = _ from conj_waveZ _ _, waveZ_neg_left]
  exact mul_inv_cancel₀ (waveZ_ne_zero _ _)

theorem preimage (cf : c.Coat u 0 f) {k} (hk : CartInt k)
    (n : u.coeff (d.color u η * f) k ≠ 0) :
    ∃ j, whistle j = 0 ∧ (j = 0 ∨ c.Has j) ∧ k = j + rest m η := by
  let j := k - rest m η
  have e : k = j + rest m η := (sub_add_cancel ..).symm
  have v : u.coeff f j ≠ 0 := by
    intro h
    apply n
    rw [e]
    funext b z
    simp only [coeff_dye, h, Pi.zero_apply, zero_mul]
  obtain ⟨w, h⟩ := cf.modes j (hk.sub a.int_rest) v
  rw [rest_zero] at h
  exact ⟨j, w, h, e⟩

theorem preimage_has (cf : c.Coat u 0 f) {k} (hk : c.Has k)
    (n : u.coeff (d.color u η * f) k ≠ 0) :
    ∃ j, whistle j = 0 ∧ c.Has j ∧ k = j + rest m η := by
  obtain ⟨j, w, h, e⟩ := a.preimage cf hk.1 n
  exact ⟨j, w, h.resolve_left (fun z => hk.ne_rest η (by rwa [z, zero_add] at e)), e⟩

omit a in
theorem face_shift {j} (w : whistle j = 0) {x} :
    x ∈ c.face (j + rest m η) ↔
      x ∈ c.face j ∧ (η ≠ 0 → x ∈ c.skin.apron) := by
  simp only [face, plan, Skin.plan, whistle_shift, w, zero_add, score_shift, Skin.face,
    Set.mem_ofPred_eq, ne_eq, not_true_eq_false, false_implies, true_and]
  exact (and_assoc.symm.trans and_right_comm)

theorem loop_color (u : Stop m ι) : u.Loop (d.color u η) := by
  intro b z x t ht
  simp only [Stop.line, Dye.color, Stop.write, Stop.dialAt_set]
  rw [periodicZ_waveZ a.int_rest _ t ht]

theorem coat (cf : c.Coat u 0 f) (ad : d.Admitted f) :
    c.Coat u η (d.color u η * f) where
  loop := (a.loop_color u).map₂ cf.loop (· * ·)
  modes := by
    intro k hk n
    obtain ⟨j, w, h, rfl⟩ := a.preimage cf hk n
    exact ⟨by rw [whistle_shift, w, zero_add],
      h.imp (fun z => by rw [z, zero_add]) (fun v => a.has_shift v w)⟩
  face k hk b z n := by
    obtain ⟨j, w, h, rfl⟩ := a.preimage_has cf hk (fun e => n (by rw [e]; rfl))
    rw [coeff_dye] at n
    have nj := left_ne_zero_of_mul n
    have hz := cf.face j h b z nj
    exact (face_shift w).mpr ⟨hz, fun p =>
      a.apron _ _ _ p ⟨j, h, hz⟩ (ad.coeff j b z nj)⟩
  width k hk x hx b θ v := by
    by_cases n : u.coeff (d.color u η * f) k = 0
    · simp only [n, Pi.zero_apply, mul_zero]
      exact .const _
    obtain ⟨j, w, h, rfl⟩ := a.preimage_has cf hk n
    have hz := ((face_shift w).mp hx).1
    simp only [coeff_dye, ← mul_assoc (G := KC), tone, score_shift]
    exact (cf.width j h x hz b θ v).mul (a.width b v x ⟨j, h, hz⟩)

theorem cancel (ad : d.Admitted f) :
    d.color u η * (star (d.color u η) * f) = f := by
  funext b z
  change _ * (star _ * f b z) = _
  by_cases e : f b z = 0
  · rw [e, mul_zero, mul_zero]
  · rw [← mul_assoc, a.color_inv _ _ _ (ad b z e), one_mul]

theorem star_cancel (ad : d.Admitted f) :
    star (d.color u η) * (d.color u η * f) = f := by
  rw [mul_left_comm]
  exact a.cancel ad

theorem good_color (u : Stop m ι) : Good (d.color u η) :=
  fun b => LiftsOn.mul
    (.wave (.pairZ (.const _) (u.liftsOn_dialAt LiftsOn.id.fst)))
    ((a.lifts b).comp LiftsOn.id.snd (fun _ _ => trivial))

theorem stable [Finite α] [∀ i, Finite (ι i)] [Finite ρ] [HullTheory]
    (v : Stable V) : Stable (d.twist u η V) := by
  have g := a.good_color u
  have gs : Good (star (d.color u η)) := fun b => (g b).conj
  refine (Dye.stable_admitted.comap v
    ((normal_mul gs).on (Dye.stable_admitted (d := d)))).congr (fun y => ?_)
  constructor
  · rintro ⟨⟨_, ad⟩, h⟩
    exact ⟨_, h, ad.mul _, (a.cancel ad).symm⟩
  · rintro ⟨f, h, ad, rfl⟩
    exact ⟨⟨(normal_mul g).good (v.good h), ad.mul _⟩, by rwa [a.star_cancel ad]⟩

theorem dx_admitted (ad : d.Admitted f) (i) :
    d.Admitted (f.dx i) := by
  intro b z h
  by_contra n
  apply h
  have e : (fun x => f b (z.1, z.2.1, x)) =ᶠ[nhdsZ z.2.2] (fun _ => 0) :=
    (a.off b _ _ n).mono (fun _ ht => ad.zero ht)
  rw [Sheet.dx, difZ_congr e, difZ_const]

variable [Finite α] [∀ i, Finite (ι i)] [Finite ρ] [ArcTheory] [ElemTheory]

theorem hol_color_aux (g : Site ι ρ → K) (b z) (h : HolAt g z) :
    HolAt (fun t => KC.wave (g t) * d.phase b t.2) z :=
  HolAt.mul (HolAt.comp (f := g) ⟨_, hol_wave _⟩ h)
    ((a.hol b z.2).comp HolAt.id.snd)

theorem hol_color (u : Stop m ι) (b z) :
    HolAt (d.color u η b) z := by
  rw [color_eq]
  have h : HolAt (fun t => η * t.1 u.note (u.index.symm (whistleKey m))) z :=
    (HolAt.const _).mul ((HolAt.id.fst.apply u.note).apply _)
  exact a.hol_color_aux (fun t => η * t.1 u.note (u.index.symm (whistleKey m))) b z h

theorem dx_twist (v : Crew c.air V) (hf : d.twist u η V f) (i) :
    d.twist u η V (f.dx i) := by
  obtain ⟨y, hy, ad, rfl⟩ := hf
  obtain ⟨r, air, deriv⟩ := a.dx i
  refine ⟨r.inert * y + y.dx i, v.add (v.mul air hy) (v.dx hy i),
    (ad.mul _).add (a.dx_admitted ad i), ?_⟩
  funext b z
  have hp : HolAt (fun x => d.phase b (z.2.1, x)) z.2.2 :=
    (a.hol b z.2).comp (f := fun x => (z.2.1, x)) ((HolAt.const _).pair HolAt.id)
  have ht : HolAt (fun x => y b (z.1, z.2.1, x)) z.2.2 :=
    (v.hol hy b z).comp (f := fun x => (z.1, z.2.1, x))
      ((HolAt.const _).pair ((HolAt.const _).pair HolAt.id))
  let w := waveZ (rest m η) (u.dialAt z.1)
  have e :
      Sheet.dx i (d.color u η * y) b z =
        w * d.phase.dx i b z.2 * y b z + d.color u η b z * y.dx i b z :=
    (((hp.hasDifZ (Pi.single i 1)).linear (LinearMap.mulLeft K w)).mul
      (ht.hasDifZ _)).difZ
  rw [e, Pi.mul_apply, Pi.mul_apply, Pi.add_apply, Pi.add_apply,
    mul_add, Pi.mul_apply, Pi.mul_apply]
  congr 1
  by_cases n : y b z = 0
  · rw [n, mul_zero, mul_zero, mul_zero]
  rw [deriv b _ (ad b z n), mul_comm (r b z.2), ← mul_assoc w, mul_assoc]
  rfl

omit a in
theorem turn_mul (u : Stop m ι) (f g : Sheet β ι ρ) (ξ) :
    u.turn ξ (f * g) = u.turn ξ f * u.turn ξ g := rfl

theorem panel (v : c.Pale u 0 V) (h) :
    u.Panel c.band h (d.twist u η V) where
  knot := by
    rintro _ ⟨y, hy, ad, rfl⟩ ξ
    refine ⟨_, (v.panel h).knot hy ξ, ad.turn _, ?_⟩
    rw [turn_mul, (color_skip h).blank]
  mask := by
    rintro T k _ ⟨y, hy, ad, rfl⟩ blank
    have sk : u.Skip (rows {h}) (d.color u η) := color_skip h
    have sk' : u.Blank h (star (d.color u η)) :=
      sk.blank.map₂ sk.blank fun z _ => star z
    have by' : u.Blank h y := by
      rw [← a.star_cancel ad]
      exact sk'.mul blank
    refine ⟨_, (v.panel h).mask k hy by', ad.knob (v.crew.hol hy) k, ?_⟩
    rw [mul_comm _ y, mul_comm _ (T y)]
    funext b z
    apply k.factor (v.crew.hol hy b z)
    intro t
    rw [turn_mul, sk.mask]
    rfl

set_option linter.unusedSectionVars true in
/-- Twist preserves the criterion. -/
theorem twist [HullTheory] (v : c.Pale u 0 V) :
    c.Pale u η (d.twist u η V) where
  crew := {
    toStable := a.stable v.crew.toStable
    mul := by
      rintro p _ air ⟨y, hy, ad, rfl⟩
      exact ⟨_, v.crew.mul air hy, ad.mul _, mul_left_comm ..⟩
    dx := a.dx_twist v.crew
    hol := by
      rintro _ ⟨_, hy, _, rfl⟩ b z
      exact (a.hol_color u b z).mul (v.crew.hol hy b z) }
  coat := by
    rintro _ ⟨_, hy, ad, rfl⟩
    exact a.coat (v.coat hy) ad
  panel := a.panel v

end CanDye
end Console

end Octave
end

/-!
# Tensor step: pulse, and conclusion

Consider a move along the ruling of a wave from an earlier packet.
We show it acts on active fields staying within the grammar (no
charge for a switch of color); sufficiently long moves give zero.
Compare ADS bchirp on transmission through an edge; dann/F.C on
pitch tests and mixed phases. Here we handle the full collection
of scales of the transition engine.

Work one sector at a time.

* Set speed per sector. With hard pegs, we can strip a carrier on
  the whole sector (regardless of the mask harmonics). In the soft
  case, rotate one mask, chosen by hierarchy of phase speeds.
* Use pitch tests against the incoming ruling velocity where we
  have markers and occupancy. Work with approximate speed in the
  hard case; in the mask case, exact for the single mask.
* Through a microscopic slope scale we profit from the through
  speed gap. After the demodulation we get analyticity. We only
  need to get a bit past the speed scale (allowing for bandwidth),
  so second-order phase terms are cheap.
* Probes of the speed: via probes of the ruling speed scale. For
  the mask we also use velocity and gradient availability, and
  analytic interpolation.
* This gives the inputs for `PulseTheory` to do the transmission
  argument. Vanishing for long moves by nonstationary phase.

Finally, assemble `Tensor`.
-/

section
namespace Octave.Console

open DSL ZoomCalc Head Lyre Pulse
open scoped BandPrice

-- Internal proof lemmas; allow blocks of hypotheses in common.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Forecast] [Zoom] [E.Size]
variable {m : Menu} {α β ρ : Type} {ι : α → Type}
variable {c : Console m β ρ} {e : Palette β ρ} {k j : Tone m}

/-! ## Prices and phase on a sector -/

abbrev soft (k : Tone m) := (score k).pegs = ∅

abbrev fee (c : Console m β ρ) (k : Tone m) :=
  if soft k then Roll.softFee c.f (score k).anchor else Roll.hardFee c.f (score k)

abbrev softCap (c : Console m β ρ) := c.f * (1.1 * db m * Design.c 8)

/-- Crude full gradient cost. -/
abbrev cap (c : Console m β ρ) (k : Tone m) :=
  if soft k then c.softCap else c.f * Roll.hardCap m

/-- How far to go past the speed scale. -/
abbrev lag (c : Console m β ρ) := c.f * (m.v 241.7 : ℝ)⁻¹

abbrev threshold (c : Console m β ρ) := c.f * (db m * Design.c 7)

namespace Framed

variable (f : c.Framed)
include f

theorem scope : Roll.scope m c.f ≤ c.cost := by eprice [f.pos]
theorem cost0 : 0 ≤ c.cost := by eprice [f.pos]

theorem lag_low : c.lag ≤ c.cost := by eprice [f.pos]
theorem threshold_high : 20 * c.cost ≤ c.threshold := by eprice [f.pos]

theorem softCap_high : 2 * c.threshold ≤ c.softCap := by eprice [f.pos]

theorem cap_high (k : Tone m) : c.softCap ≤ c.cap k := by
  unfold cap
  split
  · exact le_rfl
  · eprice [f.pos]

theorem twice (k : Tone m) :
    c.cap k + c.threshold < 2 * c.fee k := by
  have p : c.f * pitchFee m ≤ c.threshold := by eprice [f.pos]
  unfold cap fee
  split
  · have a : c.softCap + 5 * c.threshold < 2 * c.f * (score k).anchor.mask := by
      apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (score k).anchor.mask_bounds.1
        (mul_nonneg (by norm_num) f.pos.le))
      eprice [f.pos]
    unfold Roll.softFee
    linear_combination a + 4 * p
  have a : 4 * c.threshold < c.f * Spice.hard m := by eprice [f.pos]
  have d : 0 ≤ c.f * (Spice.dilation m - pitchFee m) := by eprice [f.pos]
  unfold Roll.hardFee Roll.hardCap
  unfold threshold at *
  split
  · linear_combination a + 2 * p + 2 * d
  · linear_combination a + 2 * p

theorem fee_high (k : Tone m) :
    c.threshold + c.cost + c.lag ≤ c.fee k := by
  linarith only [f.cost0, f.lag_low, f.threshold_high, f.softCap_high,
    f.cap_high k, f.twice k]

theorem slack (k : Tone m) :
    c.cap k + 2 * (5 * c.cost + c.lag) < 2 * c.fee k := by
  linarith only [f.cost0, f.lag_low, f.threshold_high, f.twice k]

theorem clarity : c.lag ≤ Roll.clarity m c.f := by eprice [f.pos]

theorem gain (h : Hue m) : c.lag ≤ c.f * (100000 * h.band.gap) := by eprice [f.pos]

theorem mask_cost (h : Hue m) :
    c.f * h.band.cap + (c.f * h.mask + Roll.aperture c.f h) ≤ c.softCap := by
  have t : c.f * h.band.cap ≤ c.cost := by eprice [f.pos]
  have a : Roll.aperture c.f h ≤ c.cost := by eprice [f.pos]
  have m' := mul_le_mul_of_nonneg_left h.mask_bounds.2 f.pos.le
  apply le_trans (add_le_add t (add_le_add m' a))
  eprice [f.pos]

theorem whole (a : c.Has k) {x} (hx : x ∈ c.face k) :
    disc c.cost x ⊆ c.face k :=
  fun _ hy => (f.issued.responds k a).face hx
    (disc_anti ((f.issued.width _ _).trans (by eprice [f.pos])) hy)

theorem live {x} (hx : x ∈ c.face k) (red : Bool) :
    c.b.Live (score k) red x := by
  intro h hh
  apply f.on h x
  apply hx.2.2
  rw [row_play]
  cases red
  · exact .inr (mask_mem.mp hh)
  · exact .inl hh

theorem tuned (a : c.Has k) {x} (hx : x ∈ c.face k) : c.b.On (score k).anchor x :=
  f.on _ _ (hx.2.2 _ a.anchor)

end Framed

def hz (c : Console m β ρ) (k : Tone m) (x : K4) : K4 :=
  c.b.additiveHz (score k) x + c.b.mom (score k) false x

theorem Framed.soft_total (f : c.Framed) (a : c.Has k) (t : soft k) (x) :
    c.hz k x = c.b.total (score k) x := by
  unfold hz Roll.total
  rw [(f.radio.decode _ a.range).mute t, f.radio.mute _ t]

theorem Framed.price (f : c.Framed) (a : c.Has k) {x} (hx : x ∈ c.face k) :
    Price (-c.cap k) (c.hz k x) := by
  have d := f.radio.decode _ a.range
  refine Price.add ?_ (Price.mono ?_ (neg_le_neg (f.cap_high k)))
  · unfold cap
    split
    · rename_i h; rw [d.mute h]; exact .zero
    · exact d.price x (f.live hx true)
  · rw [f.radio.masks _ a.range x (f.live hx false)]
    refine Price.sum fun h hh =>
      ((a.range.mask h).2.smul ((f.radio.ping h).price x
        (f.live hx false h hh))).mono ?_
    rw [← neg_add]
    exact neg_le_neg (f.mask_cost h)

section

variable [ArcTheory] {x : K4}

theorem Framed.wrap (f : c.Framed) (a : c.Has k) (hx : x ∈ c.face k) :
    Roll.Wrap (c.tone k) (c.hz k) c.cost x := by
  obtain ⟨α, ha, ea⟩ := (f.radio.decode _ a.range).unwrap x (f.live hx true)
  obtain ⟨μ, hb, eb⟩ := f.radio.unwrap _ a.range false x (f.live hx false)
  refine ⟨_, (ha.add hb).mono (disc_anti f.scope), fun y hy => ?_⟩
  have l := disc_anti f.scope hy
  refine ⟨by rw [tone, (ea y l).1, (eb y l).1, KC.phase_add], fun v => ?_⟩
  rw [(ha.at_disc l).difZ_add (hb.at_disc l), (ea y l).2, (eb y l).2, hz, add_dotProduct]

theorem Framed.unit (f : c.Framed) (a : c.Has k) (hx : x ∈ c.face k) :
    c.tone k x * star (c.tone k x) = 1 := by
  obtain ⟨_, _, e⟩ := f.wrap a hx
  rw [(e x mem_disc_self).1]
  simp [KC.phase_neg]

/-- Modulation estimate using just the through speed and a crude
second-order remainder bound. -/
theorem Framed.modulate [ElemTheory] (f : c.Framed) (a : c.Has k) {path : K → K4}
    (hx : path 0 ∈ c.face k)
    (h : Hol path (disc (4 * c.cost) 0))
    (w : Set.MapsTo path (disc (4 * c.cost) 0) (disc c.cost (path 0)))
    {r} (hr : 4 * c.cost ≤ r) (slack : c.cap k < 2 * (r - 4 * c.cost))
    {ν : K} (speed : Price (-r) (c.hz k (path 0) ⬝ᵥ difZ path 0 1 - ν)) :
    Hol (fun δ => KC.phase (-(δ * ν)) * c.tone k (path δ)) (disc r 0) := by
  obtain ⟨φ, H, e⟩ := f.wrap a hx
  let g δ := φ (path δ)
  have hg : Hol g (disc (4 * c.cost) 0) := H.comp h w
  have width y (hy : y ∈ disc (4 * c.cost) 0) :
      Price (-c.cap k) (g y - g 0) := by
    apply H.price_sub_disc_of_dir _ (w hy) mem_disc_self
    intro z hz'
    rw [(e z hz').2]
    have p := (mem_disc.mp (w hy)).price.mono f.cost0
    exact Price.sum (fun i _ => by
      simpa only [add_zero] using
        ((f.price a (f.whole a hx hz')).apply i).mul (p.apply i))
  have strip := ((Hol.id.mul (Hol.const ν)).neg.add hg).mono (disc_anti hr)
  refine ((hol_phase (g 0)).comp strip ?_).congr ?_
  · intro δ hδ
    have rem := (hg.sub (.const (g 0))).price_sub_difZ_disc width
      (disc_anti hr hδ) (mem_disc.mp hδ).price
    have at0 := hg.at_disc mem_disc_self
    rw [at0.difZ_sub (.const _), difZ_const, sub_zero, sub_self, sub_zero, sub_zero,
      at0.difZ_eq_smul, smul_eq_mul] at rem
    have speed' : Price (-r) (difZ g 0 1 - ν) := by
      dsimp only [g]
      rw [(H.at_disc mem_disc_self).difZ_comp (h.at_disc mem_disc_self),
        (e _ mem_disc_self).2]
      exact speed
    have hd : High r δ := by simpa using mem_disc.mp hδ
    have linear := hd.mul_price speed'
    rw [add_neg_cancel] at linear
    apply mem_disc.mpr
    rw [show -(δ * ν) + g δ - g 0 =
      (g δ - g 0 - δ * difZ g 0 1) + δ * (difZ g 0 1 - ν) by ring]
    exact (rem.high (by linarith only [slack])).add linear
  · intro δ hδ
    dsimp only [g]
    rw [KC.phase_add, (e _ (w (disc_anti hr hδ))).1]

end

/-! ## Portrait and test sites -/

/-- Working in a sector with designated key `k`. -/
structure Sight (c : Console m β ρ) (k : Tone m) (e : Palette β ρ) (n : ℕ) where
  b : β
  v : ρ → K
  a : Coord K
  lit : flare n ((e.chart b v).light a) ≠ 0
  face : (e.chart b v).pos a ∈ c.face k

variable {n : ℕ}

namespace Sight
variable (s : c.Sight k e n)

abbrev x := (e.chart s.b s.v).pos s.a
abbrev ray := (e.rule s.b s.v).speed s.a
abbrev read (y : Ground β ρ) := y s.b (s.v, s.x)

theorem area (a : c.Has k) : s.x ∈ c.area := ⟨_, a, s.face⟩

/-- A coupon at our test sites. -/
def Coin (p : c.Sight k e n → KC) := ∃ y, c.air y ∧ ∀ t, t.read y = p t

def Cash (p : c.Sight k e n → K) := Coin (fun t => p t)

end Sight

open Sight

/-- Read out the pitch and ruling speed data for this mate. -/
structure Tuning (c : Console m β ρ) (k : Tone m) (e : Palette β ρ) where
  framed : c.Framed
  has : c.Has k
  mate : c.Mate e
  pitch : K
  d : ℝ
  L : K
  u {n : ℕ} : c.Sight k e n → K
  head : |pitch| ≤ 4
  bound : d ≤ c.cost
  length : ExactPrice d L
  test {n : ℕ} (s : c.Sight k e n) :
    ExactPrice 0 (u s) ∧ ((L * u s)⁻¹ • s.ray) ∈ c.eye s.x pitch
  probe (ζ : K → KC) : UniformZ e.band ζ →
    ∀ n, Coin (fun s : c.Sight k e n => ζ (u s))

theorem Framed.tuning (f : c.Framed) (a : c.Has k) (m' : c.Mate e) :
    Nonempty (c.Tuning k e) := by
  rcases m'.portrait with dark | ⟨p, d, L, u, h, h', ex, ray, probe⟩
  · have absurd {n : ℕ} (s : c.Sight k e n) : False := s.lit (dark n (s.b,s.v) s.a (s.area a))
    exact ⟨⟨f, a, m', 0, 0, 1, fun _ => 0, by norm_num, f.cost0, .one,
      fun s => (absurd s).elim, fun _ _ _ => ⟨0, f.basis.zero, fun s => (absurd s).elim⟩⟩⟩
  refine ⟨⟨f, a, m', p, d, L, fun s => u (s.b,s.v) s.a, h, (abs_le.mp h').2, ex,
    fun s => ray _ _ _ s.lit (s.area a), fun ζ hζ n => ?_⟩⟩
  obtain ⟨_, hp, eq⟩ := probe ζ hζ n
  exact ⟨_, hp, fun s => eq _ _ s.lit (s.area a)⟩

/-- Frequency for action in the sector of `k`, on mode `j`. -/
def freq (k j : Tone m) : K := if soft k then (score j).mask (score k).anchor else 1

abbrev τ := 2 * K.pi

theorem tau_cost : ExactPrice 0 τ := by
  unfold τ
  zprice [ExactPrice.pi_const]

namespace Tuning
variable (t : c.Tuning k e) (s : c.Sight k e n)

/-- Speed exponent. -/
def fast := c.fee k - t.d

def radius := t.fast - c.lag

theorem high : c.threshold ≤ t.radius := by
  unfold radius fast
  linarith only [t.framed.fee_high k, t.bound]

theorem room : 4 * c.cost ≤ t.radius :=
  le_trans (by linarith only [t.framed.cost0, t.framed.threshold_high]) t.high

include t

theorem low : e.band < c.lag :=
  t.mate.low_band.trans_lt (by eprice [t.framed.pos])

theorem gap : t.radius + e.band < t.fast := by
  unfold radius
  linarith only [t.low]

theorem nonneg : 0 ≤ e.band := by
  obtain ⟨_, _, _, q, _⟩ := t.mate.quality
  exact q.band

theorem pitch_price : Price 0 t.pitch :=
  (Price.ofNat 4).of_abs_le (t.head.trans (le_abs_self _))

def note : K :=
  if soft k then c.b.listenMask (score k).anchor t.pitch else c.b.listen (score k) t.pitch

theorem note_price : ExactPrice (-c.fee k) t.note := by
  unfold note fee
  split
  · exact (t.framed.radio.ping _).listen _ (.inl t.head)
  · rename_i h
    exact ((t.framed.radio.decode _ t.has.range).hard
      (Finset.nonempty_iff_ne_empty.mpr h)).listen _ (fun _ _ => .inl t.head)

def vol := t.L * t.u s
def dir := (t.vol s)⁻¹ • s.ray

theorem vol_price : ExactPrice t.d (t.vol s) := by
  simpa only [vol, add_zero] using t.length.mul (t.test s).1

theorem scale (v : K4) : t.vol s * (v ⬝ᵥ t.dir s) = v ⬝ᵥ s.ray := by
  rw [dir, dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀ (t.vol_price s).ne_zero]

/-- Demodulation rate, in normalized velocity units. -/
def localHz :=
  if soft k then c.b.pingHz (score k).anchor s.x ⬝ᵥ t.dir s else t.note

theorem near :
    Price (c.lag - c.fee k) (t.localHz s - t.note) := by
  unfold localHz
  split
  · rename_i h
    rw [note, ite_eq_left h]
    exact ((t.framed.radio.ping _).speed _ _ _ (t.framed.tuned t.has s.face)
      (t.test s).2 t.pitch_price).mono (sub_le_sub_right t.framed.clarity _)
  · rw [sub_self]; exact .zero

/-- Speed to use in pulse test, cycles. -/
def speed := t.vol s * t.localHz s / τ

def base := t.L * t.note / τ

theorem base_price : ExactPrice (-t.fast) t.base := by
  unfold fast base
  rw [show -(c.fee k - t.d) = t.d + -c.fee k - 0 by ring]
  exact (t.length.mul t.note_price).div tau_cost

theorem close :
    Price (-t.radius) (t.speed s - t.base * t.u s) := by
  have p := (t.vol_price s).price.mul (t.near s)
  rw [show t.speed s - t.base * t.u s = t.vol s * (t.localHz s - t.note) * τ⁻¹ by
        unfold speed base vol; ring,
    show -t.radius = t.d + (c.lag - c.fee k) + -0 by unfold radius fast; ring]
  exact p.mul tau_cost.inv.price

theorem speed_price : ExactPrice (-t.fast) (t.speed s) := by
  have p : ExactPrice (-t.fast) (t.base * t.u s) := by
    simpa only [add_zero] using t.base_price.mul (t.test s).1
  have v : -t.fast < -t.radius := by linarith only [t.gap, t.nonneg]
  simpa only [add_sub_cancel] using p.add ((t.close s).high v)

section
variable (a : c.Has j) (l : Like j k) (hx : s.x ∈ c.face j)
include a l hx

theorem aim :
    Price (c.lag - c.fee k)
      (c.hz j s.x ⬝ᵥ t.dir s - freq k j * t.localHz s) := by
  have soft' : soft j ↔ soft k := by unfold soft; rw [l.pegs]
  have lv := t.framed.live hx false
  unfold fee freq localHz
  split
  · rename_i h
    rw [t.framed.soft_total a (soft'.mpr h), ← l.anchor]
    exact (t.framed.radio.rest _ a.range (soft'.mpr h) _ _ _ lv
      (t.test s).2 t.pitch_price).mono (sub_le_sub_right (t.framed.gain _) _)
  · rename_i h
    have hard := Finset.nonempty_iff_ne_empty.mpr (mt soft'.mp h)
    have both := ((t.framed.radio.decode _ a.range).hard hard).both
      s.x t.pitch (t.dir s) (t.framed.live hx true) lv (t.test s).2 t.pitch_price
    have eq : Roll.hardFee c.f (score j) = Roll.hardFee c.f (score k) := by
      unfold Roll.hardFee
      rw [l.horns]
    rw [one_mul, note, ite_eq_right h, ← l.listen _ hard, ← eq]
    exact both.mono (sub_le_sub_right t.framed.clarity _)

theorem phase_speed :
    Price (-t.radius) (c.hz j s.x ⬝ᵥ s.ray - τ * (freq k j * t.speed s)) := by
  have p := (t.vol_price s).price.mul (t.aim s a l hx)
  rw [mul_sub, t.scale, show t.d + (c.lag - c.fee k) = -t.radius by
    unfold radius fast; ring] at p
  rw [show τ * (freq k j * t.speed s) = t.vol s * (freq k j * t.localHz s) by
    rw [mul_left_comm, speed, mul_div_cancel₀ _ tau_cost.ne_zero, mul_left_comm]]
  exact p

theorem modulate [ArcTheory] [ElemTheory] {path : K → K4}
    (h : Hol path (disc (4 * c.cost) 0))
    (w : Set.MapsTo path (disc (4 * c.cost) 0) (disc c.cost (path 0)))
    (x : path 0 = s.x)
    (d : difZ path 0 1 = s.ray) :
    Hol (fun δ =>
      KC.wave (freq k j * -(t.speed s * δ)) * c.tone j (path δ)) (disc t.radius 0) := by
  have slack : c.cap j < 2 * (t.radius - 4 * c.cost) := by
    have eq : c.cap j = c.cap k := by unfold cap soft; rw [l.pegs]
    rw [eq]
    unfold radius fast
    linarith only [t.framed.slack k, t.bound]
  refine (t.framed.modulate a (x.symm ▸ hx) h w t.room slack
    (ν := τ * (freq k j * t.speed s)) ?_).congr ?_
  · rw [x, d]
    exact t.phase_speed s a l hx
  · intro δ _
    dsimp only [KC.wave, τ]
    congr 2
    ring

end
end Tuning

/-! ## Paying speed probes -/

namespace Framed

variable (f : c.Framed)
include f

theorem coin_const (a : KC) : Coin (fun _ : c.Sight k e n => a) :=
  ⟨_, f.basis.const a, fun _ => rfl⟩

theorem coin_mul {p q : c.Sight k e n → KC}
    (a : Coin p) (b : Coin q) : Coin (fun s => p s * q s) := by
  obtain ⟨_, hp, ep⟩ := a
  obtain ⟨_, hq, eq⟩ := b
  exact ⟨_, f.basis.mul hp hq, fun s => (congrArg₂ (· * ·) (ep s) (eq s))⟩

theorem coin_sum {J : Type} [Fintype J] {p : J → c.Sight k e n → KC}
    (a : ∀ i, Coin (p i)) : Coin (fun s => ∑ i, p i s) := by
  choose y hy eq using a
  refine ⟨_, f.basis.sum (u := Finset.univ) (fun i _ => hy i), fun s => ?_⟩
  simp only [Sight.read, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => eq i s)

variable {p q : c.Sight k e n → K}

theorem cash_const (a : K) : Cash (fun _ : c.Sight k e n => a) := f.coin_const _

theorem cash_mul (a : Cash p) (b : Cash q) : Cash (fun s => p s * q s) := by
  simpa [Cash] using f.coin_mul a b

theorem cash_add (a : Cash p) (b : Cash q) : Cash (fun s => p s + q s) := by
  obtain ⟨_, hp, ep⟩ := a
  obtain ⟨_, hq, eq⟩ := b
  exact ⟨_, f.basis.add hp hq, fun s =>
    (congrArg₂ (· + ·) (ep s) (eq s)).trans (KC.ofK_add ..).symm⟩

theorem cash_sub (a : Cash p) (b : Cash q) : Cash (fun s => p s - q s) := by
  simpa [sub_eq_add_neg] using f.cash_add a (f.cash_mul (f.cash_const (-1)) b)

theorem cash_div (a : Cash p) (d : K) : Cash (fun s => p s / d) := by
  simp only [div_eq_mul_inv]
  exact f.cash_mul a (f.cash_const _)

theorem cash_sum {J : Type} [Fintype J] {p : J → c.Sight k e n → K}
    (a : ∀ i, Cash (p i)) : Cash (fun s => ∑ i, p i s) := by
  simpa only [Cash, KC.ofK_sum] using f.coin_sum a

theorem cash_poly (a : Cash p) (P : Polynomial K) : Cash (fun s => P.eval (p s)) := by
  induction P using Polynomial.induction_on with
  | C r => simp only [Polynomial.eval_C]; exact f.cash_const _
  | add _ _ h g =>
      simp only [Polynomial.eval_add]
      exact f.cash_add h g
  | monomial _ _ h =>
      simp only [pow_succ, ← mul_assoc, Polynomial.eval_mul, Polynomial.eval_X] at *
      exact f.cash_mul h a

end Framed

namespace Tuning

variable [Finite ρ] [ChartTheory] (t : c.Tuning k e) (n : ℕ)
include t

theorem ray (i : Fin 4) : Cash (fun s : c.Sight k e n => s.ray i) := by
  obtain ⟨_, _, _, q, _⟩ := t.mate.quality
  obtain ⟨_, _, p⟩ := t.mate.installed
  refine ⟨_, (q.access t.framed.basis p).velocity (n+1) i, fun s => ?_⟩
  have lit := Visible.pos ⟨_, s.lit⟩
  dsimp only [Sight.read, Sight.x]
  rw [((q.chart _).legal _).pad_at lit, flare_next s.lit,
    q.vision.velocity_pos lit, one_mul]

theorem ping (i : Fin 4) :
    Cash (fun s : c.Sight k e n => c.b.pingHz (score k).anchor s.x i) := by
  obtain ⟨_, hp, ep⟩ := (t.framed.paid _ t.has).ping i
  refine ⟨_, hp, fun s => ?_⟩
  obtain ⟨_, a, x⟩ := t.has.cover s.face
  simpa only [x] using ep _ a s.b s.v

theorem scale_cash : Cash (fun s : c.Sight k e n => t.u s) :=
  t.probe (fun x => (x : KC)) ⟨LiftsOn.id.ofK, fun _ _ h _ => h.ofK⟩ _

theorem speed_cash : Cash (fun s : c.Sight k e n => t.speed s) := by
  unfold speed
  refine t.framed.cash_div ?_ _
  by_cases h : soft k
  · simp only [localHz, ite_eq_left h, t.scale]
    exact t.framed.cash_sum (fun i => t.framed.cash_mul (t.ping n i) (t.ray n i))
  · simp only [localHz, ite_eq_right h]
    exact t.framed.cash_mul
      (t.framed.cash_mul (t.framed.cash_const _) (t.scale_cash n))
      (t.framed.cash_const _)

theorem lift_speed :
    ∃ p : β → (ρ → K) × K4 → K, (∀ b, Lifts (p b)) ∧
      ∀ s : c.Sight k e n, p s.b (s.v, s.x) = t.speed s := by
  obtain ⟨y, hy, ey⟩ := t.speed_cash n
  refine ⟨fun b z => (y b z).re, fun b => (t.framed.basis.lifts hy b).re, fun s => ?_⟩
  change (s.read y).re = _
  rw [ey]
  simp

theorem samples {ζ : K → KC} (h : UniformZ e.band ζ)
    {a : K} (ha : Price 0 a) (w : K) :
    Coin (fun s : c.Sight k e n => ζ (a * t.u s + w)) := by
  apply t.probe (fun x => ζ (a * x + w))
  refine ⟨(((LiftsOn.const _).mul .id).add (.const _)).post h.lifts, fun x => ?_⟩
  refine (h.hol (a * x + w)).comp (((Hol.const _).mul .id).add (.const _)) ?_
  intro y hy
  apply mem_disc.mpr
  dsimp only
  rw [add_sub_add_right_eq_sub, ← mul_sub]
  simpa only [zero_add] using ha.mul_high (mem_disc.mp hy)

variable [ArcTheory] [GenericTheory] [IntegrationTheory]

/-- Interpolate the probe: we can take samples at the approximate
speeds with various constant shifts, and use a polynomial in the
discrepancy as multiplier. -/
theorem approx {ζ : K → KC} (h : UniformZ e.band ζ)
    (supp : ∀ x, ζ x ≠ 0 → x ∈ Set.Icc (1/2) 2)
    {d} (hd : d ≠ 0) (p : ℝ) :
    ∃ y, c.air y ∧ ∀ s : c.Sight k e n,
      Price p (s.read y - ζ (t.speed s / d)) := by
  by_cases hz : ∀ s : c.Sight k e n, ζ (t.speed s / d) = 0
  · refine ⟨_, t.framed.basis.zero, fun s => ?_⟩
    rw [hz, sub_zero]
    exact Price.zero
  have scale : Low (-t.fast) d := by
    push Not at hz
    obtain ⟨s, hs⟩ := hz
    obtain ⟨lo, hi⟩ := supp _ hs
    have pr : Price 0 (t.speed s / d) :=
      (Price.ofNat 2).of_abs_le (by
        rw [abs_of_nonneg ((by norm_num : (0:K) ≤ 1/2).trans lo)]
        exact hi.trans (le_abs_self _))
    intro bad
    have gain := pr.mul_high bad
    rw [zero_add, div_mul_cancel₀ _ hd] at gain
    exact (t.speed_price s).low gain

  let a := t.base / d
  let b := mon e.band
  let f (s : c.Sight k e n) (w : K) := ζ (a * t.u s + b * w)
  have ha : Price 0 a := (sub_self (-t.fast)) ▸ (t.base_price.price.div scale)
  have ar s : Arc (f s) := by
    refine h.hol (a * t.u s) ((Arc.const _).add ((Arc.const b).mul .id)) ?_
    intro w hw
    apply mem_disc.mpr
    dsimp only
    rw [add_sub_cancel_left]
    simpa only [add_zero] using (Price.mon e.band).mul_high (show High 0 w from hw)
  have bd : ∃ q, ∀ x, Price q (ζ x) := by
    obtain ⟨q, hq⟩ := (boxZ ((1:K)/2) 2).compact_set.exists_price_image
      (h.lifts.mono (Set.subset_univ _))
    refine ⟨q, fun x => ?_⟩
    by_cases z : ζ x = 0
    · rw [z]; exact .zero
    apply hq
    rw [boxZ_set_k]
    exact Set.mem_uIcc.mpr (.inl (supp x z))

  let err (s : c.Sight k e n) := (t.speed s - t.base * t.u s) / d / b
  have pay : Cash err :=
    t.framed.cash_div (t.framed.cash_div (t.framed.cash_sub (t.speed_cash n)
      (t.framed.cash_mul (t.framed.cash_const _) (t.scale_cash n))) _) _
  obtain ⟨q, hq⟩ := bd
  have pos : 0 < -t.radius - -t.fast - e.band := by linarith only [t.gap]
  obtain ⟨l, w, P, -, -, fit⟩ := arc_interp ar (fun _ _ => ⟨q, fun _ => hq _⟩) pos p
  have polynomial :
      Coin (fun s => ∑ i, (P i).eval (err s) • f s (w i)) := by
    simp only [KC.smul_def]
    exact t.framed.coin_sum (fun i => t.framed.coin_mul
        (t.framed.cash_poly pay (P i)) (t.samples n h ha (b * w i)))
  obtain ⟨_, hy, ey⟩ := polynomial
  refine ⟨_, hy, fun s => ?_⟩
  have hfit := fit s (err s) (((t.close s).div scale).div (ExactPrice.mon _).low)
  have eq : ζ (t.speed s / d) = f s (err s) := by
    dsimp only [f, a, err]
    rw [mul_div_cancel₀ _ (ExactPrice.mon e.band).ne_zero]
    congr 1
    ring
  rw [ey, eq]
  exact hfit.sub_symm

end Tuning

/-! ## Trajectories -/

theorem pos_sight [ChartTheory] {g : Chart K} (h : g.Legal)
    {x} (lit : flare n (g.pad x) ≠ 0) :
    ∃ a, flare n (g.light a) ≠ 0 ∧ g.pos a = x := by
  have v := Visible.pos ⟨_, lit⟩
  have ne : ∑ j, g.share j x ≠ 0 := by rw [h.sum_share v]; exact one_ne_zero
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  have pos := lt_of_le_of_ne (h.share j x).1 (Ne.symm hj)
  exact ⟨_, by rwa [h.light_back v pos], h.pos_back v pos⟩

/-- At a pulse test (base of a microscopic slope window). -/
structure WindowAt (e : Palette β ρ) (n : ℕ) where
  b : β
  v : ρ → K
  launch : Launch K
  w : K
  lit : flare n (light e b v launch w) ≠ 0

namespace WindowAt

variable (z : WindowAt e n)

abbrev chart := e.chart z.b z.v
abbrev warp := e.warp z.b z.v
abbrev coord (w : K) := z.warp.unbend (z.launch, w)
abbrev center := z.coord z.w
abbrev x := z.chart.pos z.center
abbrev ray := (e.rule z.b z.v).speed z.center

def sight (hx : z.x ∈ c.face k) : c.Sight k e n := ⟨z.b, z.v, z.center, z.lit, hx⟩

def path (δ : K) : K4 := z.chart.pos (z.coord (z.w + δ))

theorem start : z.path 0 = z.x := by rw [path, add_zero]

theorem visible : Visible (z.chart.light z.center) := ⟨_, z.lit⟩

variable [ChartTheory] [Finite ρ]

theorem speed (m' : c.Mate e) : difZ z.path 0 1 = z.ray := by
  obtain ⟨_, _, _, q, _⟩ := m'.quality
  let f w := z.chart.pos (z.coord w)
  have d : difZ f (z.warp.slope z.center) 1 =
      e.velocity z.b z.v ((e.chart z.b z.v).pos z.center) :=
    q.vision.velocity_dif (a := z.center) (b := z.b) (v := z.v) z.visible.pos
  have cancel : z.warp.slope z.center = z.w :=
    ((q.warp _).legal _).slope_aff ..
  rw [cancel, q.vision.velocity_pos z.visible.pos, ← difZ_line] at d
  simp only [smul_eq_mul, mul_one] at d
  exact d

theorem trajectory (m' : c.Mate e) :
    Hol z.path (disc (4 * c.cost) 0) ∧
      Set.MapsTo z.path (disc (4 * c.cost) 0) (disc c.cost (z.path 0)) := by
  obtain ⟨r, fee, _, q, h, l⟩ := m'.quality
  have vis := q.vision
  have chart := vis.chart z.b
  have warp := vis.warp z.b
  let s := (z.v, z.launch, z.w)
  let st δ := (z.v, z.launch, z.w + δ)
  have st0 : Set.MapsTo st (disc (4 * c.cost) 0) (disc (4 * c.cost) s) := by
    intro δ hδ
    rw [disc_prod]
    refine ⟨mem_disc_self, ?_⟩
    rw [disc_prod]
    refine ⟨mem_disc_self, mem_disc.mpr ?_⟩
    simpa [s, st] using mem_disc.mp hδ
  let trip δ := Warp.unbendAt (e.warp z.b) (st δ)
  have tripHol : Hol trip (disc (4 * c.cost) 0) :=
    (warp.unbend.hol s).comp
      ((Hol.const _).pair ((Hol.const _).pair ((Hol.const _).add .id)))
      (st0.mono_right (disc_anti (by linarith only [h, q.nonneg])))
  have mid : r ≤ c.cost + fee := by linarith only [h, q.fee]
  have trip0 :
      Set.MapsTo trip (disc (4 * c.cost) 0) (disc (c.cost + fee) (z.v, z.center)) :=
    (warp.maps_unbend (q.nonneg.trans mid) s).comp
      (st0.mono_right (disc_anti (by linarith only [h, l, q.nonneg])))
  refine ⟨((chart.embark.hol _).comp tripHol (trip0.mono_right (disc_anti mid))).snd, ?_⟩
  rw [z.start]
  intro δ hδ
  have edge := chart.maps_embark h z.visible (trip0 hδ)
  rw [disc_prod] at edge
  exact edge.2

end WindowAt

/-! ## Sector pulse argument -/

open Hull

variable [LinearOrder α] [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
variable [FourierTheory] [IntegrationTheory] [GenericTheory]
variable [ArcTheory] [ElemTheory] [ChartTheory] [HullTheory]
variable [ChirpPair.CloudTheory] [PulseTheory]

variable {u : Stop m ι} {η : K} {V : FieldSpace β ι ρ}
variable {y : Sheet β ι ρ}

namespace Strike
variable (r : c.Strike u η V)

abbrev anchor := (score r.key).anchor

def rotor : Pulse.Action ι :=
  if soft r.key then u.mask r.anchor else .carrier _

theorem good (hy : r.line y) : Good y := r.pale.crew.good hy.1
theorem coat (hy : r.line y) : c.Coat u η y := r.pale.coat hy.1
theorem loop (hy : r.line y) : u.Loop y := (r.coat hy).loop

theorem rotate (bw : e.band ≤ c.band) : Rotate r.rotor e.band r.line := by
  unfold rotor
  split
  case isFalse => exact rotate_carrier r.pale_line.crew.toStable
  rename_i h
  have b {f} (hf : r.line f) : u.Blank r.anchor f :=
    hf.2.blank (r.good hf) (r.loop hf) (by rw [show (score r.key).pegs = ∅ from h]; simp)
  have panel := r.pale_line.panel r.anchor
  exact ⟨fun hf => panel.mask .gen hf (b hf), fun hf w supp d =>
    panel.mask (.conv ⟨w.lifts, fun x => (w.hol x).mono (disc_anti bw)⟩ supp d) hf (b hf)⟩

theorem maskMean (hy : r.line y) (h : soft r.key) :
    u.maskMean r.anchor y = 0 := by
  apply u.ext_coeff (u.good_maskMean (r.good hy) _) (u.loop_maskMean (r.loop hy) _)
    stable_good.zero (fun _ _ _ _ _ => rfl)
  intro j hj
  rw [u.coeff_maskMean (r.good hy) (r.loop hy) _ hj, u.coeff_zero]
  split
  case isFalse => rfl
  rename_i eq
  by_contra n
  have l := hy.2.like hj n
  have np : r.anchor ∉ (score j).pegs := by
    rw [l.pegs, show (score r.key).pegs = ∅ from h]
    simp
  exact (row_iff np).mp ((l.play _).trans r.has.anchor) eq

theorem signal (hy : r.line y) : Pulse.Signal r.rotor y := by
  unfold rotor
  split
  case isFalse => exact signal_carrier _
  rename_i h
  constructor
  · intro b z t w hw
    dsimp only
    rw [u.mask_act, add_smul, ← u.turn_turn,
      (u.loop_iff _).mp (r.loop hy) (w • Octave.key r.anchor .mask) ?_, u.mask_act]
    refine cartInt_pi.mpr fun i => ?_
    simp only [Pi.smul_apply, Octave.key, Pi.single_apply, smul_eq_mul]
    split
    · rwa [mul_one]
    · rw [mul_zero]; exact .zero
  · intro b z
    simp only [Stop.mask_act]
    exact congrFun (congrFun (r.maskMean hy h) b) z

theorem action (hy : r.line y) (t : K) :
    let w := r.rotor.act t y
    Good w ∧ u.Loop w ∧ ∀ j, CartInt j →
      u.coeff w j = KC.wave (freq r.key j * t) • u.coeff y j := by
  dsimp only
  unfold rotor freq
  split
  · rw [u.mask_act]
    refine ⟨u.good_turn (r.good hy) _, (r.loop hy).turn _, fun j hj => ?_⟩
    rw [u.coeff_turn (r.good hy) (r.loop hy) _ hj, waveZ,
      pairZ_smul_right, Stop.pairZ_key, pin_mask (k := j), mul_comm t]
  · have a : (Action.carrier ι).act t y = KC.wave t • y := by
      funext b z; rw [Action.act_carrier]; rfl
    rw [a]
    have mem := r.pale_line.crew.smul (KC.wave t) hy
    exact ⟨r.good mem, r.loop mem, fun j _ => by rw [Stop.coeff_smul, one_mul]⟩

variable (t : c.Tuning r.key e)

/-- Demodulated analyticity, mode by mode. -/
theorem mode (hy : r.line y) (z : WindowAt e n)
    (hx : z.x ∈ c.face r.key) (θ : Clocks ι) (hj : CartInt j) :
    Hol (fun δ => u.coeff (r.rotor.act (-(t.speed (z.sight hx) * δ)) y) j z.b
      (θ, z.v, z.path δ)) (disc t.radius 0) := by
  simp only [(r.action hy _).2.2 _ hj, Pi.smul_apply, smul_eq_mul]
  by_cases n' : u.coeff y j = 0
  · simp only [n', Pi.zero_apply, mul_zero]
    exact .const _
  have a := r.active hy j hj n'
  have l := hy.2.like hj n'
  have hx' : z.x ∈ c.face j := by
    rw [l.face c (((r.coat hy).modes j hj n').1.trans r.wh.symm)]
    exact hx
  have center : z.path 0 ∈ c.face j := z.start.symm ▸ hx'
  obtain ⟨h, w⟩ := z.trajectory t.mate
  have phase := t.modulate (z.sight hx) a l hx' h w z.start (z.speed t.mate)
  have width := ((r.coat hy).width j a _ center z.b θ z.v).comp h w
  refine (phase.mul (width.mono (disc_anti t.room))).congr (fun δ hδ => ?_)
  have here := r.framed.whole a center (w (disc_anti t.room hδ))
  dsimp only
  rw [mul_assoc, ← mul_assoc (c.tone ..), r.framed.unit a here, one_mul]

/-- The microscopic test. -/
theorem beat (hy : r.line y) (z : WindowAt e n)
    (θ : Clocks ι) (q : K) (eq : ∀ hx, q = t.speed (z.sight hx)) :
    Beat t.radius t.fast q
      (fun δ => r.rotor.act (-(q * δ)) y z.b (θ, z.v, z.path δ)) := by
  by_cases hx : z.x ∈ c.face r.key
  · rw [eq hx]
    refine .inl ⟨(t.speed_price _).low, fun g h w => ?_⟩
    let op b := r.rotor.act (-(t.speed (z.sight hx) * g b)) y
    let f b := u.line (op b) z.b (θ, z.v, z.path (g b))
    have hol : ∀ ξ, Arc (fun b => f b ξ) :=
      (arc_iff_fourierCoeffZ
        (fun _ _ => u.lifts_line (r.action hy _).1 _ _)
        (fun _ _ => (r.action hy _).2.1 _ _)).mpr
          (fun j hj => r.mode t hy z hx θ hj h w)
    refine (hol (u.dialAt θ)).congr (fun b _ => ?_)
    exact u.line_dialAt (op b) _ _
  right
  intro δ hδ
  dsimp only
  unfold Action.act
  apply mul_eq_zero_of_right
  by_contra n'
  have here : z.path δ ∈ c.face r.key := r.face hy n'
  have close := (z.trajectory t.mate).2 (disc_anti t.room hδ)
  rw [z.start] at close
  exact hx (r.framed.whole r.has here (by rw [disc_eq close]; exact mem_disc_self))

theorem probe (p : β → (ρ → K) × K4 → K)
    (eq : ∀ s : c.Sight r.key e n, p s.b (s.v, s.x) = t.speed s)
    {ζ : K → KC} (h : UniformZ e.band ζ)
    (supp : ∀ x, ζ x ≠ 0 → x ∈ Set.Icc (1/2) 2)
    {d} (hd : d ≠ 0) (hy : r.line y) :
    r.line (fun b z =>
      flare n ((e.chart b z.2.1).pad z.2.2) * ζ (p b z.2 / d) * y b z) := by
  obtain ⟨_, _, I⟩ := t.mate.installed
  obtain ⟨_, _, _, q, _⟩ := t.mate.quality
  let mult : Ground β ρ :=
    fun b z => flare n ((e.chart b z.1).pad z.2) * ζ (p b z / d)
  refine approx_mul r.pale_line.crew hy mult (fun cost => ?_)
  obtain ⟨g, hg, eg⟩ := t.approx n h supp hd cost
  refine ⟨_, r.framed.basis.mul (I.pad n) hg, ?_⟩
  rintro b ⟨θ, v, x⟩ nz
  dsimp only [Pi.mul_apply, mult]
  rw [← mul_sub]
  by_cases l : flare n ((e.chart b v).pad x) = 0
  · rw [l, zero_mul]; exact .zero
  obtain ⟨a, lit, rfl⟩ := pos_sight ((q.chart _).legal _) l
  let s : c.Sight r.key e n := ⟨b, v, a, lit, r.face hy nz⟩
  have e' := eg s
  rw [← eq] at e'
  exact zero_add cost ▸ (flare_price _ _).mul e'

theorem micro (hy : r.line y) : Micro r.rotor t.radius t.fast e r.line y := by
  intro n
  obtain ⟨p, hp, eq⟩ := t.lift_speed (n+1)
  obtain ⟨_, _, _, q, h, _⟩ := t.mate.quality
  refine ⟨fun b z => p b z.2, ?_⟩
  exact {
    lifts b := LiftsOn.id.snd.post (hp b)
    invariant _ _ _ := rfl
    probe hz supp hd _ hx := r.probe t p eq hz supp hd hx
    test b v l :=
      .inr ⟨cheap q
        (by linarith only [q.nonneg, h, t.room])
        (by linarith only [q.nonneg, h, t.room, t.low, t.framed.lag_low]) b v l,
        fun w lit θ =>
          let z : WindowAt e (n+1) := ⟨b, v, l, w, lit⟩
          r.beat t hy z θ _ (fun hx => eq (z.sight hx))⟩ }

theorem transmit (m' : c.Mate e) (hy : r.line y) {op} (hop : op ∈ e.edges) :
    c.On u V (op y) := by
  obtain ⟨t⟩ := r.framed.tuning r.has m'
  obtain ⟨_, _, _, q, _⟩ := m'.quality
  obtain ⟨_, b, i⟩ := m'.installed
  have act := Pulse.transmit q r.framed.basis i b r.pale_line.crew hy
    (r.rotate m'.le_band) (r.signal hy) (r.micro t hy) t.gap hop
  exact ⟨act.1, r.active act⟩

theorem long [OscTheory] (m' : c.Mate e) (hy : r.line y)
    {mve : Move} (hm : mve.Legal e.band) (h : Low c.threshold mve.scale) :
    e.apply mve y = 0 := by
  obtain ⟨t⟩ := r.framed.tuning r.has m'
  obtain ⟨_, _, _, q, _⟩ := m'.quality
  obtain ⟨_, ex⟩ := exists_exact hm.scale.ne'
  exact Pulse.Proof.long q (r.good hy) (r.signal hy) (r.micro t hy)
    (by linarith only [t.gap, t.nonneg]) hm ex
    (by linarith only [ex.low_iff.mp h, t.high, t.gap])

end Strike

variable [ClockTheory] [Axis.RingTheory] [OscTheory]

theorem Pale.per_edge (v : c.Pale u η V) (f : c.Framed)
    (m' : c.Mate e) {op} (hop : op ∈ e.edges) (hy : c.On u V y)
    {W} (s : Stable W)
    (h : ∀ r : c.Strike u η V, ∀ z, r.line z → W (op z)) :
    W (op y) := by
  obtain ⟨_, _, _, q, _⟩ := m'.quality
  have t := v.crew.toStable
  exact (v.induct f hy
    (t.comap s ((q.vision.normal_edge hop).on t))
    (fun k _ a p z hz sector =>
      ⟨hz, h ⟨f, v, k, a, p⟩ z ⟨hz, sector⟩⟩)).2

theorem Pale.result (v : c.Pale u η V) (f : c.Framed) :
    c.Partial u V where
  project := v.project f
  decode := v.decode f
  pulse m' _ hop _ hy :=
    v.per_edge f m' hop hy v.on.crew.toStable
      (fun r _ hz => r.transmit m' hz hop)
  pulse_long m' _ hm h _ hy :=
    v.per_edge f m' hm.mem_edges hy stable_eq_zero
      (fun r _ hz => r.long m' hz hm h)
  buzz w := v.buzz f w

theorem Framed.ready (f : c.Framed) (u : Stop m ι) : c.Ready u where
  pale v := v.result f
  full w _ _ v := v.full f w
  dye a _ v := a.twist v

end Octave.Console
end

/-! ## Conclusion -/

public section

open ZoomCalc DSL

theorem makeTensor [FourierTheory] [IntegrationTheory] [GenericTheory]
    [ArcTheory] [ElemTheory] [ChartTheory] [HullTheory]
    [ChirpPair.CloudTheory] [ClockTheory] [Axis.RingTheory] [PulseTheory] [OscTheory] :
    Tensor where
  ready u f := f.ready u
  mixer D _ a := a.mixer D
  inserter s := s.insert (s.framed.ready _)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.makeTensor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
