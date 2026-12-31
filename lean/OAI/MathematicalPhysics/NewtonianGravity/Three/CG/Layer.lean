module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CGSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CG.Motion
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Weight
import OAI.MathematicalPhysics.NewtonianGravity.Three.GaugeBasic

/-!
# Passing through one mask

The main induction step for calibration, locality and weight
improvement. Per child transition, form the sheet for the traversal
with its two corrections. We apply the pointwise accounting proof
of `CG.Page` via `PolyHam.pt`.

All estimates are uniform over valid calls. We can test the
step against **visits**, in any finer index filter. This makes
statements like "gap for equal emissions" easy to apply when our
indices are widened.

A deck consists of a log and a frame, jointly indexed by valid calls.
Its associated port at a call is the underlying bottom-tick station
composed with this frame. On non-hatch emissions we need the deck
to run: its model tick (log drift followed by command) between ports
must be realizable up to error in the given budget.

We also prove the layer realization step, complementary to the algebraic
calibration and accuracy step `Layer.advance`. The frame change at a
child state is exactly given by the log for the traversal border.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CG
open Filter Mask Cal PolyHam
open scoped FastCore

variable {ι κ : Type} {l : Filter ι} {u : Filter κ} {D : Dim} {K : ℕ}

/-! ## Visits -/

abbrev Machine (D : Dim) (K : ℕ) (ι : Type) := ι → Mealy K (Cmd D.d)

structure Visit (P : Machine D K ι) (v : View l u) where
  state : κ → State
  valid : ∀ᶠ j in u, (P (v.map j)).Valid (state j)

/-- Choose a call. -/
def Visit.call {P : Machine D K ι} {v : View l u} (x : Visit P v) (j : κ) :=
  (v.map j, x.state j)

def allCalls (l : Filter ι) (P : Machine D K ι) : View l (calls l P) := ⟨Prod.fst, calls_fst⟩

namespace Visit

def all (l : Filter ι) (P : Machine D K ι) : Visit P (allCalls l P) :=
  ⟨Prod.snd, calls_valid⟩

variable {P : Machine D K ι} {v : View l u} (x : Visit P v)

theorem tend : Tendsto x.call u (calls l P) := tendsto_calls.mpr ⟨v.tend, x.valid⟩

def emit (j : κ) := (P (v.map j)).emit (x.state j)

def blank : Prop := ∀ᶠ j in u, x.emit j = .blank

def log (H : NHam D (calls l P)) := H.reidx x.tend

theorem read (H : NHam D (calls l P)) :
    Realizes (x.log H) (fun j y => pt (x.call j) y H) :=
  pt_reidx _ _

/-- Next call as an index (doesn't need validity). -/
def next (j : κ) : ι × State := nextCall P (x.call j)

end Visit

private theorem pass_calls {P : Machine D K ι}
    {R : (ι × State) × D.NB → Prop}
    (h : ∀ᶠ z in here D (calls l P), R z) :
    ∀ᶠ z in here D l, ∀ s, (P z.1).Valid s → R ((z.1, s), z.2) := by
  refine ADom.eventually_local.mpr fun x hx => ?_
  obtain ⟨_, ha, _, hb, hab⟩ :=
    eventually_prod_iff.mp (ADom.eventually_local.mp h x hx)
  exact eventually_prod_iff.mpr ⟨_, eventually_calls.mp ha, _, hb,
    fun hi _ hy s hs => hab (hi s hs) hy⟩

/-- Main grade for a joint log over machine calls, besides locality.
Here `m` is count per call, `d` a degree bound, `p` discrepancy exponent. -/
structure Grade {P : Machine D K ι}
    (M : Model D l) (m : ι → ℕ) (d : ℕ) (p : ℝ) (H : NHam D (calls l P)) : Prop where
  pos : ∀ᶠ i in l, 0 < m i
  few : Few M m
  deg : Degree d H
  beat {κ : Type} {u : Filter κ} {v : View l u} (x : Visit P v) :
    Beat (M.reindex v.tend) (m ∘ v.map) x.blank (x.log H)
  gap {κ : Type} {u : Filter κ} {v : View l u} {x y : Visit P v}
    (e : x.emit =ᶠ[u] y.emit) :
    (M.reindex v.tend).Weight p (x.log H - y.log H)

variable {P Q : Machine D K ι} {v : View l u}
  {m : ι → ℕ} {d : ℕ} {p : ℝ}

theorem Grade.raw {M : Model D l} {H : NHam D (calls l P)}
    (h : Grade M m d p H) (x : Visit P v) :
    (M.reindex v.tend).Weight (-0.0009) (x.log H) :=
  (h.beat x).weight (h.few.reindex _)

theorem Grade.unit {M : Model D l} {H : NHam D (calls l P)}
    (ht : (M.calls P).Tick 1 H) (hm : (M.calls P).Mark 1 H) (hd : Degree d H) :
    Grade M (fun _ => 1) d 0 H where
  pos := Eventually.of_forall fun _ => Nat.zero_lt_one
  few := .const ..
  deg := hd
  beat x := .unit (ht.reidx x.tend) (hm.reidx x.tend)
  gap := by
    intro κ u v x y _
    have hx : (M.reindex v.tend).Weight (-0.001) (x.log H) := ht.weight.reidx x.tend
    exact (hx.sub (ht.weight.reidx y.tend)).mono (by norm_num)

/-! ## Layer indices -/

/-- One layer transition: a parent log with a bridge to its child. -/
structure Layer (l : Filter ι) (P Q : Machine D K ι) where
  k : Kit D l
  b : ι → Bridge
  privacy : ℕ
  dep : ℕ
  ok : ∀ᶠ i in l, (b i).OK symbols (P i) (Q i) privacy dep
  child : ∀ᶠ i in l, (Q i).OK dep
  few : Few k.M (fun i => (b i).len)
  H : NHam D (calls l P)

namespace Layer
variable (a : Layer l P Q)

/-- Everywhere-positive traversal length. -/
def len (i : ι) : ℕ := max 1 (a.b i).len

def n (v : View l u) : Len κ where
  val j := a.len (v.map j)
  pos _ := le_max_left 1 _

theorem few_n (v : View l u) : Few (a.k.pull v).M (a.n v).val :=
  (a.few.reindex v.tend).mono ((v.tend.eventually a.ok).mono fun _ h =>
    max_le h.pos le_rfl)

structure At (i : ι) : Prop where
  ok : (a.b i).OK symbols (P i) (Q i) a.privacy a.dep
  child : (Q i).OK a.dep

theorem at_root : ∀ᶠ i in l, a.At i :=
  (a.ok.and a.child).mono fun _ h => ⟨h.1, h.2⟩

theorem At.len {a} {i} (h : (a : Layer l P Q).At i) : a.len i = (a.b i).len :=
  max_eq_right h.ok.pos

structure Data (x : Visit Q v) (j : κ) : Prop extends a.At (v.map j) where
  valid : (Q (v.map j)).Valid (x.state j)

theorem data (x : Visit Q v) : ∀ᶠ j in u, a.Data x j :=
  ((v.tend.eventually a.at_root).and x.valid).mono fun _ h => ⟨h.1, h.2⟩

def next (x : Visit Q v) : Visit Q v where
  state j := (Q (v.map j)).step (x.state j)
  valid := (a.data x).mono fun _ h => h.child.step h.valid

def first (x : Visit Q v) : Visit P v where
  state j := (a.b (v.map j)).snap 0 (x.state j)
  valid := (a.data x).mono fun _ h => h.ok.valid 0 (Nat.zero_le _) _ h.valid

abbrev Index (v : View l u) := Col (a.n v).val
abbrev wide (v : View l u) := cols u (a.n v).val
abbrev wideView (v : View l u) := v.wide (a.n v).val

def time (z : a.Index v) : ℕ := z.2.rev

structure Slot (x : Visit Q v) (z : a.Index v) : Prop extends a.Data x z.1 where
  lt : a.time z < (a.b (v.map z.1)).len

theorem slot (x : Visit Q v) : ∀ᶠ z in a.wide v, a.Slot x z :=
  eventually_widen.mpr ((a.data x).mono fun _ h i =>
    ⟨h, i.rev.isLt.trans_eq h.len⟩)

def snap (x : Visit Q v) : Visit P (a.wideView v) where
  state z := (a.b (v.map z.1)).snap (a.time z) (x.state z.1)
  valid := (a.slot x).mono fun _ h => h.ok.valid _ h.lt.le _ h.valid

def charge (x : Visit Q v) : Visit P (a.wideView v) where
  state z := (a.b (v.map z.1)).charge (a.time z) (x.state z.1)
  valid := (a.slot x).mono fun _ h => h.ok.charge_valid _ h.lt _ h.valid

def across (z : a.Index v) := (a.b (v.map z.1)).across (a.time z)

/-- Transporting command for a traversal entry. -/
def side (x : Visit Q v) (z : a.Index v) :=
  gate (x.emit z.1) ((a.b (v.map z.1)).flip (a.time z))

/-- Transporting command for a charge. -/
def paid (x : Visit Q v) (z : a.Index v) :=
  gate (x.emit z.1) ((a.b (v.map z.1)).paid (a.time z))

def jump (z : a.Index v) (c : Cmd D.d) :=
  symbols.jump c ((a.b (v.map z.1)).flip (a.time z))
    ((a.b (v.map z.1)).flip (a.time z + 1))

namespace Slot
variable {a} {x : Visit Q v} {z : a.Index v}

theorem snap (h : a.Slot x z) : (a.snap x).emit z = a.jump z (x.emit z.1) :=
  h.ok.jump _ h.lt _ h.valid

theorem charge (h : a.Slot x z) : (a.charge x).emit z = a.jump z (x.emit z.1) := by
  rw [← h.snap]
  let i := v.map z.1
  change (P i).emit _ = (P i).emit ((a.b (v.map z.1)).snap (a.time z) (x.state z.1))
  rw [h.ok.charge_eq _ h.lt _ h.valid]
  split
  · rename_i ha
    exact (h.ok.across_blank _ h.lt ha _ h.valid).trans
      (h.ok.across_blank _ h.lt ha _ (h.child.step h.valid)).symm
  · rfl

end Slot

theorem charge_blank {x : Visit Q v} (h : x.blank) : (a.charge x).blank :=
  ((a.slot x).and (tendsto_widen_fst.eventually h)).mono fun _ h =>
    h.1.charge.trans ((congrArg _ h.2).trans (jump_blank ..))

theorem paid_blank {x : Visit Q v} (h : x.blank) :
    ∀ᶠ z in a.wide v, a.paid x z = .blank :=
  (tendsto_widen_fst.eventually h).mono fun _ hj => by rw [paid, hj, gate_blank]

section
variable {x y : Visit Q v}

theorem snap_eq (e : x.emit =ᶠ[u] y.emit) :
    (a.snap x).emit =ᶠ[a.wide v] (a.snap y).emit := by
  filter_upwards [a.slot x, a.slot y, tendsto_widen_fst.eventually e] with z hx hy hz
  rw [hx.snap, hy.snap, hz]

theorem charge_eq (e : x.emit =ᶠ[u] y.emit) :
    (a.charge x).emit =ᶠ[a.wide v] (a.charge y).emit := by
  filter_upwards [a.slot x, a.slot y, tendsto_widen_fst.eventually e] with z hx hy hz
  rw [hx.charge, hy.charge, hz]

theorem side_eq (e : x.emit =ᶠ[u] y.emit) :
    a.side x =ᶠ[a.wide v] a.side y :=
  (tendsto_widen_fst.eventually e).mono fun _ hj => by rw [side, side, hj]

end

/-! ## Layer logs -/

/-- Boundary part of a sum. -/
def border (r : Visit P (a.wideView v)) : NHam D u :=
  collect (mask a.across (r.log a.H))

/-- Log used in the frame correction. -/
def enter (x : Visit Q v) := a.border (a.charge x)

def leave (x : Visit Q v) := a.border (a.snap x)

/-- Start with the entrance frame correction, follow the traversal
(snaps), end by undoing the exit correction. All entries use the
transport corresponding to the running nominal prefix. -/
def sheet (x : Visit Q v) : Sheet D u (a.n v) where
  pre := a.enter x
  post := (a.k.pull v).turn x.emit (-(a.leave x))
  mid := (a.k.pull (a.wideView v)).turn (a.side x) ((a.snap x).log a.H)

/-- Charged entries. -/
def paidLog (x : Visit Q v) : NHam D (a.wide v) :=
  (a.k.pull (a.wideView v)).turn (a.paid x) ((a.charge x).log a.H)

def fuse (x : Visit Q v) := (a.sheet x).fuse (a.k.pull v)

/-- Log over all child calls. -/
def output := a.fuse (.all l Q)

/-! ## Point algebra -/

def scene (i : ι) (z : D.NB) : Scene D.d (PointLog D z) where
  n := a.len i
  b := a.b i
  emit := (Q i).emit
  log s := pt (i, s) z a.H
  turn := a.k.angle i z

theorem At.scene {a : Layer l P Q} {i} (h : a.At i) (z : D.NB) :
    (a.scene i z).Good (P i) (Q i) a.privacy a.dep where
  len := h.len
  emit := rfl
  ok := h.ok
  blank := a.k.angle_blank i z

theorem realizes_enter (x : Visit Q v) :
    Realizes (a.enter x) (fun j z => (a.scene (v.map j) z).enter (x.state j)) :=
  (((a.charge x).read a.H).mask a.across).collect

private theorem realizes_leave (x : Visit Q v) :
    Realizes (a.leave x) (fun j z => (a.scene (v.map j) z).leave (x.state j)) :=
  (((a.snap x).read a.H).mask a.across).collect

theorem picture (x : Visit Q v) :
    (a.sheet x).Picture (fun j z => (a.scene (v.map j) z).page (x.state j)) where
  pre := a.realizes_enter x
  post := (a.realizes_leave x).neg.turn a.k v x.emit
  mid := ((a.snap x).read a.H).turn a.k (a.wideView v) (a.side x)

private theorem realizes_paid (x : Visit Q v) :
    Realizes (a.paidLog x)
      (fun j z => (a.scene (v.map j.1) z).charge (x.state j.1) j.2) :=
  ((a.charge x).read a.H).turn a.k (a.wideView v) (a.paid x)

/-- The across-boundary population for snapped traversal steps
coincides with those charged to the next state. Thus we can use one
correction per boundary, with a sign for entrance/exit. -/
theorem leave_eq (x : Visit Q v) : a.leave x = a.enter (a.next x) :=
  (a.realizes_leave x).eq (a.realizes_enter (a.next x)) <|
    (ADom.tendsto_local_fst.eventually (a.data x)).mono fun z h =>
      (h.scene z.2).leave h.valid

theorem linear_paid (x : Visit Q v) : (a.sheet x).linear = collect (a.paidLog x) :=
  (a.picture x).linear.eq (a.realizes_paid x).collect <|
    (ADom.tendsto_local_fst.eventually (a.data x)).mono fun z h =>
      (h.scene z.2).linear h.valid

theorem linear_eq (hl : Local P a.privacy a.H) {x y : Visit Q v}
    (e : x.emit =ᶠ[u] y.emit) :
    (a.sheet x).linear = (a.sheet y).linear := by
  refine (a.picture x).linear.eq (a.picture y).linear ?_
  filter_upwards [(ADom.tendsto_local_reindex v.tend).eventually hl,
    ADom.tendsto_local_fst.eventually (((a.data x).and (a.data y)).and e)] with z hs h
  exact (h.1.1.scene z.2).linear_eq hs h.1.1.valid h.1.2.valid h.2

theorem log_enter (x : Visit Q v) : x.log (a.enter (.all l Q)) = a.enter x :=
  ((a.realizes_enter _).reidx x.tend).ext (a.realizes_enter x)

theorem log_output (x : Visit Q v) : x.log a.output = a.fuse x :=
  (((a.picture (.all l Q)).fuse a.k _).reidx x.tend).ext
    ((a.picture x).fuse a.k v)

/-- Propagation of exact locality with a larger support allowance. -/
theorem local_step {w w'} (hl : Local P w a.H)
    (hw : a.k.trunc * (a.dep + bridgeSpread a.dep w) ≤ w') :
    Local Q w' a.output := by
  filter_upwards [ADom.tendsto_local_fst.eventually a.at_root, hl,
    pass_calls ((a.picture (.all l Q)).fuse a.k (allCalls l Q))] with z h hs hfull
  let := (a.k.M.tensor.pt z.1 z.2).poisson
  have hlocal := (h.scene z.2).bch_local h.child hs a.k.trunc
  exact fun ptr hp =>
    ((hlocal ptr hp).mono hw).congr fun _ hx => (hfull _ ⟨hp, hx⟩).symm

/-! ## Degrees and weights -/

theorem degree_border (hd : Degree d a.H) (r : Visit P (a.wideView v)) :
    Degree d (a.border r) :=
  ((hd.reidx r.tend).scale _).collect

theorem degree_fuse (hd : Degree d a.H) (x : Visit Q v) :
    Degree (a.k.trunc * (a.k.depth * 3 + d)) (a.fuse x) := by
  refine Sheet.degree (s := a.sheet x) ?_ ?_ ?_ (a.k.pull v)
  · exact (a.degree_border hd (a.charge x)).mono (Nat.le_add_left _ _)
  · exact (a.degree_border hd (a.snap x)).neg.turn (a.k.pull v) x.emit
  · exact (hd.reidx (a.snap x).tend).turn (a.k.pull (a.wideView v)) (a.side x)

section
variable (g : Grade a.k.M m d p a.H)
include g

theorem weight_border (r : Visit P (a.wideView v)) :
    (a.k.pull v).M.Weight (-0.0008) (a.border r) :=
  ((a.few_n v).collect (weight_mask (g.raw r) a.across)).mono (by norm_num)

theorem small (x : Visit Q v) :
    (a.sheet x).Small (a.k.pull v).M where
  pre := a.weight_border g (a.charge x)
  post := (a.k.pull v).weight_turn (a.weight_border g (a.snap x)).neg x.emit
  mid := (a.k.pull (a.wideView v)).weight_turn
    ((g.raw (a.snap x)).mono (by norm_num)) (a.side x)

/-- Boundary contributions vary little, by the gap hypothesis. -/
private theorem gap_border {r s : Visit P (a.wideView v)}
    (e : r.emit =ᶠ[a.wide v] s.emit) :
    (a.k.pull v).M.Weight (p + 0.00001) (a.border r - a.border s) := by
  rw [border, border, collect, collect, ← aggregate_sub, mask, mask, ← scale_sub]
  exact (a.few_n v).collect (weight_mask (g.gap e) a.across)

private theorem gap_sheet {x y : Visit Q v} (e : x.emit =ᶠ[u] y.emit) :
    ((a.sheet x).minus (a.sheet y)).Bound (a.k.pull v).M (p + 0.00001) where
  pre := a.gap_border g (a.charge_eq e)
  post := by
    simp only [Sheet.minus, sheet]
    rw [(a.k.pull v).turn_congr e, ← map_sub, neg_sub_neg]
    exact (a.k.pull v).weight_turn (a.gap_border g (a.snap_eq e).symm) y.emit
  mid := by
    simp only [Sheet.minus, sheet]
    rw [(a.k.pull _).turn_congr (a.side_eq e), ← map_sub]
    exact (a.k.pull (a.wideView v)).weight_turn ((g.gap (a.snap_eq e)).mono
      (le_add_of_nonneg_right (by norm_num))) (a.side y)

/-- Tick calibration passes through the charged population by averaging. -/
theorem beat (x : Visit Q v) :
    Beat (a.k.pull v).M ((a.n v).val * (m ∘ v.map)) x.blank (a.fuse x) := by
  refine Sheet.Small.beat (k := a.k.pull v) (a.small g x) (a.few_n v) ?_
  rw [a.linear_paid x]
  refine Beat.collect (Eventually.of_forall (a.n v).pos) (v.tend.eventually g.pos) ?_
  exact Beat.turn (k := a.k.pull (a.wideView v))
    ((g.beat (a.charge x)).mono (fun h => a.charge_blank h)) (a.paid x)
    (fun h => a.paid_blank h)

/-- Main stage: keep calibration and improve the weight of
same-emission discrepancies. -/
theorem advance {q} {m' : ι → ℕ}
    (hl : Local P a.privacy a.H)
    (he : ∀ᶠ i in l, m' i = a.len i * m i)
    (hf : Few a.k.M m') (hq : p + 0.00001 - 0.0007 ≤ q) :
    Grade a.k.M m' (a.k.trunc * (a.k.depth * 3 + d)) q a.output where
  pos := (he.and g.pos).mono fun _ h => h.1.symm ▸ Nat.mul_pos (le_max_left 1 _) h.2
  few := hf
  deg := a.degree_fuse g.deg (.all l Q)
  beat := by
    intro κ u v x
    rw [a.log_output]
    exact (a.beat g x).congr ((v.tend.eventually he).mono fun _ h => h.symm)
  gap := by
    intro κ u v x y e
    rw [a.log_output, a.log_output]
    exact (Sheet.Small.gap (k := a.k.pull v) (a.small g x) (a.small g y) (a.few_n v)
      (a.gap_sheet g e) (a.linear_eq hl e)).mono hq

end
end Layer

theorem Local.mono {w w' : ℕ} {H : NHam D (calls l P)}
    (hl : Local P w H) (h : w ≤ w') : Local P w' H :=
  Eventually.mono hl fun _ hs ptr hp => (hs ptr hp).mono h

end OAI.MathematicalPhysics.NewtonianGravity.Three.CG

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CG
open Filter Mask Cal Mech
open scoped FastCore

variable {ι κ : Type} {l : Filter ι} {u : Filter κ} {D : Dim} {K : ℕ}

/-! ## Decks -/

structure Deck (l : Filter ι) (P : Machine D K ι) where
  H : NHam D (calls l P)
  F : Frame D (calls l P)

/-- Use ports in frame F. -/
def framed (base : Ports D ι) (F : Frame D l) : Ports D ι :=
  fun i => base i ∘ F.val.rep i

theorem framed_link (base : Ports D ι) (F : Frame D l) {ρ : κ → ι} (t : Tendsto ρ u l) :
    Link (framed base F ∘ ρ) (base ∘ ρ) (pullFrame t F) :=
  (LMap.Rep.reidx t F.val.rep_ok).rep_eq.mono fun _ e => congrArg _ e.symm

private theorem framed_one (base : Ports D ι) {ρ : κ → ι} (t : Tendsto ρ u l) :
    PortEq u (base ∘ ρ) (framed base (1 : Frame D l) ∘ ρ) :=
  ((ADom.tendsto_local_reindex t).eventually
    (LMap.one_rep (l := l) (S := D.phaseDom)).rep_eq).mono fun _ e =>
      congrArg _ e.symm

variable {P Q : Machine D K ι}

/-- The tick runs in deck frames, when not at the hatch. -/
structure Rides (M : Model D l) (η q c : ι → ℝ) (p : ℝ)
    (base : Ports D (ι × State)) (m : ι → ℕ)
    (H : NHam D (calls l P)) (F : Frame D (calls l P)) : Prop where
  gauge : (M.calls P).Gauge F
  reach {κ : Type} {u : Filter κ} {v : View l u} (x : Visit P v)
    (nh : ∀ᶠ j in u, x.emit j ≠ .hatch) :
    Reach (M.reindex v.tend) (q ∘ v.map) (c ∘ v.map) p (m ∘ v.map)
      (framed base F ∘ x.call) (framed base F ∘ x.next)
      (act (M.reindex v.tend) (η ∘ v.map) x.emit (x.log H))

/-! ## Bottom -/

/-- Realizations at bottom include hatch, if we use the special
departure port there. -/
structure Ground (M : Model D l) (η q : ι → ℝ) (p : ℝ)
    (b : Bottom D l P) : Prop where
  nonneg : ∀ᶠ i in l, 0 ≤ b.cost i
  light : Light (M.calls P) b.H
  pass {κ : Type} {u : Filter κ} {v : View l u} (x : Visit P v) :
    Reach (M.reindex v.tend) (q ∘ v.map) (b.cost ∘ v.map) p (fun _ => 1)
      (b.src ∘ x.call) (b.arrived ∘ x.next)
      (act (M.reindex v.tend) (η ∘ v.map) x.emit (x.log b.H))
  glue : ∀ᶠ z in herePhase D (calls l P),
    emits P z.1 ≠ Cmd.hatch → b.src z.1 z.2 = b.arrived z.1 z.2

variable {M : Model D l} {η q c : ι → ℝ} {p : ℝ}

theorem Ground.of_good {C : NC.Ctx ι} {k : Knobs}
    {M : Model D C.l} {b : Bottom D C.l P} (h : b.Good C k M)
    (hb : (k.eta ∘ C.n) =O[C.l] (1 : ι → ℝ))
    (he : (fun i => scaleL (C.n i) ^ (-k.tick)) =O[C.l] M.w p) :
    Ground M (k.eta ∘ C.n) (k.qPhys ∘ C.n) p b := by
  have hl : Light (M.calls P) b.H := h.tick.weight.mono (by norm_num [CG.light])
  refine ⟨h.nonneg, hl, ?_, h.glue⟩
  have hr : Reach (M.calls P) ((k.qPhys ∘ C.n) ∘ Prod.fst) (b.cost ∘ Prod.fst) p
      (fun _ => 1) b.src (b.arrived ∘ nextCall P)
      (act (M.calls P) ((k.eta ∘ C.n) ∘ Prod.fst) (emits P) b.H) := by
    refine ⟨Eventually.of_forall fun _ => Nat.zero_lt_one, ?_⟩
    rw [bill_one, bill_one]
    exact h.shadows.mono (he.comp_tendsto calls_fst)
  intro κ u v x
  have h' := hr.reindex x.tend
  rw [hl.reidx_act (hb.comp_tendsto calls_fst)] at h'
  exact h'

def bottom (b : Bottom D l P) : Deck l P := ⟨b.H, 1⟩

theorem Ground.rides {b : Bottom D l P}
    (h : Ground M η q p b) {dep} (ho : ∀ᶠ i in l, (P i).OK dep) :
    Rides M η q b.cost p b.arrived (fun _ => 1) (bottom b).H (bottom b).F where
  gauge := .one
  reach := by
    intro κ u v x nh
    have t : Tendsto x.next u (calls l P) :=
      tendsto_calls.mpr ⟨v.tend, ((v.tend.eventually ho).and x.valid).mono
        fun _ e => e.1.step e.2⟩
    refine ((h.pass x).ports ?_ .refl).ports (framed_one _ x.tend) (framed_one _ t)
    exact (((ADom.tendsto_local_reindex x.tend).eventually h.glue).and
      (ADom.tendsto_local_fst.eventually nh)).mono fun _ e => e.1 e.2

/-! ## Layer frames -/

private theorem pull_mul {ρ : κ → ι} (t : Tendsto ρ u l) (F G : Frame D l) :
    pullFrame t (F * G) = pullFrame t F * pullFrame t G :=
  map_mul (Units.map _) F G

theorem pull_comp {α : Type} {w : Filter α} {ρ : κ → ι} {σ : α → κ}
    (t : Tendsto ρ u l) (h : Tendsto σ w u) (F : Frame D l) :
    pullFrame h (pullFrame t F) = pullFrame (t.comp h) F :=
  Units.ext (LMap.ext (AGerm.reidx_comp t h _))

namespace Layer

variable (a : Layer l P Q) {v : View l u} {m : ι → ℕ} {d : ℕ} {r : ℝ}

def station (base : Ports D (ι × State)) : Ports D (ι × State) :=
  base ∘ (a.first (.all l Q)).call

def frame (F : Frame D (calls l P)) : Frame D (calls l Q) :=
  pullFrame (a.first (.all l Q)).tend F * (a.k.M.calls Q).exp (a.enter (.all l Q))

def deck (F : Frame D (calls l P)) : Deck l Q :=
  ⟨a.output, a.frame F⟩

variable (g : Grade a.k.M m d r a.H)
  {F : Frame D (calls l P)} {base : Ports D (ι × State)}
include g

theorem gauge (h : (a.k.M.calls P).Gauge F) :
    (a.k.M.calls Q).Gauge (a.frame F) :=
  .mul (h.reindex (a.first (.all l Q)).tend)
    (Light.gauge (a.weight_border g (a.charge (.all l Q))))

private theorem frame_formula (x : Visit Q v) (F : Frame D (calls l P)) :
    pullFrame x.tend (a.frame F) =
      pullFrame (a.first x).tend F * (a.k.pull v).M.exp (a.enter x) := by
  have hl : Light (a.k.M.calls Q) (a.enter (.all l Q)) :=
    a.weight_border g (a.charge (.all l Q))
  rw [frame, pull_mul, pull_comp]
  exact congrArg₂ (· * ·) rfl ((Units.ext (hl.reidx_drift x.tend)).trans
    (congrArg (a.k.pull v).M.exp (a.log_enter x)))

/-- In old deck coordinates the new deck port applies the correction. -/
private theorem link_enter (x : Visit Q v) :
    Link (framed (a.station base) (a.frame F) ∘ x.call)
      (framed base F ∘ (a.first x).call)
      ((a.k.pull v).M.exp (a.enter x)) := by
  have h := (framed_link (a.station base) (a.frame F) x.tend).trans
    (framed_link base F (a.first x).tend).inv
  rw [a.frame_formula g, inv_mul_cancel_left] at h
  exact h

private theorem leave_light (x : Visit Q v) :
    Light (a.k.pull v).M (a.leave x) :=
  a.weight_border g (a.snap x)

private theorem link_leave (x : Visit Q v) :
    Link (framed base F ∘ (a.first (a.next x)).call)
      (framed (a.station base) (a.frame F) ∘ x.next)
      ((a.k.pull v).M.exp (-(a.leave x))) := by
  rw [(a.leave_light g x).exp_neg, a.leave_eq]
  exact (a.link_enter g (a.next x)).inv

/-! ## Run a traversal -/

variable (hr : Rides a.k.M a.k.η q c p base m a.H F)

omit g in
private def path (base : Ports D (ι × State)) (F : Frame D (calls l P))
    (x : Visit Q v) (j : κ) (t : ℕ) :=
  framed base F (v.map j, (a.b (v.map j)).snap t (x.state j))

omit g in
private theorem path_last (x : Visit Q v) :
    (fun j => a.path base F x j ((a.n v).val j)) =ᶠ[u]
      framed base F ∘ (a.first (a.next x)).call := by
  refine (a.data x).mono fun j h => ?_
  have e := h.ok.stop _ h.valid
  rw [← h.len] at e
  exact congrArg (fun s => framed base F (v.map j, s)) e

include hr

omit g in
private theorem across_path (x : Visit Q v) (nh : ∀ᶠ j in u, x.emit j ≠ .hatch) :
    Across (w := (a.n v).val) (a.k.pull v).M (q ∘ v.map) (c ∘ v.map)
      p (m ∘ v.map) (a.path base F x)
      (act (a.k.pull (a.wideView v)).M (a.k.pull (a.wideView v)).η
        (fun z => a.jump z (x.emit z.1)) ((a.snap x).log a.H)) := by
  have e : (a.snap x).emit =ᶠ[a.wide v] (fun z => a.jump z (x.emit z.1)) :=
    (a.slot x).mono fun _ h => h.snap
  have ns : ∀ᶠ z in a.wide v, (a.snap x).emit z ≠ .hatch :=
    (e.and (tendsto_widen_fst.eventually nh)).mono fun _ h =>
      fun he => jump_nonhatch h.2 _ _ (h.1.symm.trans he)
  rw [← act_congr _ _ e]
  unfold Across
  refine (hr.reach _ ns).ports .refl (PortEq.eventually ?_)
  exact (a.slot x).mono fun z h =>
    congrArg (fun s => framed base F (v.map z.1, s)) (h.ok.next _ h.lt _ h.valid)

variable (B : BCH.Results) (room : a.k.Room d p)
include B room

private theorem traverse (x : Visit Q v) (nh : ∀ᶠ j in u, x.emit j ≠ .hatch) :
    Reach (a.k.pull v).M (q ∘ v.map) (c ∘ v.map) p ((a.n v).val * (m ∘ v.map))
      (framed base F ∘ (a.first x).call) (framed base F ∘ (a.first (a.next x)).call)
      (((a.k.pull v).spin x.emit).val * runFlows (a.k.pull v).M (a.sheet x).mid) := by
  have hl := (g.raw (a.snap x)).mono (q := light) (by norm_num [light])
  have he : ∀ᶠ j in u, (a.b (v.map j)).flip ((a.n v).val j) = true :=
    (a.data x).mono fun j h =>
      (congrArg _ h.len).trans h.ok.flip_stop
  have h := (a.k.pull v).traverse (w := (a.n v).val) x.emit
    (fun j => (a.b (v.map j)).flip) B room (v.tend.eventually g.pos)
    (Eventually.of_forall (a.n v).pos) (g.few.reindex v.tend) (a.few_n v)
    hl (g.deg.reidx _)
    ((a.data x).mono fun _ h => h.ok.flip_start) he (a.across_path hr x nh)
  exact h.ports .refl (.eventually (a.path_last x))

/-- Non-hatch execution passes through a layer with the updated frame. -/
theorem rides {m' : ι → ℕ} (he : ∀ᶠ i in l, m' i = a.len i * m i) :
    Rides a.k.M a.k.η q c p (a.station base) m' a.output (a.frame F) where
  gauge := a.gauge g hr.gauge
  reach := by
    intro κ u v x nh
    rw [a.log_output]
    have hs : Light (a.k.pull v).M (a.enter x) := a.weight_border g (a.charge x)
    have ht : Light (a.k.pull v).M (-(a.leave x)) := (a.leave_light g x).neg
    have h := ((a.traverse g hr B room x nh).leave ht.gauge (a.link_leave g x)).enter
      hs.gauge (a.link_enter g x)
    have en := (a.k.pull v).wrap B room (a.small g x) (a.few_n v) x.emit
      ht (a.degree_border g.deg (a.snap x)).neg rfl
    exact (h.replace en).count ((v.tend.eventually he).mono fun _ hi => hi.symm)

end Layer
end OAI.MathematicalPhysics.NewtonianGravity.Three.CG
