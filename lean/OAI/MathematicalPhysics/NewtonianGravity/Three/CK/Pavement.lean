module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Route
import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Placement
import OAI.MathematicalPhysics.NewtonianGravity.Three.JobNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.Macro.Expand
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int
import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac

/-!
# Paving (§CK)

We install each side occupying half a lane. For either direction,
in tracing order:

1. strict entry from hatch, ending in aligned frame;
2. reset;
3. exit (unalign);
4. send to terminal port, including the gateway.

At the splice between (3) and (4) we have a static seam with
exact placement. (The nominal calculation will also include
accumulated bias.)

This proves the internal contract in `Paving`.

## Tablet programs

We first program in the tablet, without expanding into paths of slots.
`Block` includes execution in the private context and indexing in the
public context. These blocks are reversible, so describe them like
the intended direction of tracing.

* `enter`: remove hatch flag and packet; align.
* `leave` (exit): undo alignment.
* `send`: drain. (This excludes the gateway, the final operation.)

Coordinates, before adding header (cf. `Clears` below):

* enter: packed (memory = 1) → home → lined (shear coeff m);
* leave: home → lined (coeff -m);
* send: home → dock.

So, e.g., if leave produces output at offset z in its lined coordinates,
that's at offset (shear with -m)(z) for beginning send (if applicable). We also track
the primitive data.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK

open Filter NC Two Final CE Macro CB

variable {D : Dim} {A : Alphabet D.d} {E : Engine A}

namespace Kit

section

abbrev Cut (D : Dim) := Priv D → State D.d
abbrev Dom (D : Dim) := Priv D → Set (Pairs D.d ℂ)

abbrev row (p : Priv D) : Row D := (p.n, p.s)

variable (t : Kit E)

abbrev work := Priv.ctx t.S t.k
abbrev fmt (p : Priv D) := CD.fmt E t.k p.n
abbrev mode := NC.Mode.rate (t.k.lo 32500)

/-- Tablet block of specified length. -/
def Block (src dst : Cut D) (dom : Dom D) (len : Job D → ℕ) : Prop :=
  ∃ plan : Job D → Plan D.d, Index .nc (Job.ctx D) plan ∧
    (∀ᶠ j in (Job.ctx D).l, (plan j).length = len j) ∧
    Exec t.mode t.work t.fmt (fun p => plan p.job) dom src dst

def home : Cut D := fun p => ⟨0, staticPlace t.k p⟩

def disp (out : Side) (p : Priv D) := t.P.disp t.k p.n (t.u (row p) out)

def packed (out : Side) (mem : ℕ) : Cut D :=
  fun p => ⟨mem, staticPlace t.k p * CC.Packet.trans (t.disp out p)⟩

def align (m : Row D → ℤ) (out : Side) (p : Priv D) :=
  shear (p.s.head.axis out) (m (row p))

def lined (m : Row D → ℤ) (out : Side) : Cut D :=
  fun p => ⟨0, staticPlace t.k p * align m out p⟩

def dock : Cut D := fun p => ⟨0, Harbor.pier t.k p⟩

abbrev square : Dom D := fun p =>
  Bridge.rect (Paving.wide t.k p.n) (Paving.wide t.k p.n)
abbrev strip : Dom D := fun p =>
  Bridge.rect (Paving.wide t.k p.n) (Harbor.cap t.k p.n)

lemma ext_job : Ext (Job.ctx D) t.work Priv.job := Priv.ext_job ..

lemma ext_row : Ext t.ctx t.work row := Priv.ext_setting ..

lemma ext_priv (rom : ℕ) : Ext t.work t.ctx (priv rom) :=
  Priv.ext_of_good rom t.tendsto t.runs_setting (Setting.good_ctx ..)

lemma large : Tendsto Priv.n t.work.l atTop := Priv.tendsto ..

end

section
variable {t : Kit E}

namespace Block

variable {src dst mid : Cut D} {dom : Dom D} {l k : Job D → ℕ}

lemma rev (h : t.Block src dst dom l) : t.Block dst src dom l := by
  obtain ⟨p, i, e, g⟩ := h
  exact ⟨_, index_undo i, e.mono fun _ he => (length_undo _).trans he, g.rev⟩

lemma trans (h : t.Block src mid dom l) (h' : t.Block mid dst dom k) :
    t.Block src dst dom (fun j => l j + k j) := by
  obtain ⟨p, i, e, g⟩ := h
  obtain ⟨q, i', e', g'⟩ := h'
  refine ⟨_, i.append i', ?_, g.append g'⟩
  filter_upwards [e, e'] with j a b
  rw [List.length_append, a, b]

lemma pad (h : t.Block src dst dom l) (hk : Runs .nc (Job.ctx D) k)
    (le : ∀ᶠ j in (Job.ctx D).l, l j ≤ k j) : t.Block src dst dom k := by
  obtain ⟨p, i, e, g⟩ := h
  refine ⟨_, i.fit hk (.const .skip), .of_forall fun _ => by simp,
    g.pad (hk.lift t.ext_job) ?_⟩
  filter_upwards [t.ext_job.tendsto.eventually (e.and le)] with j h
  exact h.1.le.trans h.2

lemma toggle (h : t.Block src dst dom l) (hm : ∀ p, (dst p).mem = 0) :
    t.Block src (fun p => ⟨1, (dst p).pose⟩) dom (fun j => l j + 1) := by
  apply h.trans (k := fun _ => 1)
  let g := Rev.Gate.not 0
  refine ⟨fun _ => [.gate g], .const _, .of_forall fun _ => rfl, ?_⟩
  obtain ⟨_, _, _, ex⟩ := h
  refine (Exec.gate ex.dst_runs (Runs.const g) ?_ ?_).dst (.of_forall fun p => ?_)
  · change t.work.Poly (fun p => t.k.width (t.work.n p))
    nc
  · filter_upwards [ex.dst_in,
      (t.k.tendsto_width.comp t.large).eventually (eventually_gt_atTop 0)] with p hp b
    exact ⟨hp, b, trivial, trivial⟩
  · dsimp only
    rw [hm]
    have e : (Rev.Wire.const true != Rev.Wire.bit 0) = true := by simp
    simp [g, Rev.Gate.act, Rev.Gate.ctrl, Rev.Gate.not, Rev.Wire.read, Rev.toggle, e]

/-- Use the static shear software on a target lift and smaller domain. -/
lemma apply_shape (hs : CC.Shear E t.k)
    {s : Job D → Shape D.d} {n : Priv D → ℤ} (F : Priv D → Lift D.d ℂ)
    (i : Runs .nc (Job.ctx D) s) (r : Runs .nc t.work n)
    (ok : ∀ᶠ p in t.work.l,
      |CC.dy p.n (n p)| ≤ CC.allowance t.k p.n (s p.job).degree ∧
      (s p.job).lift (CC.dy p.n (n p) : ℂ) = F p ∧
      ∀ z ∈ dom p, ‖z‖ ≤ CC.radius t.k p.n ∧ ‖(F p).f z‖ ≤ CC.radius t.k p.n) :
    t.Block t.home (fun p => ⟨0, staticPlace t.k p * F p⟩) dom
      (fun j => t.k.stripLen j.n) := by
  obtain ⟨plan, ind, len, ex⟩ := hs t.S s n i r.up (ok.mono fun _ e => e.1)
  refine ⟨plan, ind, len, ex.convert ?_⟩
  filter_upwards [ok] with p h
  refine ⟨rfl, rfl, ?_, rfl, by rw [h.2.1]⟩
  intro z hz
  have g := h.2.2 z hz
  rw [← h.2.1] at g
  exact g

end Block

section
variable {d : ℕ}

lemma wide_pos (k : Knobs) (n : ℕ) : 0 < Paving.wide k n := by
  unfold Paving.wide scaleL
  positivity

lemma square_norm {k : Knobs} {n : ℕ} {z : Pairs d ℂ}
    (hz : z ∈ Bridge.rect (Paving.wide k n) (Paving.wide k n)) :
    ‖z‖ ≤ Paving.wide k n := by
  rw [pi_norm_le_iff_of_nonneg (wide_pos ..).le]
  exact Sum.rec hz.1 hz.2

variable [NeZero d]

lemma trans_eq (b : ℝ) :
    CC.Packet.trans (d := d) b = qtrans (Pi.single 0 b) := (qtrans_single ..).symm

lemma trans_norm (b : ℝ) (z : Pairs d ℂ) :
    ‖(CC.Packet.trans b).f z‖ ≤ ‖z‖ + |b| := by
  rw [trans_eq, qtrans_f]
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg b)).mpr
  rintro (i | i)
  · rw [qvec_inl, Complex.norm_real, Pi.single_apply]
    split <;> est
  · rw [qvec_inr]
    exact norm_zero.le.trans (abs_nonneg _)

end

lemma packet_bound [t.k.Strong] (h : t.Good) (out : Side) :
    ∀ᶠ p in t.work.l,
      |t.disp out p| ≤ scaleL p.n ^ (-0.1 * t.k.A) ∧
      ∀ z ∈ t.square p, ‖z‖ ≤ CC.radius t.k p.n ∧
        ‖(CC.Packet.trans (t.disp out p)).f z‖ ≤ CC.radius t.k p.n := by
  have a : ∀ᶠ n in atTop, t.k.live n ≤ scaleL n ^ (-0.1 * t.k.A) := by rates scaleL.tendsto
  have b : ∀ᶠ n in atTop, Paving.wide t.k n + t.k.live n ≤ CC.radius t.k n := by
    rates scaleL.tendsto
  filter_upwards [t.large.eventually ((a.and b).and h.packet.bound)] with p he
  have g : |t.disp out p| ≤ t.k.live p.n := by
    unfold disp CC.Packet.disp
    have ep : 0 < t.k.live p.n := grain_pos ..
    rw [abs_mul, abs_of_pos ep]
    exact mul_le_of_le_one_right ep.le (he.2 _)
  refine ⟨g.trans he.1.1, fun z hz => ?_⟩
  constructor
  · est [square_norm hz, he.1.2, g]
  · exact (trans_norm ..).trans ((add_le_add (square_norm hz) g).trans he.1.2)

lemma pack_block [t.k.Strong] (h : t.Good) (hs : CC.Shear E t.k) (out : Side) :
    t.Block t.home (t.packed out 1) t.square (fun j => t.k.stripLen j.n + 1) := by
  apply Block.toggle (dst := t.packed out 0) _ (fun _ => rfl)
  have rn : Runs .nc t.work (fun p => t.P.num p.n (t.u (row p) out)) :=
    h.packet.runs_num (Runs.n (C := t.work)) IsPoly.self ((h.runs out).lift t.ext_row)
  refine Block.apply_shape hs (fun p => CC.Packet.trans (t.disp out p))
    (.const (.lin (.inr 0))) rn ?_
  filter_upwards [t.large.eventually h.packet.dyadic, packet_bound h out] with p e b
  rw [← e]
  exact ⟨b.1, rfl, b.2⟩

structure FitsCoeff (t : Kit E) (m : Row D → ℤ) : Prop where
  runs : Runs .nc t.ctx m
  bound : ∀ᶠ i in t.ctx.l, |(m i : ℝ)| ≤ strength t.k i.1

lemma FitsCoeff.neg {m : Row D → ℤ} (h : FitsCoeff t m) : FitsCoeff t (-m) := by
  constructor
  · have hm := h.runs
    change Runs _ _ (fun i => -m i)
    nc
  · simpa using h.bound

lemma lined_block [t.k.Strong] (hs : CC.Shear E t.k) (out : Side) {m : Row D → ℤ}
    (hm : FitsCoeff t m) :
    t.Block t.home (t.lined m out) t.square (fun j => t.k.stripLen j.n) := by
  let num (p : Priv D) := -(m (row p)) * 2 ^ (10 * p.n)
  let sh (j : Job D) := shearShape (j.head.axis out)
  have e (p : Priv D) : CC.dy p.n (num p) = -(m (row p) : ℝ) := by
    simp [CC.dy, num, neg_div, pow_ne_zero _ (two_ne_zero' ℝ)]
  have rn : Runs .nc t.work num := by
    have rm := hm.runs.lift t.ext_row
    unfold num
    nc
    exact IsPoly.self
  have ri : Runs .nc (Job.ctx D) sh := by
    unfold sh
    nc
  apply Block.apply_shape hs (align m out) ri rn
  have a : ∀ᶠ n in atTop, strength t.k n ≤ scaleL n ^ (0.1 * t.k.A) := by rates scaleL.tendsto
  have b : ∀ᶠ n in atTop, (1 + strength t.k n) * Paving.wide t.k n ≤ CC.radius t.k n := by
    rates scaleL.tendsto
  filter_upwards [t.ext_row.tendsto.eventually hm.bound, t.large.eventually a,
      t.large.eventually b] with p hm a b
  change |(m (row p) : ℝ)| ≤ strength t.k p.n at hm
  unfold sh
  rw [e, abs_neg, shear_degree, Complex.ofReal_neg]
  refine ⟨hm.trans a, rfl, fun z hz => ?_⟩
  constructor
  · est [square_norm hz, hm, b]
  · exact (shear_bound ..).trans (by est [square_norm hz, hm, b])

lemma enter [t.k.Strong] (h : t.Good) (hs : CC.Shear E t.k) (out : Side)
    {m : Row D → ℤ} (hm : FitsCoeff t m) :
    t.Block (t.packed out 1) (t.lined m out) t.square
      (fun j => t.k.stripLen j.n + 1 + t.k.stripLen j.n) :=
  (pack_block h hs out).rev.trans (lined_block hs out hm)

lemma leave [t.k.Strong] (hs : CC.Shear E t.k) (out : Side)
    {m : Row D → ℤ} (hm : FitsCoeff t m) :
    t.Block t.home (t.lined (-m) out) t.square (fun j => t.k.stripLen j.n) :=
  lined_block hs out hm.neg

lemma depth_small (k : Knobs) [k.Strong] : ∀ᶠ n in atTop, depth k n ≤ n := by
  filter_upwards [eventually_ge_atTop 10] with n hn
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have b := (trim_bounds k n).2
  rw [CD.k_val] at b
  have : 4 * (trim k n : ℝ) ≤ n := by cost [hn', b]
  unfold depth
  exact_mod_cast this

lemma wide_radius (k : Knobs) [k.Strong] :
    ∀ᶠ n in atTop, Paving.wide k n ≤ CC.radius k n := by rates scaleL.tendsto

lemma send [t.k.Strong] (d : CD.Drainer E t.k) (seats : Seats E t.k) :
    t.Block t.home t.dock t.square (fun j => CD.drainLen t.k j.n) := by
  have h₀ : CD.Large (Job.ctx D) Job.n := ⟨fun _ => rfl, Job.tendsto _⟩
  have h : CD.Large t.work Priv.n := ⟨fun _ => rfl, t.large⟩
  have b : 0 + t.k.lo 32850 ≤ t.k.lo 32500 := by cost
  refine ⟨fun j => d.drain j.n (depth t.k j.n) Harbor.drives,
    d.index h₀ (by nc) (.const _), .of_forall fun _ => d.length .., ?_⟩
  have ok : ∀ᶠ p in t.work.l, depth t.k p.n ≤ p.n ∧
      Nat.size 0 ≤ t.k.width p.n / 2 ∧
      CD.Fits (fun _ => depth t.k p.n) (layout t.k p.n p.s) := by
    filter_upwards [h.eventually (depth_small t.k)] with p e
    exact ⟨e, by simp, layout_fits _ _ _⟩
  have ex := d.exec (n := Priv.n) (C := t.work) (m := fun _ => 0)
    (h := fun p => depth t.k p.n) (s := fun p : Priv D => layout t.k p.n p.s)
    b le_rfl h (by nc) (.const Harbor.drives) (.const 0) (by nc) ok
  refine ex.mono ?_
  · filter_upwards [h.eventually (wide_radius t.k), h.eventually seats] with p e sb
    intro z hz
    exact sb.box ((square_norm hz).trans e)

/-! ## Pages and runs

Length and decoding are public; correctness statements may also see
the private words. The pieces can be installed separately, by appending
pages. We use boundary addresses (`Mark`) to schedule intervals.

`Page` is in forward direction; `Writes` in the direction of tracing.
-/

section

abbrev Mark (D : Dim) := Job D → ℕ

def Page (t : Kit E) (a b : Mark D) (P : Priv D → Prop) : Prop :=
  ∃ ops : Job D → List (Op A), Index .nc (Job.ctx D) ops ∧
    (∀ᶠ j in (Job.ctx D).l, a j + (ops j).length = b j) ∧
    ∀ᶠ p in t.work.l, Deck E (p.job.boot t.k) true (a p.job) (ops p.job) → P p

def Writes (t : Kit E) (out : Side) (a b : Mark D) :=
  t.Page (bif out then a else b) (bif out then b else a)

variable {out : Side} {a b c : Mark D} {P Q : Priv D → Prop}

lemma Page.mono (h : t.Page a b P) (hq : ∀ᶠ p in t.work.l, P p → Q p) :
    t.Page a b Q := by
  obtain ⟨ops, i, l, e⟩ := h
  exact ⟨ops, i, l, (e.and hq).mono fun _ z d => z.2 (z.1 d)⟩

lemma Page.append (h : t.Page a b P) (g : t.Page b c Q) :
    t.Page a c (fun p => P p ∧ Q p) := by
  obtain ⟨_, i, l, e⟩ := h
  obtain ⟨_, i', l', e'⟩ := g
  refine ⟨_, i.append i', ?_, ?_⟩
  · filter_upwards [l, l'] with j x y
    rw [List.length_append, ← add_assoc, x, y]
  · filter_upwards [t.ext_job.tendsto.eventually l, e, e'] with p x f g
    intro d
    exact ⟨f d.left, g (by rw [← x]; exact d.right)⟩

lemma Writes.mono (h : t.Writes out a b P) (hq : ∀ᶠ p in t.work.l, P p → Q p) :
    t.Writes out a b Q := Page.mono h hq

lemma Writes.append (h : t.Writes out a b P) (g : t.Writes out b c Q) :
    t.Writes out a c (fun p => P p ∧ Q p) := by
  cases out
  · exact (Page.append g h).mono (.of_forall fun _ => And.symm)
  · exact Page.append h g

abbrev Pose (D : Dim) := Priv D → Lift D.d ℂ
abbrev Tracks (E : Engine A) := Priv D → StrictPath E

abbrev Easy (t : Kit E) (path : Tracks E) := RunsPath (Paving.rate t.k) t.work path

section
variable (t : Kit E)

abbrev time (n : ℕ) : ℕ := E.time (t.k.width n)

def pose (a : Mark D) (src : Cut D) : Pose D :=
  fun p => seam E (p.job.boot t.k) true (a p.job) (src p)

/-- Oriented run of slots, length parameter in tokens. -/
def Run (out : Side) (dom : Dom D) (len : Mark D) (x y : Pose D)
    (path : Tracks E) (p : Priv D) : Prop :=
  (path p).On (dom p) (len p.job * t.time p.n)
    ((bif out then x else y) p) ((bif out then y else x) p)

/-- Build a run. -/
def Build (out : Side) (dom : Dom D) (a b len : Mark D) (x y : Pose D) : Prop :=
  ∃ path : Tracks E, t.Easy path ∧
    t.Writes out a b (t.Run out dom len x y path)

end

lemma Build.append {dom x y z len len'}
    (h : t.Build out dom a b len x y) (g : t.Build out dom b c len' y z) :
    t.Build out dom a c (fun j => len j + len' j) x z := by
  obtain ⟨path, e, p⟩ := h
  obtain ⟨path', e', p'⟩ := g
  cases out
  · refine ⟨_, RunsPath.append e' e, (p.append p').mono (.of_forall fun i h => ?_)⟩
    rw [Run]
    rw [add_comm, add_mul]
    exact StrictPath.On.append h.2 h.1
  · refine ⟨_, RunsPath.append e e', (p.append p').mono (.of_forall fun i h => ?_)⟩
    rw [Run]
    rw [add_mul]
    exact StrictPath.On.append h.1 h.2

lemma Build.shrink {dom dom' len x y} (h : t.Build out dom a b len x y)
    (s : ∀ᶠ p in t.work.l, dom' p ⊆ dom p) : t.Build out dom' a b len x y := by
  obtain ⟨_, e, p⟩ := h
  exact ⟨_, e, p.mono (s.mono fun _ f h => StrictPath.On.mono h f)⟩

/-- Inputs to paving. -/
structure Ready (t : Kit E) : Prop extends t.Good where
  engine : E.Spec
  gap : E.K * t.k.ν < t.k.lo 31500
  fits : CD.Ready E t.k
  seats : Seats E t.k
  calibrate : Calibration E t.k
  shear : CC.Shear E t.k
  drain : Nonempty (CD.Drainer E t.k)

end

variable [t.k.Strong]

lemma overhead (hr : Ready t) :
    t.k.lo 32500 + E.K * t.k.ν ≤ t.k.lo 31000 := by cost [hr.gap]

lemma boots (t : Kit E) :
    Runs .nc t.work (fun p => p.job.boot t.k) := by nc

variable {out : Side} {a b : Mark D}

lemma Block.forward (hr : Ready t) {src dst dom len} (h : t.Block src dst dom len)
    (ha : Runs .nc (Job.ctx D) a) (le : ∀ᶠ j in (Job.ctx D).l, a j + len j = b j)
    (ne : ∀ p, (dom p).Nonempty) :
    t.Build true dom a b len (t.pose a src) (t.pose b dst) := by
  obtain ⟨plan, i, l, tape, cert⟩ := h
  refine ⟨fun p => expand E (p.job.boot t.k) true (a p.job) (plan p.job) (tape p), ?_,
    fun j => block (plan j), index_block i, ?_, ?_⟩
  · exact (runs_expand hr.engine (t.k.lo_pos 32500).le (t.k.lo_pos 32000).le t.boots
      t.k.rate_width (.const true) (ha.lift t.ext_job).up
      (i.lift t.ext_job).up cert).mono (overhead hr)
  · filter_upwards [l, le] with j n k using by simpa only [length_block, n]
  · filter_upwards [cert.valid, t.ext_job.tendsto.eventually (l.and le)] with p ok pair
    intro d
    have f := expand_on hr.engine.toValid (ne p) d ok
    rw [Bool.cond_true, pair.1, pair.2] at f
    exact f

omit [t.k.Strong] in
lemma square_ne (t : Kit E) (p) : (t.square p).Nonempty :=
  ⟨0, fun _ => norm_zero.le.trans (wide_pos ..).le, fun _ => norm_zero.le.trans (wide_pos ..).le⟩

def delta (out : Side) (a b : Mark D) : Mark D :=
  fun j => bif out then b j - a j else a j - b j

def space (out : Side) (i j k : ℕ) : Prop :=
  bif out then i + k ≤ j else j + k ≤ i

lemma Block.build (hr : Ready t) {src dst len} (h : t.Block src dst t.square len)
    (ha : Runs .nc (Job.ctx D) a) (hb : Runs .nc (Job.ctx D) b)
    (le : ∀ᶠ j in (Job.ctx D).l, space out (a j) (b j) (len j)) :
    t.Build out t.square a b (delta out a b) (t.pose a src) (t.pose b dst) := by
  have i : Runs .nc (Job.ctx D) (delta out a b) := by unfold delta; nc
  have h' := h.pad i (le.mono fun j hj => by
    cases out <;> simp [delta, space] at * <;> omega)
  cases out
  · exact h'.rev.forward hr hb (le.mono fun _ hj =>
      Nat.add_sub_of_le ((Nat.le_add_right ..).trans hj)) (square_ne t)
  · exact h'.forward hr ha (le.mono fun _ hj =>
      Nat.add_sub_of_le ((Nat.le_add_right ..).trans hj)) (square_ne t)

section

def hole (t : Kit E) : Mark D := fun j => span t.k j.n / 2

def shore (t : Kit E) (out : Side) : Mark D :=
  fun j => bif out then t.hole j - 1 else t.hole j + 1

def dry (t : Kit E) (out : Side) : Pose D := fun p => Harbor.harbor t.k t.l p out

lemma strip_square (hr : t.Ready) : ∀ᶠ p in t.work.l, t.strip p ⊆ t.square p := by
  filter_upwards [t.large.eventually (Harbor.admissible hr.fits t.l true)] with p e
  exact fun z hz => ⟨hz.1, fun i => (hz.2 i).trans e.thin⟩

end

lemma strip_ne (t : Kit E) (p) : (t.strip p).Nonempty := by
  have b : 0 ≤ Harbor.cap t.k p.n := by unfold Harbor.cap; est [Harbor.mag_pos t.k p.n]
  exact ⟨0, fun _ => norm_zero.le.trans (wide_pos ..).le, fun _ => norm_zero.le.trans b⟩

lemma hole_pos (t : Kit E) : ∀ᶠ j in (Job.ctx D).l, 0 < t.hole j := by
  filter_upwards [(t.k.tendsto_width.comp (Job.tendsto D)).eventually
    (eventually_ge_atTop 1)] with j h
  exact Nat.div_pos (Nat.le_self_pow (Nat.ne_zero_of_lt h) 2) (by decide)

lemma ferry (hr : Ready t) (out : Side) :
    t.Build out t.strip (t.shore out) t.hole (fun _ => 1)
      (t.pose (t.shore out) t.dock) (t.dry out) := by
  refine ⟨fun p => gateway E (p.job.boot t.k) true (Harbor.addr t.k p.n out)
    (Harbor.gate t.k p.n t.l out) (t.dock p), ?_,
    fun j => [.inr (Harbor.gate t.k j.n t.l out)], Index.singleton ?_, ?_, ?_⟩
  · have pn : t.work.Poly Priv.n := IsPoly.self
    refine (runs_gateway hr.engine (t.k.lo_pos 32500).le (t.k.lo_pos 32000).le t.boots
      t.k.rate_width (.const true) ?_ ?_ ?_).mono (overhead hr)
    · nc
    · nc
    · unfold dock; nc
  · nc
  · filter_upwards [hole_pos t] with j h
    cases out
    · rfl
    · exact Nat.sub_add_cancel h
  · filter_upwards [t.large.eventually (Harbor.admissible hr.fits t.l out),
      t.large.eventually hr.seats, t.large.eventually (wide_radius t.k),
      strip_square hr] with p e seats le sub
    intro d
    have b : Deck E (p.job.boot t.k) true (Harbor.addr t.k p.n out)
        [.inr (Harbor.gate t.k p.n t.l out)] := by cases out <;> exact d
    have f := gateway_on (s := t.dock p) hr.engine.toValid (strip_ne t p) b e.fits
      (by change Nat.size 0 ≤ _; simp)
      (fun z hz => e.valid rfl z hz (seats.box ((square_norm (sub hz)).trans le)))
    have lab : A.out (Harbor.gate t.k p.n t.l out).label = out := hr.toGood.lab.term out
    rw [lab] at f
    rw [Run, one_mul]
    cases out <;> exact f

end

/-! ## Addressing

Token schedules, including padding (strict paths indexed in slot units):
`top`→`inlet`→`outlet`→`splice`→`shore`→`hole`. The reset
(inlet to outlet) lies in the interval with endpoints lips and lips';
the gateway (shore to hole) takes just one address. In the lane:

    exit:  0 ... reset ... splice ... midpoint
    entry:                            midpoint ... splice ... reset ... span (wrap)

Entry traces right-to-left. The shared midpoint is a shared *boundary*
address, not requiring a shared state: a hole on each side, reached by the
corresponding gateway. This is compatible with gateway coding: port placement based on the
address of the gateway token, i.e., left boundary of its
one-token interval (`Harbor.addr`).
-/

abbrev usage := Paving.use

section
variable (t : Kit E) (R : ResetPlan E) (out : Side)

def top : Mark D := fun j => bif out then 0 else span t.k j.n

def lips : Mark D := fun j => (usage out).off t.k j.n

def lips' : Mark D := fun j => t.lips out j + (R.ops j).length

def inlet : Mark D := bif out then t.lips out else t.lips' R out

def outlet : Mark D := bif out then t.lips' R out else t.lips out

def splice : Mark D := fun j =>
  bif out then span t.k j.n / 4 else t.hole j + span t.k j.n / 16

def entry := delta out (t.top out) (t.inlet R out)
def returning := delta out (t.outlet R out) (t.splice out)
def sending : Mark D := fun j => delta out (t.splice out) (t.shore out) j + 1

structure Schedule (j : Job D) : Prop where
  before : space out (t.top out j) (t.inlet R out j)
    (t.k.stripLen j.n + 1 + t.k.stripLen j.n)
  back : space out (t.outlet R out j) (t.splice out j) (t.k.stripLen j.n)
  depart : space out (t.splice out j) (t.shore out j) (CD.drainLen t.k j.n)
  pos : 0 < t.entry R out j
  total : t.entry R out j + t.returning R out j + t.sending out j =
    span t.k j.n / 2 - (R.ops j).length

end

variable {t : Kit E} {R : ResetPlan E} {out : Side}

lemma schedule [t.k.Strong] (hs : R.Spec t.S t.l t.k (usage out)) :
    ∀ᶠ j in (Job.ctx D).l, t.Schedule R out j := by
  have b : ∀ᶠ (n : ℕ) in atTop, (1024 : ℝ) *
      (2 ^ ⌈t.k.lo 32400 * n⌉₊ + 2 ^ ⌈t.k.lo 32950 * n⌉₊ + 1) ≤
      2 ^ t.k.width n := by
    rates scaleL.tendsto [dyadWt _ (t.k.lo_pos 32400).le, dyadWt _ (t.k.lo_pos 32950).le,
      widthWt t.k]
  filter_upwards [hs.short, (Job.tendsto D).eventually b,
    (t.k.tendsto_width.comp (Job.tendsto D)).eventually (eventually_ge_atTop 1)]
    with j hj g w
  have b' : 1024 * (t.k.stripLen j.n + CD.drainLen t.k j.n + 1) ≤ span t.k j.n := by
    unfold span Knobs.stripLen CD.drainLen
    exact_mod_cast g
  have even : 2 ∣ span t.k j.n := dvd_pow_self _ (Nat.ne_zero_of_lt w)
  clear hs b g w
  cases out <;> constructor <;>
    dsimp only [space, top, inlet, outlet, splice, shore, hole, lips, lips',
      Use.off, entry, sending, returning, delta, Bool.cond_true, Bool.cond_false] <;>
    omega

lemma marks (hs : R.Spec t.S t.l t.k (usage out)) :
    Runs .nc (Job.ctx D) (t.top out) ∧
    Runs .nc (Job.ctx D) (t.inlet R out) ∧
    Runs .nc (Job.ctx D) (t.outlet R out) ∧
    Runs .nc (Job.ctx D) (t.splice out) ∧
    Runs .nc (Job.ctx D) (t.shore out) := by
  have sp : Runs .nc (Job.ctx D) (fun j => span t.k j.n) := by
    have pn : (Job.ctx D).Poly Job.n := IsPoly.self
    unfold span
    nc
  have hl : Runs .nc (Job.ctx D) (t.lips out) := by
    unfold lips
    cases out <;> simp only [Use.off] <;> nc
  have hl' : Runs .nc (Job.ctx D) (t.lips' R out) := hl.add hs.index.length
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold top; nc
  · cases out; exact hl'; exact hl
  · cases out; exact hl; exact hl'
  · unfold splice hole; nc
  · unfold shore hole; nc

lemma resetWrites (hs : R.Spec t.S t.l t.k (usage out)) :
    t.Writes out (t.inlet R out) (t.outlet R out)
      (fun p => R.Loaded t.k (usage out) p.job) := by
  suffices t.Page (t.lips out) (t.lips' R out) (fun p => R.Loaded t.k (usage out) p.job) by
    cases out <;> exact this
  exact ⟨_, hs.index, .of_forall fun _ => rfl, .of_forall fun _ => id⟩

/-! ## Installing one side -/

structure Leaf (E : Engine A) where
  plan : ResetPlan E
  arrive : Tracks E
  leave : Tracks E
  deliver : Tracks E

abbrev Leaves (E : Engine A) := Side → Leaf E

section
variable (t : Kit E) (m : Row D → ℤ) (L : Leaf E) (out : Side)

structure Clears (p : Priv D) : Prop where
  enter : t.Run out t.square (t.entry L.plan out)
    (t.pose (t.top out) (t.packed out 1))
    (t.pose (t.inlet L.plan out) (t.lined m out)) L.arrive p
  loaded : L.plan.Loaded t.k (usage out) p.job
  leave : t.Run out t.square (t.returning L.plan out)
    (t.pose (t.outlet L.plan out) t.home)
    (t.pose (t.splice out) (t.lined (-m) out)) L.leave p
  send : t.Run out t.strip (t.sending out)
    (t.pose (t.splice out) t.home) (t.dry out) L.deliver p

structure Compiled : Prop where
  plan : L.plan.Spec t.S t.l t.k (usage out)
  enter : t.Easy L.arrive
  leave : t.Easy L.leave
  send : t.Easy L.deliver
  page : t.Writes out (t.top out) t.hole (t.Clears m L out)

end

variable {m : Row D → ℤ}

lemma compile [t.k.Strong] (hr : Ready t) (hm : FitsCoeff t m) (out : Side) :
    ∃ L : Leaf E, t.Compiled m L out := by
  obtain ⟨R, hs⟩ := hr.calibrate t.S t.l hr.toGood.lab hr.toGood.mass (usage out)
  have b := schedule hs
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := marks hs
  obtain ⟨x, ex, px⟩ := (enter hr.toGood hr.shear out hm).build (out := out) hr h₁ h₂
    (b.mono fun _ s => s.before)
  obtain ⟨y, ey, py⟩ := (leave hr.shear out hm).build (out := out) hr h₃ h₄
    (b.mono fun _ s => s.back)
  have dep := (send (t := t) hr.drain.some hr.seats).build (out := out) hr h₄ h₅
    (b.mono fun _ s => s.depart)
  obtain ⟨z, ez, pz⟩ := (dep.shrink (strip_square hr)).append (ferry hr out)
  refine ⟨⟨R, x, y, z⟩, hs, ex, ey, ez, ?_⟩
  exact (((px.append (resetWrites hs)).append py).append pz).mono
    (.of_forall fun _ f => ⟨f.1.1.1, f.1.1.2, f.1.2, f.2⟩)

/-! ## Checking paving postconditions -/

structure Margins (t : Kit E) (out : Side) (p : Priv D) : Prop where
  positive : 0 < t.time p.n
  length : (span t.k p.n : ℝ) * t.time p.n ≤ scaleL p.n ^ t.k.lo 31400
  seats : SeatBounds E t.k p.n
  packet : ∀ z ∈ t.square p,
    ‖z‖ ≤ CC.radius t.k p.n ∧
      ‖(CC.Packet.trans (t.disp out p)).f z‖ ≤ CC.radius t.k p.n
  shrink : t.strip p ⊆ t.square p
  radius : CC.radius t.k p.n ≤ scaleL p.n ^ t.k.lo 30400

lemma margins [t.k.Strong] (hr : Ready t) (out : Side) :
    ∀ᶠ p in t.work.l, t.Margins out p := by
  have b : ∀ᶠ n in atTop, (2 : ℝ) ^ t.k.width n * (2 ^ t.k.width n) ^ E.K ≤
      scaleL n ^ t.k.lo 31400 := by rates scaleL.tendsto [hr.gap, widthWt t.k]
  have e : ∀ᶠ n in atTop, CC.radius t.k n ≤ scaleL n ^ t.k.lo 30400 := by rates scaleL.tendsto
  filter_upwards [(t.k.tendsto_width.comp t.large).eventually (eventually_ge_atTop E.min),
    t.large.eventually b, t.large.eventually e, t.large.eventually hr.seats,
    packet_bound hr.toGood out, strip_square hr] with p w b e s pkt sub
  refine ⟨hr.engine.time_pos _ w, ?_, s, pkt.2, sub, e⟩
  rw [span, Nat.cast_pow, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans b
  rw [← pow_mul, mul_comm]
  exact_mod_cast hr.engine.time_le _ w

section

variable (t : Kit E) (m : Row D → ℤ) (out : Side) (p : Priv D)

lemma pose_lined (a) :
    t.pose a (t.lined m out) p = t.pose a t.home p * align m out p :=
  (mul_assoc _ (staticPlace t.k p) _).symm

lemma align_neg : align (-m) out p = (align m out p)⁻¹ := by
  rw [align, Pi.neg_apply, Int.cast_neg, shear_neg]
  rfl

lemma pose_hatch :
    t.pose (t.top out) (t.packed out 1) p =
      t.P.place E t.k p out 0 1 (t.u (row p) out) := by
  have w :
      wrap (p.job.boot t.k) true (t.top out p.job) 1 =
        wrap (p.job.boot t.k) out 0 1 := by
    cases out
    · rw [wrap, wrap, ite_eq_left (by rfl), ite_eq_right (Ne.symm (pow_ne_zero _ (by decide)))]
      rfl
    · rfl
  simp only [pose, seam, packed, CC.Packet.place, seat, disp]
  rw [w, mul_assoc]

end

variable {p : Priv D}

namespace Margins
variable (h : Margins t out p)
include h

lemma home_good (a) : (t.pose a t.home p).Good :=
  (h.seats.seat p rfl ..).good

lemma home_anchor (a) {u v} (sub : Bridge.rect u v ⊆ t.square p) :
    Bridge.Anchor t.k p.n u v (t.pose a t.home p) :=
  ⟨h.home_good a, fun z hz =>
    ((h.seats.seat p rfl _ _ _).cot z).trans
      ((h.packet z (sub hz)).1.trans h.radius)⟩

lemma hatch_anchor :
    Bridge.Anchor t.k p.n (Paving.wide t.k p.n) (Paving.wide t.k p.n)
      (t.pose (t.top out) (t.packed out 1) p) := by
  rw [pose_hatch, CC.Packet.place, trans_eq]
  have b := h.seats.seat p rfl out 0 1
  refine ⟨b.good.mul (good_qtrans _), fun z hz => ?_⟩
  rw [Lift.cot_mul, cot_qtrans, zero_add, ← trans_eq]
  exact (b.cot _).trans ((h.packet z hz).2.trans h.radius)

lemma lined_arr (m : Row D → ℤ) (a) (s) :
    (t.pose a (t.lined m out) p).arr s =
    (t.pose a t.home p).arr s * (align m out p).arr s := by
  rw [pose_lined]
  exact Lift.arr_mul s (h.home_good a).real (shear_good ..).real

end Margins

namespace Run

variable {dom : Dom D} {len : Mark D} {x y : Pose D} {f : Tracks E}
    (g : Run t out dom len x y f p)
include g

lemma length : (f p).len = len p.job * t.time p.n := StrictPath.On.length g

lemma first :
    Paving.first t out (row p) (f p) = (x p).arr (t.l.s p.n) := by
  unfold Paving.first
  cases out
  · rw [StrictPath.On.stop g]; rfl
  · rw [StrictPath.On.start g]; rfl

lemma last :
    Paving.last t out (row p) (f p) = (y p).arr (t.l.s p.n) := by
  unfold Paving.last
  cases out
  · rw [StrictPath.On.start g]; rfl
  · rw [StrictPath.On.stop g]; rfl

lemma window (h : Margins t out p) {u v} (ed : Bridge.rect u v = dom p)
    (hl : len p.job ≤ span t.k p.n) (hx : Bridge.Anchor t.k p.n u v (x p)) :
    Bridge.Window t.k p.n (f p) u v := by
  constructor
  · rw [length g, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
      (Nat.cast_nonneg _)).trans h.length
  · rw [ed, length g, StrictPath.On.start g, StrictPath.On.stop g]
    exact g
  · rw [StrictPath.On.start g, StrictPath.On.stop g]
    cases out
    · exact .inr hx
    · exact .inl hx

end Run

def pave (t : Kit E) (m : Row D → ℤ) (L : Leaves E) (rom : ℕ) : Paving E where
  rule := Harbor.rule t.k t.l rom
  mag := Harbor.mag t.k
  reset out := (L out).plan
  coeff _ := m
  enter out i := (L out).arrive (priv rom i)
  exit out i := (L out).leave (priv rom i)
  send out i := (L out).deliver (priv rom i)

section

variable {L : Leaves E} (c : Clears t m (L out) out p)
include c

lemma splice_eq :
    (t.pave m L p.rom).middle t out (row p) = (t.pose (t.splice out) t.home p).arr (t.l.s p.n) :=
  c.send.first

lemma delivery_eq :
    (t.pave m L p.rom).delivery t out (row p) = (Harbor.harbor t.k t.l p out).arr (t.l.s p.n) :=
  c.send.last

lemma affine : (t.pave m L p.rom).Affine t out (row p) := by
  constructor
  · intro x
    rw [delivery_eq c, Harbor.harbor_arr_K]
  · intro x
    rw [delivery_eq c, Harbor.harbor_arr_f]
    rfl

lemma extra_eq (sc : Schedule t (L out).plan out p.job) :
    (t.pave m L p.rom).extra t p.rom out (row p) = drift t.l out p.n
      (((L out).arrive p).len + ((L out).leave p).len + ((L out).deliver p).len) := by
  rw [c.enter.length, c.leave.length, c.send.length, ← add_mul, ← add_mul, sc.total]
  rfl

lemma tile (h : Margins t out p) (sc : Schedule t (L out).plan out p.job)
    (slope : t.Close (m (row p)) (row p)) :
    (t.pave m L p.rom).Tiled t p.rom out (row p) := by
  have n := sc.total
  change _ = span t.k p.n / 2 - _ at n
  refine ⟨c.loaded, slope, extra_eq c sc,
    c.enter.window h rfl (by omega) h.hatch_anchor,
    c.leave.window h rfl (by omega) (h.home_anchor _ (fun _ e => e)),
    c.send.window h rfl (by omega) (h.home_anchor _ h.shrink),
    ?_, ?_, ?_, ?_, affine c, ?_, ?_⟩
  · refine c.enter.first.trans ?_
    rw [pose_hatch]
    rfl
  · refine c.enter.last.trans ?_
    rw [h.lined_arr]
    cases out <;> rfl
  · refine c.leave.first.trans ?_
    cases out <;> rfl
  · refine c.leave.last.trans ?_
    rw [h.lined_arr, splice_eq c, align_neg,
      Lift.arr_inv _ (show (align m out p).Real from (shear_good ..).real)]
    rfl
  · exact (Nat.mul_pos sc.pos h.positive).trans_eq c.enter.length.symm
  · exact (Nat.mul_pos (Nat.succ_pos _) h.positive).trans_eq c.send.length.symm

end

lemma works [t.k.Strong] (hr : Ready t) : Paving.Works t := by
  obtain ⟨m, rm, cm⟩ := hr.toGood.coefficient
  have hm : FitsCoeff t m :=
    ⟨rm, (hr.toGood.close_bound.and cm).mono fun _ e => e.1 _ e.2⟩
  choose L hL using compile hr hm
  let tiled (p : Priv D) (out) := (t.pave m L p.rom).Tiled t p.rom out (row p)
  have w (out) : t.Writes out (t.top out) t.hole (fun p => tiled p out) := by
    refine (hL out).page.mono ?_
    filter_upwards [margins hr out,
      t.ext_job.tendsto.eventually (schedule (hL out).plan),
      t.ext_row.tendsto.eventually cm] with p h sc s
    exact fun c => tile c h sc s
  have page : t.Page (fun _ => 0) (fun j => span t.k j.n) (fun p => ∀ out, tiled p out) := by
    refine (Page.append (w true) (w false)).mono (.of_forall fun p e out => ?_)
    cases out
    · exact e.2
    · exact e.1
  obtain ⟨ops, i, le, post⟩ := page
  refine ⟨ops, i, fun rom loads => ⟨t.pave m L rom, ?_⟩⟩
  refine ⟨Harbor.placeSpec rom hr.engine hr.toGood.lab hr.fits, Harbor.mag_bound _,
    fun C => Harbor.runs_mag _ Runs.n NC.IsPoly.self, fun out => (hL out).plan,
    fun out => ⟨rm, RunsPath.lift (k := priv rom) (hL out).enter (t.ext_priv rom),
      RunsPath.lift (k := priv rom) (hL out).leave (t.ext_priv rom),
      RunsPath.lift (k := priv rom) (hL out).send (t.ext_priv rom)⟩, fun out => ?_⟩
  have hw := post.and (t.ext_job.tendsto.eventually (le.and loads))
  filter_upwards [(t.ext_priv rom).tendsto.eventually hw] with x h
  exact h.1 (h.2.2 rfl ((zero_add _).symm.trans h.2.1).le) out

end Kit

public theorem Paving.contract (static : CD.StaticSpec)
    (shear : CC.ShearTheorem) (cal : CalibrationTheorem) : Paving.Contract := by
  intro D A E h he
  have b : ∀ᶠ k in hierarchy, (E.K : ℝ) * k.ν < k.lo 31500 := by knobs
  filter_upwards [Knobs.eventually_strong, b, CD.eventually_ready he, eventually_seats he,
    static D.two_le h E he, shear E h he, cal E h he] with k _ b r se d sh c
  rintro t rfl ht
  exact Kit.works ⟨ht, he, b, r, se, c, sh, d.2⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CK
