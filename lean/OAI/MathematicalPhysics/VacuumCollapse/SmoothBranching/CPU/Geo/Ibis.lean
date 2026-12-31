module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Stencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Glimmer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Prescribed pages and panels

Minting the pages and giving access to marked sashes. Cf. Ci/Cj.

A center in the reference is an event of the optical program; at
that point the mark sample has zero phase value; a detuned center
approaches the same point. Thus we can actually use the kit reader
for the stencil. Crucially the marked face *has* the phase of this
reader in detuning, scaled and shifted according to the calibration.
Hence the page literally uses this face; it compares it to a shot
at the reference mark with the expected direction and title zero
(up to echo). See `Imprint`.

Spin part: the reference spin (fourth powers) is separated for
parallel links; link readings in the detuning approach it.
Together with stencil transport for pairs, this yields `WarpAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Ultra Param Code Set Filter Geometry Bichar Pass
open Hb hiding Phase
open Stab (Venue Bench Stock Scope Display factory generic)
open scoped Topology

local notation "ly" => Budget.level YY

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] [Scope] [Colors] [Cal.Program]

class Imprint : Prop where
  center : Ev (∀ x ∈ circuit.sockets, (Colors.face generic x 0).center = sky.p.event x.cord)
  mint [Scale] {τ : Hy Trial} {n : Hy Node} {e : End} {x : Hy Socket} :
    Trial.Live τ → hasSocket n e x → ∀ i : Hy ℤ, ∃ p : Hy Page, Mint e τ n x i p

end

namespace Bind
variable (b : Bind) (h : Hue)

def center (x : Socket) := (b.sample h).event x.cord

def left (x : Socket) := b.cell h (x.bridge b.job.c)

lemma point (x : Socket) : b.center h x = eventAt h.g h.z (b.read h).source x.cord := by
  cases x <;> rfl

lemma pick (x : Socket) :
    (b.reader x).address (b.left h x) b.job.P h.g x.side (b.center h x) =
      b.address h x := by
  rw [point]
  rfl

lemma screen_eq (x : Socket) :
    ((b.reader x).address (b.left h x) b.job.P h.g x.side (b.center h x)).screen
        (b.left h x) b.job.P h.g x.side = b.screen h x := by rw [pick]; rfl

lemma phase (x : Socket) (y : V 4) :
    let n := x.bridge b.job.c
    (b.sample h).U x y =
      h.μ n * ((b.reader x).phase (b.left h x) b.job.P h.g x.side (h.D n) y +
        b.job.P * h.offset n x.side) := rfl

def lr (l : Link) : ℂ :=
  Spin.ratio (h.g (b.center h (.link l .stable)))
    (b.screen h (.link l .stable)) (b.screen h (.link l .unstable))

variable {b h} {x : Socket} {p : Program}

namespace Run
variable (r : b.Run h) (hx : x ∈ b.job.c.sockets)
include r hx

lemma pass :
    (b.reader x).Pass (b.left h x) b.job.P h.g x.side (b.center h x) := by
  rw [point]
  exact r.accepts.reader x hx

lemma within :
    (b.reader x).within (b.left h x) b.job.P h.g x.side (tube 0.1327) :=
  fun y hy => Through.mono (r.accepts.within x hx y hy)
    (interior_subset.trans fun _ g => lt_trans (b := (0.130 : ℝ)) g (by norm_num))

lemma pos [MarkAPI] :
    Spin.Pos (h.g (b.center h x)) (sp (grad ((b.sample h).U x) (b.center h x)))
      (b.screen h x) := by
  have m := MarkAPI.geometry r.works.job r.accepts.valid.basic
  have v := m.screen_pos _ hx
  obtain ⟨u, hu, e⟩ := exists_rescale _
  rw [m.direction x hx, e] at v
  have w := v.rescale (inv_pos.mpr hu)
  rw [rescale, inv_smul_smul₀ hu.ne'] at w
  exact w

end Run

namespace Master
variable (m : b.Master h p)
include m

lemma spins [MarkAPI] : SpinsSeparated b.job.c (b.lr h) :=
  (MarkAPI.spin_iff m.works.job m.calibrated m.represents (m.works.coherent _ _ _)
    (m.accepts.spinning m.works)).mp m.spin

variable (hx : x ∈ b.job.c.sockets)
include hx

lemma event [MarkAPI] : b.center h x = p.event x.cord :=
  MarkAPI.event m.calibrated.toValid.basic m.represents (b.job.c.mem_sockets.mp hx)

lemma title [ReadingAPI] :
    (b.reader x).phase (b.left h x) b.job.P h.g x.side 0 (b.center h x) / b.job.P +
      h.offset (x.bridge b.job.c) x.side = 0 := by
  have v : (b.sample h).U x (b.center h x) = 0 :=
    ReadingAPI.socket_zero m.works.job m.calibrated.rows hx
  rw [phase] at v
  have d (n) : h.D n = 0 := by simp [Hue.D, m.zero, opening]
  have n := m.pitch (m.works.job.valid.socket_bridge hx)
  rw [d, mul_eq_zero, or_iff_right n.ne'] at v
  rw [add_eq_zero_iff_eq_neg, div_eq_iff m.works.job.1.ne', neg_mul, mul_comm, ← add_eq_zero_iff_eq_neg]
  exact v

lemma ray :
    ((b.reader x).address (b.left h x) b.job.P h.g x.side (b.center h x)).direction
      (b.left h x) b.job.P h.g x.side = p.ray x.cord := by
  rw [pick]
  exact m.represents.ray x hx

lemma time [MarkAPI] :
    ((b.reader x).address (b.left h x) b.job.P h.g x.side (b.center h x)).x.1 =
      p.time x.cord := by
  have v := ((m.pass hx).event).trans (m.event hx)
  simpa only [Address.event, Program.event, tx_zero] using congrFun v 0

end Master

end Bind

section
variable [Built] {x : Hy Socket} {n : Hy Node} {e : End}

lemma hasSocket.use (h : hasSocket n e x) : Ev (x ∈ circuit.sockets) := h.left

lemma socket_end (h : Ev (x ∈ circuit.sockets)) : ∃ e, hasSocket (x.bridge circuit) e x := by
  rcases ev_or.mp (show Ev (x.side = .stable ∨ x.side = .unstable) from
    .of_forall (by intro; cases x.side <;> simp)) with g | g
  · exact ⟨_, h.and ((Ev.of_forall rfl).and g)⟩
  · exact ⟨_, h.and ((Ev.of_forall rfl).and g)⟩

variable [BuiltOK]

lemma circuit_valid : Ev circuit.Valid :=
  BuiltOK.valid.mono fun p => p.toValid

lemma hasSocket.node (h : hasSocket n e x) : Ev (n ∈ circuit.nodes) := by
  filter_upwards [h, circuit_valid] with _ h c
  rw [← h.2.1]
  exact c.socket_bridge h.1

lemma std_socket (h : Ev (x ∈ circuit.sockets)) : Std YY x :=
  (BuiltOK.std_layout.map (fun d => (d.sockets : Set Socket))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) h

end

attribute [local instance] makeStone

variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Display]

def markRef [UIdx] (x : Socket) := staple.center refHue x

variable [Scope]

def markAt [UIdx] (τ : Trial) (x : Socket) := staple.center (trialHue τ) x

def silk [UIdx] (τ : Trial) := staple.screen (trialHue τ)

variable [Cal.Program] [Bindery] {x : Hy Socket} {n : Hy Node} {τ : Hy Trial} {e : End}

namespace hasSocket
variable (h : hasSocket n e x)
include h

lemma stencil [BuiltOK] (τ : Hy Trial) :
    Stencil (reel τ n) e (staple.reader x) (markRef x) where
  reader := Bindery.std.map₂ (std_socket h.use) Bind.reader
  center := by unfold markRef; ustd [std_socket h.use, Bindery.std, Bindery.ref_std]
  pass := by
    filter_upwards [Bindery.master, h] with _ m h
    rw [← h.2.1, ← h.2.2]
    exact m.pass h.1
  within := by
    filter_upwards [Bindery.master, h] with _ m h
    rw [← h.2.1, ← h.2.2]
    exact m.within h.1

lemma open_deep [MarkAPI] [Ceiling] [DAGAPI] :
    Ev (OpenDeep (sky.cell n) cal.P sky.g e
      ((staple.reader x).address (sky.cell n) cal.P sky.g e (markRef x))) := by
  filter_upwards [Bindery.master, h, Ceiling.dome] with _ m h d
  rw [← h.2.1, ← h.2.2]
  erw [OpenDeep, m.ray h.1, m.time h.1]
  exact fun t ht => (d.socket h.1 ht).mono fun _ a =>
    lt_trans (b := (0.104 : ℝ)) a (by norm_num)

lemma photo [MarkAPI] [ReadingAPI] (i : Hy ℤ) {p : Hy Page} {y : Hy Sash}
    (q : Ev (Photo e n (staple.reader x) (markRef x) i y p)) :
    Ev (p.still.title e = i ∧ p.still.sight e = motif x.cord) := by
  filter_upwards [Bindery.master, h, q] with _ m h q
  rw [← h.2.1, ← h.2.2] at q
  rw [← h.2.2, Still.title, q.anchor, q.label, add_eq_right]
  refine ⟨?_, Sight.ext ?_ (q.dir.trans (m.ray h.1))⟩
  · exact m.title h.1
  · simpa only [Generic.Scene.event, Program.event, tx_zero] using!
      congrFun (q.event.trans (m.event h.1)) 0

omit [Bindery] [Cal.Program] in
lemma screen (τ : Hy Trial) :
    Ev ((reel τ n).screen e ((reel τ n).select e (staple.reader x) (markAt τ x)) = silk τ x) := by
  filter_upwards [h] with _ h
  rw [← h.2.1, ← h.2.2]
  exact Bind.screen_eq staple _ _

omit [Bindery] [Cal.Program] [Scope] in
lemma screen_ref :
    Ev (((staple.reader x).address (sky.cell n) cal.P sky.g e (markRef x)).screen
      (sky.cell n) cal.P sky.g e = staple.screen refHue x) := by
  filter_upwards [h] with _ h
  rw [← h.2.1, ← h.2.2]
  exact Bind.screen_eq staple _ _

lemma seam : Ev ((staple.reader x).i = staple.kit.seam e) := by
  filter_upwards [h, Bindery.master] with _ h m
  rw [← h.2.2]
  exact m.works.seam _ h.1

end hasSocket

variable [Colors] [ColorsTrace]

lemma ref_mark : Ev (∀ x, (Colors.face generic x 0).center = markRef x) := by
  filter_upwards [ColorsTrace.center, Bindery.sample] with _ e s x
  rw [e, ← s]; rfl

variable [ColorsOK]

namespace Leaf
open scoped FilterAll
variable [Scale] (l : Leaf τ)
include l

omit [Bindery] in
lemma center (x : Hy Socket) (i : Hy ℤ) :
    Ev ((socketFace τ x i).center = markAt τ x + tx (i * cal.P) 0) := by
  filter_upwards [ColorsOK.face_echo (factory τ.req) x i, ColorsTrace.center, l.sample]
    with _ echo e s
  rw [socketFace, echo, Face.center_echo, e, ← s]; rfl

omit [Bindery] in
lemma shift_phase (x : Hy Socket) (i : Hy ℤ) :
    Ev (∀ y, (socketFace τ x i).phase (y + tx (i * cal.P) 0) =
      (staple.sample (trialHue τ)).U x y) := by
  filter_upwards [ColorsOK.face_echo (factory τ.req) x i, ColorsTrace.phase, l.sample]
    with _ echo e s y
  rw [socketFace, echo]
  simp only [Face.echo, Calendar.time, add_sub_cancel_right, e, ← s]

omit [Bindery] in
lemma slope (x : Hy Socket) (i : Hy ℤ) :
    Ev ((socketFace τ x i).slope (socketFace τ x i).center =
      grad ((staple.sample (trialHue τ)).U x) (markAt τ x)) := by
  filter_upwards [l.center x i, l.shift_phase x i] with _ c p
  funext k
  simp only [c, Face.slope, grad, pd]
  rw [← fderiv_comp_add_right, funext p]

omit [Bindery] in
lemma spun (x : Hy Socket) (i : Hy ℤ) :
    Ev ((bay τ).i (socketFace τ x i).center = (bay τ).i (markAt τ x)) := by
  filter_upwards [l.center x i, l.tilt] with _ c t
  rw [c]; exact congrFun (Echo.shift t.periodic i) _

omit [Bindery] [ColorsTrace] in
lemma face (hx : Ev (x ∈ circuit.sockets)) (i : Hy ℤ) :
    SharpFace (socketFace τ x i) :=
  ((ColorsOK.good l.live.tiny).at_cycle i).sharp hx

omit [Bindery] in
lemma pos [MarkAPI] (hx : Ev (x ∈ circuit.sockets)) (i : Hy ℤ) :
    Ev (let w := socketFace τ x i
        Spin.Pos ((bay τ).i w.center) (covGrad w (w.center 0) (sp w.center)) (silk τ x)) := by
  filter_upwards [l.slope x i, Shaft.rep (l.face hx i) (.refl _), l.spun x i, hx, l.run]
    with _ s v g hx r
  dsimp only
  rw [v, shaft, s, g]
  exact r.pos hx

abbrev ballot [UIdx] (τ : Trial) (n : Node) (x : Socket) (i : ℤ) :=
  (reel τ n).atMark (socketFace τ) x i

variable (h : hasSocket n e x)
include h

omit [Bindery] in
lemma caption (i : Hy ℤ) :
    Ev (Caption (reel τ n) e (staple.reader x) i (ballot τ n x i)) := by
  filter_upwards [l.shift_phase x i, h] with _ p h y
  rw [← h.2.1, ← h.2.2]
  refine ((p y).trans (Bind.phase ..)).trans ?_
  let n := x.bridge circuit
  let r := reel τ n
  change r.μ * (r.caption x.side (staple.reader x) y + r.P * r.offset x.side) =
    r.μ * (r.caption x.side (staple.reader x) y + r.P * (r.offset x.side + i)) - r.μ*r.P*i
  ring

variable [BuiltOK]

lemma bud :
    Bud (markRef x) (markAt τ x) := by
  refine (Bud.join (.refl (h.stencil τ).center) ?_)
  have c : Close .fine (socketFace τ x 0).center
      ((Colors.face generic x 0).center + tx (cal.time 0) 0) :=
    (ColorsOK.good l.live.tiny).timing.near_face h.use 0
  refine c.val.congr ?_
  filter_upwards [l.center x 0, ref_mark] with _ c p
  rw [c, p, Calendar.time, add_sub_add_right_eq_sub]

lemma screen [CellAPI] :
    Bud (staple.screen refHue x) (silk τ x) :=
  (((h.stencil τ).screen (l.sharp h.node) (l.bud h)).rename h.screen_ref).congr (h.screen τ)

variable [Ceiling] [MarkAPI] [DAGAPI]

lemma print_ink (i : Hy ℤ) :
    Print (reel τ n) e (staple.reader x) (markRef x) (markAt τ x) i (ballot τ n x i) :=
  ⟨⟨h.stencil τ, l.bud h, l.face h.use i, l.center x i, l.caption h i⟩, h.open_deep⟩

variable [CellAPI] [TailAPI]

lemma pair {y : Hy Socket} (g : hasSocket n e y) (i : Hy ℤ) :
    PairPeels (reel τ n) e (ballot τ n x i) (ballot τ n y i) (silk τ x) (silk τ y) := by
  refine (l.print_ink h i).pair (l.sharp h.node) (l.print_ink g i) ?_ (h.screen τ) (g.screen τ)
  exact filter_all _ => ⟨(¡(h.seam)).trans (¡(g.seam)).symm, rfl⟩

lemma mint [ReadingAPI] [ReelAPI] [Sky] (i : Hy ℤ) :
    ∃ p : Hy Page, Mint e τ n x i p := by
  obtain ⟨p, s, a⟩ := (l.print_ink h i).page (l.sharp h.node) h.node
  have t := h.photo i a
  exact ⟨p, s, h, a.mono Photo.anchor, t.left, t.right, a.mono Photo.sash⟩

omit h in
lemma thread (m : Ev (n ∈ circuit.nodes)) :
    Thread τ cal.P (bay τ).i (wind τ) (socketFace τ) (silk τ) n (reel τ n) where
  raw := (l.sharp m).toRaw
  period := .of_forall rfl
  geometry := .of_forall rfl
  globalMetric := .of_forall rfl
  rate := .of_forall rfl
  slip := .of_forall rfl
  spin := (l.sharp m).spin
  pair i h g := l.pair h g i

end Leaf

/-! ## Limit of the screen data -/

variable [BuiltOK]

namespace Leaf
variable [Scale] (l : Leaf τ)
include l

lemma frame (hx : Ev (x ∈ circuit.sockets)) (i : Hy ℤ) :
    Bud (refHue.g (markRef x)) ((bay τ).i (socketFace τ x i).center) := by
  obtain ⟨e, h⟩ := socket_end hx
  have v := l.bud h
  have b : Bud (refHue.g (markRef x)) ((bay τ).i (markAt τ x)) := by
    refine Bud.make (by ustd [Bindery.ref_std, v.std]) ?_
    filter_upwards [l.metric, v.fiber, (h.stencil τ).mem] with _ m q t
    have w := (m _ t).tendsto.comp (tendsto_id.prodMk q)
    simp only [Function.comp_def, id_eq] at w
    exact w
  exact b.congr ((l.spun x i).mono Eq.symm)

variable [CellAPI]

lemma both (hx : Ev (x ∈ circuit.sockets)) :
    Bud (staple.screen refHue x) (silk τ x) :=
  let ⟨_, h⟩ := socket_end hx
  l.screen h

lemma size (hx : Ev (x ∈ circuit.sockets)) :
    ‖silk τ x‖ ≲[ly] 1 :=
  have b := (l.both hx).map_const continuous_norm
  (Bud.limit b).limit b.std

variable {k j : Hy Link}

lemma twist_bud (hk : Ev (k ∈ circuit.links)) (i : Hy ℤ) :
    Bud (staple.lr refHue k) (twist (bay τ).i (socketFace τ) (silk τ) k i) :=
  have m (e : End) : Ev (.link k e ∈ circuit.sockets) :=
    hk.mono fun h => circuit.link_mem_sockets.mpr h
  ((l.frame (m .stable) i).prod ((l.both (m .stable)).prod (l.both (m .unstable)))).map_const
    (Spin.contDiff_ratio (m := 0)).continuous

lemma separated [MarkAPI]
    (v : Ev (k ∈ circuit.links ∧ j ∈ circuit.links ∧ k ≠ j ∧ k.src = j.src ∧ k.dst = j.dst))
    (i : Hy ℤ) :
    ‖twist (bay τ).i (socketFace τ) (silk τ) k i ^ 4 -
      twist (bay τ).i (socketFace τ) (silk τ) j i ^ 4‖ ≐[ly] 1 := by
  refine (((l.twist_bud v.left i).prod (l.twist_bud v.right.left i)).map_const
    (((continuous_fst.pow 4).sub (continuous_snd.pow 4)).norm)).order_one ?_
  filter_upwards [Bindery.master, v] with _ m ⟨a,b,c,d,e⟩
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (m.spins _ a _ b c d e))

end Leaf

variable [MarkAPI] [CellAPI] [TailAPI] [DAGAPI] [Ceiling]

theorem makeWarpAPI : WarpAPI where
  panel h :=
    have l := Bindery.leaf h
    ⟨_, l.pos, l.size, l.separated, fun m => ⟨_, l.thread m⟩⟩

theorem makeImprint [ReadingAPI] [ReelAPI] [Sky] : Imprint where
  center := by
    filter_upwards [ref_mark, Bindery.master] with _ r m x hx
    exact (r x).trans (m.event hx)
  mint l h := (Bindery.leaf l).mint h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeWarpAPI SmoothBranching.CPU.Geo.makeImprint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
