module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea.FifthFarSwitch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym

/-! # Unwanted paths (Far.3): the filter

Final part of `Ep.pathCriterion`. This file proves
a uniform bound on normalized duration of bad paths at level one
(`central`). We use skimming/non-skimming to extract actual wires
along the path, between gate interactions. All intervening skimming
kicks are allowed without bound on their number (the chain is
externally finite).

* Shear test on passes through gates (see Switch): pair
  residual with infinitesimal displacement. Change to duct
  labels (`Read.tap`).
* `Wire`: path between gates. Thin wire sharp capture. Thick
  wire backward transport: readings agree in duct labels
  (`echo`) if residual size sufficiently small on arrival.
* `quad`: impossibility of the filtering pattern on
  four consecutive wires. The last turn fixes the small
  residual size, allowing backward transport along both
  previous thick wires; test displacements then silence the
  last nontrivial residual, absurd.
* `catch_wire`: if enough time remains from a gate there
  must be a wire. Thus arbitrarily long wire chains if no
  uniform time bound. Conclusion by `quad` and layout.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea

set_option autoImplicit false

open scoped EvRW VDom

open Purify FarGeo Far Filter Topology Kit
open scoped Accelerate

/-! ## The shear test

Test a harmonic residual reading at a tip against a displacement.
`tap`: only transverse (label) components in duct chart matter,
by small clock component. And we can calculate the label displacement
by the kinematic rule, by differentiating the interface on labels.
-/

lemma jac_channel {b c : X 4 → X 4} {x : X 4} (db : DifferentiableAt ℝ b x)
    (dc : DifferentiableAt ℝ c x) (A : Mat 3) (d : X 3) (P : Mat 3 4) (r : ℝ) (z : X 4) :
    (jac (fun y => A.mv (r • (b y).tail) + d - r • P.mv (c y)) x).mv z =
      r • (A.mv ((jac b x).mv z).tail - P.mv ((jac c x).mv z)) := by
  have a := A.clm.hasFDerivAt.comp x (((X.tailL _).hasFDerivAt.comp x db.hasFDerivAt).const_smul r)
  have e := ((a.add_const d).sub ((P.clm.hasFDerivAt.comp x dc.hasFDerivAt).const_smul r)).fderiv
  rw [jac_mv, jac_mv, jac_mv]
  exact (DFunLike.congr_fun e z).trans (by
    change A.mv (r • _) - r • P.mv _ = _
    rw [Mat.mv_smul, smul_sub]; rfl)

variable [Epoch] {g h i : Gate} {z : Vec}

/-- Infinitesimal displacement z in nominal coordinates:
the corresponding world-coordinate displacement. -/
def Gate.test (g : Gate) [Cur] (z : X 4) := g.co.inv.mv z

lemma Gate.test_bd [SetUp] (g : Gate) (b : K.Bd 0 z) : K.Bd 0 (g.test z) :=
  g.frame.inv.mv₀ b

variable [Ladder] [Match] {u v : Tip g} {R : ℝ} {s t : State}

namespace Tip
variable (f : Tip g)

/-- The same, converted to duct chart at this tip. -/
def image [Cur] (z : X 4) := (jac f.D.back f.s.x).mv (g.test z)

lemma scene : Scene f.D f.s.x := scenes f.foot.toStrip
lemma proj : K.Bd 0 f.L.proj := by
  evrw [f.L_eq]
  exact (g.label f.mem).proj

lemma image_bd (b : K.Bd 0 z) : K.Bd 0 (f.image z) :=
  f.scene.jac_back.mv₀ (g.test_bd b)

lemma image_plane (b : K.Bd 0 z) :
    K.Bd (-a) (f.A.mv (f.image z).tail -
      f.L.proj.mv ((jac g.sill.coords f.s.x).mv (g.test z))) := by
  have s := f.channel.labels f.here
  let F : ℋ (X 4 → X 3) := fun x => f.A.mv (H.val • (f.D.back x).tail) + f.d -
    H.val • f.L.proj.mv (g.sill.coords x)
  have d : K.Bd (-0.99 + a) (jac F f.s.x) := by
    change K.g.Sym _ F _ _ _ at s
    vdom [(s.drift.along_jac_iso (l := ⊤) le_top).val]
  have u := d.mv (g.test_bd b)
  have e : Ev ((jac F f.s.x).mv (g.test z) =
      H.val • (f.A.mv (f.image z).tail -
        f.L.proj.mv ((jac g.sill.coords f.s.x).mv (g.test z)))) := by
    evt [f.scene.back.diff le_top, f.near.coords.uc.diff le_top] with db dc
    exact jac_channel db dc _ _ _ _ _
  vdom [u, e]

/-- Thus we can calculate label displacements at the tip
via the kinematic rule. -/
lemma label_test (b : K.Bd 0 z) {y : ℋ (X 3)} (p : Ev (f.A.mv y = f.L.proj.mv z)) :
    K.Bd (-a) ((f.image z).tail - y) := by
  have d := f.proj.mv (f.near.at_jac.mv (g.test_bd b))
  simp only [Mat.sub_mv, Mat.mv_sub] at d
  have e : Ev (g.co.mv (g.test z) = z) := g.frame.ne.mono fun a => Mat.mv_inv_mv a z
  evrw [e] at d
  have u := f.reg.inv.dom_of_mv f.reg.ne ((f.image z).tail - y)
  simp only [Mat.mv_sub] at u
  evrw [p] at u
  vdom [u, f.image_plane b, d]

end Tip

namespace Read
variable (p : Read u R)

/-- In duct labels. -/
def signal : Vec := note u.s u.P u.I p.n

lemma tiny : ¬ K.Lo 1 (u.res p.n) := by vdom [p.size, p.lt]

lemma mag : K.Mag R p.signal :=
  ⟨u.scene.bias_bd.mpr p.size.bd, u.scene.bias_lo.mpr p.size.lo⟩

lemma freq : K.Mag 1 (freq p.n) := by
  have t := p.tiny
  unfold Tip.res at t
  vdom [t, u.freqF, u.along.mag]

lemma clock : ¬ K.Lo R (p.signal 0) := by
  have c : K.Bd (2 * R - 1) (p.signal 0) := u.scene.clock p.freq p.mag.bd
  vdom [c, p.lt]

lemma audible : ∃ y : X 3, K.Lo R (p.signal.tail ⬝ᵥ y) := by
  obtain ⟨i, e⟩ : ∃ i, Ev (‖p.signal i‖ = ‖p.signal‖) :=
    Ev.exists_finite.mp (.all (IsGreatest.pi_norm p.signal).1)
  have l : K.Lo R (p.signal i) := by vdom [e, p.mag]
  cases i using Fin.cases with
  | zero => exact (p.clock l).elim
  | succ i => exact ⟨Pi.single i 1, by simpa only [dotProduct_single, mul_one] using! l⟩

/-- A silent gate displacement z (pairing below signal level). -/
def Mute (z : Vec) := ¬ K.Lo R (g.test z ⬝ᵥ u.res p.n)

/-- Silence test in label coordinates (y = induced label displacement). -/
lemma tap (b : K.Bd 0 z) {y : ℋ (X 3)}
    (d : Ev (u.A.mv y = u.L.proj.mv z)) :
    p.Mute z ↔ ¬ K.Lo R (p.signal.tail ⬝ᵥ y) := by
  have e : Ev (g.test z ⬝ᵥ u.res p.n =
      p.signal 0 * u.image z 0 + p.signal.tail ⬝ᵥ (u.image z).tail) := by
    have r : Ev ((jac u.D.back u.s.x).tp.mv p.signal = u.res p.n) :=
      u.scene.world_bias
    evrw [← r]
    evt []
    rw [Mat.dot_tp_mv]
    exact X.dot_tail _ _
  have a := p.mag.bd.tail.dot (u.label_test b d)
  simp only [dotProduct_sub] at a
  unfold Mute
  evrw [e]
  constructor <;> intro h <;> vdom! [p.clock, (u.image_bd b).coord 0, h, a]

end Read

lemma Pass.mute (p : Pass u v R) (b : K.Bd 0 z)
    (h : p.left.Mute z) : p.right.Mute z := by
  have d := (g.test_bd b).dot p.same
  simp only [dotProduct_sub] at d
  unfold Read.Mute at *
  vdom! [d, h]

/-! ## Wires -/

omit [Ladder] [Match] in
lemma spot_point [Routing] {x : Vec} {v : ℋ Vertex} {j : ℋ ℤ} (h : Spot (-a) v j x) :
    ¬ K.Lo 0 (x - nominal v j) := by
  vdom [h.dist, (Routing.vertex v j h.valid).1, a_pos]

lemma Gate.Near.point (a : g.Near s.x) (c : Zoom) :
    ¬ K.Lo 0 ((s.N c).pt - gatePt g.addr g.i) := by
  evrw [s.xN c]
  change ¬ K.Lo 0 (s.x - nominal (.gate g.addr) g.i)
  exact spot_point a.spot

/-- Drifting path between two gates with identified wire
(including power-accurate directions). -/
structure Wire (g h : Gate) where
  src : State
  dst : State
  drift : Drift src dst
  start : g.Near src.x
  stop : h.Near dst.x
  p : ℋ Port
  wire : Ev (board.IsWire p)
  left : Ev (p.gate = g.addr)
  right : Ev ((board.dst p).gate = h.addr)
  shift : Ev (g.i + board.shift p = h.i)
  angL : ¬ K.Lo 0 (src.dir - (gateZ p).2)
  angR : ¬ K.Lo 0 (dst.dir - (gateZ (board.dst p)).2)

namespace Wire
variable (w : Wire g h)

def thick := Ev (board.thick w.p)
def thin := Ev (¬ board.thick w.p)

lemma hasOut : Ev (board.HasOut w.p) := w.wire.mono And.left
lemma hasIn : Ev (board.HasIn (board.dst w.p)) := by
  evt [book_wf, w.wire] with f e
  exact f.target _ e

lemma visitL : g.Visit w.p g.i := by
  unfold Gate.Visit Gate.v
  evrw [← w.left]
  evt [w.hasOut] with a
  exact ⟨⟨a, .inl rfl⟩, ite_eq_left rfl⟩

lemma visitR : h.Visit w.p g.i := by
  unfold Gate.Visit Gate.v
  evrw [← w.right, ← w.shift]
  evt [w.wire, book_wf] with a f
  refine ⟨⟨a.1, .inr ?_⟩, ?_⟩
  · unfold Board.arrival
    rw [a.2]
  · simp [Port.birth, f.noLoop _ a]

def tx : ℋ Tx := optic.tx w.p
lemma reg : Tx.Reg K w.tx := { wire_tx _ w.wire with }

def send : Tip g where
  P := w.p
  I := g.i
  s := w.src
  core := w.drift.left
  near := w.start
  visit := w.visitL
  p := w.p
  has := w.hasOut.mono Or.inr
  addr := w.left
  ang := w.angL
  A := Mat.one _
  reg := .one
  d := 0
  channel := by
    unfold Gate.sill
    evrw [← w.left]
    simp only [Mat.one_mv, add_zero]
    exact GateInterfaces.launch _ w.hasOut

def recv : Tip h where
  P := w.p
  I := g.i
  s := w.dst
  core := w.drift.right
  near := w.stop
  visit := w.visitR
  p := board.dst w.p
  has := w.hasIn.mono Or.inl
  addr := w.right
  ang := w.angR
  A := w.tx.A
  reg := ⟨w.reg.linear, w.reg.det⟩
  d := w.tx.d
  channel := by
    unfold Gate.sill
    evrw [← w.right, ← w.shift]
    exact GateInterfaces.receive _ w.wire

lemma different : Ev (w.p.gate ≠ h.addr) := by
  evt [w.right, w.wire, book_wf] with r p f
  rw [← r]
  exact (f.noLoop _ p).symm

lemma sharp (p : w.thin) : K.Bd (-(0.85 * a)) (w.send.s.dir - w.send.track) := by
  obtain ⟨_, _, b, e⟩ := w.drift.surf.reach default
  have ne : Ev ((w.p.gate, g.i) ≠ (h.addr, h.i)) := by
    evt [w.different] with d
    exact fun eq => d (congrArg Prod.fst eq)
  have a := Scan.Capture.sharp e b w.drift.surf.span.bd w.wire p h.valid ne
    (by evrw [w.src.xN default, w.left]; exact w.send.here.mono (by norm_num))
    (w.stop.point _) (by evrw [w.src.dN default]; exact w.angL)
  evrw [w.src.dN default] at a
  evrw [w.left] at a
  change H.Bd _ (w.send.s.dir - w.send.centerDir) at a
  vdom [a, w.send.bearing]

variable (v : Wire h i)

lemma joint : Ev ((board.dst w.p).gate = v.p.gate) := by
  evt [w.right, v.left] with a b
  exact a.trans b.symm

lemma switch (para : Parade w.dst v.src) (pair : Placement.pair Nword w.p v.p) :
    Switch w.recv v.send where
  jump := para
  tracks := by
    evt [w.different, v.left] with d l
    change w.p ≠ v.p
    exact fun e => d (by rw [e, l])
  slots := by
    evt [w.joint v, book_wf, w.hasIn, v.hasOut] with j b p q
    intro e
    exact b.separate _ p (by rwa [Port.ext j e])
  gap := by
    unfold Gate.recipe Gate.slots Gate.v Gate.L
    evrw [← v.left]
    exact pair

lemma step_reg : Step.Reg K (step board optic w.p v.p) := by
  have a := h.clear.step (u := w.recv.k) (v := v.send.k)
    (by evrw [← w.right]; exact w.hasIn.mono And.right)
    (by evrw [← v.left]; exact v.hasOut.mono And.right)
  change Step.Reg K ⟨w.recv.L, v.send.L⟩
  evrw [w.recv.L_eq, v.send.L_eq]
  exact a

/-- Backward transport applies, giving agreement of signals, when
reception has a sufficiently small residual (on a thick wire). -/
lemma echo (wide : w.thick) {S : ℝ}
    (p : Read w.send S) (q : Read w.recv R) (cap : R ≤ 1 - 0.85 * a) :
    S = R ∧ K.Bd (R - dust) (p.signal - q.signal) := by
  have e : K.Bd (R - dust) (p.signal - q.signal) :=
    backward (w.wire.and wide) q.floor cap w.drift w.send.foot w.recv.foot p.tiny q.size.bd
  exact ⟨by vdom [e, p.mag, q.mag], e⟩

/-- Thus silence propagates across such a wire, for matched
displacements (matched by nominal kinematics). -/
lemma mute {p : Read w.send R} {q : Read w.recv R}
    (diff : K.Bd (R - dust) (p.signal - q.signal))
    {z t : Vec} (b : K.Bd 0 z) (c : K.Bd 0 t)
    (e : Ev (w.tx.A.mv (w.send.L.proj.mv z) = w.recv.L.proj.mv t))
    (h : p.Mute z) : q.Mute t := by
  have u := (p.tap b (.all (Mat.one_mv (w.send.L.proj.mv z)))).mp h
  apply (q.tap c e).mpr
  have d := diff.tail.dot (w.send.proj.mv₀ b)
  simp only [X.tail_sub, sub_dotProduct] at d
  vdom! [u, d]

end Wire

omit [Epoch] [Ladder] [Match] in
lemma moves {t : Triple} (h : t.Ok) (v : X 3) :
    t.p.minus.proj.mv (t.dp.mv v) = 0 ∧
    t.pq.A.mv (t.p.plus.proj.mv (t.dp.mv v)) = t.q.minus.proj.mv (t.dq.mv v) ∧
    t.qr.A.mv (t.q.plus.proj.mv (t.dq.mv v)) = t.r.minus.proj.mv (t.dr.mv v) ∧
    t.r.plus.proj.mv (t.dr.mv v) = v := by
  simp [← Mat.mm_mv, h.first, h.pq_match, h.qr_match, h.last]

/-- Four consecutive wires cannot form the filter pattern. -/
lemma quad {j k : Gate} (w : Wire g h) (x : Wire h i) (y : Wire i j) (z : Wire j k)
    (a : Parade w.dst x.src) (b : Parade x.dst y.src) (c : Parade y.dst z.src)
    (test : Placement.filterAt Nword w.p x.p y.p z.p) : False := by
  obtain ⟨R₁, ⟨p⟩⟩ := (w.switch x a test.pq).pass
  obtain ⟨R₂, ⟨q⟩⟩ := (x.switch y b test.qr).pass
  obtain ⟨R, ⟨r⟩⟩ := (y.switch z c test.rs).pass

  -- Sharp capture sets up backward transport on the two thick wires.
  have cap := r.cap (z.sharp (by
    unfold Wire.thin; evt [test.thick] with e; simp [e.2.2]))
  obtain ⟨e, dy⟩ := y.echo (test.thick.mono (·.2.1)) q.right r.left cap
  subst R₂
  obtain ⟨e, dx⟩ := x.echo (test.thick.mono And.left) p.right q.left cap
  subst R₁

  -- Make displacement audible on exit. But it has to be silent!
  obtain ⟨v, sound⟩ := r.right.audible
  let T : ℋ Triple := triple board optic w.p x.p y.p z.p
  have reg : Triple.Reg K T :=
    ⟨w.step_reg x, x.step_reg y, y.step_reg z, x.reg, y.reg, test.transv⟩
  have bp := reg.dp.mv₀ (K.const_bd v)
  have bq := reg.dq.mv₀ (K.const_bd v)
  have br := reg.dr.mv₀ (K.const_bd v)
  have m := reg.ok.mono fun h => moves h v
  simp only [Ev.and_iff] at m
  obtain ⟨zero, pq, qr, last⟩ := m

  have a : p.left.Mute (T.dp.mv v) := by
    have e : Ev (w.recv.A.mv 0 = w.recv.L.proj.mv (T.dp.mv v)) :=
      zero.mono fun e => (Mat.mv_zero _).trans e.symm
    apply (p.left.tap bp e).mpr
    simp only [dotProduct_zero]; vdom []
  have b := x.mute dx bp bq pq (p.mute bp a)
  have c := y.mute dy bq br qr (q.mute bq b)
  have e : Ev (z.send.A.mv v = z.send.L.proj.mv (T.dr.mv v)) :=
    last.mono fun e => (Mat.one_mv _).trans e.symm
  exact (r.right.tap br e).mp (r.mute br c) sound

/-! ## Extracting a chain of actual wires -/

def Printed (s : State) := ∃ u : ℋ ℝ, ¬ K.Lo 0 (s.x - station.mark.x u)

lemma Printed.still (p : Printed s) (r : Rock s t) : Printed t := by
  obtain ⟨u, n⟩ := p
  exact ⟨u, by vdom [n, r.move]⟩

lemma Hop.report (k : Hop Rock s t) :
    Hop Skim s t ∨ (Rock s t ∧ (Printed s ∨ ∃ g : Gate, g.Near s.x)) := by
  cases k with
  | trip L => exact .inl (.trip L)
  | move r =>
    rcases r.mark with a | ⟨v, i, m⟩
    · exact .inl (.move a)
    refine .inr ⟨r, ?_⟩
    rcases split_vertex v with ⟨a, e⟩ | ⟨l, e⟩
    · evrw [e] at m
      exact .inr ⟨⟨a, i, m.valid⟩, m⟩
    · have d := spot_point m
      evrw [e, Season.axis l i] at d
      exact .inl ⟨_, d⟩

/-- Once printed, a drift cannot reach a gate, nor even have
positive normalized duration (strict frequency loss). -/
lemma Printed.barrier (p : Printed s) (d : Drift s t) :
    s.T = t.T ∧ ∀ g : Gate, ¬ g.Near t.x := by
  obtain ⟨u, n⟩ := p
  obtain ⟨c, r⟩ := d.surf.sail.reach default
  evrw [← s.xN default] at n
  have m : K.Mag (t.T - s.T) (Real.exp (t.time - s.time)) := d.surf.span.mag
  have e : s.T = t.T := by
    by_contra h
    have b := Scan.Rates.departure r n (sub_pos.mpr (d.surf.le.lt_of_ne h)) m
    have f := ratio s t default c
    rw [d.left.level, d.right.level, sub_self] at f
    exact b f.2
  rw [e, sub_self] at m
  exact ⟨e, fun g h => Season.knots.print_gate r g.valid n (h.point c) m⟩

lemma Printed.parade (p : Printed s) (q : Parade s t) : s.T = t.T := by
  have h : ∃ u, Printed u ∧ s.T = u.T ∧ Drift u t := by
    induction q with
    | idle k => exact ⟨s, p, rfl, .idle k⟩
    | tail q e k ih =>
      obtain ⟨u, m, h, d⟩ := ih
      rcases e.report with z | ⟨r, z | ⟨g, z⟩⟩
      · exact ⟨u, m, h, d.tail z k⟩
      · exact ⟨_, z.still r, h.trans ((m.barrier d).1.trans r.time.2), .idle k⟩
      · exact ((m.barrier d).2 g z).elim
  obtain ⟨_, m, h, d⟩ := h
  exact h.trans (m.barrier d).1

/-- Thus a long parade catches a gate outside the starting
width ball, after a drift from that ball. -/
lemma catch_gate (q : Parade s t) (long : budget < t.T - s.T) :
    ∃ (r u : State) (h : Gate), K.Bd (-a) (r.x - s.x) ∧ Parade s r ∧
      Drift r u ∧ h.Near u.x ∧ ¬ h.Near s.x ∧ u.T - s.T ≤ budget ∧ Parade u t := by
  have short {r u : State} (n : K.Bd (-a) (r.x - s.x)) (d : Drift r u) :
      u.T - s.T ≤ budget := by
    rw [(later_close n).2]; exact d.surf.sail.bound
  refine Route.pump q (fun u => ∃ r, K.Bd (-a) (r.x - s.x) ∧ Parade s r ∧ Drift r u)
    ⟨s, by vdom [], .idle q.left, .idle q.left⟩ ?_ ?_
  · rintro ⟨r, n, _, d⟩
    exact (long.not_ge (short n d)).elim
  rintro u v p ⟨r, n, b, d⟩ e tail
  have rest := tail.cons e d.right
  rcases e.report with k | ⟨k, pr | ⟨h, m⟩⟩
  · exact .inl ⟨r, n, b, d.tail k tail.left⟩
  · rw [← pr.parade rest] at long
    exact (long.not_ge (short n d)).elim
  by_cases z : h.Near s.x
  · -- restart drift
    exact .inl ⟨v, by vdom [m.sep z, k.move], p.tail e tail.left, .idle tail.left⟩
  exact .inr ⟨r, u, h, n, b, d, m, z, short n d, rest⟩

/-- When starting near one gate, this drift identifies a wire. -/
lemma catch_wire (a : g.Near s.x) (q : Parade s t) (long : budget < t.T - s.T) :
    ∃ (h : Gate) (w : Wire g h), Parade s w.src ∧ w.dst.T - s.T ≤ budget ∧ Parade w.dst t := by
  obtain ⟨r, u, h, dist, b, d, m, far, short, rest⟩ := catch_gate q long
  have n := a.move dist
  have ne : Ev ((g.addr, g.i) ≠ (h.addr, h.i)) := by
    refine (evsplit _).resolve_left fun eq => far ?_
    simp only [Prod.mk.injEq, Ev.and_iff] at eq
    unfold Gate.Near Gate.v
    evrw [← eq.1, ← eq.2]; exact a

  -- Scanner recognition.
  obtain ⟨c, gone⟩ := d.surf.sail.reach default
  obtain ⟨-, l, wire, L, R⟩ := Season.knots.gates gone g.valid h.valid ne (n.point _) (m.point _)
  simp only [Ev.and_iff] at wire
  evrw [r.dN default] at L
  evrw [u.dN c] at R
  obtain ⟨w, left, right, f⟩ := wire
  exact ⟨h, ⟨r, u, d, n, m, l, w, left, right, f, L, R⟩, b, short, rest⟩

def cons (p : Port) (q : ℕ → Port) : ℕ → Port
| 0 => p
| i + 1 => q i

/-- The extracted chain, with an ordinary-sequence-of-ports
record (in ℋ) for using the kinematic test. -/
inductive Tape : Gate → State → ℕ → (ℋ (ℕ → Port)) → Prop
| nil (g : Gate) (s : State) : Tape g s 0 default
| add {g h : Gate} {s : State} {d : ℕ} {p : ℋ (ℕ → Port)}
    (w : Wire g h) (jump : Parade s w.src) (tail : Tape h w.dst d @p) :
    Tape g s (d + 1) (cons w.p p)

lemma debit {d : ℕ} (long : ↑(d + 1) * budget < t.T - s.T) :
    budget < t.T - s.T ∧ ∀ r : State, r.T - s.T ≤ budget → d * budget < t.T - r.T := by
  have nn : 0 ≤ budget := by simpa using (Sail.refl s).bound
  push_cast at long
  constructor
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) nn]
  · intro r b; linarith

lemma tape (d : ℕ) (a : g.Near s.x) (q : Parade s t) (long : d * budget < t.T - s.T) :
    ∃ p, Tape g s d p := by
  induction d generalizing g s with
  | zero => exact ⟨_, .nil g s⟩
  | succ d ih =>
    obtain ⟨_, w, j, b, tail⟩ := catch_wire a q (debit long).1
    obtain ⟨_, p⟩ := ih w.stop tail ((debit long).2 _ b)
    exact ⟨_, .add w j p⟩

namespace Tape
variable {p : ℋ (ℕ → Port)} {d : ℕ}

lemma spec (tape : Tape g s d @p) :
    Ev (WirePath board p d ∧ (0 < d → (p 0).gate = g.addr)) := by
  induction tape with
  | nil => evt []; simp [WirePath]
  | add w _ _ ih =>
    evt [w.wire, w.left, w.right, ih] with a l r ih
    refine ⟨⟨?_, ?_⟩, fun _ => l⟩
    · rintro (_ | i) m
      · exact a
      · exact ih.1.1 i (by omega)
    · rintro (_ | i) m
      · exact r.trans (ih.2 (by omega)).symm
      · exact ih.1.2 i (by omega)

lemma reject (tape : Tape g s d @p) (i : ℕ) (m : i + 3 < d) :
    ¬ Placement.filterAt Nword (p i) (p (i + 1)) (p (i + 2)) (p (i + 3)) := by
  induction i generalizing g s d p with
  | succ i ih =>
    cases tape with
    | nil => omega
    | add _ _ t => exact ih t (by omega)
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 4 := ⟨d - 4, by omega⟩
    cases tape with | add w _ tail =>
    cases tail with | add x a tail =>
    cases tail with | add y b tail =>
    cases tail with | add z c _ =>
    exact quad w x y z a b c

end Tape

lemma central : Bound Parade := by
  obtain ⟨d, f⟩ := filter_gap
  refine ⟨↑(d + 1) * budget, ?_⟩
  intro s t q
  by_contra! h
  obtain ⟨_, _, _, -, -, -, a, -, b, r⟩ := catch_gate q (debit h).1
  obtain ⟨p, k⟩ := tape d a r ((debit h).2 _ b)
  obtain ⟨i, h⟩ := f p (k.spec.mono And.left)
  exact k.reject i (by omega) h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea
