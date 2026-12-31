module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkMapAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkQuart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Cost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkSpots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketGreenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Clamps on all mark copies

Ck2–4. Production of routed signals in the chamber, beginning with
actual clamp operations. A single construction (`Lens`) serves all
clamps:

* for `sampled`, receiving from a field;
* for `feed`, feeding data through a slightly wider clamp;
* for `send`, clamping on emission.

Implement the clamps by masks and position cutoffs, and glue across
all copies using `spot`. Then compose with the physical quartic and
wave operators. All these operations have exact linearity
(respectively multilinearity), even on arbitrary fields.

Key to subsequent proofs are the narrow detection rules:
`through` (from a detection at the output backtrack a little packet
through the clamp; this also forces us within aperture) and
`invisible` (no effect strictly inside the aperture). In particular,
reinserting a sampled signal through the feed clamp recovers the
`Hot` piece of the field.

Also here: actual `TouchAPI`, coarse costs and paths, the starting
source prices, and a criterion for dropping the feed clamp when
computing the quartic source at a point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Mapper

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Grow Ultra.ShowStd Ultra.UPar

open Ultra Param Code Cal
open Ribbons (mark)
open scoped ContDiff

/-! ## One clamp -/

abbrev Select := Gate → ℤ → Prop

def all : Select := fun _ _ => True

inductive Lens where
  | sampled (s : Shelf) (j : Fin 4)
  | feed (s : Shelf) (j : Fin 4)
  | send

namespace Lens

def shelf : Lens → Shelf
  | sampled s _ | feed s _ => s
  | send => .logic

/-- Scaling at this clamp (in powers of the local h). -/
@[upar_def] def price : Hy (Lens → ℝ) :=
  fun
  | sampled s _ => -s.price
  | feed s _ => s.price
  | send => 0

def aperture : Lens → ℝ
  | sampled .. => 1
  | feed .. => 0.90
  | send => 0.70

@[upar_def] def radius : Hy (Lens → ℝ) :=
  fun
  | sampled .. => σ0
  | feed .. => 0.85 * σ0
  | send => 0.70 * σ0

variable [Device] [Annual] [Ribbons] [Filters] [UIdx]

def face : Lens → Gate → ℤ → Face
  | sampled _ j | feed _ j => fun g i => inFace g i j
  | send => outFace

def region (l : Lens) (g : Gate) (i : ℤ) : Beam → Prop :=
  catchFace (gateH g i) σ0 (l.face g i) l.aperture

end Lens

@[upar_def] def floor : Hy ℝ := 0.72 * σ0

/-- Field to mask. The extra position cutoff before the packet mask
makes this a convenient choice of folded physical source. -/
def folded [Device] [Annual] [Ribbons] [UIdx]
    (g : Gate) (i : ℤ) (f : CFld) : CFld :=
  stampCut floor g i • f

namespace Lens

variable [Device] [Annual] [Ribbons] [Filters] [UIdx]

def masked (l : Lens) (g : Gate) (i : ℤ) (f : CFld) : CFld :=
  scopeMask (l.region g i) (folded g i f)

open Classical in
def field (l : Lens) (sel : Select) (f : CFld) (g : Gate) (i : ℤ) : CFld :=
  if g.shelf = l.shelf ∧ sel g i then (gateH g i ^ l.price) • l.masked g i f else 0

lemma field_add (l : Lens) (sel : Select) (f f' : CFld) :
    l.field sel (f + f') = l.field sel f + l.field sel f' := by
  funext g i
  simp only [field, masked, folded, Pi.add_apply, smul_add, map_add]
  split <;> simp

lemma field_smul (l : Lens) (sel : Select) (r : ℝ) (f : CFld) :
    l.field sel (r • f) = r • l.field sel f := by
  funext g i
  simp only [field, masked, folded, Pi.smul_apply]
  split
  · rw [smul_comm _ r f, LinearMap.map_smul_of_tower, smul_comm]
  · rw [smul_zero]

variable [Built]

/-- Select a family of gateway copies; apply cutoffs, clamp and scaling; assemble. -/
def op (l : Lens) (sel : Select) : CFld →ₗ[ℝ] CFld where
  toFun f := spot l.radius (l.field sel f)
  map_add' _ _ := by rw [field_add, spot_add]
  map_smul' _ _ := by rw [field_smul, spot_smul]; rfl

lemma op_split (l : Lens) (a b c : Select)
    (split : ∀ g i, a g i ↔ b g i ∨ c g i) (disj : ∀ g i, b g i → ¬ c g i) (f : CFld) :
    l.op a f = l.op b f + l.op c f := by
  have : l.field a f = l.field b f + l.field c f := by
    funext g i
    by_cases hb : b g i
    · simp [field, split, hb, disj g i hb]
    · by_cases hc : c g i <;> simp [field, split, hb, hc]
  change spot l.radius (l.field a f) = _
  rw [this, spot_add]
  rfl

end Lens

/-! ## Routing -/

def enabled [Schedule] : Hy Select := fun g i => emit g i ≠ none

def side : Bool → CFld →ₗ[ℝ] CFld
  | true => .id
  | false => (starLinearEquiv ℝ).toLinearMap

def arm (j : Fin 4) : CFld →ₗ[ℝ] CFld where
  toFun f := if j < 2 then f else star f
  map_add' _ _ := by split <;> simp
  map_smul' _ _ := by split <;> simp

def sides : CFld →ₗ[ℝ] CFld := side true + side false

def real : CFld →ₗ[ℝ] Fld := (2 : ℝ) • ofCFld

lemma toCFld_twiceReal (f : CFld) : toCFld (twiceReal f) = sides f := by
  change toCFld ((2 : ℝ) • ofCFld f) = f + star f
  rw [map_smul, toCFld_ofCFld, ← Complex.coe_smul, smul_smul]
  norm_num

section
variable [Built] [Device] [Annual] [Ribbons] [Filters]

def receive [UIdx] (s : Shelf) : CFld →ₗ[ℝ] Terms :=
  LinearMap.pi fun j => (Lens.sampled s j).op all

def input [UIdx] (s : Shelf) : Terms →ₗ[ℝ] Terms :=
  LinearMap.pi fun j => ((Lens.feed s j).op all).comp (LinearMap.proj j)

@[instance_reducible] def touch : Touch where
  sample := fun s P => receive s (toCFld P)
  widen := fun s => input s
  flare := Lens.send.op all

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Mapper.touch

variable [Quartic]

/-- Quartic source produced at gates from one shelf of inputs.
Same construction for routing (logic) or writing. -/
def source [UIdx] (n : Fld) (s : Shelf) (E : Terms) : CFld :=
  qRoot n (orient (input s E))

/-- Selected, positive emission. -/
def launch [UIdx] (n : Fld) (sel : Select) (E : Terms) : CFld :=
  Lens.send.op sel (source n .logic E)

variable [GreenOps]

def land [UIdx] (n : Fld) (s : Shelf) : CFld →ₗ[ℝ] Terms :=
  (receive s).comp ((green n).restrictScalars ℝ)

def route [UIdx] (sel : Select) (n : Fld) (s : Shelf) (E : Terms) : Terms :=
  land n s (sides (launch n sel E))

lemma route_split [UIdx] (a b c : Select)
    (split : ∀ g i, a g i ↔ b g i ∨ c g i) (disj : ∀ g i, b g i → ¬ c g i)
    (n : Fld) (s : Shelf) (E : Terms) :
    route a n s E = route b n s E + route c n s E := by
  unfold route launch
  rw [Lens.send.op_split a b c split disj, map_add, map_add]

@[instance_reducible] def signals [Schedule] : Signals where
  qOut := route all
  qSched := route enabled
  writing := fun n E => twiceReal (source n .write E)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Mapper.signals

attribute [local instance] touch signals

section

variable [Schedule]

lemma route_off [UIdx] (n : Fld) (s : Shelf) (E : Terms) :
    route (fun g i => emit g i = none) n s E = qOut n s E - qSched n s E := by
  rw [eq_sub_iff_add_eq]
  exact (route_split all _ enabled (fun _ _ => iff_of_true trivial (em _))
    (fun _ _ h e => e h) n s E).symm

lemma route_real [UIdx] (n : Fld) (star : ∀ f, star (green n f) = green n (star f))
    (s : Shelf) (E : Terms) :
    qOut n s E = Touch.sample s (restrictG (green n) (hail n E)) := by
  change land n s (sides (launch n all E)) =
    receive s (toCFld (restrictG (green n) (twiceReal (launch n all E))))
  rw [toCFld_restrictG star, toCFld_twiceReal]
  rfl

end

section

variable [Drum] [RootOK]

omit [GreenOps] in
lemma source_linear :
    Ev (∀ n s, ∃ m : MultilinearMap ℝ (fun _ : Fin 4 => CFld) CFld, source n s = m) := by
  filter_upwards [RootOK.multilinear] with _ h n s
  obtain ⟨m, hm⟩ := h n
  refine ⟨(m.restrictScalars ℝ).compLinearMap
    (fun j => (arm j).comp ((Lens.feed s j).op all)), ?_⟩
  funext E
  rw [source, hm]
  rfl

lemma route_linear (sel : Hy Select) :
    Ev (∀ n s, ∃ m : MultilinearMap ℝ (fun _ : Fin 4 => CFld) Terms, route sel n s = m) := by
  filter_upwards [source_linear] with _ h n s
  obtain ⟨m, hm⟩ := h n .logic
  refine ⟨(land n s).compMultilinearMap (sides.compMultilinearMap
    ((Lens.send.op sel).compMultilinearMap m)), ?_⟩
  funext E
  rw [route, launch, hm]
  rfl

lemma write_linear [Schedule] :
    Ev (∀ n, ∃ m : MultilinearMap ℝ (fun _ : Fin 4 => CFld) Fld, writing n = m) := by
  filter_upwards [source_linear] with _ h n
  obtain ⟨m, hm⟩ := h n .write
  refine ⟨real.compMultilinearMap m, ?_⟩
  funext E
  change twiceReal (source n .write E) = _
  rw [hm]
  rfl

end

end

/-! ## Apertures -/
@[upar_def] def freq (q : ℝ) := 0.994 + 0.002 * q
@[upar_def] def width (q : ℝ) : Hy ℝ := 0.90 * q * σ0
@[upar_def] def angle (q : ℝ) : Hy ℝ := 0.20 * q * σ0

section
variable [Scale]

def High (q : Hy ℝ) (v : Hy (V 4)) : Prop := hh ^ (-q) ≲[sub] ‖v‖

/-- Relaxed (`sub`-loss) version of `catchFace`.
Used to express a necessary condition **on the exact beam** for a
signal to be detected after masking. -/
structure Cone (q : ℝ) (f : Hy Face) (b : Hy Beam) : Prop where
  high : High (freq q) b.k
  pos : Mic (width q) f.center b.x
  dir : Cost (angle q) (dirErr b.k f.stamp.k)

variable [Fact Scale.Ok]
  {q r : ℝ} {f : Hy Face} {b b' : Hy Beam} {h : Hy ℝ}

lemma High.mono {u v : Hy ℝ} {k : Hy (V 4)} (hi : High u k) (e : Ev (v ≤ u)) :
    High v k := (scaleOk.rpow_le (e.mono neg_le_neg)).trans hi

lemma Cone.mono (c : Cone q f b) (le : r ≤ q) : Cone r f b := by
  have le : Ev (r ≤ q) := ev_const.mpr le
  exact ⟨c.high.mono (by upar [le]), c.pos.mono (by upar [le]), c.dir.mono (by upar [le])⟩

lemma power {p : Hy ℝ} (eh : ExactCost 1 h) (sp : Std YY p) :
    ExactCost p (h ^ p) := by
  simpa only [one_mul] using eh.rpow sp

lemma cone_of_catch (eh : ExactCost 1 h) (qp : 0 < q)
    (hc : Ev (catchFace h σ0 f q b)) :
    Cone q f b := by
  have pos : Cost (width q) (b.x - f.center) := (power eh (by show_std [])).cost.of_le
    (hc.mono fun e => e.1)
  have qp : Ev (0 < q) := ev_const.mpr qp
  refine ⟨?_, Mic.of_pos (by show_std []) (by upar [qp]) pos, Cost.of_real ?_⟩
  · exact (power eh (by show_std [])).lower.trans
      (.of_le ((power eh (by show_std [])).pos.mono le_of_lt) (hc.mono fun e => e.2.2))
  · refine Budget.Bound.trans (.of_le (.of_forall (dirErr_nonneg ..)) ?_)
      (power eh (by show_std [])).upper
    exact hc.mono fun e => e.2.1

lemma Cone.catch (c : Cone q f b) (lt : r < q) (eh : ExactCost 1 h) :
    Ev (catchFace h σ0 f r b) := by
  have lt : Ev (r < q) := ev_const.mpr lt
  have pos : Cost (width q) (b.x - f.center) := c.pos.bound
  have p := pos.norm_lt (power (p := width r) eh (by show_std [])) (by upar [lt])
    (by show_std []) (by show_std [])
  have d := c.dir.lt (power (p := angle r) eh (by show_std [])) (by upar [lt])
    (by show_std []) (by show_std [])
  have g : h ^ (-freq r) ≺[sub] ‖b.k‖ :=
    fun e => (scaleOk.rpow_lt_rpow (a := -freq r) (b := -freq q) (by show_std [])
      (by show_std [])).mpr (by upar [lt]) (Budget.Bound.trans c.high
        (e.trans (power eh (by show_std [])).upper))
  filter_upwards [p, d, g.strict.lt] with _ p d g
  rw [abs_norm] at g
  exact ⟨p.le, d.le, (le_abs_self _).trans g.le⟩

lemma cone_of_hot (hot : Hot f b) : Cone 2 f b :=
  ⟨High.mono (u := 0.999) hot.1 (by upar),
    hot.2.1.mono (by upar), (Cost.of_real hot.2.2).mono (by upar)⟩

lemma Cone.matches' (c : Cone q f b) (le : 0.70 ≤ q) : Matches f b :=
  let c' := c.mono le
  ⟨c'.high.mono (v := 0.994) (by upar), c'.pos.mono (by upar),
    (c'.dir.mono (by upar)).real⟩

variable {v w : Hy (V 4)} {p d : Hy ℝ}

lemma High.transfer (hi : High p v) (err : Cost d (v - w))
    (sp : Std YY p) (sd : Std YY d) (lt : Ev (-p < d)) : High p w := by
  have err := err.strict (ExactCost.base _) lt sd (sp.map (-·))
  unfold High at *
  vgrow! [hi, err]

lemma High.dir (hi : High p v) (err : Cost d (v - w)) :
    Cost (d + p) (dirErr v w) := by
  have le : Ev (dirErr v w * ‖v‖ ≤ 2 * ‖v - w‖) := .of_forall (dirErr_le ..)
  have pos : Ev (0 ≤ dirErr v w) := .of_forall (dirErr_nonneg ..)
  unfold High at hi
  apply Cost.of_real
  ugrow [hi, le, pos, scaleOk.pos, err.bound]

omit [Fact Scale.Ok] in
lemma dir_rev (c : Cost p (dirErr v w)) : Cost p (dirErr w v) :=
  c.congr (.of_forall (dirErr_symm ..))

omit [Fact Scale.Ok] in
lemma dir_tri {z : Hy (V 4)} (c : Cost p (dirErr v w)) (c' : Cost p (dirErr w z)) :
    Cost p (dirErr v z) :=
  (c.add c').of_le (.of_forall (by
    intro; rw [Real.norm_of_nonneg (dirErr_nonneg ..)]; exact dirErr_triangle ..))

lemma Cone.transfer (c : Cone q f b) (q1 : 0.70 ≤ q) (q2 : q ≤ 2)
    (dx : Mic (1 / 3) b.x b'.x) (dk : Cost (-(2 / 3)) (b.k - b'.k)) : Cone q f b' := by
  have q1 : Ev (0.70 ≤ q) := ev_const.mpr q1
  have q2 : Ev (q ≤ 2) := ev_const.mpr q2
  exact ⟨c.high.transfer dk (by show_std []) (by show_std []) (by upar [q1]),
    c.pos.trans (dx.mono (by upar [q2])),
    dir_tri ((dir_rev (c.high.dir dk)).mono (by upar [q1, q2])) c.dir⟩

namespace Lens

def clear : Lens → ℝ
  | sampled .. | send => 2
  | feed .. => 1

omit [Scale] [Fact Scale.Ok]

lemma aperture_lo (l : Lens) : 0.70 ≤ l.aperture := by cases l <;> norm_num [aperture]

lemma aperture_hi (l : Lens) : l.aperture < l.clear := by cases l <;> norm_num [aperture, clear]

lemma clear_hi (l : Lens) : l.clear ≤ 2 := by cases l <;> norm_num [clear]

lemma radius_lo (l : Lens) : Ev (0 < l.radius) := by cases l <;> upar

lemma radius_hi (l : Lens) : Ev (l.radius < width l.clear) := by
  cases l <;> simp only [clear] <;> upar

end Lens

/-! ## Sharp frequency band by projection -/

omit [Fact Scale.Ok]

omit [Scale] in
lemma pin {α : Type*} [Finite α] (j : Hy α) : ∃ i : α, Ev (j = i) := by
  by_contra! h
  have : Ev (∀ i : α, j ≠ i) := Filter.eventually_all.mpr fun i => ev_not.mpr (h i)
  obtain ⟨_, hi⟩ := this.exists
  exact hi _ rfl

lemma det_row (M : Hy (Mat 4 4)) (row : ∀ i : Fin 4, Cost 0 (M i))
    (h : Cost p v) (j : Fin 4) :
    Cost p (M.updateRow j v).det := by
  let D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => V 4) ℝ :=
    ⟨Matrix.detRowAlternating.toMultilinearMap, continuous_id.matrix_det⟩
  have z : Cost 0 (∏ i ∈ Finset.univ.erase j, ‖M.updateRow j v i‖) := by
    apply Cost.prod_unit (.const _)
    intro i mem
    obtain ⟨k, hk⟩ := pin i
    apply (row k).norm.of_eq
    filter_upwards [mem, hk] with _ hm he
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hm), he]
  apply ((Cost.const ‖D‖).mul_left (h.norm.mul_right z)).of_le
  apply Ev.of_forall
  intro
  have t := D.le_opNorm (M.updateRow j v)
  rwa [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Matrix.updateRow_self] at t

lemma cost_sum {E : Type*} [SeminormedAddCommGroup E] {v : Hy (Fin 4 → E)}
    (h : ∀ i : Fin 4, Cost p (v i)) : Cost p (∑ i, v i) := by
  apply Cost.sum (.const _)
  intro i _
  obtain ⟨k, hk⟩ := pin i
  exact (h k).of_eq (hk.mono fun e => by rw [e])

lemma project (M : Hy (Mat 4 4)) (row : ∀ i : Fin 4, Cost 0 (M i)) (det : 1 ≲[sub] M.det)
    {u : Hy (Fin 4 → ℝ)} (h : Cost p (∑ i, u i • M i)) (j : Fin 4) :
    Cost p (u j) := by
  have bd := (det_row M row h j).real
  simp only [Matrix.det_updateRow_sum, smul_eq_mul] at bd
  apply Cost.of_real
  ugrow [bd, det]

def stretch (v w : V 4) : ℝ := ‖v‖ * ‖w‖⁻¹

lemma parallel (bd : Cost 0 v) (angle : Cost p (dirErr v w)) :
    Cost p (v - stretch v w • w) := by
  apply (bd.norm.mul_left angle).of_le
  apply Ev.of_forall
  intro
  rw [dirErr, ← Real.norm_of_nonneg (norm_nonneg v), ← norm_smul, smul_sub,
    Real.norm_of_nonneg (norm_nonneg v), stretch, ← smul_smul]
  by_cases e : v = 0
  · simp [e]
  rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr e)]

def sign (j : Fin 4) : ℝ := if j < 2 then 1 else -1

def signed (u : Fin 4 → V 4) := ∑ i, sign i • u i

lemma signed_cost {u : Hy (Fin 4 → V 4)} (bd : ∀ i : Fin 4, Cost 0 (u i)) :
    Cost 0 (signed u) := cost_sum (fun i => (Cost.const _).smul_left (bd i))

/-- At an emitting gate, suppose the four frequencies match the directions
of their arms, and the signed sum matches the outgoing direction.
One good *frequency vector* estimate then gives a good outgoing one. -/
lemma one_arm (M : Hy (Mat 4 4)) (row : ∀ i : Fin 4, Cost 0 (M i)) (det : 1 ≲[sub] M.det)
    {u : Hy (Fin 4 → V 4)} (bd : ∀ i : Fin 4, Cost 0 (u i))
    (arms : ∀ i : Fin 4, Cost p (dirErr (u i) (M i)))
    (sum : Cost p (dirErr (signed u) (signed M)))
    {j : Fin 4} (arm : Cost p (u j - M j)) :
    Cost p (signed u - signed M) := by
  let α : Hy ℝ := stretch (signed u) (signed M)
  let β : Hy (Fin 4 → ℝ) := fun i => if i = j then 1 else stretch (u i) (M i)
  have whole : Cost p (signed u - α • signed M) := parallel (signed_cost bd) sum
  have part (i : Fin 4) : Cost p (u i - β i • M i) := by
    by_cases e : i = j
    · rw [e]
      simpa only [β, ↓reduceIte, one_smul] using arm
    · simpa only [β, ite_eq_right e] using parallel (bd i) (arms i)
  have comb : Cost p (∑ i, (α * sign i - sign i * β i) • M i) := by
    refine ((cost_sum fun i => (Cost.const (sign i)).smul_left (part i)).sub whole).congr
      (.of_forall ?_)
    intro
    simp only [smul_sub, signed, Finset.smul_sum, Finset.sum_sub_distrib, smul_smul, sub_smul,
      sub_sub_sub_cancel_left]
  have diff : Cost p (α - 1) := by
    have raw := project M row det comb j
    exact raw.of_norm_eq (.of_forall (by
      intro
      simp only [β, ↓reduceIte, mul_one, ← sub_one_mul, norm_mul]
      by_cases e : j < 2 <;> simp [sign, e]))
  exact whole.tri ((diff.smul_right (signed_cost row)).congr
    (.of_forall (by intro; rw [sub_smul, one_smul])))

end

/-! ## Backtracking a narrow detection -/

section

variable [Clock] [Scale] [Drum]
  {F G : Hy CFld} {x : Hy (V 4)} {b : Hy Beam} {p d : Hy ℝ}

/-- A narrow detection at an admissible price and position. -/
structure Hit (F : Hy CFld) (b : Hy Beam) (d : Hy ℝ) : Prop where
  ch : InCh b.x
  std : Std YY d
  test : Narrow F b d

namespace Hit

lemma ok (h : Hit F b d) : Scale.Ok := h.ch.ok

lemma zero (h : Hit 0 b d) : False := not_narrowK_zero h.ok h.test

lemma congr (h : Hit F b d) (e : Ev (F = G)) : Hit G b d :=
  ⟨h.ch, h.std, h.test.congr_ev e⟩

lemma add (h : Hit (F + G) b d) : Hit F b d ∨ Hit G b d :=
  h.test.of_add.imp (.mk h.ch h.std) (.mk h.ch h.std)

lemma sub (h : Hit (F - G) b d) : Hit F b d ∨ Hit G b d :=
  h.test.of_sub.imp (.mk h.ch h.std) (.mk h.ch h.std)

lemma sum {α : Type} {s : Finset α} {F : Hy (α → CFld)}
    (h : Hit (∑ j ∈ s, F j) b d) : ∃ j ∈ s, Hit (F j) b d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty] at h
    exact h.zero.elim
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj] at h
    rcases h.add with h | h
    · exact ⟨_, Finset.mem_insert_self j s, h⟩
    obtain ⟨k, hk, h⟩ := ih h
    exact ⟨k, Finset.mem_insert_of_mem hk, h⟩

lemma of_star (h : Hit (star F) b d) : Hit F b.neg d :=
  ⟨h.ch, h.std, (narrow_star_iff h.ok).mp h.test⟩

lemma side {v : Bool} (h : Hit (side v F) b d) : Hit F (b.polar v) d := by
  cases v
  · exact of_star h
  · exact h

lemma smul {z : Hy ℝ} (h : Hit (z • F) b d) (c : Cost p z) (sp : Std YY p) :
    Hit F b (d - p) := by
  refine ⟨h.ch, by show_std [h.std, sp], ?_⟩
  apply NarrowK.of_smul_cost _ h.ok c.ofReal
  exact h.test.congr_ev (.of_forall (by intro; rw [← Complex.coe_smul]; rfl))

variable [BoxChartAPI]

lemma localize (h : Hit F b d)
    (e : ∀ x : Hy (V 4), Mic (1 / 3) b.x x → Ev (F x = G x)) : Hit G b d :=
  ⟨h.ch, h.std, h.test.congr h.ch e⟩

lemma support (h : Hit F b d) :
    ∃ x : Hy (V 4), Mic (1 / 3) b.x x ∧ Ev (F x ≠ 0) := by
  by_contra! e
  exact (h.localize fun x m => by
    simpa using ev_not.mpr (e x m)).zero

lemma price (h : Hit F b d) (cd : Ev (ContDiff ℝ ∞ F)) (sp : Std YY p)
    (v : ∀ x : Hy (V 4), Mic (1 / 3) b.x x → Cost p (F x)) :
    Ev (p ≤ d) := by
  upar [h.test.price h.ch h.std sp
    (fun _ _ => cd.mono fun c => c.continuous.continuousAt) v]

variable [FocusTheory]

lemma band (h : Hit F b d) (t : MicTyped (1 / 3) 1 F b.x) :
    Cost (-1) b.k := by
  have v := h.test.freq h.ch h.std (.const _) (by upar) t
  rwa [show max ((1 : ℝ) / 3) 1 = 1 by norm_num] at v

lemma freq (h : Hit F b d) (t : MicTyped (1 / 3) 1 F b.x) :
    ∃ u : Hy ℝ, Freq b.k u ∧ Ev (u ≤ 1) := by
  obtain ⟨u, f⟩ := Freq.exists h.ok (((h.band t).bound.mono sub_le_powb).trans
    (h.ok.powb_rpow (.const _)).1)
  exact ⟨_, f, (f.bound_iff h.ok (.const _) (by upar)).mp (h.band t)⟩

lemma shear [TestAPI] (h : Hit F b d) (t : MicTyped (1 / 3) 1 F b.x)
    {b' : Hy Beam} (c : BeamClose b b') : Cost (-(2 / 3)) (b'.k - b.k) := by
  obtain ⟨u, f, e⟩ := h.freq t
  exact (c.shear h.ch f).trans (h.ok.rpow_le (e.mono
    fun e => neg_le_neg <| max_le (by norm_num) (by linarith only [e])))

lemma strip {w : Hy (V 4 → ℝ)} (h : Hit (w • F) b d)
    (t : MicTyped (1 / 3) 1 F b.x) (slow : ∀ x : Hy (V 4), Typed (1 / 3) 0 w x) :
    Hit F b d := by
  refine ⟨h.ch, h.std, ?_⟩
  have := h.ok.fact
  have n : Narrow (fun x => (w x : ℂ) • F x) b d :=
    h.test.congr_ev (.of_forall (by intro; ext x; rw [Complex.coe_smul]; rfl))
  simpa only [sub_zero] using n.of_smul_slow h.ch h.std (.const _)
    (fun x _ => (slow x).map Complex.ofRealCLM) (t.mod h.ok)

lemma cost (hx : InCh x) (t : MicTyped (1 / 3) 1 F x) (sp : Std YY p)
    (ban : ∀ k : Hy (V 4), ¬ Hit F ⟨x, k⟩ (p + 4)) : Cost p (F x) := by
  by_contra bad
  obtain ⟨k, n⟩ := exists_narrowK ℂ hx sp (.const _) (by upar) t
    (Budget.StrictBound.bound bad)
  norm_num at n
  exact ban k ⟨hx, by show_std [sp], n⟩

lemma tiny (hx : InCh x) (t : MicTyped (1 / 3) 1 F x)
    (ban : ∀ (k : Hy (V 4)) (d : Hy ℝ), ¬ Hit F ⟨x, k⟩ d) : ‖F x‖ ≺[powb] 1 :=
  hx.ok.negl_iff.mpr fun _ sp => cost hx t sp fun k => ban k _

end Hit
end

/-! ## Admissible inputs -/

section
variable [Clock] {F G : Hy CFld}

def Admits (F : Hy CFld) : Prop := ∃ p : Hy ℝ, Std YY p ∧ Ch 1 p F

lemma Admits.sharpen [ClockOK] {d : Hy ℝ} (h : Admits F) (sd : Std YY d)
    (v : ∀ [Scale] (x : Hy (V 4)), InCh x → Cost d (F x)) :
    Ch 1 d F := by
  obtain ⟨p, sp, c⟩ := h
  exact c.sharpen sp sd (by upar) v

lemma Admits.cd (h : Admits F) : Ev (ContDiff ℝ ∞ F) :=
  let ⟨_, _, c⟩ := h; c.cd

variable [Scale]

lemma Admits.window (h : Admits F) {c : Hy ℝ} : WaveWindow c F :=
  let ⟨_, sp, ch⟩ := h; ch.waveWindow sp

lemma Admits.mic [ClockOK] (h : Admits F) {x : Hy (V 4)} (hx : InCh x) :
    MicTyped (1 / 3) 1 F x := h.window.micTyped hx

end

/-! ## The assembled clamp -/

namespace Lens

variable {l : Lens} {F : Hy CFld} {p d : Hy ℝ} {g : Hy Gate} {i : Hy ℤ}
  {x : Hy (V 4)} {sel : Hy Select} {b : Hy Beam}

lemma clear_floor (l : Lens) : Ev (floor < width l.clear) := by
  cases l <;> simp only [clear] <;> upar

lemma width_third (l : Lens) : Ev (width l.clear ≤ 1 / 3) := by
  cases l <;> simp only [clear] <;> upar

lemma radius_third (l : Lens) : Ev (l.radius ≤ 1 / 3) := by cases l <;> upar

lemma radius_one (l : Lens) : Ev (l.radius ≤ 1) := by cases l <;> upar

lemma std (l : Lens) : Std YY l.radius := by show_std []

lemma price_std (l : Lens) : Std YY l.price := by show_std []

variable [Device] [Built] [Annual] [Ribbons]

structure On [Scale] (l : Lens) (sel : Hy Select) (g : Hy Gate) (i : Hy ℤ) : Prop
    extends StampOn l.shelf g i where
  selected : Ev (sel g i)

omit [Annual] in
lemma center [Scale] [StampOK] (s : StampOn l.shelf g i) :
    Ev ((l.face g i).center = mark g i) := by
  cases l
  · exact s.inCenter _
  · exact s.inCenter _
  · exact s.outCenter

def rate (l : Lens) : Hy (Gate → ℤ → ℝ) :=
  fun g i => gateH g i ^ l.price

omit [Built] in
lemma folded_cd {F : Hy CFld} (c : Ev (ContDiff ℝ ∞ F)) :
    Ev (ContDiff ℝ ∞ (folded g i F)) :=
  c.mono fun h => (chi_smooth ..).smul h

section
variable [Drum] [Filters] [MaskAPI]

omit [Built] in
lemma field_cd : Ev (ContDiff ℝ ∞ (l.field sel F g i)) := by
  filter_upwards [MaskAPI.smooth] with _ h
  unfold field; split
  · exact (h _ _).const_smul (gateH g i ^ l.price)
  · exact contDiff_const

end

variable [Program] [AnnualOK]

section
variable [Scale]

omit [Ribbons] in
lemma gate_exact (s : Stamp g i) : ExactCost 1 (gateH g i) := by
  have := s.ok.fact
  refine ExactCost.scale.of_same (s.alive.gateH_pos _) ?_
  exact ⟨(s.alive.gateH_same _).1.mono level_le_sub, (s.alive.gateH_same _).2.mono level_le_sub⟩

omit [Ribbons] in
lemma rate_exact (l : Lens) (s : Stamp g i) : ExactCost l.price (l.rate g i) :=
  haveI := s.ok.fact
  power (gate_exact s) l.price_std

lemma floor_type (s : Stamp g i) (x : Hy (V 4)) : Typed (1 / 3) 0 (stampCut floor g i) x :=
  haveI := s.ok.fact
  (s.cut (by show_std []) x).mono_p (by upar)

lemma folded_type (s : Stamp g i) (t : Typed 1 p F x) : Typed 1 p (folded g i F) x :=
  haveI := s.ok.fact
  (((floor_type s x).mono_p (by upar)).smul t).mono_cost (by upar)

lemma folded_window (s : Stamp g i) (h : Admits F) {c : Hy ℝ} : WaveWindow c (folded g i F) :=
  let ⟨_, sp, ch⟩ := h
  ⟨_, sp, fun _ hx _ => ⟨folded_type s (ch.typed hx),
    (folded_cd ch.cd).mono fun t => t.contDiffAt⟩⟩

end

variable [StampOK] [DeviceOK] [Drum] [Filters] [MaskAPI]

section
variable [Scale]

omit [Program] [AnnualOK] [StampOK] [DeviceOK] [Drum] [MaskAPI] in
lemma field_active (a : On l sel g i) (F : Hy CFld) :
    Ev (l.field sel F g i = l.rate g i • l.masked g i F) :=
  (a.shelf.and a.selected).mono fun e => ite_eq_left e

omit [Program] [AnnualOK] [StampOK] [DeviceOK] [Drum] [MaskAPI] in
lemma field_off (s : Stamp g i) (a : ¬ On l sel g i) (F : Hy CFld) :
    Ev (l.field sel F g i = 0) :=
  have e : ¬ Ev (g.shelf = l.shelf ∧ sel g i) := fun e => a ⟨⟨s, e.left⟩, e.right⟩
  (ev_not.mpr e).mono fun e => ite_eq_right e

omit [DeviceOK] in
lemma at_stamp (s : Stamp g i) (m : Mic 0 (mark g i) x) :
    Ev (l.op sel F x = stampCut l.radius g i x • l.field sel F g i x) :=
  s.spot_eq l.std l.radius_lo
    (fun _ _ => field_cd.mono fun h => h.contDiffAt) m

omit [DeviceOK] in
lemma at_on (a : On l sel g i) (F : Hy CFld) (m : Mic 0 (mark g i) x) :
    Ev (l.op sel F x = l.rate g i • stampCut l.radius g i x • l.masked g i F x) := by
  filter_upwards [at_stamp (l := l) (sel := sel) (F := F) a.toStamp m,
    field_active a F] with _ e eq
  rw [e, eq, Pi.smul_apply, smul_comm]

omit [DeviceOK] in
lemma at_off (s : Stamp g i) (a : ¬On l sel g i) (m : Mic 0 (mark g i) x) :
    Ev (l.op sel F x = 0) := by
  filter_upwards [at_stamp (l := l) (sel := sel) (F := F) s m, field_off s a F]
  simp_all

lemma support (hx : InCh x) (v : Ev (l.op sel F x ≠ 0)) :
    ∃ (g : Hy Gate) (i : Hy ℤ), On l sel g i ∧ Mic l.radius (mark g i) x := by
  obtain ⟨g, i, s, m⟩ := spot_support l.std l.radius_lo hx v
  exact ⟨g, i, by_contra fun a => ev_not.mp v (at_off s a m.zero), m⟩

omit [DeviceOK] in
lemma support_near (s : Stamp g i) (m : Mic 0 (mark g i) x)
    (v : Ev (l.op sel F x ≠ 0)) : Mic l.radius (mark g i) x := by
  apply s.cut_mic l.std l.radius_lo
  filter_upwards [v, at_stamp (l := l) (sel := sel) (F := F) s m] with _ v e he
  exact v (by rw [e, he, zero_smul])

end

lemma cost (l : Lens) (sel : Hy Select) (sp : Std YY p) (ch : Ch 1 p F) :
    Ch 1 (p - touchFee + l.price) (l.op sel F) := by
  refine ch_spot l.std l.radius_lo l.radius_one ?_
  intro _ g i s y m
  refine ⟨field_cd.mono (fun h => h.contDiffAt), ?_⟩
  have := s.ok.fact
  by_cases a : On l sel g i
  · have hx := s.ch.mic m
    have t : Typed 1 (p - packetFee) (l.masked g i F) y :=
      MaskAPI.typed hx sp fun _ e => folded_type s (ch.typed (hx.mic e))
    have v := (Typed.const (l.rate_exact s).cost).smul t
    refine (v.mono_cost (by upar)).congr ?_
    exact (field_active a F).mono fun e => e.symm ▸ Filter.EventuallyEq.refl _ _
  · exact Typed.zero.congr ((field_off s a F).mono fun e => e.symm ▸ Filter.EventuallyEq.refl _ _)

lemma admits (l : Lens) (sel : Hy Select) (h : Admits F) : Admits (l.op sel F) :=
  let ⟨_, sp, ch⟩ := h
  ⟨_, by show_std [sp], l.cost sel sp ch⟩

variable [Scale]

lemma path (l : Lens) (sel : Hy Select) {F : Hy (ℝ → CFld)} {c : Hy ℝ}
    (sp : Std YY p) (ch : ∀ t : Hy ℝ, Lim t → Ch 1 p (F t)) (r : ChPath c F) :
    ChPath c (fun t => l.op sel (F t)) := by
  refine path_spot l.std l.radius_lo ?_
  intro g i s x m zone
  refine ⟨fun _ _ => field_cd.mono fun h => h.contDiffAt, ?_⟩
  have := s.ok.fact
  by_cases a : On l sel g i
  · have hx := s.ch.mic m
    have z : Regular (fun t => l.masked g i (F t) x) := by
      refine MaskAPI.regular hx sp
        (fun t ht _ e => folded_type s ((ch t ht).typed (hx.mic e))) ?_
      intro y e
      have ct := (RegularAt.const (floor_type s y).val).regular (.const _)
      exact ct.smul (r y (hx.mic e) (zone.mic s.ok e.time))
    have v := (RegularAt.const (l.rate_exact s).cost.bound).regular l.price_std
    exact (v.smul z).congr fun t _ => (field_active a (F t)).mono fun e => congrFun e.symm x
  · exact Regular.zero.congr fun t _ => (field_off s a (F t)).mono fun e => congrFun e.symm x

/-! ### Through the mask and the two cutoffs -/

variable [BoxChartAPI] [FocusTheory] [TestAPI]

lemma through_at (h : Admits F) (out : Hit (l.op sel F) b d)
    (s : Stamp g i) (m : Mic 0 (mark g i) b.x) :
    (On l sel g i ∧ Mic l.radius (mark g i) b.x ∧ Cone l.aperture (l.face g i) b) ∧
    Hit F b (d + touchFee - l.price) := by
  have := s.ok.fact
  have a : On l sel g i := by
    by_contra e
    exact (out.localize fun _ y => at_off s e (m.trans y.zero)).zero
  have pos : Mic l.radius (mark g i) b.x := by
    obtain ⟨x, e, v⟩ := out.support
    exact (support_near s (m.trans e.zero) v).trans (e.symm.mono l.radius_third)
  have fl : WaveWindow b.time (folded g i F) := folded_window s h
  have md : MicTyped (1 / 3) 1 (l.masked g i F) b.x :=
    (MaskAPI.waveWindow fl).micTyped out.ch
  have total : Hit (l.rate g i • stampCut l.radius g i • l.masked g i F) b d :=
    out.localize fun _ y => at_on a F (m.trans y.zero)
  have raw := (total.smul (l.rate_exact s).cost l.price_std).strip md
    (fun x => (s.cut l.std x).mono_p l.radius_third)
  obtain ⟨n, c, close, sel⟩ := MaskAPI.narrow out.ch (fl.micTyped out.ch) raw.std raw.test
  have ball := cone_of_catch (gate_exact s) (lt_of_lt_of_le (by norm_num) l.aperture_lo) sel
  refine ⟨⟨a, pos, ball.transfer l.aperture_lo (l.aperture_hi.le.trans l.clear_hi)
    close.mic.symm (raw.shear md close)⟩, ?_⟩
  have fd : Hit (folded g i F) b (d + touchFee - l.price) :=
    ⟨out.ch, by show_std [out.std], n.mono out.ok (by upar)⟩
  exact fd.strip (h.mic out.ch) (floor_type s)

lemma through (h : Admits F) (out : Hit (l.op sel F) b d) :
    (∃ (g : Hy Gate) (i : Hy ℤ),
      On l sel g i ∧ Mic l.radius (mark g i) b.x ∧ Cone l.aperture (l.face g i) b) ∧
    Hit F b (d + touchFee - l.price) := by
  obtain ⟨x, e, v⟩ := out.support
  obtain ⟨g, i, a, p⟩ := support (out.ch.mic e) v
  obtain ⟨pr, n⟩ := through_at h out a.toStamp (p.zero.trans e.zero.symm)
  exact ⟨⟨_, _, pr⟩, n⟩

/-- The clamp is invisible to a packet well inside its aperture. -/
lemma invisible (h : Admits F) (a : On l sel g i)
    (cone : Cone l.clear (l.face g i) b) :
    ¬ Hit (l.rate g i • F - l.op sel F) b d := by
  intro bad
  have s := a.toStamp
  have := s.ok.fact
  have m := (Mic.of_eq (center a.toStampOn)).symm.trans cone.pos
  have diff : Hit (l.rate g i • (folded g i F - l.masked g i F)) b d := by
    apply bad.localize
    intro x e
    have x' := m.trans (e.mono l.width_third)
    filter_upwards [at_on a F x'.zero,
      s.cut_one l.std (by show_std []) l.radius_hi x',
      s.cut_one (by show_std []) (by show_std []) l.clear_floor x']
      with _ hit post pre
    rw [Pi.sub_apply, hit, post, one_smul, Pi.smul_apply, Pi.smul_apply,
      Pi.sub_apply, folded, Pi.smul_apply', pre, one_smul, smul_sub]
  have raw := diff.smul (l.rate_exact s).cost l.price_std
  have t : MicTyped (1 / 3) 1 (folded g i F) b.x := (folded_window s h).micTyped raw.ch
  obtain ⟨n, c, close, miss⟩ := MaskAPI.narrow_compl raw.ch t raw.std raw.test
  have shear := (Hit.mk raw.ch (by show_std [raw.std]) n).shear t close
  have ball := cone.transfer (l.aperture_lo.trans l.aperture_hi.le) l.clear_hi
    close.mic shear.symm
  exact ev_not.mp miss (ball.catch l.aperture_hi (gate_exact s))

end Lens

/-! ## Sampling and extraction -/

attribute [local instance] touch signals

section
variable [Device] [Program] [Built] [Annual] [Ribbons] [Drum] [Filters]
  [DeviceOK] [AnnualOK] [StampOK] [MaskAPI] [BoxChartAPI] [FocusTheory] [TestAPI]

open Lens
open Touch

section

variable [Scale] {b : Hy Beam} {F : Hy CFld} {g : Hy Gate} {i : Hy ℤ} {d : Hy ℝ}

lemma detect (l : Lens) (h : Admits F) (out : Hit (l.op all F) b d) :
    Narrow F b (d + touchFee - l.price) ∧
    ∃ (g : Hy Gate) (i : Hy ℤ), StampOn l.shelf g i ∧ Matches (l.face g i) b :=
  haveI := out.ok.fact
  let ⟨⟨_, _, a, _, cone⟩, n⟩ := through h out
  ⟨n.test, _, _, a.toStampOn, cone.matches' l.aperture_lo⟩

variable {s : Shelf} {j : Fin 4}

lemma round_trip (h : Admits F) (t : StampOn s g i) (hot : Cone 2 (inFace g i j) b) :
    ¬ Hit (F - (feed s j).op all ((sampled s j).op all F)) b d := by
  intro bad
  have := bad.ok.fact
  let f := feed s j
  let p := sampled s j
  let Q : Hy CFld := p.op all F
  have v : Hit (f.rate g i • (p.rate g i • F - Q) +
      (f.rate g i • Q - f.op all Q)) b d := by
    apply bad.congr
    filter_upwards [(gate_exact t.toStamp).pos] with _ pos
    rw [smul_sub, smul_smul, sub_add_sub_cancel, rate, rate, ← Real.rpow_add pos]
    change _ = (gateH g i ^ (s.price + -s.price)) • F - _
    rw [add_neg_cancel, Real.rpow_zero, one_smul]
  rcases v.add with v | v
  · exact invisible (l := p) h ⟨t, .of_forall trivial⟩ hot
      (v.smul (f.rate_exact t.toStamp).cost f.price_std)
  · exact invisible (l := f) (p.admits all h) ⟨t, .of_forall trivial⟩
      (hot.mono f.clear_hi) v

lemma refuse {R : Hy Fld} (h : Admits (toCFld R))
    (t : StampOn s g i) (hot : Hot (inFace g i j) b) :
    ¬ Hit (toCFld (debris s R)) b d := by
  intro bad
  have := bad.ok.fact
  let Q : Hy Terms := pullBackSignal s R
  have excl (k : Fin 4) (v : Bool) (hit : Hit (Q k) (b.polar v) d) :
      k = j ∧ v = true := by
    obtain ⟨_, _, t', m⟩ := (detect (feed s k) ((sampled s k).admits all h) hit).2
    exact (t'.toStamp.match_unique (v := true) t.toStamp m hot.as_matches).2
  have split : Hit (toCFld R - Q j -
      ∑ k ∈ Finset.univ.erase j, Q k - ∑ k, star (Q k)) b d := by
    apply bad.congr
    refine .of_forall ?_
    intro
    rw [debris, map_sub, map_sum]
    simp only [toCFld_twiceReal]
    change toCFld R - ∑ k, (Q k + star (Q k)) = _
    rw [Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← sub_sub, ← sub_sub]
  rcases split.sub with v | v
  · rcases v.sub with v | v
    · exact round_trip h t (cone_of_hot hot) v
    · obtain ⟨k, ne, hit⟩ := v.sum
      exact (Finset.mem_erase.mp ne).1 (excl k true hit).1
  · obtain ⟨k, _, hit⟩ := v.sum
    cases (excl k false hit.of_star).2

end

theorem makeTouch [Schedule] [Quartic] [GreenOps] [GreenAPI] : TouchAPI where
  out := green_law.conj.mono fun star n => route_real n (star n)
  write := .of_forall (by intros; rfl)
  sample_linear := .of_forall (by intro _ s; exact ((receive s).comp toCFld).isLinear)
  widen_linear := .of_forall (by intro _ s; exact (input s).isLinear)
  flare_linear := .of_forall (send.op all).isLinear
  widen_slot := .of_forall (by
    intro _ s _ _ j e
    exact congrArg ((feed s j).op all) e)
  sample_cost s _ _ sp ch j :=
    (sampled s j).cost all sp (ch.map includeTen)
  widen_cost s _ _ sp ch j := (feed s j).cost all sp (ch j)
  flare_cost sp ch := by simpa only [price, add_zero] using! send.cost all sp ch
  sample_path s _ _ _ _ sp ch r j :=
    (sampled s j).path all sp (fun t ht => (ch t ht).map includeTen) (r.map includeTen)
  widen_path s _ _ _ _ sp ch r j :=
    (feed s j).path all sp (fun t ht => ch t ht j) (r j)
  flare_path _ sp ch r := send.path all sp ch r
  sample_wf s _ j _ _ _ hx sp ch sd n := by
    simpa only [price, sub_neg_eq_add] using!
      detect (sampled s j) ⟨_, sp, ch.map includeTen⟩ ⟨hx, sd, n⟩
  widen_wf s _ j _ _ _ hx sp ch sd n :=
    detect (feed s j) ⟨_, sp, ch j⟩ ⟨hx, sd, n⟩
  flare_wf hx sp ch sd n := by
    simpa only [price, sub_zero] using! detect send ⟨_, sp, ch⟩ ⟨hx, sd, n⟩
  debris_hot s _ _ _ j _ _ _ hx sp ch t hot sd n :=
    refuse ⟨_, sp, ch.map includeTen⟩ t hot ⟨hx, sd, n⟩
  flare_hot hx sp ch t hot sd n := by
    have := hx.ok.fact
    refine invisible (l := send) (sel := all) ⟨_, sp, ch⟩ ⟨t, .of_forall trivial⟩
      (cone_of_hot hot) ⟨hx, sd, ?_⟩
    simpa only [rate, price, Real.rpow_zero, one_smul] using! n

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Mapper.makeTouch

end

/-! ## The kernel at admissible inputs -/

open Lens

variable {p d : Hy ℝ} {F G : Hy CFld} {n : Hy Fld} {E : Hy Terms}
  {x : Hy (V 4)} {b : Hy Beam}

def flipTen : EAlg.Ten ℂ →L[ℝ] EAlg.Ten ℂ :=
  (starL' ℝ).toContinuousLinearMap

def realPart : EAlg.Ten ℂ →L[ℝ] EAlg.Ten ℝ := (2 : ℝ) • realTen

def kernel [Quartic] : Hy (Fld → Terms → CFld) :=
  fun n E => qRoot n (orient E)

section

variable [Clock]

lemma orient_ch (e : SignalBall p E) : SignalBall p (orient E) := by
  intro j
  by_cases t : j < 2
  · simpa only [orient, ite_eq_left t] using e j
  · simpa only [orient, ite_eq_right t] using! (e j).map flipTen

lemma orient_path [Scale] {X : Hy (ℝ → Terms)} (r : SignalPath d X) :
    SignalPath d (fun t => orient (X t)) := by
  intro j
  by_cases t : j < 2
  · simpa only [orient, ite_eq_left t] using r j
  · simpa only [orient, ite_eq_right t] using! (r j).map flipTen

lemma Admits.flip (h : Admits F) : Admits (star F) :=
  let ⟨_, sp, ch⟩ := h; ⟨_, sp, ch.map flipTen⟩

lemma Admits.both (h : Admits F) : Admits (sides F) :=
  let ⟨_, sp, ch⟩ := h; ⟨_, sp, ch.add (ch.map flipTen)⟩

lemma Admits.diff (h : Admits F) (k : Admits G) : Admits (F - G) :=
  let ⟨_, sp, ch⟩ := h
  let ⟨_, sq, ck⟩ := k
  ⟨_, sp.map₂ sq min, (ch.mono_cost (.of_forall (min_le_left ..))).sub
    (ck.mono_cost (.of_forall (min_le_right ..)))⟩

/-- Admissible input. -/
structure Run (n : Hy Fld) (E : Hy Terms) : Prop where
  valid : ValidN n
  terms : ∃ p : Hy ℝ, Std YY p ∧ SignalBall p E

lemma Run.admits (r : Run n E) (j : Fin 4) : Admits (E j) :=
  let ⟨_, sp, h⟩ := r.terms; ⟨_, sp, h j⟩

lemma Run.smul (r : Run n E) (z : Lim p) : Run n (p • E) :=
  let ⟨_, sp, h⟩ := r.terms
  ⟨r.valid, _, sp, fun j => (h j).const_smul z⟩

variable [Quartic] [Drum] [RootOK]

lemma kernel_linear :
    Ev (∀ n, ∃ m : MultilinearMap ℝ (fun _ : Fin 4 => CFld) CFld, kernel n = m) := by
  filter_upwards [RootOK.multilinear] with _ h n
  obtain ⟨m, hm⟩ := h n
  refine ⟨(m.restrictScalars ℝ).compLinearMap arm, ?_⟩
  funext E
  change qRoot n (orient E) = _
  rw [hm]
  rfl

lemma kernel_ch (v : ValidN n) (sp : Std YY p) (e : SignalBall p E) :
    Ch 1 (4 * p - rootFee) (kernel n E) := by
  simpa using! RootOK.cost v (fun _ => sp) (orient_ch e)

lemma Run.raw (r : Run n E) : Admits (kernel n E) :=
  let ⟨_, sp, h⟩ := r.terms; ⟨_, by show_std [sp], kernel_ch r.valid sp h⟩

lemma Hit.arms [Scale] (hit : Hit (kernel n E) b d) (r : Run n E) :
    ∃ (k : Hy (Fin 4 → V 4)) (c : Hy (Fin 4 → ℝ)),
      Ev (signed k = b.k) ∧ Ev (∑ j, c j ≤ d + rootFee) ∧
      ∀ j : Fin 4, Hit (E j) ⟨b.x, k j⟩ (c j) := by
  have win : RootWindow b.time (orient E) :=
    let ⟨_, sp, h⟩ := r.terms
    ⟨_, sp, fun _ hx _ j =>
      ⟨(orient_ch h j).typed hx, (orient_ch h j).cd.mono fun z => z.contDiffAt⟩⟩
  obtain ⟨k, c, sc, eq, bill, n⟩ := RootOK.narrow hit.ch r.valid win hit.std hit.test
  refine ⟨fun j => if j < 2 then k j else -k j, c, ?_, bill, ?_⟩
  · filter_upwards [eq] with _ e
    rw [← e]
    exact Finset.sum_congr rfl fun j _ => by
      by_cases t : j < 2 <;> simp [sign, t]
  · intro j
    have h : Hit (orient E j) ⟨b.x, k j⟩ (c j) := ⟨hit.ch, sc j, n j⟩
    by_cases t : j < 2
    · simpa only [orient, ite_eq_left t] using h
    · simp only [orient, ite_eq_right t] at *
      exact h.of_star

def delta (A B : Terms) (j : Fin 4) : Terms :=
  fun k => if k < j then A k else if j = k then A k - B k else B k

variable {E' : Hy Terms}

omit [Quartic] [Drum] [RootOK] in
lemma run_delta (r : Run n E) (r' : Run n E') (j : Fin 4) : Run n (delta E E' j) := by
  obtain ⟨p, sp, h⟩ := r.terms
  obtain ⟨q, sq, h'⟩ := r'.terms
  refine ⟨r.valid, _, sp.map₂ sq min, fun k => ?_⟩
  have a : Ch 1 (min p q) (E k) := (h k).mono_cost (.of_forall (min_le_left ..))
  have b : Ch 1 (min p q) (E' k) := (h' k).mono_cost (.of_forall (min_le_right ..))
  by_cases t : k < j
  · simpa only [delta, ite_eq_left t] using a
  by_cases e : j = k
  · simpa only [delta, ite_eq_right t, ite_eq_left e] using! a.sub b
  · simpa only [delta, ite_eq_right t, ite_eq_right e] using b

lemma kernel_telescope :
    Ev (kernel n E - kernel n E' = ∑ j, kernel n (delta E E' j)) := by
  filter_upwards [kernel_linear] with _ step
  obtain ⟨m, eq⟩ := step n
  rw [eq]
  simpa using! m.map_sub_map_piecewise E E' Finset.univ

lemma kernel_same [Scale] [ClockOK] [BoxChartAPI] [FocusTheory]
    (hx : InCh x) (r : Run n E) (r' : Run n E')
    (pass : ∀ (j : Fin 4) (k : Hy (V 4)) (d : Hy ℝ), ¬ Hit (E j - E' j) ⟨x, k⟩ d) :
    ‖kernel n E x - kernel n E' x‖ ≺[powb] 1 := by
  refine Hit.tiny (F := kernel n E - kernel n E') hx ((r.raw.diff r'.raw).mic hx) ?_
  intro k d hit
  obtain ⟨j, _, take⟩ := (hit.congr kernel_telescope).sum
  obtain ⟨_, _, _, _, leg⟩ := take.arms (run_delta r r' j)
  exact pass j _ _ (by simpa [delta] using leg j)

lemma kernel_scale :
    Ev (kernel n (p • E) = (p ^ (4 : ℕ)) • kernel n E) := by
  filter_upwards [kernel_linear] with _ step
  obtain ⟨m, eq⟩ := step n
  rw [eq]
  simpa using! m.map_smul_univ (fun _ => p) E

end

/-! ## Coarse bounds and paths -/

@[upar_def] def feedPrice : Hy (ℝ → Shelf → ℝ) :=
  fun p s => p - touchFee + s.price

@[upar_def] def rootPrice : Hy (ℝ → Shelf → ℝ) :=
  fun p s => 4 * feedPrice p s - rootFee

@[upar_def] def launchPrice : Hy (ℝ → ℝ) :=
  fun p => rootPrice p .logic - touchFee

variable [Device] [Program] [Built] [Annual] [Ribbons] [Drum] [Filters]
  [DeviceOK] [AnnualOK] [StampOK] [MaskAPI]
  {sel : Hy Select} {s : Shelf}

lemma input_ch (sp : Std YY p) (e : SignalBall p E) (s : Shelf) :
    SignalBall (feedPrice p s) (input s E) :=
  fun j => (feed s j).cost all sp (e j)

lemma Run.inputs (r : Run n E) (s : Shelf) : Run n (input s E) :=
  let ⟨_, sp, e⟩ := r.terms
  ⟨r.valid, _, by show_std [sp], input_ch sp e s⟩

variable [Quartic] [RootOK]

lemma source_ch (v : ValidN n) (sp : Std YY p) (e : SignalBall p E) (s : Shelf) :
    Ch 1 (rootPrice p s) (source n s E) :=
  kernel_ch v (by show_std [sp]) (input_ch sp e s)

lemma Run.src (r : Run n E) (s : Shelf) : Admits (source n s E) :=
  (r.inputs s).raw

lemma launch_ch (sel : Hy Select) (v : ValidN n) (sp : Std YY p) (e : SignalBall p E) :
    Ch 1 (launchPrice p) (launch n sel E) := by
  simpa only [price, add_zero] using! send.cost sel (by show_std [sp]) (source_ch v sp e .logic)

lemma Run.launched (r : Run n E) (sel : Hy Select) : Admits (launch n sel E) :=
  send.admits sel (r.src .logic)

section

variable [Scale] {n : Hy (ℝ → Fld)} {X : Hy (ℝ → Terms)}

lemma source_path (s : Shelf) (hc : Alive d) (sp : Std YY p)
    (field : ∀ t : Hy ℝ, Lim t → ValidN (n t) ∧ SignalBall p (X t))
    (base : ChPath d n) (r : SignalPath d X) :
    ChPath d (fun t => source (n t) s (X t)) := by
  have path : SignalPath d (fun t => input s (X t)) :=
    fun j => (feed s j).path all sp (fun t ht => (field t ht).2 j) (r j)
  exact RootOK.path hc (by show_std [sp])
    (fun t ht => ⟨(field t ht).1, orient_ch (input_ch sp (field t ht).2 s)⟩)
    base (orient_path path)

lemma route_path [GreenOps] [GreenAPI] (sel : Hy Select) (s : Shelf) (hc : Alive d)
    (sp : Std YY p) (field : ∀ t : Hy ℝ, Lim t → ValidN (n t) ∧ SignalBall p (X t))
    (base : ChPath d n) (r : SignalPath d X) :
    SignalPath d (fun t => route sel (n t) s (X t)) := by
  have path := send.path sel (by show_std [sp])
    (fun t ht => source_ch (field t ht).1 sp (field t ht).2 .logic)
    (source_path .logic hc sp field base r)
  let Q : Hy (ℝ → CFld) := fun t => sides (launch (n t) sel (X t))
  have path' : ChPath d Q := path.add (path.map flipTen)
  have fld (t : Hy ℝ) (ht : Lim t) : Ch 1 (launchPrice p) (Q t) :=
    let v := launch_ch sel (field t ht).1 sp (field t ht).2
    v.add (v.map flipTen)
  have std : Std YY (launchPrice p) := by show_std [sp]
  have next := green_law.path hc std (fun t ht => ⟨(field t ht).1, fld t ht⟩) base path'
  exact fun j => (sampled s j).path all (by show_std [std])
    (fun t ht => green_law.ch (field t ht).1 std (fld t ht)) next

end

lemma writing_ch [Schedule] [GreenOps] (v : ValidN n) (sp : Std YY p) (e : SignalBall p E) :
    Ch 1 (4 * (aW + p) - mapFee) (writing n E) :=
  ((source_ch v sp e .write).map realPart).mono_cost (by
    change Ev (_ ≤ 4 * (p - touchFee + aW) - rootFee)
    upar)

omit [Quartic] [RootOK] in
lemma receive_run (v : ValidN n) (h : Admits F) (s : Shelf) : Run n (receive s F) :=
  let ⟨p, sp, ch⟩ := h
  ⟨v, p - touchFee + -s.price, by show_std [sp], fun j => (sampled s j).cost all sp ch⟩

/-! ## Source at one stamp -/

variable [BoxChartAPI] [FocusTheory] [TestAPI] [Scale] {g : Hy Gate} {i : Hy ℤ}

lemma Hit.inputs (r : Run n E) (hit : Hit (source n s E) b p)
    (t : StampOn s g i) (m : Mic 0 (mark g i) b.x) :
    ∃ (k : Hy (Fin 4 → V 4)) (c : Hy (Fin 4 → ℝ)),
      Ev (signed k = b.k) ∧ Ev (∑ j, c j ≤ p + rootFee) ∧
      ∀ j : Fin 4,
        Cone 0.90 (inFace g i j) ⟨b.x, k j⟩ ∧
        Hit (E j) ⟨b.x, k j⟩ (c j + touchFee - s.price) := by
  obtain ⟨k, c, eq, pay, leg⟩ := hit.arms (r.inputs s)
  refine ⟨k, c, eq, pay, fun j => ?_⟩
  obtain ⟨⟨_, _, cone⟩, h⟩ :=
    through_at (l := feed s j) (r.admits j) (leg j) t.toStamp m
  exact ⟨cone, h⟩

lemma Hit.grant (r : Run n E) (hit : Hit (source n .logic E) b p)
    (t : StampOn .logic g i) (m : Mic (0.5 * σ0) (mark g i) b.x) (budget : Grant d E g i) :
    Ev (4 * a + d ≤ p + rootFee + 4 * touchFee) := by
  have := hit.ok.fact
  obtain ⟨k, c, _, pay, leg⟩ := hit.inputs r t m.zero
  obtain ⟨c', sc, bill, bd⟩ := budget
  have le : Ev (∀ j, c' j ≤ c j + touchFee - a) :=
    Filter.eventually_all.mpr fun j => (leg j).2.price (r.admits j).cd (sc j) fun x e =>
      bd j x (hit.ch.mic e) (m.trans (e.mono (by upar)))
  filter_upwards [pay, bill, le] with _ pay bill le
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => le j)
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib] at sum
  linarith only [pay, bill, sum]

lemma source_value (r : Run n E)
    (t : StampOn .logic g i) (m : Mic (0.5 * σ0) (mark g i) x)
    (sd : Std YY d) (budget : Grant d E g i) :
    Cost (4 * a + d - mapFee) (source n .logic E x) := by
  have hx := t.ch.mic m
  refine Hit.cost hx ((r.src _).mic hx) (by show_std [sd]) (fun k hit => ?_)
  exact ev_const.mp (by upar [hit.grant r t m budget])

/-- Passing all inputs through their reinsertion clamps at one point. -/
lemma source_pass (r : Run n E) (hx : InCh x) (t : StampOn s g i)
    (pass : ∀ (j : Fin 4) (k : Hy (V 4)) (d : Hy ℝ), Hit (E j) ⟨x, k⟩ d →
      Cone 1 (inFace g i j) ⟨x, k⟩) :
    ‖source n s E x - gateH g i ^ (4 * s.price) • kernel n E x‖ ≺[powb] 1 := by
  let z : Hy ℝ := gateH g i ^ s.price
  have pos : Ev (0 < s.price) := by cases s <;> simp [Shelf.price] <;> upar
  have := t.ok.fact
  have sz := gate_exact t.toStamp
  have zl : Lim z := by
    have zd := (power sz (p := s.price) (by show_std [])).cost.real
    have : z ≺[sub] 1 := fun b => scaleOk.strict_rpow (by show_std []) pos (b.trans zd)
    exact Budget.StrictBound.bound (fun b => this (b.mono level_le_sub))
  have tiny : ‖kernel n (z • E) x - kernel n (input s E) x‖ ≺[powb] 1 := by
    apply kernel_same hx (r.smul zl) (r.inputs s)
    intro j k c bad
    have cone : Cone 1 (inFace g i j) ⟨x, k⟩ := by
      rcases bad.sub with hit | hit
      · exact pass j k _ (hit.smul (Cost.of_real_one (zl.mono level_le_sub)) (.const _))
      · exact pass j k _ (through (l := feed s j) (r.admits j) hit).2
    exact invisible (l := feed s j) (r.admits j) ⟨t, .of_forall trivial⟩ cone bad
  intro v
  apply tiny
  refine v.trans (.of_ev_eq ?_)
  filter_upwards [sz.pos, kernel_scale (n := n) (p := z) (E := E)] with _ pos eq
  rw [norm_sub_rev, eq, Pi.smul_apply, mul_comm (4 : ℝ) _, Real.rpow_mul pos.le]
  rw [Real.rpow_ofNat]
  rfl

section

variable [Schedule] [GreenOps]

lemma replay (v : ValidN n) (h : Admits F) (hx : InCh x) :
    let Y : Hy Terms := receive .write F
    (∀ (g : Hy Gate) (i : Hy ℤ), StampOn .write g i → Mic 0 (mark g i) x →
      ‖writing n Y x - gateH g i ^ (4 * aW) • twiceReal (qRoot n (orient Y)) x‖ ≺[powb] 1) ∧
    (‖writing n Y x‖ ≺[powb] 1 ∨
      ∃ (g : Hy Gate) (i : Hy ℤ), StampOn .write g i ∧ Mic σ0 (mark g i) x) := by
  intro Y
  have r : Run n Y := receive_run v h _
  have real {z : Hy (EAlg.Ten ℂ)} (h : ‖z‖ ≺[powb] 1) :
      ‖realPart z‖ ≺[powb] 1 := by
    have le : Ev (‖realPart z‖ ≤ ‖realPart‖ * ‖z‖) :=
      .of_forall (realPart.le_opNorm _)
    ugrow [le, h]
  constructor
  · intro g i t m
    have v := source_pass r hx t (fun j _ _ hit =>
      (through_at (l := sampled .write j) h hit t.toStamp m).1.2.2)
    change ‖realPart (source n .write Y x) -
      gateH g i ^ (4 * Shelf.write.price) • realPart (kernel n Y x)‖ ≺[powb] 1
    simp only [← map_smul, ← map_sub]
    exact real v
  · refine or_iff_not_imp_right.mpr fun e => ?_
    have v : ‖source n .write Y x‖ ≺[powb] 1 := by
      refine Hit.tiny hx ((r.src _).mic hx) ?_
      intro k d hit
      obtain ⟨_, _, _, _, leg⟩ := hit.arms (r.inputs .write)
      have n := (through (l := feed .write 0) (r.admits 0) (leg 0)).2
      obtain ⟨g, i, a, p, _⟩ := (through (l := sampled .write 0) h n).1
      exact e ⟨_, _, a.toStampOn, p⟩
    exact real v

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Mapper
