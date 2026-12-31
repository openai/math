module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF.Split
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Cabinet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.CPUModelSlots

/-!
# The wire compiler

Compiler, part III (Cn4–5, Co4).

For one path and tuple of input channels at a time, we calculate
all instructions (entries of a `Table` in `Model.Table`). The data
we need are:

* local tilts;
* the mark kernel jets;
* the gate coefficients (spatial moments in the quartic projection;
  these will come from the tagged polynomials in the gate WKB).

This file concerns exact algebra throughout. We specify how to set
the scales, films etc. entering `NF`'s engine. We do so for the full
algorithm and for a version recovering just the principal transmission
(the `crystal` data). Then:

* verify, on crystal data, exact reduction to a simple matrix chain
  — with one special joint accounting for the dark lens probe;
* give exact gate and lens formulas satisfied by the compiler at each
  step of evaluation of a wire.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Code Cal Param EAlg Split
open Pass Pulp
open scoped Matrix

/-- Number of terms for the raw mask's Taylor expansion. Sufficiently
large even to retain aperture-tail accuracy. Used also in the Wide temporal
expansion. -/
@[upar_def] def filmOrder : Hy ℕ := giant 2100

/-- Strike index bound (time powers and frequency derivative tags).
Sufficient to accommodate our logic gate polynomials. -/
@[upar_def] def strikeCap : Hy ℕ := giant 1243

/-- Clock aperture exponent, intermediate between Wide and any
of the input lift apertures. -/
@[upar_def] def tempoσ : Hy ℝ := 2 * σW

structure Key where
  i : ℤ
  y : ℕ
  path : Route

abbrev Key.w (k : Key) := k.path.wire

def cells (m : ℕ) : Finset Orders := Finset.range m ×ˢ Finset.range m

def strikeBox (m : ℕ) : Finset Strike :=
  let t : Finset Counts := Fintype.piFinset fun _ => Finset.range m
  t ×ˢ t

/-- Links carrying the mask train. -/
def trainSlots (l : Layout) (w : Wire) : Finset ℕ :=
  Finset.Ico (l.tailStart w + 10) (l.tailStart w + 10 + l.count w.dst)

def pattern [Built] : Hy (Wire → Pattern) :=
  fun w =>
    { xs := rows order
      strikes := strikeBox strikeCap
      coils := square order
      films := cells filmOrder
      skin := fun n =>
        if n ∈ trainSlots layout w then 2 * apM (layout.aperture w.dst) else 0 }

/-- Supplies for a run (including full kernel jets). -/
structure Reel where
  tilt : ℕ → ℝ × ℝ
  row : ℕ → Multiset Arg → Proc
  light : Mono → Strike → Ten ℂ

/-! ## Film recipe

Drop transverse powers involving index 0, since the lenses only
sample relative time zero. Use the raw moments for the remaining
side powers. Expand in frequency offset and, only if Wide, in
the time label as well.
-/

/-- Drop index zero. -/
def sides (x : Mono) : Multiset (Fin 2) :=
  x.map (Fin.cases 0 id)

/-- For Wide masks: Taylor coefficient times dilation power. -/
def coeff0 (m : Mask) (l : ℕ) (s : ℝ) : ℂ :=
  (s : ℂ)^l * (l.factorial : ℂ)⁻¹ * iteratedDeriv l m.1 0

theorem OK.one : OK 0 1 :=
  ⟨Fit.one, fun _ => ⟨1,(one_smul ..).symm⟩⟩

theorem OK.smul {k} {m} (h : OK k m) (z : ℂ) : OK k (z • m) := by
  refine ⟨h.toFit.smul z, fun e => ?_⟩
  obtain ⟨w,rfl⟩ := h.constant e
  exact ⟨_, smul_smul ..⟩

namespace Key

variable [Built] [UIdx] (k : Key)

def plan := pattern k.w
def last := layout.len k.w - 1
def mark := layout.testSlot k.w
def train := trainSlots layout k.w
def ap := layout.aperture k.w.dst
def dark := layout.sensed k.w.dst

def lens (n : ℕ) := if n ∈ k.train then k.ap else Aperture.W

def skinSize := 2 * apM k.ap

variable [Device]

def frame := pulseFrame k.w k.y
def h := k.frame.h
def wide := k.h ^ σW
def rad := k.h ^ σ0
def T := k.h ^ tempoσ
/-- Chosen as ratio for the chain rule in gate WKB. -/
def W := k.frame.hIn / k.frame.hIn ^ (1 - e / 4)
def t := k.h ^ (5 * ι)

/-- Longitudinal scale factor for a dark run after passing the test slot. -/
def tax : ℂ := if k.dark then Complex.ofReal (k.h ^ ι) else 1
def factor (n : ℕ) : ℂ := if k.mark < n then k.tax else 1
def fee (n : ℕ) : ℂ := if n = k.mark then k.tax else 1

/-- Costing factor in the moment expansion (before charging dark fee). -/
def pre (x : Mono) (j : ℕ) : ℂ :=
  Complex.ofReal (k.h ^ (ι * x.card)) * (k.W : ℂ)^j

section
variable [Pulp] (r : Reel)

/-- Raw moment. The time power restriction is already included. -/
def raw (n : ℕ) (x : Mono) (j : ℕ) : Mask :=
  if 0 ∈ x then 0 else body (k.lens n) (r.tilt n) (sides x) j

def film (n : ℕ) (x : Mono) (o : Orders) : Mask :=
  let m := k.raw r n x o.2
  ((k.fee n)⁻¹ * k.pre x o.2) •
    (if n ∈ k.train then
      if o.1 = 0 then m else 0
     else coeff0 m o.1 (k.T/k.wide) • 1)
end

def scene (f : Fin 4 → Spec1) : Setup :=
  { toFrame := k.frame, f := f, t := k.t }

/-- Operation is the afterlink of passage 70. -/
def stage (f : Fin 4 → Spec1) (n : ℕ) : Setup :=
  { k.scene f with d := if n ≤ 70 then 0 else k.frame.d
                   ξ := if n ≤ 70 then 0 else k.frame.ξ }

def readLabel (n : ℕ) (u : ℝ) :=
  if n = 70 then (1+k.frame.d)*u + k.frame.ξ else u

def recipe [Pulp] (r : Reel) : Data where
  chord := (k.scene 0).chords k.T k.W
  clock n := (k.stage 0 n).tempo k.T
  pitch n := (k.stage 0 n).tuning k.W
  gate := r.light
  coil n := coil order k.T k.W (r.row n)
  film := k.film r

def save (c : Chan) (p : Powers) : ℂ :=
  (k.rad : ℂ)^c.2.card * (k.t : ℂ)^deg p

/-- Procedure for producing one mask in the output table. -/
def issue (d : Data) (c : Chan) (p : Powers) : Mask :=
  k.tax • k.save c p • k.plan.state d k.last c.2 c.1 p

/-! ### Index and scale sanity -/

structure Valid : Prop where
  layout_ok : layout.Valid
  paths : k.path ∈ layout.paths
  h : 0 < k.h
  hIn : 0 < k.frame.hIn
  slope : 0 < 1 + k.frame.d
  order_pos : 0 < order
  strike_pos : 0 < strikeCap
  film_pos : 0 < filmOrder
  m_pos : 0 < apM k.ap

omit [Device] in
theorem len : k.last + 1 = layout.len k.w :=
  Nat.sub_add_cancel (layout.len_pos k.w)

omit [Device] in
theorem load (n) :
    k.plan.load n = k.skinSize * ((Finset.range n) ∩ k.train).card := by
  change (∑ i ∈ Finset.range n, if i ∈ k.train then k.skinSize else 0) = _
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, smul_eq_mul, mul_comm]

omit [Device] in
theorem mem_xs {x : Mono} : x ∈ k.plan.xs ↔ x.card ≤ order :=
  Taylor.mem_through

theorem stage_early (f : Fin 4 → Spec1) {n} (h : n ≤ 70) :
    k.stage f n = (k.scene f).straight := by simp [stage, h, Setup.straight]

theorem stage_late (f : Fin 4 → Spec1) {n} (h : 70 < n) :
    k.stage f n = k.scene f := by simp [stage, h.not_ge, scene]

theorem factor_succ (n) : k.factor (n+1) = k.factor n * k.fee n := by
  unfold factor fee
  split_ifs <;> (first | omega | simp)

namespace Valid

variable {k} (v : k.Valid)
include v

theorem wires : k.w ∈ layout.wires := layout.mem_paths.mp v.paths

theorem dst : k.w.dst ∈ layout.terms := v.layout_ok.dst v.wires

theorem tail_late : 70 < layout.tailStart k.w := by
  have := v.layout_ok.body_ge v.wires
  unfold Circuit.tailStart
  omega

theorem mark_late : 70 < k.mark := v.tail_late.trans_le (Nat.le_add_right ..)

theorem mark_lt : k.mark < k.last := by
  have := v.layout_ok.tail_ge v.dst
  unfold mark Layout.testSlot last Circuit.len
  omega

theorem last_late : 70 < k.last := v.mark_late.trans v.mark_lt

theorem train_bounds {i} (hi : i ∈ k.train) : 70 < i ∧ i < k.mark := by
  have := v.layout_ok.masks_fit v.dst
  have := v.tail_late
  have := Finset.mem_Ico.mp hi
  unfold mark Layout.testSlot
  omega

theorem mark_not : k.mark ∉ k.train := fun h => (v.train_bounds h).2.ne rfl

theorem count : ((Finset.range k.last) ∩ k.train).card = layout.count k.w.dst := by
  rw [Finset.inter_eq_right.mpr
    (fun i h => Finset.mem_range.mpr ((v.train_bounds h).2.trans v.mark_lt))]
  simp [train, trainSlots]

theorem load_last : k.plan.load k.last = trainK k.w.dst := by
  rw [load, v.count]
  rfl

theorem load_70 : k.plan.load 70 = 0 := by
  have : Disjoint (Finset.range 70) k.train :=
    Finset.disjoint_left.mpr fun _ hi hj => (v.train_bounds hj).1.asymm (Finset.mem_range.mp hi)
  rw [load, Finset.disjoint_iff_inter_eq_empty.mp this, Finset.card_empty, mul_zero]

theorem skin_size : 2 ≤ k.skinSize := by
  have := v.m_pos
  unfold skinSize
  omega

theorem dichotomy (n) : k.plan.load n = 0 ∨ 2 ≤ k.plan.load n := by
  rw [load]
  rcases Nat.eq_zero_or_pos ((Finset.range n) ∩ k.train).card with h|h
  · exact Or.inl (by rw [h, mul_zero])
  · exact Or.inr (v.skin_size.trans (Nat.le_mul_of_pos_right _ h))

theorem tax_ne : k.tax ≠ 0 := by
  unfold tax
  have := Real.rpow_pos_of_pos v.h ι
  split
  · exact_mod_cast this.ne'
  · exact one_ne_zero

theorem fee_ne (n) : k.fee n ≠ 0 := by unfold fee; split <;> [exact v.tax_ne; simp]

theorem factor_last : k.factor k.last = k.tax := ite_eq_left v.mark_lt

theorem T : 0 < k.T := Real.rpow_pos_of_pos v.h _

theorem W : 0 < k.W := div_pos v.hIn (Real.rpow_pos_of_pos v.hIn _)

theorem scene {f} (hf : ∀ i, Rapid (f i)) : (k.scene f).Valid :=
  ⟨v.h, v.hIn, fun _ => Real.rpow_pos_of_pos v.hIn _,
   Real.rpow_pos_of_pos v.h _, v.slope, hf, Real.rpow_pos_of_pos v.h _⟩

theorem stage {f} (hf : ∀ i, Rapid (f i)) (n) : (k.stage f n).Valid := by
  rcases le_or_gt n 70 with h|h
  · rw [stage_early _ _ h]
    exact (v.scene hf).straight
  · rw [stage_late _ _ h]
    exact v.scene hf

theorem shift (f n u) :
    k.plan.shiftOK n (k.stage f (n+1)) (k.stage f n) (k.readLabel n u) u := by
  rcases lt_trichotomy n 70 with h|rfl|h
  · rw [stage_early _ _ h, stage_early _ _ h.le]
    exact .inl ⟨rfl, ite_eq_right h.ne⟩
  · rw [stage_late _ _ (by decide), stage_early _ _ le_rfl]
    exact .inr ⟨rfl, ite_eq_left rfl, v.load_70⟩
  · rw [stage_late _ _ (h.trans (Nat.lt_succ_self _)), stage_late _ _ h]
    exact .inl ⟨rfl, ite_eq_right h.ne'⟩

theorem valid_link {n} (hn : n < k.last) : layout.link k.path n ∈ layout.links :=
  layout.link_mem v.paths (k.len ▸ Nat.succ_lt_succ hn)

theorem operation {n} (hn : n < k.last) (w) :
    layout.role (layout.link k.path n) = .operation w ↔ n = 70 ∧ k.w = w := by
  constructor
  · intro e
    have h := v.layout_ok.role_spec (v.valid_link hn)
    rw [e] at h
    obtain ⟨rfl, _, rfl⟩ := layout.node_eq_body.mp (congrArg Link.src h.2)
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl,rfl⟩
    rw [v.layout_ok.link_op v.paths, layout.role_opLink]

omit [Device] v in
theorem train_mask {n} (hn : n ∈ k.train) :
    ∃ j, layout.role (layout.link k.path n) = .mask k.w.dst j := by
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hn
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le lo
  have hj' : j < layout.count k.w.dst := by omega
  rw [hj, add_assoc]
  change ∃ j', layout.role (layout.link k.path (layout.tailStart k.path.wire + _)) = _
  rw [Layout.role_tail, Layout.roleTail, ite_eq_left]
  · exact ⟨_,rfl⟩
  · exact ⟨Nat.le_add_right .., Nat.add_lt_add_left hj' _⟩

theorem train_of_mask {n} (hn : n < k.last) {t j}
    (e : layout.role (layout.link k.path n) = .mask t j) : n ∈ k.train := by
  have h := v.layout_ok.role_spec (v.valid_link hn)
  rw [e] at h
  obtain ⟨rfl,rfl⟩ := layout.node_eq_tail.mp (congrArg Link.src h.2.2)
  rw [← add_assoc]
  exact Finset.mem_Ico.mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left h.2.1 _⟩

theorem lens {n} (hn : n < k.last) :
    layout.lens (layout.link k.path n) = k.lens n := by
  unfold Layout.lens Key.lens
  split_ifs with m
  · obtain ⟨j,e⟩ := train_mask m; rw [e]; rfl
  · split
    · rename_i e
      exact absurd (v.train_of_mask hn e) m
    · rfl

end Valid

/-! ## Crystal data -/

open Pattern

variable [Pulp] (r : Reel)

/-- Coefficient of the first transverse moment in a dark joint. -/
def firstMoment : ℂ :=
  if k.dark then Complex.ofReal (k.h ^ ι) * lever (r.tilt k.mark) else 0

def hue [Shapes] (n : ℕ) : Mask :=
  if n ∈ k.train then shape k.ap else 1

def tone (n : ℕ) : ℂ :=
  if n = k.mark then 1 else mass (r.tilt n)

def shade (n : ℕ) : Mono → ℂ :=
  if n = k.mark then shaded (mass (r.tilt n)) (k.firstMoment r) else clear

/-- The surviving film at principal order (before fee). -/
def pureFilm [Shapes] (n : ℕ) (x : Mono) : Mask :=
  (k.shade r n x * k.tone r n) • k.hue n

def tint [Shapes] (g : Ten ℂ) : Tint where
  source := g
  paint n := ((k.fee n)⁻¹ * k.tone r n) • k.hue n
  tau := k.shade r

/--
A crystal run. Having paid any charge in full, freeze masks and
commutations at their principal values, and feed a principal gate
drive as well. Mark jets are kept unchanged. So are films and gate
coefficients at nonzero orders; these no longer affect the answer.
-/
def crystal [Shapes] (g : Ten ℂ) : Data :=
  { k.recipe r with
    chord := 0
    clock := fun _ => 0
    pitch := fun _ => 0
    gate := fun x s => if s = 0 then (if x = 0 then g else 0) else r.light x s
    film := fun n x o =>
      if o = 0 then (k.fee n)⁻¹ • k.pureFilm r n x else k.film r n x o }

/-- Path weight. -/
def weight : ℂ :=
  ∏ n ∈ Finset.range k.last with n ≠ k.mark, mass (r.tilt n)

/-- Joint matrix through the test link (principal, or the
pair-derivative expression in the dark case). -/
def joint : Proc :=
  let a := r.row k.mark
  let b := r.row (k.mark+1)
  let z := mass (r.tilt k.mark)
  z • (b 0 * a 0) +
    if k.dark then k.firstMoment r •
      (b {.src 1} * a 0 + b 0 * a {.dst 1})
    else 0

def chain (n : ℕ) : Proc :=
  if n = k.mark then k.joint r else if n = k.mark+1 then 1 else r.row n 0

/-- Leading path response. -/
def response (g : Ten ℂ) : Ten ℂ :=
  k.weight r • push (k.chain r) g (layout.len k.w)

namespace Valid

variable {k} (v : k.Valid) [Shapes]
  (hs : Fit k.skinSize (shape k.ap)) (g : Ten ℂ)
include v

omit [Pulp] in
theorem hue (n) (hs : Fit k.skinSize (shape k.ap)) : OK (k.plan.skin n) (k.hue n) := by
  change OK (if n ∈ k.train then k.skinSize else 0) _
  unfold Key.hue
  split
  · exact ⟨hs, by have := v.skin_size; omega⟩
  · exact OK.one

theorem pure_ok (n x) (hs : Fit k.skinSize (shape k.ap)) :
    OK (k.plan.skin n) (k.pureFilm r n x) :=
  (v.hue n hs).smul _

include hs in
theorem centered :
    k.plan.Centered (k.crystal r g) k.last (k.tint r g) where
  zero_mem := k.mem_xs.mpr (by simp)
  strike_mem := by
    change (0 : Strike) ∈ strikeBox _
    simp [strikeBox, v.strike_pos]
  coil_mem := by
    change (0 : Orders) ∈ square _
    simp [square]
  film_mem := by
    change (0 : Orders) ∈ cells _
    simp [cells, v.film_pos]
  chord := rfl
  clock _ := rfl
  pitch _ := rfl
  gate _ _ := by simp [crystal, tint]
  layer n _ x _ y _ := by
    simp only [layer, crystal, tint, ↓reduceIte]
    rw [guard_good _ ((v.pure_ok r n _ hs).smul _)]
    rw [pureFilm, smul_smul, mul_left_comm, smul_smul]

theorem tax_bar :
    k.tax • bar (k.tint r g) k.last = k.weight r • Spec.train k.w.dst := by
  simp only [bar, tint]
  rw [Finset.prod_smul, smul_smul, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  unfold fee
  rw [Finset.prod_ite_eq', ite_eq_left (Finset.mem_range.mpr v.mark_lt),
    mul_inv_cancel_left₀ v.tax_ne]
  unfold Key.hue tone Key.weight
  rw [Finset.prod_filter, ← Finset.prod_filter (· ∈ k.train), Finset.filter_mem_eq_inter,
    Finset.prod_const, v.count]
  simp only [ne_eq, ite_not]
  rfl

omit v in
theorem block (n : ℕ) (x b : Mono)
    (ho : (slot x b 0).card ≤ order)
    (h : Taylor.fact (slot x b 0) = 1) :
    Pattern.block (k.crystal r g) n x b = r.row n (slot x b 0) := by
  change coil _ _ _ _ x b 0 = _
  ext i j
  simp [coil, Split.coeff, key, h, ho]

theorem blocks (n : ℕ) :
    let d := k.crystal r g
    plain d n = r.row n 0 ∧
    Pattern.block d n spot 0 = r.row n {.src 1} ∧
    Pattern.block d n 0 spot = r.row n {.dst 1} := by
  dsimp only
  have := Nat.succ_le_iff.mpr v.order_pos
  unfold plain
  rw [block, block, block] <;> simp [slot,spot,this]

theorem merged_eq :
    merged (k.crystal r g) k.mark (mass (r.tilt k.mark)) (k.firstMoment r) =
      k.chain r := by
  funext n
  simp only [merged, pair, chain, joint, (v.blocks r g _).1,
    (v.blocks r g _).2.1, (v.blocks r g _).2.2]
  cases h : k.dark <;> simp [firstMoment, h]

include hs in
/-- Exact leading response on crystal data. -/
theorem principal (i : SymIx) :
    k.issue (k.crystal r g) (i,0) 0 =
      k.response r g i • Spec.train k.w.dst := by
  have e := (v.centered r hs g).shaded_result
    (k.mem_xs.mpr (by simpa [spot] using Nat.succ_le_iff.mpr v.order_pos)) v.mark_lt
    (fun n _ hn => by simp [tint,shade,hn])
    (z := mass (r.tilt k.mark)) (w := k.firstMoment r)
    (by simp [tint,shade]) i
  rw [v.merged_eq, k.len] at e
  rw [issue, show k.save (i,0) 0 = 1 by simp [save,deg], one_smul]
  dsimp only
  rw [e, dot, Finsupp.smul_apply, Finsupp.single_eq_same, smul_comm k.tax, v.tax_bar]
  rw [smul_smul, mul_comm]
  rfl

end Valid

/-! ## Exact projections -/

variable (f : Fin 4 → Spec1)

/-- Spectral moments just before projecting in passage n. -/
def source (n : ℕ) (i : SymIx) : Mass :=
  k.factor n • projected k.plan (k.recipe r) (k.stage f n) n i

/-- Their temporal representation. -/
def feed (n : ℕ) (i : SymIx) (x : Mono) : Spec1 :=
  k.factor n • (k.stage f n).time (k.plan.source (k.recipe r) n x i)

/-- State spectra after passage n. -/
def track (n : ℕ) (x : Mono) (i : SymIx) : Spec1 :=
  k.factor n • (k.stage f n).eval (k.plan.state (k.recipe r) n x i)

/-- Full state in spacetime coordinates. -/
def msg (n : ℕ) (v : ℝ) (Y : Vec) : Ten ℂ :=
  k.factor n • readout k.plan (k.recipe r) (k.stage f n) n v Y

theorem source_proj (n i x) :
    k.source r f n i x = proj k.h (k.feed r f n i x) := by
  rw [feed, map_smul]
  simp only [source, Pi.smul_apply, projected, Setup.eval_apply]; rfl

open MeasureTheory
open scoped ContDiff

namespace Valid

variable {k} (v : k.Valid) {f : Fin 4 → Spec1} (hf : ∀ i, Rapid (f i))
include v hf

theorem focus_msg (n : ℕ) (u : ℝ) (Y : Vec) (i) :
    k.msg r f n u Y i =
      ∑ j, focus order k.h u Y (Split.full order (fun a => r.row n a i j))
        (k.source r f n j) := by
  simp only [msg, source, Pi.smul_apply, map_smul, ← Finset.smul_sum]
  congr 1
  exact projection (v.stage hf _) v.T v.W rfl rfl (r.row n) rfl rfl rfl u Y i

theorem message (n u Y i) :
    k.msg r f n u Y i =
      ∑ x ∈ k.plan.xs, mon x Y * syn k.h (k.track r f n x i) u := by
  simp only [msg, readout, track, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mul_left_comm, ← (v.stage hf n).syn_eval (k.plan.state_good _ _ hx i)]
  rfl

theorem smooth_msg (n) :
    ContDiff ℝ ∞ (Function.uncurry (k.msg r f n)) := by
  refine contDiff_pi.mpr fun i => ?_
  simp only [Function.uncurry, msg, readout, Pi.smul_apply, smul_eq_mul]
  exact contDiff_const.mul (ContDiff.sum (fun x hx =>
    (Complex.ofRealCLM.contDiff.comp ((Taylor.contDiff_powMon x).comp contDiff_snd)).mul
      (((v.stage hf n).smooth (k.plan.state_good _ _ hx _)).comp contDiff_fst)))

theorem source_gate (i x q) :
    k.source r f 0 i x q =
      norming k.frame.hIn ^ 4 * Micro.hintegral volume (fun U =>
        Micro.cis (-(q * Split.charge U / k.frame.hIn)) *
          patch k.plan (k.recipe r) (k.scene f) k.T k.W x i U) := by
  rw [source, show k.factor 0 = 1 by simp [factor], one_smul,
    k.stage_early _ (Nat.zero_le _)]
  exact gate (v.scene hf) _ _ rfl x i q

theorem pulse_track (n) {x} (hx : x ∈ k.plan.xs) (i) :
    Pulse k.h (k.stage f n).radius (k.track r f n x i) :=
  ((v.stage hf n).pulse (k.plan.state_good _ _ hx i)).smul _

theorem smooth_feed (n i) {x} (hx : x ∈ k.plan.xs) :
    ContDiff ℝ ∞ (k.feed r f n i x) :=
  contDiff_const.mul ((v.stage hf n).smooth (k.plan.source_good _ _ hx i))

theorem feed_supp (n i x u) (hu : (k.stage f n).radius < |u|) :
    k.feed r f n i x u = 0 := by simp [feed, (v.stage hf n).time_supp _ _ hu]

end Valid

/-! ## Lens expansion

We solve for the compiler output before passage projection
(treating the kernel as part of the projection, not here).
The source is a spatial moment at the link, which should
be related to an integral in the two side variables. At
this stage we give the spectral identity, which would be exact
if the raw oscillatory integrals were replaced by our polynomials:
in frequency and also, for Wide lenses, the time label.
-/

/-- Power coming from the side-variable change of scale to the moment variable. -/
def scale (x : Mono) : ℂ := Complex.ofReal (k.h ^ (ι * x.card))

/-- Taylor value for a Wide mask. -/
def wcut (m : Mask) (u : ℝ) : ℂ :=
  ∑ l ∈ Finset.range filmOrder, (Complex.ofReal (u / k.wide))^l *
    (l.factorial : ℂ)⁻¹ * iteratedDeriv l m.1 0

/-- Multiplier before Wide Taylor. -/
def rawVal (n : ℕ) (x : Mono) (j : ℕ) (u : ℝ) : ℂ :=
  k.scale x * (k.raw r n x j).1 (u / k.h ^ apσ (k.lens n))

/-- Tuned multiplier. -/
def jetVal (n : ℕ) (x : Mono) (j : ℕ) (u : ℝ) : ℂ :=
  if n ∈ k.train then k.rawVal r n x j u
  else k.scale x * k.wcut (k.raw r n x j) u

/-- We never trip the film sanitizer on the specified links. -/
def Genuine : Prop :=
  ∀ n < k.last, ∀ x ∈ k.plan.xs, ∀ y ∈ k.plan.xs, ∀ o ∈ k.plan.films,
    OK (k.plan.skin n) (k.film r n (x+y) o)

theorem layer_eq (h : k.Genuine r) {n x y o}
    (hn : n < k.last) (hx : x ∈ k.plan.xs) (hy : y ∈ k.plan.xs)
    (ho : o ∈ k.plan.films) :
    k.plan.layer (k.recipe r) n (x+y) o = k.film r n (x+y) o :=
  k.plan.guard_good (h n hn x hx y hy o ho)

namespace Valid

variable {k} (v : k.Valid)
include v

omit [Pulp] in
theorem wcut (m u) :
    k.wcut m u = ∑ l ∈ Finset.range filmOrder,
      ((u : ℂ) / k.T)^l * coeff0 m l (k.T / k.wide) := by
  unfold Key.wcut coeff0
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc _ (_ * _), ← mul_assoc _ (_ ^ _), ← mul_pow]
  push_cast
  rw [div_mul_div_cancel₀ (show (k.T : ℂ) ≠ 0 by exact_mod_cast v.T.ne')]

theorem film_sum (n x j) (u : ℝ) :
    (∑ l ∈ Finset.range filmOrder, ((u : ℂ) / k.T)^l *
      (k.film r n x (l,j)).1 (u/k.frame.H)) =
    (k.fee n)⁻¹ * (k.W : ℂ)^j * k.jetVal r n x j u := by
  by_cases h : n ∈ k.train
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr v.film_pos)]
    · have : k.h ^ apσ k.ap = k.frame.H := rfl
      simp [film, pre, jetVal, h, rawVal, scale, Key.lens, this]
      ac_rfl
    · intro l _ hl
      simp [film, h, hl]
  · simp [film, pre, jetVal, h, v.wcut, Finset.mul_sum, scale]
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl

omit [Pulp] in
theorem offset (j : ℕ) :
    (k.W : ℂ)^j • NF.offset k.W ^ j = (arg - 1)^j := by
  funext q
  simp only [Pi.smul_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply,
    NF.offset, smul_eq_mul, ← mul_pow]
  rw [mul_div_cancel₀ _ (by exact_mod_cast v.W.ne')]
  rfl

variable {f : Fin 4 → Spec1} (hf : ∀ i, Rapid (f i))
include hf

/-- Exact feed through the link, in terms of the incoming spectra. -/
theorem feed_link (h : k.Genuine r) {n x}
    (hn : n < k.last) (hx : x ∈ k.plan.xs) (i u) :
    k.feed r f (n+1) i x u =
      ∑ y ∈ k.plan.xs, ∑ j ∈ Finset.range filmOrder, k.jetVal r n (x+y) j u *
        syn k.h ((arg - 1)^j * k.track r f n y i) (k.readLabel n u) := by
  rw [feed, Pi.smul_apply, smul_eq_mul,
    k.plan.time_link _ (T := k.T) (W := k.W) (v.stage hf _) (v.shift f n u) rfl rfl,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [show k.plan.films = cells filmOrder from rfl, cells,
    Finset.sum_product_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only
  rw [← Finset.sum_mul]
  have e :
      (∑ l ∈ Finset.range filmOrder, ((u : ℂ) / k.T)^l *
        (k.plan.layer (k.recipe r) n (x+y) (l,j)).1 (u / (k.stage f (n+1)).H)) =
      (k.fee n)⁻¹ * (k.W : ℂ)^j * k.jetVal r n (x+y) j u := by
    rw [← v.film_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [k.layer_eq r h hn hx hy (Finset.mem_product.mpr ⟨hl,hj⟩)]
    rfl
  rw [e, factor_succ, ← v.offset, track, smul_mul_assoc, mul_smul_comm,
    map_smul, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [mul_inv_cancel_left₀ (v.fee_ne _)]
  rw [show (k.stage f n).h = k.h from rfl]
  ac_rfl

end Valid

open Micro (cis hintegral)

def well (n : ℕ) : ℝ → V 2 → ℝ :=
  Pulp.well (k.lens n) (r.tilt n) k.h

/-- The incident label at a lens, using the ideal lens polynomial. -/
def incident (n : ℕ) (u : ℝ) (y : V 2) : ℝ :=
  k.readLabel n u + k.well r n u y

def iris (χ : V 2 → ℝ) (y : V 2) : ℂ :=
  Complex.ofReal (k.h ^ (-2 * ι)) * χ ((k.h ^ (0.2 * ι))⁻¹ • y)

/-- Spin with the transverse monomial (zero at bad indices). -/
def spin (χ : V 2 → ℝ) (n : ℕ) (x : Mono) (u : ℝ) : Spec1 :=
  fun q => hintegral volume (fun y =>
    (mon x (tx 0 y) * k.iris χ y) * cis (q * k.well r n u y / k.h))

/-- Actual lens moment with ideal incident label and the compiled input. -/
def relaunch (χ : V 2 → ℝ) (n : ℕ) (x : Mono) (i : SymIx) (u : ℝ) : ℂ :=
  hintegral volume (fun y =>
    (mon x (tx 0 y) * k.iris χ y) *
      k.msg r f n (k.incident r n u y) (tx 0 y) i)

/-- Exact-frequency polynomial after replacing spin, before Wide expansion. -/
def flicker (n : ℕ) (x : Mono) (u : ℝ) : Spec1 :=
  ∑ j ∈ Finset.range filmOrder, k.rawVal r n x j u • (arg - 1)^j

theorem flicker_eq (n x u q) :
    k.flicker r n x u q =
    if 0 ∈ x then 0 else
      series (k.lens n) (r.tilt n) (sides x) filmOrder k.h u q := by
  have sz : (sides x).card = x.card := Multiset.card_map ..
  by_cases h : 0 ∈ x
  · simp [flicker, rawVal, raw, h]
  · simp [flicker, rawVal, raw, h, series, sz, scale, arg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl

section
omit [Pulp]

theorem continuous_well (n) : Continuous (Function.uncurry (k.well r n)) := by
  unfold well Pulp.well rad2 focusBase Function.uncurry
  fun_prop

theorem continuous_incident (n) : Continuous (Function.uncurry (k.incident r n)) := by
  unfold incident readLabel
  split
  · exact (((continuous_const.mul continuous_fst).add continuous_const).add (k.continuous_well r n))
  · exact continuous_fst.add (k.continuous_well r n)

theorem continuous_iris {χ} (hc : Continuous χ) : Continuous (k.iris χ) := by
  unfold iris; fun_prop

omit [Built] [Device] [UIdx] in
private theorem mask_cont (x : Mono) :
    Continuous (fun y : V 2 => mon x (tx 0 y)) :=
  (continuous_mon x).comp ((txCLE _).continuous.comp (continuous_const.prodMk continuous_id))

end

namespace Valid

variable {k} (v : k.Valid) {χ : V 2 → ℝ} (hc : Continuous χ) (hs : HasCompactSupport χ)
include v hs

section
omit [Pulp]

theorem compact_iris : HasCompactSupport (k.iris χ) :=
  ((hs.comp_smul (inv_ne_zero (Real.rpow_pos_of_pos v.h (0.2*ι)).ne')).comp_left
    Complex.ofReal_zero).mul_left

include hc

theorem spin_integral (n x u q) :
    k.spin r χ n x u q =
      ∫ y, (mon x (tx 0 y) * k.iris χ y) * cis (q * k.well r n u y / k.h) := by
  refine Micro.hintegral_eq _ (Continuous.integrable_of_hasCompactSupport ?_
    (v.compact_iris hs).mul_left.mul_right)
  refine ((mask_cont x).mul (k.continuous_iris hc)).mul ?_
  have : Continuous (k.well r n u) :=
    (k.continuous_well r n).comp (continuous_const.prodMk continuous_id)
  unfold cis
  fun_prop

theorem spin_eq (n x u q) :
    k.spin r χ n x u q =
    if 0 ∈ x then 0 else
      Pulp.spin χ (k.lens n) (r.tilt n) (sides x) k.h u q := by
  rw [v.spin_integral r hc hs]
  split_ifs with h
  · have van (y : V 2) : Taylor.powMon x (tx 0 y) = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨_,h,rfl⟩)
    simp [mon, van]
  · rw [Pulp.spin, ← integral_const_mul]
    congr 1
    funext y
    have : Taylor.powMon x (tx 0 y) = Taylor.powMon (sides x) y := by
      simp only [Taylor.powMon, sides, Multiset.map_map]
      refine congrArg _ (Multiset.map_congr rfl ?_)
      intro i
      refine Fin.cases (fun e => (h e).elim) (fun _ _ => ?_) i
      simp [tx]
    rw [mon, this]
    unfold iris well
    ac_rfl

theorem continuous_spin (n x u) :
    Continuous (k.spin r χ n x u) := by
  refine continuous_hintegral ?_ (v.compact_iris hs) ?_
  · refine (((mask_cont x).mul (k.continuous_iris hc)).comp continuous_snd).mul ?_
    have : Continuous (k.well r n u) :=
      (k.continuous_well r n).comp (continuous_const.prodMk continuous_id)
    unfold cis
    fun_prop
  · intro q y e
    rw [image_eq_zero_of_notMem_tsupport e, mul_zero, zero_mul]

private theorem synthesis (n x u) (g : Spec1) (hg : Rapid g) :
    syn k.h (k.spin r χ n x u * g) (k.readLabel n u) =
      hintegral volume (fun y =>
        (mon x (tx 0 y) * k.iris χ y) * syn k.h g (k.incident r n u y)) := by
  let a := fun y => mon x (tx 0 y) * k.iris χ y
  let F := fun y q => a y * (cis (q*k.incident r n u y/k.h) * g q)
  have ia : Integrable a :=
    ((mask_cont x).mul (k.continuous_iris hc)).integrable_of_hasCompactSupport
      (v.compact_iris hs).mul_left
  have integr : Integrable (Function.uncurry F) (volume.prod volume) := by
    have cg : Continuous (k.incident r n u) :=
      (k.continuous_incident r n).comp (continuous_const.prodMk continuous_id)
    have ce : Continuous (fun z : V 2 × ℝ => cis (z.2 * k.incident r n u z.1 / k.h)) := by
      unfold cis
      fun_prop
    refine ((ia.mul_prod hg.integrable).bdd_mul (c := 1) ce.aestronglyMeasurable
      (by simp [cis, Complex.norm_exp])).congr ?_
    exact Filter.Eventually.of_forall fun _ => mul_left_comm ..
  calc
    _ = hintegral volume (fun q => hintegral volume (fun y => F y q)) := by
      unfold syn
      change hintegral volume (fun q => cis (q*k.readLabel n u/k.h) *
        (k.spin r χ n x u q * g q)) = _
      congr 1
      funext q
      rw [mul_comm _ (g q), spin, Split.factor, Split.factor]
      congr 1
      funext y
      simp only [F, a, incident, cis, mul_add, add_div,
        Complex.ofReal_add, Complex.exp_add]
      ac_rfl
    _ = hintegral volume (fun y => hintegral volume (F y)) := (swap integr).symm
    _ = _ := by
      congr 1
      funext y
      unfold syn
      exact (Split.factor volume (a y) (fun q => cis (q*k.incident r n u y/k.h)*g q)).symm

end

variable {f : Fin 4 → Spec1} (hf : ∀ i, Rapid (f i))
include hc hf

theorem relaunch_syn (n x i u) :
    k.relaunch r f χ n x i u =
      ∑ b ∈ k.plan.xs,
        syn k.h (k.spin r χ n (x+b) u * k.track r f n b i) (k.readLabel n u) := by
  rw [Finset.sum_congr rfl fun b hb =>
    v.synthesis r hc hs n (x+b) u _ ((v.pulse_track r hf n hb i).rapid v.h)]
  rw [← map_sum, relaunch]
  congr 1
  funext y
  rw [v.message r hf, Finset.mul_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [mon,Taylor.powMon]
  ac_rfl

end Valid

/-- Moment error for one monomial. -/
def gap (χ : V 2 → ℝ) (n : ℕ) (x : Mono) (u : ℝ) (s : Spec1) : ℂ :=
  syn k.h ((k.spin r χ n x u - k.flicker r n x u) * s) (k.readLabel n u)
    + ∑ j ∈ Finset.range filmOrder,
        (k.rawVal r n x j u - k.jetVal r n x j u) *
          syn k.h ((arg - 1)^j * s) (k.readLabel n u)

namespace Valid

variable {k} (v : k.Valid) {f : Fin 4 → Spec1} (hf : ∀ i, Rapid (f i))
include v hf

/-- Exact moment error. -/
theorem relaunch_gap {χ : V 2 → ℝ} (hc : Continuous χ) (hs : HasCompactSupport χ)
    (h : k.Genuine r) {n x} (hn : n < k.last) (hx : x ∈ k.plan.xs) (i u) :
    k.relaunch r f χ n x i u - k.feed r f (n+1) i x u =
      ∑ b ∈ k.plan.xs, k.gap r χ n (x+b) u (k.track r f n b i) := by
  rw [v.relaunch_syn r hc hs hf, v.feed_link r hf h hn hx, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [gap, flicker, sub_mul, Finset.sum_mul, map_sub, Pi.sub_apply,
    smul_mul_assoc, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_sub_distrib]
  abel

end Valid

end Key

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF
