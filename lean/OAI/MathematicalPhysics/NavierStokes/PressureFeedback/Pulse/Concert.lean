module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Program.Centering
import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.CIWidth

/-!
# Pulse synthesis by superposition
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Pulse

open Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

section Partition

/-!
## Smooth partition over nearby slope keys

Each requested tangent offset has a normalized spread across the
grid within a much smaller distance than L⁻¹ (we use L⁻¹¹).
The spread is smoothly varying. In particular we needn't ask
for jet bounds on the singleton-selection scale, which would be
asking for much more than we need.
-/

variable [Scale]

namespace Program

open scoped Rates
open Route

section
variable (P : Program)

/-- Naive (linear) slope offset relative to the flag. -/
def offset (j : 𝓡) := (j - P.flag) / P.l.m

def cursor (b j) := (P.offset j - b) * P.L ^ 11

def ramp (b j) := cstep (P.cursor b j)

def dial (b j) := P.ramp b (j + 1) - P.ramp b j

/-- Spread both target slopes over their lattice neighborhoods. -/
def pan (x c) (i : Cell) :=
  P.dial (P.aim x c) i.1 * P.dial (P.follow x c) i.2

theorem cursor_diff (b j) :
    P.cursor b (j + 1) - P.cursor b j = P.L ^ 11 / P.l.m := by
  unfold cursor offset
  ring

theorem dial_norm (b j) : ‖P.dial b j‖ ≤ ‖P.L‖ ^ 11 / ‖P.l.m‖ :=
  (step_lip _ _).trans_eq (by rw [cursor_diff, norm_div, norm_pow])

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X} {j : X → 𝓡}

theorem ni_offset (hj : NearlyInternalOn j U) : NearlyInternalOn (fun t => P.offset (j t)) U :=
  (hj.sub (.const _)).div_const _

theorem ni_ramp (b) (hj : NearlyInternalOn j U) :
    NearlyInternalOn (fun t => P.ramp b (j t)) U :=
  (((P.ni_offset hj).sub (.const _)).mul (.const _)).cstep

theorem ni_dial (b) (hj : NearlyInternalOn j U) :
    NearlyInternalOn (fun t => P.dial b (j t)) U :=
  (P.ni_ramp b (hj.add (.const _))).sub (P.ni_ramp b hj)

end

variable {P : Program} [p : Params]

namespace Good
variable (h : P.Good)
include h

theorem cursor_le (b j) : P.cursor b j ≤ P.cursor b (j + 1) := by
  rw [← sub_nonneg, cursor_diff]
  exact (div_pos (pow_pos h.pos _) h.lattice.pos).le

theorem dial_nonneg (b j) : 0 ≤ P.dial b j :=
  sub_nonneg.mpr (monotone_cstep (h.cursor_le b j))

theorem horns : P.offset P.l.lo ≤ -1 ∧ 1 ≤ P.offset (P.l.hi + 1) := by
  have m := h.lattice.pos
  rw [offset, offset, div_le_iff₀ m, le_div_iff₀ m, Lattice.lo, Lattice.hi]
  rcases h.flag with d | d <;> rw [d] <;> constructor <;> linarith

variable [Separated p] {j b : 𝓡}

theorem dial_total (hb : ‖b‖ < 1) :
    isum P.l.lo P.l.hi (P.dial b) = 1 := by
  have lo : P.ramp b P.l.lo = 0 := by
    apply cstep_zero_of_nonpos
    have e : -1 < b := neg_lt.mp (col_lt zero_le_one (by simpa using hb))
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (h.horns.1.trans e.le)) (pow_pos h.pos _).le
  have hi : P.ramp b (P.l.hi + 1) = 1 := by
    apply cstep_one_of_one_le
    rw [cursor, ← div_le_iff₀ (pow_pos h.pos 11), le_sub_iff_add_le]
    apply le_trans _ h.horns.2
    exact (col_lt zero_le_one (by trop [h.low, hb])).le
  rw [isum_of_primitive (f := P.dial b) (g := P.ramp b) (P.ni_ramp _ .id)
    (fun _ _ => rfl), cceil_eq_self h.lattice.lo, cfloor_eq_self h.lattice.hi,
    max_eq_left (h.lattice.nonempty.trans (le_add_of_nonneg_right zero_le_one)),
    lo, hi, sub_zero]

theorem cursor_near (he : P.dial b j ≠ 0) :
    ‖P.cursor b j‖ ≤ 1 := by
  have u := h.cursor_le b j
  unfold dial ramp at he
  have p : P.cursor b j < 1 := lt_of_not_ge fun n =>
    he (by rw [cstep_one_of_one_le n, cstep_one_of_one_le (n.trans u), sub_self])
  have q : 0 < P.cursor b (j + 1) := lt_of_not_ge fun n =>
    he (by rw [cstep_zero_of_nonpos n, cstep_zero_of_nonpos (u.trans n), sub_self])
  have r : P.L ^ 11 / P.l.m ≤ 1 :=
    (col_lt zero_le_one (by trop [h.high, h.lattice.mesh])).le
  have d : -P.cursor b j ≤ P.cursor b (j + 1) - P.cursor b j :=
    le_add_of_nonneg_left q.le
  rw [cursor_diff] at d
  exact Profile.bound ⟨neg_le.mp (d.trans r), p.le⟩

theorem offset_err (hj : j ∈ P.l.keys) :
    ‖P.l.b j - j / P.l.m‖ ≤ (cost 401)⁻¹ := by
  have e := h.lattice.unit hj
  have n := h.lattice.ν_pos hj
  rw [Lattice.b, div_sub' n.ne']
  have r : j / P.l.m - P.l.ν j * (j / P.l.m) = P.l.ε * (j / P.l.m) ^ 2 := by rw [Lattice.ν]; ring
  rw [r]
  trop [e, Lattice.ratio hj, h.lattice.shift]

theorem nearby (hj : j ∈ P.l.keys) (he : P.dial b j ≠ 0) :
    ‖P.l.b j - P.slope - b‖ ≤ (‖P.L‖ ^ 10)⁻¹ := by
  have e := h.cursor_near he
  unfold cursor at e
  rw [show P.l.b j - P.slope - b =
    (P.l.b j - j / P.l.m) - (P.l.b P.flag - P.flag / P.l.m) + (P.offset j - b) by
      rw [Program.slope, offset]; ring]
  trop [h.offset_err hj, h.offset_err h.key, e, h.low, h.high]

/-- Both target slopes are approximated at every active cell. -/
theorem pan_snap {x c i} (hi : i ∈ P.g.keys) (he : P.pan x c i ≠ 0) : P.Snap x c i :=
  ⟨hi, h.nearby hi.1 (left_ne_zero_of_mul he), h.nearby hi.2 (right_ne_zero_of_mul he)⟩

theorem volume : ‖P.g.size‖ ≤ ‖P.l.m‖ ^ 2 := by
  change ‖P.l.rail.count * P.l.rail.count‖ ≤ _
  trop [h.lattice.count, h.lattice.mesh]

theorem pan_bound (x c i) : ‖P.pan x c i‖ ≤ ‖P.L‖ ^ 22 / ‖P.g.size‖ := by
  unfold pan
  trop [h.volume, h.grid.large, P.dial_norm (P.aim x c) i.1, P.dial_norm (P.follow x c) i.2]

end Good

variable [Separated p] {a : 𝓡} {B : ℝ}

theorem Centered.partition (h : P.Centered a B)
    {x c} (hx : x ∈ P.Ω) (hc : c ∈ P.centers a) : Partition P.g (P.pan x c) := by
  have n : NearlyInternalOn (P.pan x c) P.g.keys :=
    (P.ni_dial _ NearlyInternalOn.id.fst).mul (P.ni_dial _ NearlyInternalOn.id.snd)
  refine ⟨n, fun _ _ => mul_nonneg (h.good.dial_nonneg ..) (h.good.dial_nonneg ..), ?_⟩
  rw [h.good.grid.total_eq n]
  have u := h.good.dial_total (b := P.aim x c) (by trop [h.aim hx hc, h.ok])
  have v := h.good.dial_total (b := P.follow x c) (by trop [h.follow hx hc, h.ok])
  apply Eq.trans _ u
  apply isum_congr
  intro i _
  change isum P.l.lo P.l.hi (fun j => P.dial (P.aim x c) i • P.dial (P.follow x c) j) = _
  rw [isum_smul (P.ni_dial _ .id), v, smul_eq_mul, mul_one]

/-! ### Filing the partition and amplitude factors -/

/-- Depending on label, center and grid cell, e.g. a density of coefficients
per unit center time. -/
abbrev Density := AsymptoticVector3 → 𝓡 → Cell → 𝓡

/-- Accounting for this density: joint NI (for summing/integrating),
and filed in label directions. -/
structure Stock (P : Program) (a : 𝓡) (W : Set AsymptoticVector3) (f : Density) : Prop where
  ni : NearlyInternalOn (fun p => f p.1.2 p.2 p.1.1) ((P.g.keys ×ˢ P.Ω) ×ˢ P.centers a)
  file {c i} : c ∈ P.centers a → i ∈ P.g.keys →
    MovingDomain.HasLineExtensionBound (P.s.run.land W) (fun x => f x c i)

variable {W : Set AsymptoticVector3}

namespace Stock

omit p [Separated p]

variable {f g : Density}

section

theorem static {f : Cell → 𝓡 → 𝓡}
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (P.g.keys ×ˢ P.centers a)) :
    P.Stock a W (fun _ c i => f i c) where
  ni := hf.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
    (fun _ hp => ⟨hp.1.1, hp.2⟩)
  file _ _ := (LineExtensionBound.const _ _).filed

theorem item {f : Cell → 𝓡} (hf : NearlyInternalOn f P.g.keys) :
    P.Stock a W (fun _ _ i => f i) :=
  static hf.liftLeft

theorem fixed (q : 𝓡) : P.Stock a W (fun _ _ _ => q) := item (.const _)

theorem sub (hf : P.Stock a W f) (hg : P.Stock a W g) :
    P.Stock a W (fun x c i => f x c i - g x c i) where
  ni := hf.ni.sub hg.ni
  file hc hi := ((hf.file hc hi).loan.sub (hg.file hc hi).loan).filed

theorem mul (hf : P.Stock a W f) (hg : P.Stock a W g) :
    P.Stock a W (fun x c i => f x c i * g x c i) where
  ni := hf.ni.mul hg.ni
  file hc hi := ((hf.file hc hi).loan.mul (hg.file hc hi).loan).filed

theorem add (hf : P.Stock a W f) (hg : P.Stock a W g) :
    P.Stock a W (fun x c i => f x c i + g x c i) where
  ni := hf.ni.add hg.ni
  file hc hi := ((hf.file hc hi).loan.add (hg.file hc hi).loan).filed

theorem neg (hf : P.Stock a W f) :
    P.Stock a W (fun x c i => -f x c i) :=
  ⟨hf.ni.neg, fun hc hi => (hf.file hc hi).loan.neg.filed⟩

theorem pow (hf : P.Stock a W f) (n : ℕ) :
    P.Stock a W (fun x c i => f x c i ^ n) :=
  ⟨hf.ni.pow _, fun hc hi => ((hf.file hc hi).loan.pow _).filed⟩

theorem restrict {V} (hf : P.Stock a W f) (hv : V ⊆ W) :
    P.Stock a V f :=
  ⟨hf.ni, fun hc hi => (hf.file hc hi).restrict ⟨Subset.rfl, fun _ => hv⟩⟩

end

theorem cut (hf : P.Stock a W f) {K : ℝ} {V}
    (h : Narrow K (P.s.run.land W) (P.s.run.land V))
    (hb : ∀ x ∈ P.Ω, ∀ c ∈ P.centers a, ∀ i ∈ P.g.keys, ‖f x c i‖ ≤ K) :
    P.Stock a V (fun x c i => cstep (f x c i)) :=
  ⟨hf.ni.cstep, fun hc hi => h.cut (hf.file hc hi) (fun _ hx => hb _ hx _ hc _ hi)⟩

theorem inv (hf : P.Stock a W f) {K : ℝ} {V}
    (h : Narrow K (P.s.run.land W) (P.s.run.land V))
    (hb : ∀ x ∈ P.Ω, ∀ c ∈ P.centers a, ∀ i ∈ P.g.keys, ‖f x c i‖ ∈ Icc K⁻¹ K) :
    P.Stock a V (fun x c i => (f x c i)⁻¹) :=
  ⟨hf.ni.inv (fun _ hp => norm_pos_iff.mp
    (lt_of_lt_of_le (by trop [h.one_le]) (hb _ hp.1.2 _ hp.2 _ hp.1.1).1)),
    fun hc hi => h.inv (hf.file hc hi) (fun _ hx => hb _ hx _ hc _ hi)⟩

end Stock

namespace Centered
variable (h : P.Centered a B)
include h

omit [Separated p] in
theorem stocked {f : 𝓡 × AsymptoticVector3 → 𝓡} {δ}
    (hf : MovingDomain.HasLineExtensionBound ((P.s.run.full δ W).sheet P.s.run) f) :
    P.Stock a W (fun x c _ => f (P.z c, x)) where
  ni := hf.ni.comp ((NearlyInternalOn.id.snd.min (.const _)).prod NearlyInternalOn.id.fst.snd)
    (fun _ hp => ⟨h.zmem hp.2, hp.1.2⟩)
  file hc _ := hf.comp ((P.s.run.full δ W).slice _ (h.zmem hc))

-- Static label slices let us choose any available positive time width.
theorem shrink (n) :
    Narrow (cost 404) (P.s.run.land (tierWays n)) (P.s.run.land (tierWays (n + 1))) :=
  let ⟨_, hw⟩ := h.good.shifted.wide.exists
  hw.stack.land_narrow n

theorem stock_data :
    P.Stock a (tierWays 2) (fun x c _ => P.r x (P.z c)) ∧
    P.Stock a (tierWays 2) (fun x c _ => (P.r x (P.z c))⁻¹) ∧
    P.Stock a (tierWays 2) (fun x c _ => P.D x (P.z c)) ∧
    P.Stock a (tierWays 2) (fun x c _ => P.Q x (P.z c)) ∧
    P.Stock a (tierWays 2) (fun x c _ => P.peak x c) := by
  obtain ⟨_, hw⟩ := h.good.shifted.wide.exists
  have e := hw.plot
  refine ⟨h.stocked e.r, h.stocked e.ir, h.stocked e.D, h.stocked e.Q, ?_⟩
  have y : P.Stock a (tierWays 2) (fun _ c _ => c - P.z c) :=
    Stock.static (NearlyInternalOn.id.snd.sub (NearlyInternalOn.id.snd.min (.const _)))
  exact (h.stocked e.η).add ((Stock.fixed _).mul
    ((h.stocked hw.file_time).add (y.mul (h.stocked e.Q))))

theorem stock_aim : P.Stock a (tierWays 3) (fun x c _ => P.aim x c) := by
  apply Stock.neg
  exact h.stock_data.2.2.2.2.inv (h.shrink 2) (fun _ hx _ hc _ _ =>
    by constructor <;> trop [h.peak hx hc, h.ok, h.good.high])

theorem stock_follow : P.Stock a (tierWays 3) (fun x c _ => P.follow x c) :=
  h.stock_aim.sub ((h.stock_aim.pow _).mul
    (h.stock_data.1.restrict (ways_anti (by decide))))

theorem stock_dial {b : AsymptoticVector3 → 𝓡 → 𝓡} {j : Cell → 𝓡}
    (hb : P.Stock a (tierWays 3) (fun x c _ => b x c))
    (hb' : ∀ x ∈ P.Ω, ∀ c ∈ P.centers a, ‖b x c‖ ≤ 1)
    (hj : NearlyInternalOn j P.g.keys) (mem : MapsTo j P.g.keys P.l.keys) :
    P.Stock a (tierWays 4) (fun x c i => P.dial (b x c) (j i)) := by
  have g (k) (n : NearlyInternalOn k P.g.keys) (u : ∀ i ∈ P.g.keys, ‖k i‖ ≤ ‖P.l.m‖) :
      P.Stock a (tierWays 4) (fun x c i => P.ramp (b x c) (k i)) := by
    apply Stock.cut _ (h.shrink 3)
    · intro x hx c hc i hi
      unfold cursor offset
      trop [u i hi, Lattice.key_norm h.good.key, hb' x hx c hc, h.good.high]
    · exact ((Stock.item (P.ni_offset n)).sub hb).mul (.fixed _)
  have u (i) (hi : i ∈ P.g.keys) := Lattice.key_norm (mem hi)
  exact (g _ (hj.add (.const 1)) (fun i hi => by trop [u i hi, h.good.lattice.mesh])).sub
    (g _ hj u)

variable (hw : W ⊆ ball 406)
include hw

/-- Partition weights are filed: even if the mesh is extremely fine,
as a function of *label* this is a product of simple step differences. -/
theorem stock_pan : P.Stock a W P.pan :=
  let d := h.stock_dial h.stock_aim (fun _ hx _ hc => by trop [h.aim hx hc, h.ok])
    NearlyInternalOn.id.fst (fun _ hi => hi.1)
  let e := h.stock_dial h.stock_follow (fun _ hx _ hc => by trop [h.follow hx hc, h.ok])
    NearlyInternalOn.id.snd (fun _ hi => hi.2)
  (d.mul e).restrict (tests_ways hw (by decide))

omit hw in
theorem ni_b : NearlyInternalOn P.b P.g.keys :=
  ((NearlyInternalOn.id.fst.div_const _).div
    (Family.ν P.l NearlyInternalOn.id.fst)
    (fun _ hi => (h.good.lattice.ν_pos hi.1).ne')).sub (.const _)

theorem stock_lamp : P.Stock a W P.lamp := by
  unfold lamp
  simp only [div_eq_mul_inv]
  obtain ⟨r, s, d, q, -⟩ := h.stock_data
  exact ((((Stock.fixed _).mul q).mul s).mul
    ((d.pow _).mul (((Stock.item h.ni_b).pow _).mul (r.pow _)))).restrict
      (tests_ways hw (by decide))

theorem stock_spark : P.Stock a W P.spark :=
  ((Stock.item h.ni_b).pow _).neg.mul
    ((h.stock_data.1.pow _).restrict (tests_ways hw (by decide)))

omit hw
variable {x : AsymptoticVector3} (hx : x ∈ P.Ω) {c : 𝓡} (hc : c ∈ P.centers a)
include hx hc

theorem lamp_pos (i) : 0 ≤ P.lamp x c i := by
  have z := h.zmem hc
  exact mul_nonneg (div_nonneg (mul_nonneg h.good.pos.le (h.Qpos hx z).le) (h.rpos hx z).le)
    (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _)))

variable {i : Cell} (hi : i ∈ P.g.keys)
include hi

theorem lamp_bound : ‖P.lamp x c i‖ ≤ ‖P.L‖ ^ 2 := by
  unfold lamp
  have z := h.zmem hc
  trop [h.ok, h.bounds hx z, h.bottom hx z (h.ze hc), h.good.b hi]

theorem spark_bound : ‖P.spark x c i‖ ≤ ‖P.L‖ ^ 2 := by
  unfold spark
  trop [h.ok, h.bounds hx (h.zmem hc), h.good.b hi]

end Centered
end Program

end Partition

section Synthesis

/-!
## Axial and mixed pulse synthesis

We integrate speakers over center-time, applying the smooth partition.
Sections "General estimates", "Axial" (late support and positivity),
"Mixed" (drive by differentiated target).
-/

variable [Scale] [p : Params]

/-! ### General estimates -/

open Route
open scoped Rates

section
variable {m : Option ℝ}

theorem Tracks.mul {x y} (h : Tracks m x y) (z) :
    Tracks m (x * z) (y * z) := by
  cases m
  · exact congrArg (· * z) h
  · rw [Tracks, norm_mul, norm_mul, ← _root_.mul_assoc]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem Tracks.mul_left {x y} (h : Tracks m x y) (z) :
    Tracks m (z * x) (z * y) := by rw [mul_comm z x, mul_comm z y]; exact h.mul z

/-- Integrating preserves not just positivity of the baseline, but
also a sharp-norm bound by that baseline. -/
theorem tracks_intervalIntegral (hm : Ticket m) {a b} (ho : a ≤ b)
    {f g} (hf : NearlyInternalOn f (uIcc a b)) (hg : NearlyInternalOn g (uIcc a b))
    (h : ∀ c ∈ uIcc a b, 0 ≤ f c ∧ Tracks m (f c) (g c)) :
    0 ≤ intervalIntegral a b f ∧ Tracks m (intervalIntegral a b f) (intervalIntegral a b g) := by
  have np c hc := (h c hc).1
  refine ⟨by
    rw [uIcc_of_le ho] at hf np
    exact intervalIntegral_nonneg ho hf np, ?_⟩
  cases m with
  | none => exact intervalIntegral_congr fun _ hc => (h _ hc).2
  | some A => exact norm_intervalIntegral_le_norm_intervalIntegral hg hf np (by trop [hm A rfl]) fun _ hc => (h _ hc).2

end

namespace Program

def turn (P : Program) (d : Density) : Density :=
  fun x c i => P.pan x c i * d x c i

/-- Issue coefficients: multiply by pan weight then integrate over centers. -/
def issue (P : Program) (a b : 𝓡) (d : Density) : Tab :=
  fun i x => intervalIntegral a b (fun c => P.turn d x c i)

variable {P : Program} {a b t : 𝓡} {x : AsymptoticVector3}
  {B δ : ℝ} {W : Set AsymptoticVector3} {d : Density}

namespace Stock
omit p

theorem here (hd : P.Stock a W d) (hx : x ∈ P.Ω) :
    NearlyInternalOn (fun p => d x p.1 p.2) (P.centers a ×ˢ P.g.keys) :=
  hd.ni.comp ((NearlyInternalOn.id.snd.prod (NearlyInternalOn.const _)).prod NearlyInternalOn.id.fst)
    (fun _ hp => ⟨⟨hp.2, hx⟩, hp.1⟩)

theorem cell (hd : P.Stock a W d) (hx : x ∈ P.Ω) {i} (hi : i ∈ P.g.keys) :
    NearlyInternalOn (fun c => d x c i) (P.centers a) :=
  (hd.here hx).holdRight hi

theorem lane (hd : P.Stock a W d) {i} (hi : i ∈ P.g.keys) :
    NearlyInternalOn (fun p => d p.1 p.2 i) (P.Ω ×ˢ P.centers a) :=
  hd.ni.comp (((NearlyInternalOn.const i).prod NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
    (fun _ hp => ⟨⟨hi, hp.1⟩, hp.2⟩)

theorem center (hd : P.Stock a W d) (hx : x ∈ P.Ω) {c} (hc : c ∈ P.centers a) :
    NearlyInternalOn (d x c) P.g.keys :=
  (hd.here hx).holdLeft hc

end Stock

namespace Centered
variable (h : P.Centered a B)
include h

omit p h in
theorem zone (hb : b ∈ P.centers a) : uIcc a b ⊆ P.centers a := by
  rw [uIcc_of_le hb.1]
  exact Icc_subset_Icc le_rfl hb.2

theorem gate_mem : a ∈ P.U := by
  have e := h.zmem (c := a) ⟨le_rfl, h.end_le⟩
  rwa [P.z_of_le h.stop] at e

variable [Separated p]
variable (hs : Session P.s P.order δ W) (hd : P.Stock a W d)
include hs hd

theorem turning : P.Stock a W (P.turn d) := (h.stock_pan hs.tests.width).mul hd

/-- Any accounted density with the indicated coarse bound results in
cheap filed coefficients, via the pan volume estimate. -/
theorem tally (hb : b ∈ P.centers a)
    (bd : ∀ x ∈ P.Ω, ∀ c ∈ P.centers a, ∀ i ∈ P.g.keys, ‖d x c i‖ ≤ ‖P.L‖ ^ 4) :
    Tallied P.s W P.g (P.issue a b d) (‖P.L‖ ^ 26 / ‖P.g.size‖) := by
  have v := h.turning hs hd
  have pos : 0 ≤ ‖P.L‖ ^ 26 / ‖P.g.size‖ := by positivity
  refine ⟨pos, NearlyInternalOn.intervalIntegral_const
    (v.ni.mono (prod_mono Subset.rfl (zone hb))), fun i hi => ?_⟩
  apply (LineExtensionBound.ci (f := fun x c => P.turn d x c i)
    (A := ‖P.L‖ ^ 26 / ‖P.g.size‖) ?_ ?_).mono
  · exact mul_le_of_le_one_left pos (h.dist hb h.gate_mem)
  · exact (v.lane hi).mono (prod_mono Subset.rfl (zone hb))
  · intro c hc
    apply hs.land.pay (v.file (zone hb hc) hi) pos
    intro x hx
    unfold turn
    trop [h.good.pan_bound x c i, bd x hx c (zone hb hc) i hi]

end Centered

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] {f : Cell → E}

def aggregate (P : Program) (d : Density) (x : AsymptoticVector3) (f : Cell → E) (c) :=
  P.g.total (fun i => P.turn d x c i • f i)

namespace Centered

variable [Separated p] (h : P.Centered a B)
    (hs : Session P.s P.order δ W) (hd : P.Stock a W d)
    (hx : x ∈ P.Ω) (hf : NearlyInternalOn f P.g.keys)
include h hs hd hx hf

theorem joint :
    NearlyInternalOn (fun p => P.turn d x p.1 p.2 • f p.2) (P.centers a ×ˢ P.g.keys) :=
  ((h.turning hs hd).here hx).smul hf.liftRight

theorem all : NearlyInternalOn (P.aggregate d x f) (P.centers a) :=
  NearlyInternalOn.isum (h.good.grid.flatten (h.joint hs hd hx hf))

/-- Fubini: to play these coefficients, can play one center at a time
and integrate. -/
theorem agg (hb : b ∈ P.centers a) :
    P.g.total (fun i => P.issue a b d i x • f i) = intervalIntegral a b (P.aggregate d x f) := by
  refine Eq.trans ?_ (h.good.grid.total_intervalIntegral (f := fun i c => P.turn d x c i • f i)
    ((h.joint hs hd hx hf).mono (prod_mono (zone hb) Subset.rfl)))
  exact h.good.grid.congr fun _ hi =>
    (intervalIntegral_smul_const (((h.turning hs hd).cell hx hi).mono (zone hb)) _).symm

/-- Error mechanism: CIWidth about observation time, after the (convex)
sum over cells. -/
theorem error
    (t) {l r} (on : uIcc l r ⊆ P.centers a)
    {H : 𝓡 → E} (nH : NearlyInternalOn H (uIcc l r)) {A} (pa : 0 ≤ A)
    (he : ∀ c ∈ uIcc l r, ∀ i, P.Snap x c i →
      ‖d x c i • f i - H c‖ * ‖c - t‖ ≤ A) :
    ‖intervalIntegral l r (P.aggregate d x f) - intervalIntegral l r H‖ ≤ A := by
  have n := (h.all hs hd hx hf).mono on
  rw [← intervalIntegral_sub n nH]
  apply norm_intervalIntegral_le_of_center (n.sub nH) t
  intro c hc
  have p := h.partition hx (on hc)
  have g := h.good.grid
  have u := ((h.turning hs hd).center hx (on hc)).smul hf
  have v := p.ni.smul (.const (H c))
  rw [aggregate, ← norm_smul, ← p.const g (H c), ← g.sub u v, ← g.smul (u.sub v)]
  apply p.bound g pa ((NearlyInternalOn.const _).smul (u.sub v))
  intro i hi
  rw [turn, mul_smul, ← smul_sub, norm_smul, norm_smul]
  by_cases e : P.pan x c i = 0
  · simp [e]
  · trop [he c hc i (h.good.pan_snap hi e)]

end Centered
end

/-- Time regularity needed of the target (axial or mixed). -/
structure Smooth (s : Scene) (x : AsymptoticVector3) (V : Part) (B : ℝ) : Prop where
  run : s.run.Good
  reg : RegularOn (fun t => V (t, x)) s.run.U
  bound {R t u} : s.run.At R t → s.run.At R u → fee t u (fun v => V (v, x)) ≤ B

namespace Smooth
variable {s : Scene} {V : Part} (h : Smooth s x V B)
include h

theorem size (ht : t ∈ s.run.U) : ‖V (t, x)‖ ≤ B :=
  fee_left (h.bound (at_depth ht) (at_depth ht))

theorem dot (ht : t ∈ s.run.U) : ‖timeDot V (t, x)‖ ≤ B :=
  h.run.dirDerivWithin_from_fee h.reg (at_depth ht) (fun _ hu => h.bound hu (at_depth ht))

theorem lip {u} (ht : t ∈ s.run.U) (hu : u ∈ s.run.U) :
    ‖V (t, x) - V (u, x)‖ ≤ B * ‖t - u‖ :=
  h.run.lip h.reg ht hu (fun _ _ _ => h.bound)

end Smooth

/-! ### Axial block -/

abbrev axB := cost 316.94
abbrev axGate (P : Program) := P.s.run.axial
abbrev weight (P : Program) := Profile.mass (-P.L) P.L

/-- Density to hit axial level w, to combine with pan then integrate. -/
def lights (P : Program) (w : Part) : Density :=
  fun x c i => P.weight⁻¹ * (w (P.z c, x) * P.lamp x c i)

def torch (P : Program) (w) :=
  P.issue P.axGate P.endTime (P.lights w)

structure Ax (P : Program) : Prop where
  good : P.Good
  c : P.c = -1
  d : P.d = Profile.key
  price : ‖P.L‖ = cost 317

variable [Separated p]

namespace Ax
variable (h : P.Ax)
include h

theorem center : P.Centered P.axGate axB where
  good := h.good
  line := by rw [h.c, h.d]; exact Profile.tuned
  gate := ⟨_, h.good.scene.run.axial, by tfast⟩
  ok := ⟨by tfast, by trop [h.price]⟩

theorem right : P.endTime ∈ P.centers P.axGate := ⟨h.center.end_le, le_rfl⟩

theorem sleeve : P.sleeve.Good P.order (cost 317.1) :=
  h.good.sleeve (by unfold Program.price; trop [h.price])

theorem weight : ‖P.weight‖ = 1 :=
  Profile.weight h.good.pos (by trop [h.price])

omit [Separated p] in
theorem nonneg : 0 ≤ P.weight :=
  Profile.mass_nonneg ((neg_nonpos.mpr h.good.pos.le).trans h.good.pos.le)

section
variable (hs : Session P.s P.order δ W)
include hs

theorem file {w : Part} (hw : MovingDomain.HasLineExtensionBound (P.s.desk δ W) w) :
    P.Stock P.axGate W (P.lights w) :=
  (Stock.fixed _).mul ((h.center.stocked hw).mul (h.center.stock_lamp hs.tests.width))

variable {m : Option ℝ} {Z : StressField} (hz : Ask P.s P.order δ W m Z)
include hz

theorem stock : P.Stock P.axGate W (P.lights (level P.s Z)) :=
  h.file hs (hs.file_level hz.entry.file)

/-- These axial coefficients respect baseline tracking — crucial
for admissibility in books. -/
theorem tracks (hm : Ticket m) {i} (hi : i ∈ P.g.keys) (hx : x ∈ P.Ω) :
    let r := P.torch (P.order.baseline P.s) i x
    0 ≤ r ∧ Tracks m r (P.torch (level P.s Z) i x) := by
  have z := Centered.zone h.right
  have a := h.center.turning hs (h.file hs hs.file_baseline)
  have b := h.center.turning hs (h.stock hs hz)
  refine tracks_intervalIntegral hm h.right.1 ((a.cell hx hi).mono z) ((b.cell hx hi).mono z) ?_
  intro c hc
  have v := h.center.zmem (z hc)
  exact ⟨mul_nonneg ((h.center.partition hx (z hc)).nonneg i hi)
    (mul_nonneg (inv_nonneg.mpr h.nonneg)
      (mul_nonneg (hs.charge.baseline hx v) (h.center.lamp_pos hx (z hc) _))),
    (((hz.tracks _ hx _ v).mul _).mul_left _).mul_left _⟩

theorem smooth (hx : x ∈ P.Ω) : Smooth P.s x (level P.s Z) axB where
  run := hs.run
  reg := hs.reg (hs.file_level hz.entry.file) hx
  bound ht hu := by
    have e := h.good.scene.poise hx ht hu
    unfold level axial
    trop [hz.entry.through hx ht hu, e.hat_d, e.depth]

theorem tally : Tallied P.s W P.g (P.torch (level P.s Z)) (cost 317.5 / ‖P.g.size‖) := by
  refine (h.center.tally hs (h.stock hs hz) h.right ?_).mono (by trop [h.price])
  intro x hx c hc i hi
  unfold lights
  trop [(h.smooth hs hz hx).size (h.center.zmem hc), h.center.lamp_bound hx hc hi, h.weight, h.price]

variable (hx : x ∈ P.Ω) (ht : t ∈ P.U)
include hx ht

omit hs h [Separated p] in
theorem off (he : t ≤ P.axGate + P.s.run.gap) : level P.s Z (t, x) = 0 := by
  rw [level, axial, hz.quiet x hx t ht he, zero_mulVec, dotProduct_zero]

theorem cell {c} (hc : c ∈ P.centers P.axGate) {i} (hi : P.Snap x c i) :
    ‖P.lights (level P.s Z) x c i • level P.s (P.sleeve.quad i) (t, x)
      - P.weight⁻¹ * (level P.s Z (t, x) * P.envelope x t c)‖ * ‖c - t‖ ≤ axB ^ 300 / ‖P.L‖ := by
  rw [lights, smul_eq_mul, _root_.mul_assoc, ← mul_sub,
    norm_mul, norm_inv, h.weight, inv_one, one_mul, mul_comm]
  have s := h.smooth hs hz hx
  have z := h.center.zmem hc
  exact h.center.axial_cell hx hc hi ht h.c h.d (s.size z) (s.lip ht z) fun e =>
    off hz hx ht ((e.trans h.center.early).trans (le_add_of_nonneg_right hs.run.gap_pos.le))

omit hs hz in
theorem normalize {w : 𝓡} (hw : ‖w‖ ≤ axB)
    (ho : t ≤ P.axGate + P.s.run.gap → w = 0) :
    ‖intervalIntegral P.axGate P.endTime (fun c => P.weight⁻¹ • (w • P.envelope x t c)) - w‖ ≤
      axB ^ 15 / ‖P.L‖ := by
  have n := (h.center.ni_envelope hx t).mono (Centered.zone h.right)
  rw [intervalIntegral_smul ((NearlyInternalOn.const _).smul n),
    intervalIntegral_smul n, smul_eq_mul, smul_eq_mul]
  rcases le_total t (P.axGate + P.s.run.gap) with e | e
  · rw [ho e, zero_mul, mul_zero, sub_self, norm_zero]
    trop []
  · have d : P.weight⁻¹ * (w * P.weight) = w := by
      have m : P.weight ≠ 0 := norm_pos_iff.mp (by rw [h.weight]; norm_num)
      rw [mul_left_comm, inv_mul_cancel₀ m, mul_one]
    conv_lhs => arg 1; rhs; rw [← d]
    rw [← mul_sub, ← mul_sub]
    trop [hw, h.weight, h.center.normalize hx ht e]

theorem accuracy :
    ‖level P.s (P.g.emit P.sleeve.quad (P.torch (level P.s Z))) (t, x) - level P.s Z (t, x)‖ ≤
      (cost 316.85)⁻¹ := by
  have g := h.good.grid
  have k : Tuned P.s δ W P.g P.sleeve.quad (cost 317.1) := h.sleeve.quad hs
  rw [k.level_emit g (h.tally hs hz) hx ht]
  have n : NearlyInternalOn (fun i => level P.s (P.sleeve.quad i) (t, x)) P.g.keys :=
    (NearlyInternalOn.const _).dot ((k.here hx ht).mulVec (.const _))
  have u := h.stock hs hz
  rw [torch, h.center.agg hs u hx n h.right]
  have v := Centered.zone h.right
  have j := (h.center.ni_envelope hx t).mono v
  have nH := (NearlyInternalOn.const P.weight⁻¹).smul
    ((NearlyInternalOn.const (level P.s Z (t, x))).smul j)
  have e := h.center.error hs u hx n t v nH
    (A := axB ^ 300 / ‖P.L‖) (by trop []) (fun _ hc _ hi => h.cell hs hz hx ht (v hc) hi)
  have f := h.normalize hx ht ((h.smooth hs hz hx).size ht) (off hz hx ht)
  exact um_trans (e.trans (by trop [h.price])) (f.trans (by trop [h.price]))

end

theorem play : ∃ a, AxBlock P.s P.l P.order a :=
  ⟨_, h.sleeve.ax (P.torch (P.order.baseline P.s)) fun hs hm hz =>
    ⟨_, h.tally hs hz, fun _ hi _ hx => h.tracks hs hz hm hi hx,
      fun _ hx _ ht => h.accuracy hs hz hx ht⟩⟩

end Ax

theorem axial {s : Scene} {l : Lattice} {c : Charge}
    (hs : s.Good) (hl : l.Good) (hc : c.Good s) :
    ∃ a, AxBlock s l c a := by
  apply Ax.play (P := ⟨s, l, c, 0, mark 317, -1, Profile.key⟩)
  refine ⟨⟨hs, hl, hc, .inl rfl, mark_pos _, ?_, ?_,
    ?_, Profile.switch Profile.tune_mem⟩, rfl, rfl, ?_⟩
  all_goals dsimp only; trop []

/-! ### Mixed block -/

abbrev mixB := cost 319.94
abbrev mixGate (P : Program) := P.s.run.mixed
abbrev stop (P : Program) := P.s.run.finish

/-- Density using step response: integrate against the derivative of V. -/
def flashes (P : Program) (V : Part) : Density :=
  fun x c i => timeDot V (P.z c, x) * (Profile.M⁻¹ * P.spark x c i)

def flicker (P : Program) (V) :=
  P.issue P.mixGate P.stop (P.flashes V)

structure Mix (P : Program) : Prop where
  good : P.Good
  quiet : P.Quiet
  price : ‖P.L‖ = cost 320

omit p [Separated p] in
/-- To compare the aggregate (integral in c) with target at observation t,
split into centers before and after t. On each side the ideal step response is
constant; after integrating this leaves the target increment up to t (apart
from errors controlled by hypotheses, including end adjustments). -/
private theorem stitch {f : 𝓡 → AsymptoticVector3} {g : 𝓡 → 𝓡} {v : AsymptoticVector3} (ab : a ≤ b)
    (n : NearlyInternalOn f (Icc a b)) (start : g a = 0)
    (early : t ≤ a → g t = 0) (late : b ≤ t → ‖g b • v - g t • v‖ ≤ B)
    (step : ∀ l r, uIcc l r ⊆ Icc a b → ∀ w : 𝓡,
      (∀ c ∈ uIcc l r, (c ≤ t ∧ w = 1) ∨ (t ≤ c ∧ w = 0)) →
      ‖intervalIntegral l r f - (g r - g l) • w • v‖ ≤ B) :
    ‖intervalIntegral a b f - g t • v‖ ≤ B := by
  have left r (ar : a ≤ r) (rb : r ≤ b) (rt : r ≤ t) :
      ‖intervalIntegral a r f - g r • v‖ ≤ B := by
    specialize step a r
    rw [uIcc_of_le ar, start, sub_zero] at step
    simpa using step (Icc_subset_Icc le_rfl rb) 1 (fun _ hc => .inl ⟨hc.2.trans rt, rfl⟩)
  have right l (al : a ≤ l) (lb : l ≤ b) (tl : t ≤ l) :
      ‖intervalIntegral l b f‖ ≤ B := by
    specialize step l b
    rw [uIcc_of_le lb] at step
    simpa using step (Icc_subset_Icc al le_rfl) 0 (fun _ hc => .inr ⟨tl.trans hc.1, rfl⟩)
  rcases le_total t a with ta | at'
  · rw [early ta, zero_smul, sub_zero]
    exact right _ le_rfl ab ta
  rcases le_total b t with bt | tb
  · exact um_trans (left _ ab le_rfl bt) (late bt)
  have x := n.mono (show uIcc a t ⊆ _ by rw [uIcc_of_le at']; exact Icc_subset_Icc le_rfl tb)
  have y := n.mono (show uIcc t b ⊆ _ by rw [uIcc_of_le tb]; exact Icc_subset_Icc at' le_rfl)
  rw [← intervalIntegral_add_adjacent x y, add_sub_right_comm]
  exact um_add (left _ at' tb le_rfl) (right _ at' tb le_rfl)

namespace Mix

variable (h : P.Mix)
include h

section

theorem center : P.Centered P.mixGate mixB where
  good := h.good
  line := by rw [h.quiet.1, h.quiet.2]; exact Profile.mixed
  gate := ⟨_, h.good.scene.run.mixed, by tfast⟩
  ok := ⟨by tfast, by trop [h.price]⟩

theorem right : P.stop ∈ P.centers P.mixGate :=
  ⟨h.center.stop, le_add_of_nonneg_right zero_le_one⟩

theorem zone : Icc P.mixGate P.stop ⊆ P.centers P.mixGate :=
  Icc_subset_Icc le_rfl h.right.2

theorem road : Icc P.mixGate P.stop ⊆ P.U :=
  h.center.run.ord.out h.center.gate_mem h.center.run.finish

end

theorem sleeve : P.sleeve.Good P.order (cost 320.1) :=
  h.good.sleeve (by unfold Program.price; trop [h.price])

section

variable (hs : Session P.s P.order δ W)

include hs

theorem tun : Tuned P.s δ W P.g P.sleeve.lin (cost 320.1) :=
  h.sleeve.lin hs

theorem ni (hx : x ∈ P.Ω) (ht : t ∈ P.U) :
    NearlyInternalOn (fun i => column P.s (P.sleeve.lin i) (t, x)) P.g.keys :=
  ((h.tun hs).here hx ht).mulVec (.const _)

variable {V : Part} (hv : Drives P.s δ W V)
include hv

omit h [Separated p] in
theorem smooth (hx : x ∈ P.Ω) : Smooth P.s x V (cost 318) :=
  ⟨hs.run, hs.reg hv.file hx, hv.bound hx⟩

theorem stock : P.Stock P.mixGate W (P.flashes V) :=
  (h.center.stocked (timeDot_hasLineExtensionBound hs.ok hv.file)).mul
    ((Stock.fixed _).mul (h.center.stock_spark hs.tests.width))

theorem tally : Tallied P.s W P.g (P.flicker V) (cost 320.5 / ‖P.g.size‖) := by
  refine (h.center.tally hs (h.stock hs hv) h.right ?_).mono (by trop [h.price])
  intro x hx c hc i hi
  unfold flashes
  have u := (smooth hs hv hx).dot (h.center.zmem hc)
  trop [u, h.center.spark_bound hx hc hi, h.price, Profile.M_norm]

variable (hx : x ∈ P.Ω)
include hx

omit h [Separated p] in
theorem dot : NearlyInternalOn (fun c => timeDot V (c, x)) P.U :=
  (hs.reg (timeDot_hasLineExtensionBound hs.ok hv.file) hx).ni

omit h [Separated p] in
theorem drive (ha : a ∈ P.U) (hb : b ∈ P.U) :
    intervalIntegral a b (fun c => timeDot V (c, x)) = V (b, x) - V (a, x) :=
  let r := hs.reg hv.file hx
  intervalIntegral_eq_sub_of_deriv hs.run.ord r.ni
    (fun _ hc => HasRegularDerivAlongAt.hasDerivAt
      ((r.regAt (hs.run.openness.mem_nhds hc)).cdat 1)) ha hb

variable (ht : t ∈ P.U)
include ht

theorem cell {c} (hc : c ∈ Icc P.mixGate P.stop) {i} (hi : P.Snap x c i) {v : 𝓡}
    (he : (c ≤ t ∧ v = 1) ∨ (t ≤ c ∧ v = 0)) :
    ‖P.flashes V x c i • column P.s (P.sleeve.lin i) (t, x)
      - timeDot V (c, x) • v • flagVec (P.ref x t)‖ * ‖c - t‖ ≤ (cost 316.6)⁻¹ := by
  have he' : (c ≤ t ∧ Profile.M * v = Profile.M) ∨ (t ≤ c ∧ Profile.M * v = 0) :=
    he.imp (fun ⟨e, w⟩ => ⟨e, by rw [w, mul_one]⟩) (fun ⟨e, w⟩ => ⟨e, by rw [w, mul_zero]⟩)
  have a := h.center.mixed_cell hx (h.zone hc) hi ht h.quiet hc.2 he'
  have m : Profile.M ≠ 0 := norm_pos_iff.mp (by rw [Profile.M_norm]; norm_num)
  rw [flashes, P.z_of_le hc.2, mul_smul, mul_smul, ← smul_sub]
  rw [← inv_mul_cancel_left₀ m v, mul_smul, ← smul_sub]
  trop [a, h.price, Profile.M_norm, (smooth hs hv hx).dot (h.road hc)]

theorem accuracy :
    ‖column P.s (P.g.emit P.sleeve.lin (P.flicker V)) (t, x)
      - V (t, x) • flagVec (P.ref x t)‖ ≤ (cost 316.6)⁻¹ := by
  have g := h.good.grid
  have n := h.ni hs hx ht
  have u := h.stock hs hv
  rw [(h.tun hs).column_emit g (h.tally hs hv) hx ht, flicker,
    h.center.agg hs u hx n h.right]
  apply stitch (g := fun c => V (c, x)) h.right.1 ((h.center.all hs u hx n).mono h.zone)
    (hv.start _ hx _ h.center.gate_mem le_rfl) (hv.start _ hx _ ht)
  · intro e
    have d := hs.run.extra _ ht e
    have k := (smooth hs hv hx).lip ht hs.run.finish
    rw [← sub_smul, norm_smul, norm_sub_rev]
    trop [k, d, h.good.flagBound hx ht]
  · intro l r hr v he
    have z := hr.trans h.road
    have j := (dot hs hv hx).mono z
    rw [← drive hs hv hx (z left_mem_uIcc) (z right_mem_uIcc), ← intervalIntegral_smul_const j]
    exact h.center.error hs u hx n t (hr.trans h.zone)
      (j.smul (.const _)) (by tfast) (fun _ hc _ hi => h.cell hs hv hx ht (hr hc) hi (he _ hc))

end

theorem play : ∃ a, MixBlock P.s P.l P.order P.flag a :=
  ⟨_, h.sleeve.mix fun hs hv =>
    ⟨_, h.tally hs hv, fun _ hx _ ht => h.accuracy hs hv hx ht⟩⟩

end Mix

theorem mixed {s : Scene} {l : Lattice} {c : Charge}
    (hs : s.Good) (hl : l.Good) (hc : c.Good s)
    (i) (hi : l.Flag i) :
    ∃ a, MixBlock s l c i a := by
  apply Mix.play (P := ⟨s, l, c, i, mark 320, 0, 0⟩)
  refine ⟨⟨hs, hl, hc, hi, mark_pos _, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl⟩, ?_⟩
  all_goals dsimp only; trop []

end Program

end Synthesis

end PressureFeedback.Pulse

end

end OAI.MathematicalPhysics.NavierStokes
