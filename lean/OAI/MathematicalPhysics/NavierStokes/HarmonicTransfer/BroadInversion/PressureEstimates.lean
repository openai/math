module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.EngineSolutionFromWakeExtension
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrechetDerivativeOfRigMap
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.WakeContractionBudgets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.InterpolationForBroadEnergies
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.WakeRegularityTiers
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.BroadInversion

open Analysis.AsymptoticField Filter ElasticDrive ElasticDrive.Extension
open scoped Topology Pointwise FastPack

variable [Scale]

def totalN (r : Rows) := intY .core (r .core).n + intY .core (r .spin).n

def totalJ (r : Rows) := intY .core (r .core).j + intY .core (r .spin).j

theorem rigLine {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (x v : X) (S : Set 𝓡) : RigOn (fun t => x + t • v) S :=
  (RigOn.const _).add (RigOn.id.smul (RigOn.const _))

variable [Challenge] [Reference]

/-- Variation along a wake direction. -/
abbrev momentLine (x : Duo Rows) (t : 𝓡) := seedRows + t • x
def patch (x : Duo Rows) := momentLine x ⁻¹' nearbyRows

theorem momentLine_maps (x) : Set.MapsTo (momentLine x) (patch x) nearbyRows :=
  Set.mapsTo_preimage _ _

theorem momentLine_zero (x) : momentLine x 0 = seedRows := by simp [momentLine]

theorem momentLine_rig (x) : RigOn (momentLine x) (patch x) :=
  rigLine _ _ _

theorem near {x} (hx : x ∈ V) : patch x ∈ 𝓝 0 := by
  have h : Continuous (fun t : 𝓡 => (t • (⟨x, hx⟩ : V))) := by fun_prop
  refine Filter.mem_of_superset ((h.tendsto 0) (by rw [zero_smul]; exact solid.thick)) ?_
  rintro t ⟨y, hy, e⟩
  change momentLine x t - seedRows ∈ reach • rowBox
  rw [momentLine, add_sub_cancel_left]
  exact ⟨_, hy.1, e⟩

variable [ElasticOp]

abbrev stateLine (x : Duo Rows) (w : World) (t : 𝓡) := form seedInput (momentLine x t) w

section
variable [DirectMap] [ElasticOpLaw]

theorem stateLine_zero (x) (w) : stateLine x w 0 = origin := by
  rw [stateLine, momentLine_zero, form_seed]

theorem stateLine_rig (x) (w) : RigOn (stateLine x w) (patch x) :=
  (rig_form.comp
    ((RigOn.const _).prodMk (momentLine_rig x))
    (fun _ h => ⟨nearby_seed_input, momentLine_maps _ h⟩)).apply w

end

def bend (x : Duo Rows) (w : World) : Ypk := deriv (fun t => (stateLine x w t).elastic) 0

class BendTT : Prop where
  bound {x} (hx : x ∈ V) (w : World) (l : Label) {C : ℝ}
    (hn : ∀ y ∈ yBand.dom, GradeE (Label.m l) (fun p => uppY .core (x w .spin).n l (p, y)) C) :
    Plus (bend x w l) (premium * C)

variable [Vacuum]

def swell (x : Duo Rows) (w : World) : Skt := deriv (fun t => (stateLine x w t).bore) 0

class VacTT : Prop where
  bound {x} (hx : x ∈ V) (w : World) (l : Label) {C : ℝ}
    (hn : GradeE (Label.m l) (totalN (x w) l) C)
    (hj : Label.m l = 0 → GradeE (Label.m l) (totalJ (x w) l) C) :
    Energy (swell x w l) (premium * C)

end HarmonicTransfer.BroadInversion

/-!
## Wake-supported packets

Paper II A10. A wake-supported perturbation has low labels even
for the wide macro structure. In particular its envelopes are
symbols on the unit scale horizontally.
-/

namespace HarmonicTransfer.BroadInversion
open Analysis.AsymptoticField Packet Set
open scoped FastPack

variable [Scale]

section

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  {b : Tile X}

structure Rear (f : Packet b) : Prop where
  mac : Macro .wide f
  agree : Agree (Column front) f 0

namespace Rear

variable {f g : Packet b}

theorem of_macro [Panel b] {w} (hf : Macro w f) (ha : Agree (Column front) f 0) : Rear f := by
  refine ⟨?_, ha⟩
  cases w
  · exact hf.widen
  · exact hf

theorem van (hf : Rear f) {i} (hi : ¬Label.low i) : f i = 0 :=
  Packet.wake_tl hf.mac hf.agree hi

theorem kp_zero (hf : Rear f) : kp f = 0 :=
  Packet.wake_kp hf.mac hf.agree

theorem gz_at (hf : Rear f) (i) :
    gz f i = if Label.m i = 0 then f i else dz f i := by
  rw [gz_apply, dz, pd_apply]
  split
  · by_cases hi : Label.low i
    · rw [hi.cr_eq, one_smul]
    · rw [hf.van hi, smul_zero]
  · rfl

theorem red_at (hf : Rear f) (i) :
    red f i = if Label.m i = 0 then dz f i else f i := by
  rw [red_apply, dz, pd_apply]
  split
  · by_cases hi : Label.low i
    · rw [hi.cr_eq, inv_one, one_smul]
    · rw [hf.van hi, map_zero, smul_zero]
  · rfl

theorem off (hf : Rear f) (i : Label) {x} (hx : x ∈ b.dom) (hw : x ∉ Column wakeT) :
    f i x = 0 :=
  hf.agree i x hx fun hz => hw
    ⟨(show ‖B‖ ≤ ‖Bs‖ by tfast).trans_lt hz.1, hz.2⟩

/-- Along a perturbation, multiplication by a nominal packet reads
just the zero label of that packet. -/
theorem nominal (hf : Rear f) (hg : Macro .narrow g) (i : Label) {x} (hx : x ∈ b.dom) :
    (g * f) i x = g 0 x * f i x := by
  change ev x (g * f) i = _
  rw [map_mul, Pack.mul_apply, tsum_eq_single 0]
  · rw [sub_zero]
    rfl
  intro j hj
  change g j x * f (i - j) x = 0
  by_cases hw : x ∈ Column wakeT
  · rw [hg.wake_zero hj hx hw, zero_mul]
  · rw [hf.off _ hx hw, mul_zero]

theorem nominal_le (hf : Rear f) {n M} (hg : Tier n g M) (i : Label) {x}
    (hx : x ∈ b.dom) :
    ‖(g * f) i x‖ ≤ M * ‖f i x‖ := by
  rw [hf.nominal hg.macro i hx, norm_mul]
  by_cases hw : x ∈ Column wakeT
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := hg.bound x hx hw 0
    rwa [Cost.eval_const] at this
  · rw [hf.off i hx hw, norm_zero, mul_zero, mul_zero]

theorem zero : Rear (0 : Packet b) := ⟨.zero, .refl _ _⟩

theorem add (hf : Rear f) (hg : Rear g) : Rear (f + g) :=
  ⟨hf.mac.add hg.mac, (hf.agree.add hg.agree).trans (.of_eq (add_zero _))⟩

theorem neg (hf : Rear f) : Rear (-f) :=
  ⟨hf.mac.neg, hf.agree.neg.trans (.of_eq (neg_zero))⟩

theorem smul (hf : Rear f) (c : 𝓡) : Rear (c • f) :=
  ⟨hf.mac.smul c, (hf.agree.smul c).trans (.of_eq (smul_zero c))⟩

theorem csmul (hf : Rear f) (c : 𝓒) : Rear (c • f) :=
  ⟨hf.mac.csmul c, fun i x hx hw => by
    change c • (f i x) = 0
    rw [hf.agree i x hx hw]
    exact smul_zero _⟩

theorem da (hf : Rear f) : Rear (da f) :=
  ⟨hf.mac.da, hf.agree.da.trans (.of_eq (map_zero _))⟩

theorem mean (hf : Rear f) : Rear (mean f) :=
  ⟨hf.mac.mean, hf.agree.mean.trans (.of_eq (map_zero _))⟩

theorem pane (hf : Rear f) : Rear (pane f) :=
  ⟨hf.mac.pane, hf.agree.pane.trans (.of_eq (map_zero _))⟩

variable [Panel b]

theorem closed : IsClosed {f : Packet b | Rear f} := by
  have e : ∀ f : Packet b, Rear f ↔ Macro .wide f ∧ Agree (Column front) f 0 :=
    fun _ => ⟨fun h => ⟨h.mac, h.agree⟩, fun h => ⟨h.1, h.2⟩⟩
  simp only [e]
  exact isClosed_macro.inter (agree_zero_test _).closed

theorem times (hf : Rear f) (hg : Macro .wide g) : Rear (g * f) :=
  ⟨hg.mul hf.mac, ((Agree.refl _ g).mul hf.agree).trans (.of_eq (mul_zero g))⟩

theorem gz (hf : Rear f) : Rear (gz f) :=
  ⟨hf.mac.gz, (hf.agree.gz stable_front.column).trans (.of_eq (map_zero _))⟩

theorem red (hf : Rear f) : Rear (red f) :=
  ⟨hf.mac.red, (hf.agree.red stable_front.column).trans (.of_eq (map_zero _))⟩

theorem pd (hf : Rear f) (v) : Rear (pd v f) :=
  ⟨hf.mac.pd v, (hf.agree.pd stable_front.column v).trans (.of_eq (map_zero _))⟩

theorem dt (hf : Rear f) : Rear (dt f) := hf.pd _

theorem dz (hf : Rear f) : Rear (dz f) := hf.pd _

/-! ## Unit-scale derivatives -/

theorem vert {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [Frame Y] {d : Tile Y} [Panel d] {u : Packet b →L[𝓒] Packet d}
    (hf : Rear f) (hu : Vert u) : Rear (u f) := by
  refine ⟨hu.isMacro hf.mac, ?_⟩
  exact (Packet.agree_vert hu hf.agree).trans (.of_eq hu.map_zero)

private def level (v : X) :=
  ∃ s t : 𝓡, ‖s‖ ≤ 1 ∧ ‖t‖ ≤ 1 ∧ v = s • Frame.et + t • Frame.ez

private theorem jet (hf : Rear f) {U} (h : ∀ v ∈ U, level v) (i)
    {x} (hx : x ∈ b.dom) : JetBound U (f i) x ‖f i‖ := by
  by_cases hi : i.low
  · have ha := (hf.mac.t i).rate
    have hz := (hf.mac.z i).rate
    rw [TrigonometricField.tenv_zero_freq hi.ω_eq] at ha
    rw [TrigonometricField.zenv_zero_freq (Width.κ_wide_low hi)] at hz
    refine TrigonometricField.SafeDir.jet ?_ (fun _ _ => TrigonometricField.norm_apply_le ..) hx hx
    intro v hv
    obtain ⟨_, _, ta, tz, rfl⟩ := h v hv
    refine (TrigonometricField.SafeDir.rate (Panel.rate_tRate _) ha Subset.rfl ?_ (by simp)).add
      (TrigonometricField.SafeDir.rate (Panel.rate_zRate _) hz Subset.rfl ?_ (by simp))
    · exact fun _ _ => ta.trans (one_le_inv₀ Width.wide.tRate_pos |>.mpr Width.wide.tRate_lt_one.le)
    · exact fun _ _ => tz.trans ((one_le_inv₀ (zRate_pos ..)).mpr (zRate_le ..))
  rw [hf.van hi, norm_zero]
  exact (JetBound.const 0).mono norm_zero.le

end Rear
end

namespace Rear

private theorem level_base : ∀ v ∈ baseCap, level v := by
  rintro ⟨a, b⟩ h
  refine ⟨a, b, (norm_fst_le _).trans h, (norm_snd_le _).trans h, ?_⟩
  change (a, b) = a • ((1, 0) : BasePt) + b • ((0, 1) : BasePt)
  simp

private theorem level_band : ∀ v ∈ bandCap, level v := by
  rintro ⟨v, y⟩ ⟨hv, rfl⟩
  obtain ⟨a, b, ha, hb, e⟩ := level_base v hv
  exact ⟨a, b, ha, hb, Prod.ext e (by change 0 = a • (0 : 𝓡) + b • 0; simp)⟩

private theorem level_full : ∀ v ∈ bandCap ×ˢ ({0} : Set 𝓡), level v := by
  rintro ⟨v, q⟩ ⟨hv, rfl⟩
  obtain ⟨a, b, ha, hb, e⟩ := level_band v hv
  exact ⟨a, b, ha, hb, Prod.ext e (by change 0 = a • (0 : 𝓡) + b • 0; simp)⟩

theorem sheet {f : Skt} (hf : Rear f) (i) : Sheet (f i) :=
  ⟨(f i).reg, _, fun _ hx => hf.jet level_base i hx⟩

theorem fieldOn {f : Ypk} (hf : Rear f) (i) : FieldOn (f i) :=
  ⟨(f i).reg, _, fun _ hx => hf.jet level_band i hx⟩

theorem qslice {f : Qpkt} (hf : Rear f) (i) {q} (hq : q ∈ qBand.dom) :
    FieldOn (fun x => f i (x, q)) := by
  refine ⟨(f i).reg.comp (RegularOn.id.prod (.const q)) (fun _ h => ⟨h, hq⟩), ‖f i‖, fun x h => ?_⟩
  exact (hf.jet level_full i (x := (x, q)) ⟨h, hq⟩).left (fun _ hv => ⟨hv, rfl⟩)

end Rear

/-! ## Energy -/

namespace Pressure

inductive Axis
| t | z

section
variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]

def Axis.vec : Axis → X
  | .t => Frame.et
  | .z => Frame.ez

def step {b : Tile X} (i : Axis) := pd (b := b) i.vec

/-- A fixed-label observation at fixed levels (if any). -/
structure View (b : Tile X) where
  label : Label
  place : BasePt → X
  coord (x) : Frame.z (place x) = x.2
  mem : MapsTo place slab.dom b.dom
  sheet {f : Packet b} : Rear f → Sheet (fun x => f label (place x))
  diff (f : Packet b) (i : Axis) {x} (hx : x ∈ slab.dom) :
    step i f label (place x) =
    dirDerivWithin univ i.vec (fun p => f label (place p)) x

namespace View

variable {b : Tile X} (v : View b)

def read (f : Packet b) (x : BasePt) := f v.label (v.place x)

/-- Energy bill per label. -/
structure Paid (f : Packet b) (M : ℝ) : Prop where
  rear : Rear f
  energy : Energy (v.read f) M

theorem axis_unit (i : Axis) : i.vec ∈ baseCap := by
  cases i
  · exact t_mem_baseCap
  · exact z_mem_baseCap

namespace Paid

variable {v} {f g : Packet b} {M N : ℝ}

theorem nonneg (h : v.Paid f M) : 0 ≤ M := h.energy.nonneg

theorem mono (h : v.Paid f M) (b : M ≤ N) : v.Paid f N :=
  ⟨h.rear, h.energy.mono b⟩

theorem zero : v.Paid 0 0 :=
  ⟨.zero, Energy.zero⟩

theorem congr (h : v.Paid f M) (r : Rear g) (he : f v.label = g v.label) :
    v.Paid g M :=
  ⟨r, h.energy.congr (by intro _ _; simp [read, he])⟩

theorem add (h : v.Paid f M) (j : v.Paid g M) : v.Paid (f + g) M :=
  ⟨h.rear.add j.rear, h.energy.add j.energy⟩

theorem neg (h : v.Paid f M) : v.Paid (-f) M :=
  ⟨h.rear.neg, h.energy.neg⟩

theorem csmul (h : v.Paid f M) (c : 𝓒) : v.Paid (c • f) (‖c‖ * M) :=
  ⟨h.rear.csmul c, h.energy.const_mul c⟩

theorem coarse (r : Rear f) (h : ∀ x ∈ slab.dom, ‖v.read f x‖ ≤ M) :
    v.Paid f (‖emissionTimescale‖ * M) :=
  ⟨r, (v.sheet r).energy h⟩

variable [Panel b]

theorem times (h : v.Paid f M) {n} (hg : Tier n g N) :
    v.Paid (g * f) (N * M) := by
  have r := h.rear.times hg.macro.widen
  refine ⟨r, v.sheet r, fun {R} b => ?_⟩
  refine (R.vol.l2_le_mul ((v.sheet r).niBox b) (h.energy.toSheet.niBox b)
    hg.nonneg ?_).trans (mul_le_mul_of_nonneg_left (h.energy.bound b) hg.nonneg)
  intro x hx
  exact h.rear.nominal_le hg _ (v.mem (b.sub hx))

theorem step (h : v.Paid f M) (i : Axis) :
    v.Paid (step i f) M :=
  ⟨h.rear.pd _, (h.energy.cd (axis_unit i)).congr (fun _ hx => (v.diff f i hx).symm)⟩

theorem closed : IsClosed {f | v.Paid f M} := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  have r : Rear f := closure_minimal (s := {f | v.Paid f M}) (fun _ h => h.rear) Rear.closed hf
  obtain ⟨_, a, _⟩ := Metric.mem_closure_iff.mp hf 1 one_pos
  refine ⟨r, v.sheet r, fun {R} b =>
    R.vol.l2_approx_uniform ((v.sheet r).niBox b) a.nonneg ?_⟩
  intro B hB ε he
  obtain ⟨g, hg, d⟩ := Metric.mem_closure_iff.mp hf ε he
  rw [dist_eq_norm] at d
  refine ⟨v.read g, hg.energy.toSheet.niBox b, (hg.energy.bound b).trans hB.le, ?_⟩
  intro x _
  exact (TrigonometricField.norm_apply_le ((f - g) v.label) (v.place x)).trans
    ((Pack.norm_apply_le ..).trans d.le)

end Paid

end View
end

/-- Reading a sheet. -/
def atBase (l : Label) : View slab where
  label := l
  place := id
  coord _ := rfl
  mem := mapsTo_id _
  sheet h := h.sheet l
  diff f i _ hx := (f l).pd_apply i.vec hx

/-- Reading at fixed y, q. -/
def atLevel (l : Label) {y q} (hy : y ∈ yBand.dom) (hq : q ∈ qBand.dom) :
    View qSlab where
  label := l
  place := fun x => ((x, y), q)
  coord _ := rfl
  mem := fun _ hx => ⟨⟨hx, hy⟩, hq⟩
  sheet h := (h.qslice l hq).eval hy
  diff f i {x} hx := by
    have hp : ((x, y), q) ∈ qSlab.dom := ⟨⟨hx, hy⟩, hq⟩
    have h := (f l).reg.regAt (qSlab.isOpen.mem_nhds hp)
    have g : RegularAt (fun z => f l (z, q)) (x, y) :=
      h.comp (f := fun z => (z, q)) (RegularAt.id.prod (.const q))
    refine ((f l).pd_apply _ hp).trans ?_
    have e := (g.dirDerivWithin_left (i.vec : BasePt)).trans (h.dirDerivWithin_left _)
    cases i <;> exact e.symm

end Pressure
end HarmonicTransfer.BroadInversion


namespace HarmonicTransfer.BroadInversion.Pressure
open Analysis.AsymptoticField Packet Set
open scoped FastPack

variable [Scale]

/-- Allowance for credit n. -/
def due (M : ℝ) (n : ℕ) := M / ‖sig‖ ^ (2 - n)

theorem sig_pos : 0 < ‖sig‖ := by tfast
theorem sig_le : ‖sig‖ ≤ 1 := by tfast

namespace due

variable {M : ℝ}

theorem top {n : ℕ} (hn : 2 ≤ n) : due M n = M := by
  simp [due, Nat.sub_eq_zero_of_le hn]

theorem weaken (hm : 0 ≤ M) {n k : ℕ} (hk : k ≤ n) :
    due M n ≤ due M k :=
  div_le_div_of_nonneg_left hm (pow_pos sig_pos _)
    (pow_le_pow_of_le_one (norm_nonneg _) sig_le (by omega))

theorem discount (hm : 0 ≤ M) (n k : ℕ) :
    ‖sig‖ ^ k * due M n ≤ due M (k + n) := by
  rw [due, due, ← mul_div_assoc, div_le_div_iff₀ (pow_pos sig_pos _) (pow_pos sig_pos _),
    mul_comm _ M, mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one sig_pos.le sig_le (by omega)) hm

end due

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  {b : Tile X} {f g : Packet b} {n k : ℕ}

/-- Extra small-amplitude tag for nominal cost. In the bore
calculation, tag every velocity or pressure quantity; their
formulas are at least linear in the input flux. -/
def amp (tag : Bool) := if tag then ElasticDrive.tierSize else 1

def cost (tag : Bool) (n : ℕ) := ‖sig‖ ^ n * amp tag

theorem amp_nn (tag) : 0 ≤ amp tag := by unfold amp; split <;> tfast

theorem cost_nn (tag n) : 0 ≤ cost tag n :=
  mul_nonneg (pow_nonneg sig_pos.le _) (amp_nn tag)

theorem cost_le (tag n) : cost tag n ≤ ‖sig‖ ^ n :=
  mul_le_of_le_one_right (pow_nonneg sig_pos.le _) (by unfold amp; split <;> tfast)

/-- Nominal credit, without saturation. -/
def Still (f : Packet b) (tag : Bool) (n : ℕ) := ∀ i, Tier i f (cost tag n)

variable {t u : Bool}

namespace Still

theorem weaken (hf : Still f t n) (hk : k ≤ n) : Still f t k :=
  fun i => (hf i).mono (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one sig_pos.le sig_le hk) (amp_nn t))

variable [Panel b]

theorem mul (hf : Still f t n) (hg : Still g u k) : Still (f * g) (t || u) (n + k) := by
  intro i
  refine ((hf i).mul (hg i)).mono ?_
  unfold cost
  rw [mul_mul_mul_comm, ← pow_add]
  exact mul_le_mul_of_nonneg_left (by cases t <;> cases u <;> unfold amp <;> simp; tfast)
    (pow_nonneg sig_pos.le _)

theorem step (hf : Still f t n) (a : Axis) : Still (step a f) t (n + 1) := by
  intro i
  rw [cost, pow_succ', mul_assoc]
  cases a
  · exact (hf i).dt
  · exact (hf (i + 1)).spend

end Still

/-- Apply successive horizontal derivatives, head first. -/
def strokes : List Axis → Packet b →L[𝓒] Packet b
  | [] => .id ..
  | a :: l => (strokes l).comp (step a)

theorem strokes_cons (a : Axis) (l) : strokes (a :: l) f = strokes l (step a f) := rfl

theorem strokes_congr {i : Label} (he : f i = g i) (l) : strokes l f i = strokes l g i := by
  induction l generalizing f g with
  | nil => exact he
  | cons a l ih =>
    exact ih (f := step a f) (g := step a g) (congrArg (TrigonometricField.pd a.vec) he)

namespace View

variable (v : View b)
/-- Energy price M on a perturbation at credit n. -/
def Charge (M : ℝ) (f : Packet b) (n : ℕ) :=
  ∀ l, v.Paid (strokes l f) (due M (n + l.length))

namespace Charge

variable {v} {M N : ℝ}

theorem bill (h : v.Charge M f n) : v.Paid f (due M n) := h []

theorem paid (h : v.Charge M f 2) : v.Paid f M :=
  by simpa only [due.top le_rfl] using h.bill

theorem nonneg (h : v.Charge M f n) : 0 ≤ M := by
  have := (le_div_iff₀ (pow_pos sig_pos _)).mp h.bill.nonneg
  rwa [zero_mul] at this

theorem step (h : v.Charge M f n) (a : Axis) : v.Charge M (step a f) (n + 1) := by
  intro l
  simpa only [strokes_cons, List.length_cons, add_assoc, add_comm 1 _] using h (a :: l)

theorem weaken (h : v.Charge M f n) (b : k ≤ n) : v.Charge M f k :=
  fun l => (h l).mono (due.weaken h.nonneg (by omega))

theorem mono (h : v.Charge M f n) (b : M ≤ N) : v.Charge N f n :=
  fun l => (h l).mono (div_le_div_of_nonneg_right b (pow_nonneg sig_pos.le _))

theorem add (h : v.Charge M f n) (j : v.Charge M g n) : v.Charge M (f + g) n := by
  intro l
  rw [map_add]
  exact (h l).add (j l)

theorem neg (h : v.Charge M f n) : v.Charge M (-f) n := by
  intro l
  rw [map_neg]
  exact (h l).neg

theorem csmul (h : v.Charge M f n) (c : 𝓒) : v.Charge (‖c‖ * M) (c • f) n := by
  intro l
  rw [map_smul, due, mul_div_assoc]
  exact (h l).csmul c

theorem smul (h : v.Charge M f n) (c : 𝓡) : v.Charge (‖c‖ * M) (c • f) n := by
  simpa using h.csmul c

theorem zero (hM : 0 ≤ M) : v.Charge M 0 n := by
  intro l
  rw [map_zero]
  exact Paid.zero.mono (div_nonneg hM (pow_nonneg sig_pos.le _))

variable [Panel b]

private theorem strokes_rear (r : Rear g) (l) : Rear (strokes l g) := by
  induction l generalizing g with
  | nil => exact r
  | cons a l ih => exact ih (r.pd _)

theorem congr (h : v.Charge M f n) (r : Rear g) (he : f v.label = g v.label) :
    v.Charge M g n :=
  fun l => (h l).congr (strokes_rear r l) (strokes_congr he l)

theorem da (h : v.Charge M f n) : v.Charge M (da f) n :=
  ((h.csmul _).congr h.bill.rear.da (Packet.da_apply f v.label).symm).mono
    (mul_le_of_le_one_left h.nonneg (Label.norm_im_le _))

theorem closed : IsClosed {f | v.Charge M f n} := by
  unfold Charge
  rw [ofPred_forall]
  exact isClosed_iInter fun l => Paid.closed.preimage (strokes l).continuous

/-- First-order rule with a nominal factor. -/
theorem times (h : v.Charge M f n) (hg : Still g t k) : v.Charge M (g * f) (k + n) := by
  intro l
  induction l generalizing f g n k with
  | nil => exact (h.bill.times ((hg 0).mono (cost_le _ _))).mono (due.discount h.nonneg n k)
  | cons a l ih =>
    rw [strokes_cons, Pressure.step, pd_mul, map_add, List.length_cons]
    apply Paid.add
    · rw [show k + n + (l.length + 1) = k + 1 + n + l.length by omega]
      exact ih h (hg.step a)
    · rw [show k + n + (l.length + 1) = k + (n + 1) + l.length by omega]
      exact ih (h.step a) hg

omit [Panel b] in
private theorem strokes_read (l : List Axis) {x} (hx : x ∈ slab.dom) :
    cds univ (l.reverse.map Axis.vec) (v.read f) x = v.read (strokes l f) x := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton,
      cds_append, cds_singleton, strokes_cons, ← ih]
    exact cds_congr_nhds (Filter.Eventually.mono (slab.isOpen.mem_nhds hx)
      (fun _ h => (v.diff f a h).symm)) _

theorem of_gradeE (h : GradeE (Label.m v.label) (v.read f) M) (r : Rear f) :
    v.Charge M f (if Label.m v.label = 0 then 1 else 0) := by
  intro l
  have hb := h (l.reverse.map Axis.vec) (by
    intro _ hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact axis_unit i)
  rw [List.length_map, List.length_reverse] at hb
  refine ⟨strokes_rear r l, ?_⟩
  rw [due, ← Nat.sub_sub,
    show 2 - (if Label.m v.label = 0 then 1 else 0) = order (Label.m v.label) by
      unfold order; split <;> rfl]
  exact hb.congr fun _ hx => strokes_read l hx

/-- Saturated credit is just energy, by interpolation. -/
theorem of_paid (h : v.Paid f M) : v.Charge M f n := by
  intro l
  have t : v.Paid (strokes l f) M := by
    induction l generalizing f with
    | nil => exact h
    | cons a l ih => exact ih (h.step a)
  refine t.mono ((le_div_iff₀ (pow_pos sig_pos _)).mpr ?_)
  exact mul_le_of_le_one_right h.nonneg (pow_le_one₀ sig_pos.le sig_le)

end Charge
end View
end HarmonicTransfer.BroadInversion.Pressure

end

end OAI.MathematicalPhysics.NavierStokes
