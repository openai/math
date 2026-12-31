module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err.Engine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Person
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.ChartBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio.Kino
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.AngularStandard
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts

/-!
# Finite range for hard vacuum waves: the calculus

For the version of the vacuum construction with a quiet hole (cf. PRS I.H.8).
The formulas for a wave are used **literally**, not merely up
to errors. We need two properties:

* Exact agreement on overlap given exact agreement on a slightly
  larger overlap in log radius.
* Exact vanishing in a quiet hole. Here only launch must shut off.
  The range must also be more careful than for agreement: to produce
  the quiet at a point we need launch zero for a long interval of
  log radius to its *left*, but only a short interval to its *right*.
  This asymmetry is critical, as the aperture B is mild, but the
  backwards domain of dependence of a wave may reach by order D.

We treat both at once by tracking the formulas as in Err.Engine.
The reasoning is classical and even works on rough inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Camera

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 40000

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Stat Stat.D Cyl Render Set Filter
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- A comparison test. The bright test compares two fields identically.
The dark test compares the first field with zero. -/
structure Sight where
  c : Chart
  works : c.Works
  bright : Bool
  lo : ℝ
  hi : ℝ

namespace Sight

/-! ## Geometry of the tests -/

variable (s : Sight) {n i j : ℕ}

def back := 3 * (s.c.B + s.c.D)

def fore := if s.bright then s.back else 3 * s.c.B

def interval (i : ℕ) := Ioo (s.lo + i * s.back) (s.hi - i * s.fore)

def win (i : ℕ) : Set (V n) := {x | x ≠ 0 ∧ ell x ∈ s.interval i}

theorem B_pos : 0 < s.c.B := lt_of_lt_of_le (by norm_num) s.works.bLarge

theorem back_big : 3*s.c.B ≤ s.back := by
  unfold back
  linarith only [s.works.dLarge]

theorem fore_big : 3*s.c.B ≤ s.fore := by
  unfold fore
  split
  · exact s.back_big
  exact le_rfl

theorem interval_anti (h : i ≤ j) : s.interval j ⊆ s.interval i := by
  refine Ioo_subset_Ioo (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h)
    (le_trans (by have := s.B_pos; positivity) s.back_big)) _)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast h)
      (le_trans (by have := s.B_pos; positivity) s.fore_big)) _)

theorem win_anti (h : i ≤ j) : (s.win j : Set (V n)) ⊆ s.win i :=
  fun _ hx => ⟨hx.1, s.interval_anti h hx.2⟩

theorem win_mem {x : V n} (hx : x ∈ s.win i) : s.win i ∈ 𝓝 x := by
  have hc : ContinuousAt ell x :=
    continuous_rad.continuousAt.log (rad_eq_zero.not.mpr hx.1)
  exact inter_mem (compl_singleton_mem_nhds hx.1)
    (hc (isOpen_Ioo.mem_nhds hx.2))

theorem retreat {a b : ℝ} (ha : a ∈ s.interval (i+1))
    (h : a - b ≤ s.back) (g : b - a ≤ s.fore) : b ∈ s.interval i := by
  obtain ⟨h₁, h₂⟩ := ha
  push_cast at h₁ h₂
  constructor
  · linarith only [h₁, h]
  · linarith only [h₂, g]

variable {k : ℤ}

theorem row_pos {x : V 4} (h : k ∈ s.c.rowsAt x) :
    shift k - ell x ≤ s.c.B ∧ ell x - shift k ≤ s.back := by
  have hy := s.works.mem_rowsAt.mp h
  have hb := Real.log_le_sub_one_of_pos s.B_pos
  constructor
  · conv_lhs => rw [← s.works.phys_coords k x, s.c.ell_phys (s.works.rho_pos hy)]
    linarith only [(abs_le.mp (s.works.abs_log_rho hy)).1, hb,
      Real.log_nonneg (Real.one_le_cosh (s.c.D * s.c.coords k x 0))]
  · unfold back
    linarith only [(abs_le.mp (s.works.ell_bound hy)).2, s.works.dLarge, s.B_pos, hb]

theorem to_row {x : V 4} (hx : x ∈ s.win (i+1)) (hr : k ∈ s.c.rowsAt x) :
    shift k ∈ s.interval i :=
  s.retreat hx.2 (s.row_pos hr).2 ((s.row_pos hr).1.trans (by
    linarith only [s.B_pos, s.fore_big]))

theorem of_row (hb : s.bright = true) (hk : shift k ∈ s.interval (i+1))
    {x : V 4} (hr : k ∈ s.c.rowsAt x) : x ∈ s.win i :=
  ⟨by rintro rfl; simp [s.works.rowsAt_zero] at hr,
   s.retreat hk ((s.row_pos hr).1.trans (by linarith only [s.B_pos, s.back_big]))
     ((s.row_pos hr).2.trans (by simp [fore, hb]))⟩

theorem phys_rows (k : ℤ) {y : V 4} (hy : y ∈ s.c.zone 1) :
    k ∈ s.c.rowsAt (s.c.phys k y) :=
  s.works.mem_rowsAt.mpr (by rwa [s.works.coords_phys])

theorem retreat_abs {a b : ℝ} (ha : a ∈ s.interval (i+1))
    (h : |b - a| ≤ s.c.B) : b ∈ s.interval i :=
  s.retreat ha (by linarith only [(abs_le.mp h).1, s.back_big, s.B_pos])
    (by linarith only [(abs_le.mp h).2, s.fore_big, s.B_pos])

theorem spot_pos {x : V n} (h : dy (-k) x ∈ spotBand) :
    x ≠ 0 ∧ |ell x - shift k| ≤ s.c.B := by
  obtain ⟨hne, hl, hu⟩ := h
  have hx : x ≠ 0 := by rintro rfl; simp [dy] at hne
  rw [ell_dy hx, shift_neg k, ← sub_eq_add_neg] at hl hu
  refine ⟨hx, (abs_le.mpr ⟨le_trans ?_ hl, hu.trans ?_⟩)⟩
  · unfold shift; push_cast; linarith only [s.works.bLarge, Real.log_le_sub_one_of_pos
      (by norm_num : (0 : ℝ) < 2)]
  · unfold shift; push_cast; linarith only [s.B_pos, Real.log_nonneg
      (by norm_num : (1 : ℝ) ≤ 2)]

theorem to_spot {x : V n} (hx : x ∈ s.win (i+1)) (h : dy (-k) x ∈ spotBand) :
    shift k ∈ s.interval i :=
  s.retreat_abs hx.2 (by rw [abs_sub_comm]; exact (s.spot_pos h).2)

theorem of_spot (hk : shift k ∈ s.interval (i+1)) {x : V n}
    (h : dy (-k) x ∈ spotBand) : x ∈ s.win i :=
  ⟨(s.spot_pos h).1, s.retreat_abs hk (s.spot_pos h).2⟩

/-! ## The two tests -/

variable {E : Type*}

def Agree (i : ℕ) (f g : V n → E) : Prop :=
  s.bright = true → EqOn f g (s.win i)

structure See [Zero E] (i : ℕ) (f g : V n → E) : Prop where
  agree : s.Agree i f g
  mute : s.bright = false → EqOn f 0 (s.win i)

structure Ready (d d' : Core) : Prop where
  g : s.Agree 0 d.g d'.g
  block : s.Agree 0 d.block d'.block
  stress : s.Agree 0 d.stress d'.stress
  launch : s.See 0 d.launch d'.launch

variable {s} {f g f' g' : V n → E}

theorem Agree.mono (h : s.Agree i f g) (le : i ≤ j) : s.Agree j f g :=
  fun hb => (h hb).mono (s.win_anti le)

namespace See

theorem mono [Zero E] (h : s.See i f g) (le : i ≤ j) : s.See j f g :=
  ⟨h.agree.mono le, fun hb => (h.mute hb).mono (s.win_anti le)⟩

variable [AddCommGroup E]

theorem add (h : s.See i f g) (h' : s.See i f' g') : s.See i (f+f') (g+g') :=
  ⟨fun hb _ hx => congrArg₂ (· + ·) (h.agree hb hx) (h'.agree hb hx),
    fun hb _ hx => by rw [Pi.add_apply, h.mute hb hx, h'.mute hb hx, Pi.zero_apply, add_zero]⟩

theorem neg (h : s.See i f g) : s.See i (-f) (-g) :=
  ⟨fun hb _ hx => congrArg Neg.neg (h.agree hb hx),
    fun hb _ hx => by rw [Pi.neg_apply, h.mute hb hx, Pi.zero_apply, neg_zero]⟩

theorem sub (h : s.See i f g) (h' : s.See i f' g') : s.See i (f-f') (g-g') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem smul [Module ℝ E] (h : s.See i f g) (a : ℝ) : s.See i (a • f) (a • g) :=
  ⟨fun hb _ hx => congrArg (a • ·) (h.agree hb hx),
    fun hb _ hx => by rw [Pi.smul_apply, h.mute hb hx, Pi.zero_apply, smul_zero]⟩

theorem sum {I : Type} (t : Finset I) {f g : I → V n → E} (h : ∀ a, s.See i (f a) (g a)) :
    s.See i (∑ a ∈ t, f a) (∑ a ∈ t, g a) := by
  constructor
  · intro hb _ hx
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => (h a).agree hb hx
  · intro hb _ hx
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun a _ => (h a).mute hb hx

end See

/-! ### Wave gasket
Row coefficients and differential operators are germ-local.
-/

theorem Agree.germ {x : V n} (h : s.Agree i f g) (hb : s.bright = true)
    (hx : x ∈ s.win i) : f =ᶠ[𝓝 x] g :=
  EqOn.eventuallyEq_of_mem (h hb) (s.win_mem hx)

variable {d d' : Core} {u u' v v' w w' : Tensor}

theorem Agree.jet {x : V 4} (h : s.Agree i u u') (hb : s.bright = true)
    (hx : x ∈ s.win i) : jPhys u x = jPhys u' x :=
  jPhys_congr (h.germ hb hx)

theorem See.muteJet {x : V 4} (h : s.See i u u') (hb : s.bright = false)
    (hx : x ∈ s.win i) : jPhys u x = 0 :=
  (jPhys_congr (EqOn.eventuallyEq_of_mem (h.mute hb) (s.win_mem hx))).trans (jPhys_zero x)

namespace Ready

variable (h : s.Ready d d')
include h

theorem row : s.Agree i d.row d'.row := by
  intro hb x hx
  have hx := s.win_anti (Nat.zero_le _) hx
  rw [Core.row, Core.row, rj2_congr (h.g.germ hb hx), rj2_congr (h.block.germ hb hx),
    h.stress hb hx]

theorem L (hu : s.See i u u') : s.See i (lhs d u) (lhs d' u') := by
  constructor
  · intro hb x hx
    rw [lhs_apply, lhs_apply, h.row hb hx, hu.agree.jet hb hx]
  · intro hb x hx
    rw [lhs_apply, hu.muteJet hb hx, act₁_zero]; rfl

theorem Q (hu : s.Agree i u u') (hv : s.See i v v') :
    s.See i (quadOp d u v) (quadOp d' u' v') := by
  constructor
  · intro hb x hx
    rw [quadOp_apply, quadOp_apply, h.row hb hx, hu.jet hb hx, hv.agree.jet hb hx]
  · intro hb x hx
    rw [quadOp_apply, hv.muteJet hb hx, act₂_zero_right]; rfl

theorem T (hu : s.Agree i u u') (hv : s.Agree i v v') (hw : s.See i w w') :
    s.See i (cubicOp d u v w) (cubicOp d' u' v' w') := by
  constructor
  · intro hb x hx
    rw [cubicOp_apply, cubicOp_apply, h.row hb hx, hu.jet hb hx, hv.jet hb hx,
      hw.agree.jet hb hx]
  · intro hb x hx
    rw [cubicOp_apply, hw.muteJet hb hx, act₃_zero_right]; rfl

theorem move (hu : s.Agree i u u') (hv : s.See i v v') :
    s.See i (Err.move d u v) (Err.move d' u' v') :=
  (h.L hv).add ((h.Q hu hv).smul 2)

/-- An application of the row solver reads in the previous windows. -/
theorem privateFix {P : Wave.Fixer} (hP : Wave.Private s.c P) (hv : s.See i v v') :
    s.See (i+2) (P d v) (P d' v') :=
  ⟨fun hb _ hx => hP.nearby
      (fun _ hj _ _ hy => hv.agree hb (s.of_spot (s.to_row hx hj) hy))
      (fun _ hj _ _ _ _ _ hy => h.row hb (s.of_row hb (s.to_row hx hj) hy)),
    fun hb _ hx => hP.inward d
      (fun _ hj _ _ hy => hv.mute hb (s.of_spot (s.to_row hx hj) hy))⟩

theorem repair {P : Wave.Fixer} (hP : Wave.Private s.c P) (hu : s.Agree 0 u u')
    (r : ℕ) (hv : s.See i v v') :
    s.See (i+2*r) (Err.repair d (P d) u r v) (Err.repair d' (P d') u' r v') := by
  induction r generalizing i v v' with
  | zero =>
    rw [Err.repair_zero, Err.repair_zero]
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | succ r ih =>
    have hp := h.privateFix hP hv
    have hz := h.move (hu.mono (Nat.zero_le _)) hp
    rw [Err.repair_succ, Err.repair_succ, Err.miss_apply, Err.miss_apply]
    exact (hp.mono (by omega)).add ((ih ((hv.mono (Nat.le_add_right ..)).sub hz)).mono (by omega))

end Ready

/-- Finite range of cylinder projections. -/
theorem cLP_congr (h : EqOn u u' (s.win i)) (p : ℝ) :
    EqOn (cLP p u) (cLP p u') (s.win (i+2)) := by
  intro x hx
  rw [cLP_def, cLP_def, putSpots_finsum, putSpots_finsum]
  refine finsum_congr fun k => ?_
  by_cases he : spotOut (dy (-k) x) = 0
  · simp [putSpot, patch_apply, he]
  have hk := s.to_spot hx (support_spotOut he)
  have hj : spot k u = spot k u' :=
    look_congr _ fun y hy => h (s.of_spot hk (by simpa using support_spotIn hy))
  rw [hj]

theorem See.lp (h : s.See i u u') (j : ℕ) : s.See (i+2) (Err.lp j u) (Err.lp j u') :=
  ⟨fun hb => cLP_congr (h.agree hb) _,
    fun hb => by simpa only [map_zero] using cLP_congr (h.mute hb) (dyFreq j)⟩

/-! ## Exact range propagation through the engine -/

namespace Show

open Stat.D.Err

variable {K : Type}

/-- Key locality hypotheses on an engine for a pair of inputs. -/
structure Props (s : Sight) (e : Engine K) (m : ℕ) (d d' : Core) : Prop where
  solve {i : ℕ} {u u' v v' : Tensor} : s.Agree 0 u u' → s.See i v v' →
    s.See (i+m) (e.solve d u v) (e.solve d' u' v')
  divide (p q : ℝ) (j : ℕ) {i : ℕ} {u u' v v' : Tensor} :
    s.See i u u' → s.See i v v' →
    s.See (i+2) (e.divide d p q j u v) (e.divide d' p q j u' v')
  launch {i : ℕ} {y y' : Seed} (k : K) : s.Agree i y.1 y'.1 → s.See i y.2 y'.2 →
    s.See (i+10) ((e.troupe d).wave y k) ((e.troupe d').wave y' k) ∧
    s.See (i+10) ((e.troupe d).mass y k) ((e.troupe d').mass y' k)
  poly (k : K) : ∃ n : ℕ, LinePoly n (fun y => (e.troupe d).wave y k) ∧
    LinePoly n (fun y => (e.troupe d').wave y k)

structure SetUp (s : Sight) (e : Engine K) (m : ℕ) (d d' : Core) (p p' : Parts)
    : Prop where
  rd : s.Ready d d'
  props : Props s e m d d'
  mets (i : ℕ) : s.Agree 0 (p.1 i) (p'.1 i)
  starts : s.See 0 p.2 p'.2

namespace SetUp

variable {e : Engine K} {m : ℕ} {p p' : Parts} (h : SetUp s e m d d' p p') (N : ℝ)
include h

theorem through (r : ℝ) :
    s.Agree 0 (Parts.through N r p) (Parts.through N r p') := by
  intro hb x hx
  rw [Parts.through_apply, Parts.through_apply, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => h.mets i hb hx

theorem senses : s.Agree 0 (Parts.w N p) (Parts.w N p') := h.through N _

theorem cool : s.Agree 0 (cool N p) (cool N p') := h.through N _

theorem A (k : K) : s.See 10 (e.A N d p k) (e.A N d' p' k) :=
  (h.props.launch (y := controls N p) (y' := controls N p') k (h.senses N) h.starts).1

theorem μ (k : K) : s.See 10 (e.μ N d p k) (e.μ N d' p' k) :=
  (h.props.launch (y := controls N p) (y' := controls N p') k (h.senses N) h.starts).2

theorem pairLoad (k : K × K) :
    s.See 10 (e.pairLoad N d p k) (e.pairLoad N d' p' k) :=
  (h.rd.Q (h.A N k.1).agree (h.A N k.2)).add
    ((h.rd.T ((h.senses N).mono (Nat.zero_le _)) (h.A N k.1).agree (h.A N k.2)).smul 3)

theorem zShort (j : ℕ) (k : K × K) :
    s.See 12 (e.zShort N d p j k) (e.zShort N d' p' j k) :=
  (h.props.divide N N j (h.A N k.1) (h.A N k.2)).neg

theorem zLoad (j : ℕ) (k : K × K) :
    s.See 12 (e.zLoad N d p j k) (e.zLoad N d' p' j k) :=
  ((h.pairLoad N k).lp j).add (h.rd.move ((h.cool N).mono (Nat.zero_le _)) (h.zShort N j k))

theorem zLong (j : ℕ) (k : K × K) :
    s.See (12+m) (e.zLong N d p j k) (e.zLong N d' p' j k) :=
  (h.props.solve (h.cool N) (h.zLoad N j k)).neg

theorem Z (j : ℕ) (k : K × K) :
    s.See (12+m) (e.Z N d p j k) (e.Z N d' p' j k) :=
  ((h.zShort N j k).mono (Nat.le_add_right ..)).add (h.zLong N j k)

theorem r (k : K × K) :
    s.See (12+m) (e.r N d p k) (e.r N d' p' k) :=
  See.sum (lower N) fun i => h.Z N i k

theorem zHigh (k : K × K) :
    s.See 12 (e.zHigh N d p k) (e.zHigh N d' p' k) :=
  See.sum (upper N) fun i => h.zShort N i k

theorem insert (j : K) (k : K × K) :
    s.See (12+m+10) (e.insert N d p j k) (e.insert N d' p' j k) := by
  obtain ⟨n, hl, hr⟩ := h.props.poly j
  rw [Engine.insert, Engine.insert, hl.interp (Curve.grid_injective n),
    hr.interp (Curve.grid_injective n)]
  refine See.sum _ fun i => See.smul (h.props.launch j ?_ ?_).1 _
  · intro hb x hx
    change Parts.w N p x + Curve.grid n i • e.r N d p k x =
      Parts.w N p' x + Curve.grid n i • e.r N d' p' k x
    rw [h.senses N hb (s.win_anti (Nat.zero_le _) hx), (h.r N k).agree hb hx]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
    exact h.starts.mono (Nat.zero_le _)

theorem H3 (k : K × K × K) :
    s.See (12+m+10) (e.H3 N d p k) (e.H3 N d' p' k) :=
  h.insert N k.1 k.2

theorem kick (j : K) (k : K × K) :
    s.See 12 (e.kick N d p j k) (e.kick N d' p' j k) :=
  h.rd.Q ((h.A N j).agree.mono (by decide)) (h.zHigh N k)

theorem triple (j : K) (k : K) (l : K) :
    s.See 10 (e.triple N d p j k l) (e.triple N d' p' j k l) :=
  h.rd.T (h.A N j).agree (h.A N k).agree (h.A N l)

theorem p3 (k : K × K × K) :
    s.See 12 (e.p3 N d p k) (e.p3 N d' p' k) :=
  ((h.triple N k.1 k.2.1 k.2.2).mono (by decide)).add ((h.kick N k.1 k.2).smul 2)

theorem V3 (i : ℕ) (k : K × K × K) :
    s.See (14+m) (e.V3 N d p i k) (e.V3 N d' p' i k) :=
  (h.props.solve (h.cool N) ((h.p3 N k).lp i)).neg

theorem return3 (t : K × K) (k : K × K × K) :
    s.See (12+m+10) (e.return3 N d p t k) (e.return3 N d' p' t k) :=
  h.rd.Q ((h.r N t).agree.mono (Nat.le_add_right ..)) (h.H3 N k)

theorem wLoad5 (k : K × K × K × K × K) :
    s.See (12+m+10) (e.wLoad5 N d p k) (e.wLoad5 N d' p' k) :=
  (h.return3 N (k.1, k.2.1) k.2.2).smul 2

theorem W5 (k : K × K × K × K × K) :
    s.See (12+m+10+m) (e.W5 N d p k) (e.W5 N d' p' k) :=
  (h.props.solve (h.senses N) (h.wLoad5 N k)).neg

variable [Fintype K]

omit h in
theorem wick {I : Type} [Fintype I] {a : ℕ}
    (r : I ≃ (Fin a → K)) (w : K → ℝ) {f g : I → Tensor}
    (hf : ∀ k, s.See i (f k) (g k)) : s.See i (wickEval r w f) (wickEval r w g) := by
  simp only [wickEval_apply]
  exact See.sum _ fun k => (hf k).smul _

omit h in
theorem cross12 {f g : K → K × K → Tensor}
    (hf : ∀ k l, s.See i (f k l) (g k l)) (k : K) :
    s.See i (cross12₁ f k) (cross12₁ g k) := by
  unfold cross12₁
  exact .add (.sum _ fun _ => hf ..) (.sum _ fun _ => hf ..)

omit h in
theorem cross231 {f g : K × K → K × K × K → Tensor}
    (hf : ∀ k l, s.See i (f k l) (g k l)) (k : K) :
    s.See i (cross23₁ f k) (cross23₁ g k) := by
  unfold cross23₁
  iterate 5
    refine See.add ?_ (.sum _ fun _ => hf ..)
  exact .sum _ fun _ => hf ..

omit h in
theorem cross233 {f g : K × K → K × K × K → Tensor}
    (hf : ∀ k l, s.See i (f k l) (g k l)) (k : K × K × K) :
    s.See i (cross23₃ f k) (cross23₃ g k) := by
  unfold cross23₃
  iterate 5
    refine See.add ?_ (.sum _ fun _ => hf ..)
  exact .sum _ fun _ => hf ..

theorem H1 (k : K) :
    s.See (12+m+10) (e.H1 N d p k) (e.H1 N d' p' k) :=
  cross12 (h.insert N) k

theorem p1 (k : K) :
    s.See 12 (e.p1 N d p k) (e.p1 N d' p' k) :=
  ((((See.sum Finset.univ fun t => h.triple N k t t).smul 3).mono (by decide)).add
    ((cross12 (h.kick N) k).smul 2)).sub ((h.μ N k).mono (by decide))

theorem V1 (i : ℕ) (k : K) :
    s.See (14+m) (e.V1 N d p i k) (e.V1 N d' p' i k) :=
  (h.props.solve (h.cool N) ((h.p1 N k).lp i)).neg

theorem return1 (t : K) (k : K × K) :
    s.See (12+m+10) (e.return1 N d p t k) (e.return1 N d' p' t k) :=
  h.rd.Q (h.H1 N t).agree ((h.r N k).mono (Nat.le_add_right ..))

theorem wLoad3 (k : K × K × K) :
    s.See (12+m+10) (e.wLoad3 N d p k) (e.wLoad3 N d' p' k) :=
  ((h.return1 N k.1 k.2).add (cross233 (h.return3 N) k)).smul 2

theorem wLoad1 (k : K) :
    s.See (12+m+10) (e.wLoad1 N d p k) (e.wLoad1 N d' p' k) :=
  ((cross12 (h.return1 N) k).add (cross231 (h.return3 N) k)).smul 2

theorem W3 (k : K × K × K) :
    s.See (12+m+10+m) (e.W3 N d p k) (e.W3 N d' p' k) :=
  (h.props.solve (h.senses N) (h.wLoad3 N k)).neg

theorem W1 (k : K) :
    s.See (12+m+10+m) (e.W1 N d p k) (e.W1 N d' p' k) :=
  (h.props.solve (h.senses N) (h.wLoad1 N k)).neg

theorem readA (g : K → ℝ) : s.See 10 ((e.master N d p).readA g)
    ((e.master N d' p').readA g) :=
  wick slots1 g (h.A N)

theorem output (g : K → ℝ) : s.See (12+m+10+m) ((e.master N d p).X N g)
    ((e.master N d' p').X N g) := by
  have ha := h.readA N g
  have hh := (wick slots1 g (h.H1 N)).add (wick slots3 g (h.H3 N))
  have hw := ((wick slots1 g (h.W1 N)).add (wick slots3 g (h.W3 N))).add
    (wick slots5 g (h.W5 N))
  exact ((ha.mono (by omega)).add ((hh.mono (by omega)).add hw)).add
    (See.sum (active N) fun i =>
      ((wick slots2 g (h.Z N i)).mono (by omega)).add
        (((wick slots1 g (h.V1 N i)).add (wick slots3 g (h.V3 N i))).mono (by omega)))

end SetUp
end Show

/-! ## Verification using the actual recipes

We first check what goes into a row's score and mass.
-/

open Micro

variable {l l' : Launch}

theorem start_congr (h : EqOn l l' (s.win i)) (hk : shift k ∈ s.interval (i+1)) :
    start s.c k l = start s.c k l' := by
  funext z
  simp only [start_apply]
  by_cases hm : spotMask (s.c.B • wrap z.1) = 0
  · simp [hm]
  rw [h (s.of_spot hk (by simpa using support_spotMask hm))]

theorem strike_congr (p : ℝ) (h : EqOn l l' (s.win i)) (hk : shift k ∈ s.interval (i+1)) :
    strike s.c p k l = strike s.c p k l' := by
  funext z
  rw [strike_apply, strike_apply, start_congr h hk]

variable (hb : s.bright = true)
include hb

theorem Agree.phys {f g : V 4 → E} (h : s.Agree i f g) (hk : shift k ∈ s.interval (i+1))
    {y : V 4} (hy : y ∈ s.c.zone 1) :
    f (s.c.phys k y) = g (s.c.phys k y) :=
  h hb (s.of_row hb hk (s.phys_rows k hy))

theorem Agree.ham (h : s.Agree i u u') (hk : shift k ∈ s.interval (i+1)) :
    s.c.ham u k = s.c.ham u' k := by
  funext t z
  simp only [Chart.ham, Chart.root]
  by_cases hm : s.c.cut (1/2) (3/4) (wrap (tx t z.1)) = 0
  · simp only [hm, mul_zero, zero_mul]
  rw [h.phys hb hk (s.works.cut_zone (by constructor <;> norm_num) hm)]

theorem Agree.enter (h : s.Agree i u u') (hk : shift k ∈ s.interval (i+1)) :
    Wave.enter s.c k u = Wave.enter s.c k u' := by
  funext y
  simp only [Wave.enter, Chart.pull_apply]
  by_cases hm : s.c.cut (4/5) (9/10) (wrap y) = 0
  · simp only [hm, zero_smul]
  rw [h.phys hb hk (s.works.cut_zone Wave.enter_width hm)]

theorem Ready.spec (h : s.Ready d d') (hk : shift k ∈ s.interval 1) :
    spectrum s.c d.g d.launch k = spectrum s.c d'.g d'.launch k := by
  funext t z
  rw [spectrum_apply, spectrum_apply, start_congr (h.launch.agree hb) hk, h.g.ham hb hk]

theorem Ready.sun (h : s.Ready d d') {x : V 4} (hx : x ∈ s.win 2) :
    Mass.sun s.c d x = Mass.sun s.c d' x := by
  funext ξ
  simp only [Mass.sun, Mass.glint]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Mass.localGlint, h.spec hb (s.to_row (i := 1) hx hk)]

variable {fac fac' : Mass.Face}

omit hb in
theorem force_congr {x : V 4} {q q' : V 4 → V 3 → ℝ} (hg : d.g x = d'.g x)
    (hβ : d.block x = d'.block x) (hs : q x = q' x) (hf : fac x = fac' x) :
    Mass.force d q fac x = Mass.force d' q' fac' x := by
  funext z
  simp only [Mass.force, Mass.response, Mass.scatter, Mass.hit, Mass.interaction,
    Mass.pt, Mass.baseTone, Mass.Face.run, hg, hβ, hs, hf]

theorem Ready.budget (h : s.Ready d d') (hf : s.Agree 2 fac fac')
    (hk : shift k ∈ s.interval 3) {y : V 4} (hy : y ∈ s.c.zone 1) :
    Mass.budget s.c d fac k y = Mass.budget s.c d' fac' k y := by
  have hx := s.of_row hb (i := 2) hk (s.phys_rows k hy)
  have hg := h.g hb (s.win_anti (Nat.zero_le _) hx)
  have hβ := h.block hb (s.win_anti (Nat.zero_le _) hx)
  funext ζ
  simp only [Mass.budget, Mass.launch, force_congr hg hβ (h.sun hb hx) (hf hb hx), hg, hβ]

theorem Ready.frame [Wave.Data] [Wave.HingeAPI] (h : s.Ready d d')
    (hf : s.Agree 2 fac fac') (p : ℝ) (hk : shift k ∈ s.interval 3) :
    Wave.make s.c p d k (Mass.budget s.c d fac k) =
      Wave.make s.c p d' k (Mass.budget s.c d' fac' k) :=
  Wave.HingeAPI.local_frame s.works p (fun _ hr => h.row hb (s.of_row hb (i := 2) hk hr))
    fun _ hy => h.budget hb hf hk hy

theorem Ready.fee (h : s.Ready d d') (hf : s.Agree 2 fac fac') (p : ℝ)
    (hk : shift k ∈ s.interval 3) :
    Wave.fee s.c p (Mass.budget s.c d fac k) = Wave.fee s.c p (Mass.budget s.c d' fac' k) := by
  funext t z
  simp only [Wave.fee, Wave.tint, Wave.stamp]
  by_cases hm : s.c.cut (3/10) (4/10) (wrap (tx t z.1)) = 0
  · simp only [hm, zero_mul, zero_smul]
  rw [h.budget hb hf hk (s.works.cut_zone Wave.stamp_width hm)]

omit hb

/-! The launching procedure. -/

section
variable {K : Type} [Duhamel]

theorem sound_quiet {b : Score K} {y : Seed} (hq : b.page y = 0) (n : ℕ) (x : Arr K) :
    b.sound n y x = 0 := by
  have hb : b.beginWith y x = 0 := by
    simp [Score.beginWith, Score.first, Score.weigh, hq]
  induction n with
  | zero => exact b.sound_zero y x
  | succ n ih =>
    rw [Score.sound_succ, hb, ih, map_zero]
    exact map_zero _

theorem music_quiet {b : Score K} {y : Seed} (hq : b.page y = 0) (n : ℕ)
    (r : PartRole) (x : Arr K) : b.music n r y x = 0 := by
  rw [Score.music_apply, sound_quiet hq, map_zero]

theorem perform {bs bs' : ℤ → Score K} {y y' : Seed}
    (bright : s.bright = true → ∀ k, shift k ∈ s.interval i → (bs k).Match (bs' k) y y')
    (dark : s.bright = false → ∀ k, shift k ∈ s.interval i → (bs k).page y = 0)
    (N : ℝ) (n : ℕ) (r : PartRole) (t : K) : s.See (i+1)
      (((Score.stage bs n).toTroupe N s.c).field r y t)
      (((Score.stage bs' n).toTroupe N s.c).field r y' t) := by
  rw [Backstage.toTroupe_field, Backstage.toTroupe_field]
  refine See.smul ⟨?_, ?_⟩ _
  · intro hb x hx
    simp only [twiceReal_apply, chorus_apply, Score.stage]
    refine congrArg _ (Finset.sum_congr rfl fun k hr => ?_)
    rw [(bright hb k (s.to_row hx hr)).music]
  · intro hb x hx
    simp only [twiceReal_apply, chorus_apply, Score.stage]
    rw [Finset.sum_eq_zero, map_zero]
    · rfl
    intro k hr
    rw [music_quiet (dark hb k (s.to_row hx hr)), map_zero]
    rfl

end

/-! We now put the checks together for Kino. -/

theorem vicinity {x : V 4} (hx : x ∈ s.win (i+1)) : Divider.vicinity x ⊆ s.win i := by
  intro y hy
  have hp := rad_pos_iff.mpr hx.1
  have hq : 0 < rad y := by linarith only [hp, hy.1]
  refine ⟨rad_pos_iff.mp hq, s.retreat_abs hx.2 ?_⟩
  have hl := Real.log_le_log hp hy.1.le
  have hu := Real.log_le_log hq hy.2.le
  rw [Real.log_mul (by norm_num) hq.ne'] at hl
  rw [Real.log_mul (by norm_num) hp.ne'] at hu
  have hb := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000000)
  unfold ell
  rw [abs_le]
  constructor <;> linarith only [hl, hu, hb, s.works.bLarge]

variable {o : Divider} (ho : o.Operational) (h : s.Ready d d')
include ho h

theorem Ready.face : s.Agree 2 (o.face d) (o.face d') := by
  intro hb x hx
  exact ho.face_congr ((h.row hb).mono (vicinity (i := 1) hx))

theorem Ready.divide (p q r : ℝ) (hu : s.See i u u') (hv : s.See i v v') :
    s.See (i+1) (o.b d p q r u v) (o.b d' p q r u' v') := by
  constructor
  · intro hb x hx
    exact ho.b_congr p q r ((h.row hb).mono (vicinity hx))
      ((hu.agree hb).mono (vicinity hx)) ((hv.agree hb).mono (vicinity hx))
  · intro hb x hx
    rw [ho.b_congr p q r (fun _ _ => rfl) (fun _ _ => rfl) ((hv.mute hb).mono (vicinity hx)),
      map_zero]

open Vacuum Vacuum.Studio

variable [Wave.Data] [Wave.HingeAPI]
variable {y y' : Seed} (hu : s.Agree i y.1 y'.1) (hv : s.See i y.2 y'.2)
variable (N : ℝ) (p : Palette (Studio.Slot N) Note)

include hu hv in
theorem Ready.match_score (hb : s.bright = true) (hk : shift k ∈ s.interval (i+9)) :
    (Kino.score N s.c o p d k).Match (Kino.score N s.c o p d' k) y y' := by
  have hf := h.face ho
  have hk3 := s.interval_anti (show 3 ≤ i+9 by omega) hk
  have hk1 := s.interval_anti (show i+1 ≤ i+9 by omega) hk
  have he := h.frame hb hf N hk3
  have hr := hu.enter hb hk1
  refine ⟨rfl, rfl, rfl, strike_congr N
    (((h.launch.mono (Nat.zero_le _)).add hv).agree hb) hk1, ?_, ?_, ?_⟩
  · simp only [Kino.score, Kino.f, Kino.mass, he, hr]
  · simp only [Kino.score, Kino.f, Kino.mass, he]
  · rintro (_|_)
    · simp only [Kino.score, Kino.f, Kino.mass, he, hr]
    · exact h.fee hb hf N hk3

omit ho [Wave.HingeAPI] in
include hv in
theorem Ready.page (hb : s.bright = false) (hk : shift k ∈ s.interval (i+9)) :
    (Kino.score N s.c o p d k).page y = 0 :=
  (strike_congr N (((h.launch.mono (Nat.zero_le _)).add hv).mute hb)
    (s.interval_anti (by omega) hk)).trans (map_zero _)

variable [Duhamel]

include hu hv in
theorem Ready.perform (δ : ℝ) (r : PartRole) (t : Studio.Slot N) : s.See (i+10)
    (((Kino.stage N s.c o p δ d).toTroupe N s.c).field r y t)
    (((Kino.stage N s.c o p δ d').toTroupe N s.c).field r y' t) :=
  Sight.perform (fun hb _ => h.match_score ho hu hv N p hb) (fun hb _ => h.page hv N p hb)
    N _ r t

end Sight

def Plays {K : Type} (e : Err.Engine K) (d : Core) : Prop :=
  ∀ t : K, ∃ n : ℕ, LinePoly n (fun y => (e.troupe d).wave y t)

namespace Sight

open Vacuum Vacuum.Studio

/-- Exposing the recipes of the engine gives it the key locality properties. -/
theorem Ready.props [Wave.Data] [Wave.HingeAPI] [Duhamel]
    {s : Sight} {d d' : Core} (h : s.Ready d d') (N δ : ℝ)
    (p : Palette (Studio.Slot N) Note) {o : Divider} (ho : o.Operational)
    {R : Wave.Fixer} (hR : Wave.Private s.c R) (e : Err.Engine (Studio.Slot N))
    (he : e = Kino.engine N s.c o p δ R) (hd : Plays e d) (hd' : Plays e d') :
    Show.Props s e (2 * Venue.depth δ) d d' := by
  subst e
  refine ⟨fun hu hv => h.repair hR hu _ hv,
    fun p q _ _ _ _ _ _ hu hv => (h.divide ho p q _ hu hv).mono (by omega),
    fun t hu hv => ⟨h.perform ho hu hv N p δ _ t, h.perform ho hu hv N p δ _ t⟩, fun t => ?_⟩
  obtain ⟨a, ha⟩ := hd t
  obtain ⟨b, hb⟩ := hd' t
  exact ⟨max a b, ha.mono (le_max_left _ _), hb.mono (le_max_right _ _)⟩

end Sight

/-! ## Consequences for the tape

Distances are in log-radius. The finite-range estimate has constant
depending only on a fixed tape (through its finite repair depth).
-/

open Vacuum Vacuum.Studio

def ann {n : ℕ} (l u : ℝ) : Set (V n) :=
  {x | x ≠ 0 ∧ ell x ∈ Ioo l u}

theorem Sight.window (s : Sight) {n : ℕ} : (s.win 0 : Set (V n)) = ann s.lo s.hi := by
  simp [win, interval, ann]

variable [Tape]

def rolls := 12 + 2 * Venue.depth Tape.δ + 10 + 2 * Venue.depth Tape.δ

def reach (r : ℝ) : ℝ := (rolls : ℝ) * (3*r)

def take (n : ℝ) (c : Chart) (P : ℕ) (ω : Roll n) (d : Core) (p : Parts) : Tensor :=
  ((Tape.engine n c P).master n d p).X n ω

/-- The locality properties we will require of tapes. -/
structure Footage (n : ℝ) (c : Chart) (P : ℕ) : Prop where
  works : c.Works
  localizes (bright : Bool) (lo hi : ℝ) {d d' : Core} (ω : Roll n) {p p' : Parts} :
    let s : Sight := ⟨c, works, bright, lo, hi⟩
    Plays (Tape.engine n c P) d → Plays (Tape.engine n c P) d' →
    s.Ready d d' → (∀ i, s.Agree 0 (p.1 i) (p'.1 i)) → s.See 0 p.2 p'.2 →
    s.See rolls (take n c P ω d p) (take n c P ω d' p')

variable {n : ℝ} {c : Chart} {P : ℕ}

theorem footage [Wave.Data] [Wave.HingeAPI] [Duhamel] (hc : c.Works)
    (p : Palette (Studio.Slot n) Note) {o : Divider} (ho : o.Operational)
    {R : Wave.Fixer} (hR : Wave.Private c R)
    (he : Tape.engine n c P = Kino.engine n c o p Tape.δ R) : Footage n c P := by
  refine ⟨hc, ?_⟩
  intro b l u d d' ω y y' s hd hd' rd h1 h2
  have h := rd.props n Tape.δ p ho hR _ he hd hd'
  exact Sight.Show.SetUp.output (p := y) (p' := y') ⟨rd, h, h1, h2⟩ n ω

namespace Footage

variable (h : Footage n c P) (ω : Roll n) {d d' : Core}
variable {p p' : Parts} {l u : ℝ} (hd : Plays (Tape.engine n c P) d)
include h hd

/-- The quiet test, with asymmetric range. -/
theorem dark (hlaunch : EqOn d.launch 0 (ann l u)) (hp : EqOn p.2 0 (ann l u)) :
    EqOn (take n c P ω d p) 0 (ann (l + reach (c.B+c.D)) (u - reach c.B)) := by
  refine (h.localizes false l u (p := p) (p' := p) ω hd hd
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ => by rw [Sight.window]; exact hlaunch⟩
    (fun _ _ _ _ => rfl) ⟨fun _ _ _ => rfl, fun _ => by rw [Sight.window]; exact hp⟩).mute rfl

/-- The exact seam test. -/
theorem bright (hd' : Plays (Tape.engine n c P) d')
    (hg : EqOn d.g d'.g (ann l u)) (hb : EqOn d.block d'.block (ann l u))
    (hs : EqOn d.stress d'.stress (ann l u)) (hl : EqOn d.launch d'.launch (ann l u))
    (hv : ∀ i, EqOn (p.1 i) (p'.1 i) (ann l u)) (hp : EqOn p.2 p'.2 (ann l u)) :
    EqOn (take n c P ω d p) (take n c P ω d' p')
      (ann (l + reach (c.B+c.D)) (u - reach (c.B+c.D))) := by
  refine (h.localizes true l u (p := p) (p' := p') ω hd hd'
    ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun he => by cases he⟩
    (fun i _ => ?_) ⟨fun _ => ?_, fun he => by cases he⟩).agree rfl
  · rw [Sight.window]; exact hg
  · rw [Sight.window]; exact hb
  · rw [Sight.window]; exact hs
  · rw [Sight.window]; exact hl
  · rw [Sight.window]; exact hv i
  · rw [Sight.window]; exact hp

end Footage

def tail {m : ℕ} (l : ℝ) : Set (V m) := {x | x ≠ 0 ∧ l < ell x}

section
omit [Tape]

theorem ann_subset_tail {m : ℕ} (l u : ℝ) : ann l u ⊆ (tail l : Set (V m)) :=
  fun _ hx => ⟨hx.1, hx.2.1⟩

theorem crop_tail {l : ℝ} {y y' : Y} (B : ℝ) (hc : c.Works)
    (hv : EqOn y.v y'.v (tail l)) :
    ∃ l', ∀ i, EqOn ((crop B y).1 i) ((crop B y').1 i) (tail l') := by
  let r := (↑(2 : ℕ) : ℝ) * (3 * (c.B + c.D))
  refine ⟨l+r, fun i => ?_⟩
  simp only [crop_apply, D.clip]
  split
  · intro x hx
    let s : Sight := ⟨c, hc, true, l, ell x + 1 + r⟩
    have hh : EqOn y.v y'.v (s.win 0) := by rw [s.window]; exact hv.mono (ann_subset_tail ..)
    refine Sight.cLP_congr hh _ ⟨hx.1, hx.2, ?_⟩
    change ell x < ell x + 1 + r - r
    rw [add_sub_cancel_right]
    exact lt_add_one _
  · intro _ _; exact rfl

end

theorem Footage.far (h : Footage n c P) (ω : Roll n) {d : Core}
    (hd : Plays (Tape.engine n c P) d) {l : ℝ} {p p' : Parts}
    (hv : ∀ i, EqOn (p.1 i) (p'.1 i) (tail l)) (hp : EqOn p.2 p'.2 (tail l)) :
    EqOn (take n c P ω d p) (take n c P ω d p') (tail (l + reach (c.B+c.D))) := by
  intro x hx
  refine h.bright (l := l) (u := ell x + 1 + reach (c.B+c.D)) ω hd hd (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun i => (hv i).mono (ann_subset_tail ..))
    (hp.mono (ann_subset_tail ..)) ⟨hx.1, hx.2, ?_⟩
  rw [add_sub_cancel_right]
  exact lt_add_one _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Camera
