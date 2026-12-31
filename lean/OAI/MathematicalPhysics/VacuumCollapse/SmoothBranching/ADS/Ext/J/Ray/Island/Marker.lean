module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender

/-!
# Marker on action space

The marker exit integral (ADS) corrects axial momentum so it has zero
derivative along the coded direction wherever that direction is being
used (positive weight). The weight checks that a gate which is on here
will be off at the short-segment endpoint. We smoothly round and gate the
code: we want locally constant integers in regions of application, and
also global analytic width for the recipe.

For navigating station islands (incl. manuscript locators).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Ultra Set

/-! ## Raw transition function is drawable -/

section
open scoped ContDiff
open Filter Topology

open Real.smoothTransition in
private theorem stepBound (n : ℕ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n Real.smoothTransition x‖ ≤ C := by
  have d : ContDiff ℝ n Real.smoothTransition :=
    Real.smoothTransition.contDiff (n:=n)
  by_cases hn : n = 0
  · subst n
    refine ⟨1, fun x => ?_⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (nonneg _)] using le_one x
  obtain ⟨C, c⟩ := isCompact_Icc (a:=(0:ℝ)) (b:=1) |>.exists_bound_of_continuousOn
    (d.continuous_iteratedFDeriv (m:=n) le_rfl).continuousOn
  have cp : 0 ≤ C := (norm_nonneg _).trans (c 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C, fun x => ?_⟩
  by_cases hx : x ∈ Icc 0 1
  · exact c x hx
  obtain ⟨a, h⟩ : ∃ a, Real.smoothTransition =ᶠ[𝓝 x] fun _ => a := by
    rcases lt_or_ge x 0 with l|l
    · exact ⟨0, (gt_mem_nhds l).mono fun _ e => zero_of_nonpos e.le⟩
    · have t : 1 < x := lt_of_not_ge fun e => hx ⟨l, e⟩
      exact ⟨1, (lt_mem_nhds t).mono fun _ e => one_of_one_le e.le⟩
  rw [(h.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_const_of_ne hn]
  simpa using cp

theorem drawStep [Zoom] (x : K) : DrawsAt K.smoothTransition Real.smoothTransition x := by
  have m : ModelsOn K.smoothTransition Real.smoothTransition univ :=
    fun _ _ _ h => h.smoothTransition
  refine m.drawsAt (fun _ _ _ _ n => ⟨?_, ?_⟩) .univ
  · exact .of_forall (by intro; exact (Real.smoothTransition.contDiff (n:=n)).contDiffAt)
  · obtain ⟨C, c⟩ := stepBound n
    refine (Moderate.const C).of_bound (.of_abs_le (.of_forall ?_))
    intro
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (c _).trans (le_abs_self _)

end

/-! ## Smoothed integer latch

Offset and gate. Within a half unit, even a bit beyond, we may compute them
using the chosen integer. The gate ensures we are close, where subtracting
the offset snaps exactly to that integer locally. At other inputs we need
only analytic regularity. Both functions are globally drawable.
-/

namespace Snap

section
variable {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L]

def patch (s : L → L) (d : L) : L × L :=
  (s (2 - 32*d^2) * d, s (1 - 256*d^2))

theorem patch_far {s : L → L} (zero : ∀ x, x ≤ 0 → s x = 0)
    {d : L} (h : 1/4 ≤ |d|) : patch s d = (0, 0) := by
  have k := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_abs] at k
  rw [patch, zero _ (by linarith only [k]), zero _ (by linarith only [k]), zero_mul]

theorem patch_agree {s : L → L} (zero : ∀ x, x ≤ 0 → s x = 0)
    {x n k : L} (sep : n = k ∨ 1 ≤ |n-k|)
    (hn : |x-n| ≤ 3/4) (hk : |x-k| ≤ 3/4) :
    patch s (x-n) = patch s (x-k) := by
  rcases sep with rfl|h
  · rfl
  have t := abs_sub_le n x k
  rw [abs_sub_comm n x] at t
  rw [patch_far zero (by linarith only [hk, h, t]), patch_far zero (by linarith only [hn, h, t])]

end

def raw (x : ℝ) := patch Real.smoothTransition (x - ⌊x + 1/2⌋)

theorem raw_eq {x : ℝ} {n : ℤ} (h : |x-n| ≤ 3/4) :
    raw x = patch Real.smoothTransition (x - n) := by
  apply patch_agree (fun _ => Real.smoothTransition.zero_of_nonpos) _ _ h
  · generalize ⌊x + 1/2⌋ = z
    exact_mod_cast (show z = n ∨ 1 ≤ |z-n| by rw [abs_eq_max_neg]; omega)
  · rw [abs_le]
    constructor <;> linarith only [Int.floor_le (x+1/2), Int.lt_floor_add_one (x+1/2)]

variable [Zoom]

def nearest (x : K) := K.floor (x+1/2)

def pair (x : K) := patch K.smoothTransition (x - nearest x)

theorem close (x : K) : |x - nearest x| ≤ 1/2 := by
  rw [nearest, abs_le]
  constructor <;> linarith only [K.floor_le (x+1/2), K.lt_floor_add_one (x+1/2)]

theorem pair_eq {x n : K} (j : IntK n) (h : |x-n| ≤ 3/4) :
    pair x = patch K.smoothTransition (x-n) := by
  apply patch_agree (fun _ => K.smoothTransition.zero_of_nonpos) _
    ((close x).trans (by norm_num)) h
  have k : IntK (nearest x) := .floor _
  rcases lt_trichotomy (nearest x) n with l|l|l
  · exact .inr ((show 1 ≤ -(nearest x-n) by
      linarith only [k.add_one_le j l]).trans (neg_le_abs _))
  · exact .inl l
  · exact .inr ((show 1 ≤ nearest x-n by
      linarith only [j.add_one_le k l]).trans (le_abs_self _))

end Snap

variable [Zoom]

theorem small {x : K} (h : High 0 x) (n : ℕ) [n.AtLeastTwo] : |x| < 1/(n:K) := by
  have : 0 < n := NeZero.pos _
  have hp : (0:K) < 1/n := by positivity
  rw [← abs_of_pos hp]
  apply h.abs_lt
  simpa only [sub_zero] using (ExactPrice.one (A:=K)).low.div (Price.natCast n) (by positivity)

theorem small_ofNat {x : K} (h : High 0 x) (n : ℕ) [n.AtLeastTwo] :
    |x| < 1/ofNat(n) := small h n

namespace Snap

theorem disc_close {x y : K} (hy : y ∈ disc 0 x) : |y - nearest x| ≤ 3/4 := by
  apply (abs_sub_le y x _).trans
  linarith only [close x, small_ofNat (mem_disc.mp hy) 4]

theorem disc_eq {x y : K} (hy : y ∈ disc 0 x) :
    pair y = patch K.smoothTransition (y-nearest x) :=
  pair_eq (.floor _) (disc_close hy)

theorem draws (x : K) : DrawsAt pair raw x := by
  obtain ⟨n, hn⟩ : IntK (nearest x) := .floor _
  have d : DrawsAt (fun y => patch K.smoothTransition (y-nearest x))
      (fun z => patch Real.smoothTransition (z-n)) x := by
    have t := (DrawsAt.id (a:=x)).sub (.const hn)
    exact .pair
      (((drawStep _).comp ((DrawsAt.const (.ofNat 2)).sub
        ((DrawsAt.const (.ofNat 32)).mul (t.pow 2)))).mul t)
      ((drawStep _).comp (DrawsAt.one.sub ((DrawsAt.const (.ofNat 256)).mul (t.pow 2))))
  apply (d.congr ?_).congr_raw
  · intro y hy
    have h := (hy.sub hn).abs.ev_lt ((Reads.ofNat 3).div (.ofNat 4) (by norm_num))
      ((close x).trans_lt (by norm_num))
    exact h.mono fun l => raw_eq l.le
  · filter_upwards [NearZ.disc 0 x] with y hy
    exact disc_eq hy

theorem intK {x : K} (h : IntK x) : pair x = (0, 1) := by
  rw [pair_eq h (by rw [sub_self, abs_zero]; norm_num), patch]
  simp

theorem latch {x y : K} (hy : y ∈ disc 0 x) (h : (pair x).2 ≠ 0) :
    y - (pair y).1 = nearest x := by
  have p : |x-nearest x| < 1/16 := by
    by_contra! k
    have a := pow_le_pow_left₀ (by norm_num) k 2
    rw [sq_abs] at a
    apply h
    exact K.smoothTransition.zero_of_nonpos (by linarith only [a])
  have l : |y-nearest x| ≤ 1/8 := by
    apply (abs_sub_le y x _).trans
    linarith only [p, small_ofNat (mem_disc.mp hy) 16]
  have b := pow_le_pow_left₀ (abs_nonneg _) l 2
  rw [sq_abs] at b
  rw [disc_eq hy, patch, K.smoothTransition.one_of_one_le (by linarith only [b])]
  simp

theorem price (x : K) : Price 0 (pair x) := by
  have p : Price 0 (x-nearest x) :=
    Price.one.of_abs_le ((close x).trans (by norm_num))
  exact Price.pair
    (((Price.smoothTransition _).mul p).mono (zero_add _).ge)
    (.smoothTransition _)

variable [ArcTheory] [ElemTheory]

theorem hol (x : K) : Hol pair (disc 0 x) := by
  intro f hf m
  have d : Wave 0 0 (fun t => f t - nearest x) :=
    ((Flutter.of_disc hf m).sub (.const _)).wave
      ((Price.one.of_abs_le ((disc_close (m zero_mem_delta)).trans (by norm_num))).mono (by simp))
      (by simp) (by simp)
  have s := d.sq.mono (zero_add _).le
  have b := ((Wave.c (.ofNat 2)).sub (s.cmul (.ofNat 32))).smoothTransition le_rfl le_rfl
  have g := (Wave.one.sub (s.cmul (.ofNat 256))).smoothTransition le_rfl le_rfl
  exact ((b.arc.mul d.arc).pair g.arc).congr fun _ ht => (disc_eq (m ht)).symm

end Snap

theorem Wave.snap [ArcTheory] [ElemTheory] {w a : ℝ} {f : K → K}
    (h : Wave w a f) (ha : 0 ≤ a) (hw : a ≤ w) :
    Wave w a (fun t => Snap.pair (f t)) :=
  h.post (Snap.hol _) (fun y _ => Snap.price y)
    (sub_nonneg.mpr hw) (neg_nonpos.mpr ha) (by rw [zero_add, sub_zero])

end

open ZoomCalc Ultra Set

/-! ## The marker recipe

`w a` on normalized actions aims for an integer triple, the spatial frequency
direction. Use soft gates to assign a retention weight: keep nonconstant modes
only in a definite integer direction, with a precise entry and exit property
along a short segment in action space. Also define the small correction to axial
momentum by integrating a gate on this segment.

This is an implementation of the ADS signed correction preserving the spatial
comparison Hamiltonian. The soft gated form makes it possible to enforce **exact**
conservation throughout *every* future zoom by replaying the recipe; we save only
its ingredients. -/

/-- Shared real/K gate primitives. -/
class Gate (R : Type) where
  ramp : R → R
  snap : R → R × R

instance : Gate ℝ := ⟨Real.smoothTransition, Snap.raw⟩

instance [Zoom] : Gate K := ⟨K.smoothTransition, Snap.pair⟩

export Gate (ramp snap)

namespace Marker

abbrev A (R : Type) := Fin 3 → R
abbrev Plane (R : Type) := R × R
abbrev FieldMap (R : Type) := Plane R → A R

section
variable {R : Type} [Field R] [Gate R]

/-- Remove leading scale from actions. -/
def shape (x : A R) : Plane R := (x 0)⁻¹ • (x 1, x 2)

def mode (w : FieldMap R) (a : Plane R) : A R :=
  fun i => w a i - (snap (w a i)).1

def denom (d : R) := 1 + ramp (2*d - 1) * (d - 1)

def dir (w : FieldMap R) (a : Plane R) : A R :=
  (denom (mode w a 0))⁻¹ • mode w a

def sweep (a : Plane R) (d : A R) (u : R) : Plane R :=
  (1+u)⁻¹ • (a + u • (d 1, d 2))

def path (w : FieldMap R) (a : Plane R) := sweep a (dir w a)

/-- Gate integrated to define the correction. Gates the result too. -/
def signal (w : FieldMap R) (a : Plane R) := ramp (4 * w a 0 - 1)

/-- Retention weight. Its nonvanishing implies an integral frequency direction is
latched and the gate is 1 here and 0 at the endpoint. -/
def weight (w : FieldMap R) (η : R) (a : Plane R) :=
  ramp (4 * w a 0 - 3) * ramp (1 - 8 * w (path w a η) 0) *
    ∏ i, (snap (w a i)).2

end

variable [Zoom]

/-- Small normalized axial correction. -/
def charge (w : FieldMap K) (η : K) (a : Plane K) :=
  signal w a * (∫ᶻ u in 0..η, signal w (path w a u))

def rawCharge (w : FieldMap ℝ) (η : ℝ) (a : Plane ℝ) :=
  signal w a * Render.intervalIntegral 0 η (fun u => signal w (path w a u))

/-- Candidate first integral in action variables. -/
def conserved (w : FieldMap K) (η : K) (x : A K) :=
  x 0 + x 0 * charge w η (shape x)

variable {a : Plane K} {d : A K} {w : FieldMap K} {η : K}

theorem signal_nonneg (w : FieldMap K) (a) : 0 ≤ signal w a :=
  K.smoothTransition.nonneg _

theorem signal_le_one (w : FieldMap K) (a) : signal w a ≤ 1 :=
  K.smoothTransition.le_one _

private theorem off {x : K} (h : x ≤ 0) : ramp x = 0 :=
  K.smoothTransition.zero_of_nonpos h

private theorem on {x : K} (h : 1 ≤ x) : ramp x = 1 :=
  K.smoothTransition.one_of_one_le h

private theorem fires {x : K} (h : ramp x ≠ 0) : 0 < x :=
  lt_of_not_ge fun l => h (off l)

private theorem denom_top {x : K} (h : 1 ≤ x) : denom x = x := by
  rw [denom, on (by linarith only [h]), one_mul]
  ring

private theorem denom_bound (x : K) : 1/2 ≤ denom x := by
  rcases le_total 1 x with hx|hx
  · rw [denom_top hx]
    exact (by norm_num : (1:K)/2 ≤ 1).trans hx
  unfold denom
  rcases le_total x (1/2) with h|h
  · rw [off (by linarith only [h]), zero_mul]
    norm_num
  have l : ramp (2*x-1) ≤ 1 := K.smoothTransition.le_one _
  linarith only [h, mul_le_mul_of_nonpos_right l (sub_nonpos.mpr hx)]

private theorem denom_low (x : K) : Low 0 (denom x) := by
  have l : Low 0 (1/2 : K) := by
    simpa only [sub_zero] using (ExactPrice.one (A:=K)).low.div (Price.ofNat 2) (by norm_num)
  exact l.of_abs_le ((abs_of_pos (by norm_num : (0:K) < 1/2)).trans_le
    ((denom_bound x).trans (le_abs_self _)))

theorem mode_int (h : ∀ i, IntK (w a i)) : mode w a = w a := by
  funext i
  change _ - (Snap.pair (w a i)).1 = _
  rw [Snap.intK (h i)]
  exact sub_zero _

theorem dir_mode (h : 1 ≤ mode w a 0) : dir w a = (mode w a 0)⁻¹ • mode w a := by
  rw [dir, denom_top h]

theorem dir_int (h : ∀ i, IntK (w a i)) (pos : 1 ≤ w a 0) :
    dir w a = (w a 0)⁻¹ • w a := by
  rw [dir, mode_int h, denom_top pos]

/-- Full retention criterion for birth. -/
theorem retain (h : ∀ i, IntK (w a i)) (pos : 1 ≤ w a 0)
    (exit : w (sweep a ((w a 0)⁻¹ • w a) η) 0 ≤ 0) :
    weight w η a = 1 := by
  have p : w (path w a η) 0 ≤ 0 := by rwa [path, dir_int h pos]
  rw [weight, on (by linarith only [pos]), on (by linarith only [p]), one_mul, one_mul]
  exact Finset.prod_eq_one fun i _ => congrArg Prod.snd (Snap.intK (h i))

theorem fence (h : w a 0 ≤ 1/4) : charge w η a = 0 := by
  unfold charge signal
  rw [off (by linarith only [h]), zero_mul]

section

variable (h : weight w η a ≠ 0)
include h

theorem entry : 3/4 < w a 0 := by
  have k := fires (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  linarith only [k]

theorem endpoint : w (path w a η) 0 < 1/8 := by
  have k := fires (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  linarith only [k]

theorem latch {y} (hy : w y ∈ disc 0 (w a)) (i) :
    mode w y i = Snap.nearest (w a i) :=
  Snap.latch ((mem_disc.mp hy).apply i)
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) i (Finset.mem_univ i))

theorem mode_integer (i) : IntK (mode w a i) := by
  rw [latch h mem_disc_self]
  exact .floor _

theorem mode_pos : 1 ≤ mode w a 0 := by
  rw [← zero_add (1:K)]
  apply IntK.add_one_le (.zero) (mode_integer h 0)
  rw [latch h mem_disc_self]
  linarith only [entry h, (abs_le.mp (Snap.close (w a 0))).2]

end

/-! ## Enduring hypotheses and rendering -/

structure Good (p : ℝ) (w : FieldMap K) (r : Hy (FieldMap ℝ)) (η : K) : Prop
    extends Shelf.Ink p w r where
  nonneg : 0 ≤ p
  short : η ∈ Icc (0 : K) 1

variable {p : ℝ} {r : Hy (FieldMap ℝ)} {N : Hy ℝ}

namespace Good
variable (h : Good p w r η)
include h

theorem drawMode (a) : DrawsAt (mode w) (mode r) a :=
  .pi fun i => ((h.draws a).apply i).sub ((Snap.draws _).comp ((h.draws a).apply i)).fst

theorem drawDir (a) : DrawsAt (dir w) (dir r) a := by
  have x := (h.drawMode a).apply 0
  have d : DrawsAt (fun y => denom (mode w y 0)) (fun y => denom (mode r y 0)) a :=
    .add .one (.mul ((drawStep _).comp (((DrawsAt.const (.ofNat 2)).mul x).sub .one))
      (x.sub .one))
  exact (d.inv (denom_low _).ne_zero).smul (h.drawMode a)

theorem drawSignal (a) : DrawsAt (signal w) (signal r) a :=
  (drawStep _).comp (((DrawsAt.const (.ofNat 4)).mul ((h.draws a).apply 0)).sub .one)

theorem drawPath {u : K} {v : Hy ℝ} (hu : Reads u v) (n : 1+u ≠ 0) (a) :
    DrawsAt (fun x => path w x u) (fun x => path r x v) a :=
  (DrawsAt.const ((Reads.one.add hu).inv n)).smul
    (DrawsAt.id.add ((DrawsAt.const hu).smul
      (((h.drawDir a).apply 1).pair ((h.drawDir a).apply 2))))

theorem drawWeight (hr : Reads η N) (a) :
    DrawsAt (weight w η) (weight r N) a := by
  have d := (h.draws _).comp (h.drawPath hr (by linarith only [h.short.1]) a)
  exact .mul
    (.mul
      ((drawStep _).comp (((DrawsAt.const (.ofNat 4)).mul ((h.draws a).apply 0)).sub
        (.const (.ofNat 3))))
      ((drawStep _).comp (DrawsAt.one.sub ((DrawsAt.const (.ofNat 8)).mul (d.apply 0)))))
    (.prod fun i _ => ((Snap.draws _).comp ((h.draws a).apply i)).snd)

theorem modelsKernel {x : Hy (Plane ℝ)} (ha : Reads a x) :
    ModelsOn (fun u => signal w (path w a u)) (fun u => signal r (path r x u))
      (boxZ 0 η).set := by
  rw [boxZ_set_k, uIcc_of_le h.short.1]
  intro u hu v hv
  exact (h.drawSignal _).reads ((h.drawPath hv (by linarith only [hu.1]) a).reads ha)

theorem liftsKernel (a) : LiftsOn (fun u => signal w (path w a u)) (boxZ 0 η).set :=
  (h.modelsKernel (.rep a)).lifts

theorem readsCharge [RenderIntegrationTheory] {x : Hy (Plane ℝ)}
    (ha : Reads a x) (hr : Reads η N) :
    Reads (charge w η a) (rawCharge r N x) :=
  ((h.drawSignal a).reads ha).mul (render_boxZ_k .zero hr (h.modelsKernel ha))

theorem bound [IntegrationTheory] [GenericTheory] (a) : |charge w η a| ≤ η := by
  have l (a) : |signal w a| ≤ 1 := (abs_of_nonneg (signal_nonneg ..)).trans_le (signal_le_one ..)
  have k := abs_integralZ_le (h.liftsKernel a) fun _ _ => l _
  rw [boxZ_mass_k, sub_zero, abs_of_nonneg h.short.1, mul_one] at k
  rw [charge, abs_mul]
  exact (mul_le_mul (l a) k (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end Good

/-! ## Analytic widths -/

private theorem prod3 {W b : ℝ} {f : K → Fin 3 → K}
    (h : ∀ i, Wave W b (fun t => f t i)) :
    Wave W (3*b) (fun t => ∏ i, f t i) := by
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  exact ((h _).mul ((h _).mul (h _))).mono (by linarith only)

private theorem flutter_smul {p : ℝ} {f : K → K} (hf : Flutter p f)
    {c : K} (hc : Price 0 c) : Flutter p (fun t => c * f t) := by
  refine ⟨(Arc.const c).mul hf.arc, fun ht => ?_⟩
  rw [← mul_sub]
  exact (hc.mul (hf.change ht)).mono (zero_add _).ge

namespace Good

variable [ArcTheory] [ElemTheory]
variable {x : K → Plane K} {W b : ℝ}
variable (h : Good p w r η) (hx : Flutter (W-b) x) (hb : p ≤ b) (hw : 12*b ≤ W)
include h hx hb hw

omit [ElemTheory] in
theorem mark : Wave W (3*b) (fun t => w (x t)) :=
  h.val hx (by linarith only [h.nonneg, hb, hw])
    (by linarith only [h.nonneg, hb]) (by linarith only [hb])

theorem waveMode : Wave W (3*b) (fun t => mode w (x t)) := by
  have n := h.nonneg.trans hb
  have m := h.mark hx hb hw
  exact .pi fun i => (m.apply i).sub
    ((m.apply i).snap (by positivity) (by linarith only [n, hw])).fst

theorem waveDir : Wave W (9*b) (fun t => dir w (x t)) := by
  have n := h.nonneg.trans hb
  have m := h.waveMode hx hb hw
  have q := m.apply 0
  have k : Wave W (3*b) (fun _ => (1:K)) := Wave.one.mono (by positivity)
  have s := ((q.cmul (.ofNat 2)).sub k).smoothTransition (by positivity)
    (by linarith only [n, hw])
  have e : Wave W (3*b + 3*b) (fun t => denom (mode w (x t) 0)) :=
    (Wave.one.mono (by positivity)).add (s.mul (q.sub k))
  have i := e.inv (denom_low _) (by positivity) (by linarith only [n, hw])
  exact (i.smul m).mono (by linarith only)

theorem wavePath {u} (hu : u ∈ Icc 0 1) :
    Wave W (11*b) (fun t => w (path w (x t) u)) := by
  have n := h.nonneg.trans hb
  have pu : Price 0 u := Price.one.of_le hu.1 hu.2
  have lu : Low 0 (1+u) := ExactPrice.one.low.of_abs_le
    ((abs_of_pos zero_lt_one).trans_le ((le_add_of_nonneg_right hu.1).trans (le_abs_self _)))
  have pi : Price 0 (1+u)⁻¹ := by simpa only [neg_zero] using lu.inv
  have l := hx.mono (show W-9*b ≤ _ by linarith only [n])
  have m := h.waveDir hx hb hw
  have fl : Flutter (W-9*b) (fun t => path w (x t) u) :=
    .pair
      (flutter_smul (l.fst.add (flutter_smul (m.apply 1).toFlutter pu)) pi)
      (flutter_smul (l.snd.add (flutter_smul (m.apply 2).toFlutter pu)) pi)
  exact h.val fl (by linarith only [hb, n, hw])
    (by linarith only [hb, n]) (by linarith only [hb])

theorem waveWeight : Wave W (23*b) (fun t => weight w η (x t)) := by
  have n := h.nonneg.trans hb
  have u : 0 ≤ 3*b := by positivity
  have l : 3*b ≤ W := by linarith only [hw, n]
  have v : 0 ≤ 11*b := by positivity
  have m := h.mark hx hb hw
  have c := (((m.apply 0).cmul (.ofNat 4)).sub ((Wave.c (.ofNat 3)).mono u)).smoothTransition u l
  have d := ((Wave.one.mono v).sub
    (((h.wavePath hx hb hw h.short).apply 0).cmul (.ofNat 8))).smoothTransition v
      (by linarith only [hw, n])
  have g : Wave W (3*(3*b)) (fun t => ∏ i, (snap (w (x t) i)).2) :=
    prod3 fun i => ((m.apply i).snap u l).snd
  exact ((c.mul d).mul g).mono (by linarith only)

variable [GenericTheory] [IntegrationTheory]

theorem waveCharge : Wave W (14*b) (fun t => charge w η (x t)) := by
  have n := h.nonneg.trans hb
  have sg {f : K → Plane K} {c : ℝ} (hf : Wave W c (fun t => w (f t)))
      (hc : 0 ≤ c) (l : c ≤ W) : Wave W c (fun t => signal w (f t)) :=
    (((hf.apply 0).cmul (.ofNat 4)).sub (Wave.one.mono hc)).smoothTransition hc l
  unfold charge
  rw [show 14*b = 3*b + 11*b by ring]
  refine (sg (h.mark hx hb hw) (by positivity) (by linarith only [hw, n])).mul
    (.integral ?_ (fun _ _ => h.liftsKernel _) ?_)
  · rw [boxZ_set_k, uIcc_of_le h.short.1]
    exact fun u hu => sg (h.wavePath hx hb hw ⟨hu.1, hu.2.trans h.short.2⟩)
      (by positivity) (by linarith only [hw, n])
  · rw [boxZ_mass_k, sub_zero]
    exact Price.one.of_le h.short.1 h.short.2

omit hx hb hw

theorem holCharge (a) : HolAt (charge w η) a := by
  have k : Hol (charge w η) (disc (12*p - p) a) :=
    fun _ ha ma => (h.waveCharge (Flutter.of_disc ha ma) le_rfl le_rfl).arc
  exact k.at_disc mem_disc_self

end Good

/-! ## Exact direction identity -/

variable {x : A K}

theorem shape_hol [ArcTheory] (hx : x 0 ≠ 0) : HolAt shape x :=
  ((HolAt.id.apply 0).inv hx).smul ((HolAt.id.apply 1).pair (HolAt.id.apply 2))

theorem sweep_id (hx : x 0 ≠ 0) (hd : d 0 = 1) (u : K) :
    sweep (shape x) d u = shape (x + (x 0 * u) • d) := by
  simp only [sweep, shape, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd, mul_one]
  rw [show x 0 + x 0 * u = (1+u) * x 0 by ring, mul_inv]
  change _ = _ • ((x 1, x 2) + (x 0 * u) • (d 1, d 2))
  rw [mul_smul, smul_add ((x 0)⁻¹), ← mul_smul ((x 0)⁻¹), inv_mul_cancel_left₀ hx]

private theorem near_gt {x y : K} (h : x < y) : NearZ y (Ioi x) := by
  obtain ⟨p, hp⟩ := exists_mon_lt (sub_pos.mpr h)
  refine ⟨p, fun z hz => ?_⟩
  have l := (mem_disc.mp hz).abs_lt_mon
  exact mem_Ioi.mpr (by linarith only [(abs_lt.mp l).1, hp])

private theorem affine [IntegrationTheory]
    {m t : K} {f : K → K} {g : K → K}
    (hf : LiftsOn f (boxZ 0 η).set)
    (hg : LiftsOn g (boxZ t (t+m*η)).set)
    (e : ∀ u, f u = g (t+m*u)) :
    m * integralZ (boxZ 0 η) f = integralZ (boxZ t (t+m*η)) g := by
  rw [boxZ_eq_unitZ hf, boxZ_eq_unitZ hg,
    Cart.content_k, Cart.content_k, smul_eq_mul, smul_eq_mul,
    sub_zero, add_sub_cancel_left, ← mul_assoc]
  congr 1
  refine integralZ_congr fun u _ => ?_
  change f (0 + (η-0)*u) = g (t + ((t+m*η)-t)*u)
  rw [e, zero_add, sub_zero, add_sub_cancel_left, mul_assoc]

open Filter

namespace Good

variable (h : Good p w r η)
include h

theorem lift_profile (x : A K) (hd : d 0 = 1) :
    LiftsOn (fun t => signal w (shape (x+t • d))) (Ioi (-x 0)) := by
  have l : LiftsOn (fun t => x+t • d) (Ioi (-x 0)) := .add (.const _) (.smul .id (.const _))
  apply LiftsOn.post (p:=signal w)
  · have n : ∀ t ∈ Ioi (-x 0), (x+t • d) 0 ≠ 0 := by
      intro t ht
      simp only [Pi.add_apply, Pi.smul_apply, hd, smul_eq_mul, mul_one]
      rw [add_comm]
      exact (neg_lt_iff_pos_add.mp ht).ne'
    exact ((l.apply 0).inv n).smul ((l.apply 1).pair (l.apply 2))
  · exact ⟨signal r, fun a _ _ ha => (h.drawSignal a).reads ha⟩

variable [ArcTheory]

theorem stay (hx : 0 < x 0) (hit : weight w η (shape x) ≠ 0) (d : A K) :
    ∀ᶠ t in nhdsZ (0:K),
      signal w (shape (x+t • d)) = 1 ∧ dir w (shape (x+t • d)) = dir w (shape x) := by
  have l : HolAt (fun t => x+t • d) (0:K) :=
    .add (.const _) (.smul .id (.const _))
  have f := (h.hol _).at_disc mem_disc_self |>.comp
    ((shape_hol (by simpa using hx.ne')).comp l)
  have m := f.contAtZ.tendsto (NearZ.disc 0 _)
  simp only [zero_smul, add_zero] at m
  filter_upwards [m] with t ht
  change w (shape (x+t • d)) ∈ disc 0 (w (shape x)) at ht
  constructor
  · apply on
    have k := small_ofNat ((mem_disc.mp ht).apply 0) 4
    rw [Pi.sub_apply] at k
    linarith only [entry hit, (abs_lt.mp k).1]
  · have e : mode w (shape (x+t • d)) = mode w (shape x) :=
      funext fun i => (latch hit ht i).trans (latch hit mem_disc_self i).symm
    rw [dir, e]
    rfl

variable [IntegrationTheory]

theorem tangent (hx : 0 < x 0) (hit : weight w η (shape x) ≠ 0) :
    difZ (conserved w η) x (dir w (shape x)) = 0 := by
  let d := dir w (shape x)
  have hd : d 0 = 1 := by
    have l := mode_pos hit
    simp only [d, dir_mode l, Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ (by linarith only [l])
  let f (u : K) := signal w (shape (x + u • d))
  let F (t : K) := integralZ (boxZ 0 t) f
  have hl : LiftsOn f (Ioi (-x 0)) := h.lift_profile x hd
  have ox : -x 0 < 0 := neg_lt_zero.mpr hx
  have sub {t u} (ht : -x 0 < t) (hu : -x 0 < u) : uIcc t u ⊆ Ioi (-x 0) :=
    fun _ ha => lt_of_lt_of_le (lt_min ht hu) ha.1
  have p (t : K) (ht : -x 0 < t) : HasDifZ F t 1 (f t) :=
    hasDifZ_primitive hl (sub ox ht) (near_gt ht)
  have i : f 0 = 1 := by
    unfold f signal
    rw [zero_smul, add_zero]
    apply on
    linarith only [entry hit]
  have e : f (x 0 * η) = 0 := by
    unfold f signal
    rw [← sweep_id hx.ne' hd]
    apply off
    change 4 * w (path w (shape x) η) 0 - 1 ≤ 0
    linarith only [endpoint hit]
  have ep := (p _ (ox.trans_le (mul_nonneg hx.le h.short.1))).dir_smul (1 + η)
  rw [e, smul_zero, smul_eq_mul, mul_one] at ep
  have k := ((HasDifZ.const (x 0)).add HasDifZ.id).add
    ((hasDifZ_line_iff.mpr ep).sub (p 0 ox))
  rw [i, zero_add, add_sub_cancel] at k
  change difZ _ _ d = _
  refine (hasDifZ_line_iff.mp (k.congr ?_)).difZ
  filter_upwards [near_gt ox, h.stay hx hit d] with t ht st
  change -x 0 < t at ht
  have z : (x + t • d) 0 = x 0 + t := by simp [hd]
  have hp : 0 < x 0 + t := by linarith only [ht]
  have he : -x 0 < t + (x 0 + t) * η :=
    ht.trans_le (le_add_of_nonneg_right (mul_nonneg hp.le h.short.1))
  have hg : LiftsOn f (boxZ t (t + (x 0 + t) * η)).set := by
    rw [boxZ_set_k]; exact hl.mono (sub ht he)
  rw [conserved, z, charge, st.1, one_mul, affine (h.liftsKernel _) hg]
  · rw [show x 0 * η + t • (1 + η) = t + (x 0 + t) * η by rw [smul_eq_mul]; ring]
    unfold F
    rw [← boxZ_add_k (hl.mono (union_subset (sub ox ht) (sub ht he))), add_sub_cancel_left]
  · intro u
    unfold path f
    rw [st.2, sweep_id _ hd, z, add_smul, add_assoc]
    rw [z]
    exact hp.ne'

variable [ElemTheory] [GenericTheory]

theorem holConserved (hx : x 0 ≠ 0) : HolAt (conserved w η) x :=
  .add (HolAt.id.apply 0) (.mul (HolAt.id.apply 0)
    ((h.holCharge _).comp (shape_hol hx)))

theorem dif_mode (hx : 0 < x 0) (hit : weight w η (shape x) ≠ 0) :
    difZ (conserved w η) x (mode w (shape x)) = 0 := by
  have l := mode_pos hit
  have e := h.tangent hx hit
  rw [dir_mode l, (h.holConserved hx.ne').difZ_dir_smul, smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (inv_ne_zero (by linarith only [l]))

end Good

end Marker

/-! ## Keeping just harmonics in the latched direction

Use either the full spatial average or the average along the codimension one
subgroup, or interpolate depending on marker weight. At positive weight the
conserved action has its derivative-vector orthogonal to the integer normal;
the corresponding continuous torus action leaves the result invariant. At
zero weight we don't need the direction. Both cases covered below.

Work with torus angles scaled to have period one. -/

namespace Harmonic

open Marker

section
variable {R : Type} [Field R]

/-- Project to tangent plane for normal `m`, multiplied by `m 0`. -/
def tilt (m θ : A R) : A R :=
  fun i => m 0 * θ i - if i=0 then m ⬝ᵥ θ else 0

def blend [Gate R] (w : FieldMap R) (η : R) (a : Plane R)
    (f : A R → R) (θ : A R) : R :=
  f θ + weight w η a * (f (tilt (mode w a) θ) - f θ)

end

variable [Zoom]
variable {a : Plane K} {m u : A K}

theorem tilt_add (m θ u : A K) : tilt m (θ+u) = tilt m θ + tilt m u := by
  funext i
  simp only [tilt, dotProduct_add, Pi.add_apply, mul_add]
  split <;> abel

theorem normal (m θ : A K) : m ⬝ᵥ tilt m θ = 0 := by
  have e : tilt m θ = m 0 • θ - Pi.single 0 (m ⬝ᵥ θ) := by
    funext i
    simp [tilt, Pi.single_apply]
  rw [e, dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul, sub_self]

private theorem covers (hu : m ⬝ᵥ u = 0) (hm : m 0 ≠ 0) :
    tilt m ((m 0)⁻¹ • u) = u := by
  funext i
  simp [tilt, dotProduct_smul, hu, hm]

theorem lifts_tilt (m : A K) : Lifts (tilt m) := by
  have l : Lifts (m ⬝ᵥ ·) :=
    .sum (fun i _ => (LiftsOn.const _).mul (LiftsOn.id.apply i))
  refine LiftsOn.pi fun i => ((LiftsOn.const _).mul (LiftsOn.id.apply i)).sub ?_
  split
  · exact l
  · exact .const _

variable {f : A K → K}

theorem periodic_tilt (hf : PeriodicZ f) (j : ∀ i, IntK (m i)) :
    PeriodicZ (fun θ => f (tilt m θ)) := by
  intro θ z hz
  have k : ∀ i, IntK (z i) := fun i => hz ⟨i, ()⟩
  have d : IntK (m ⬝ᵥ z) := by
    rw [dotProduct, Fin.sum_univ_three]
    exact (((j _).mul (k _)).add ((j _).mul (k _))).add ((j _).mul (k _))
  dsimp only
  rw [tilt_add]
  refine hf _ _ (cartInt_pi.mpr fun i _ => ?_)
  change IntK (tilt m z i)
  refine ((j 0).mul (k i)).sub ?_
  split
  · exact d
  · exact .zero

theorem invariant [IntegrationTheory]
    (hf : PeriodicZ f) (l : Lifts f) {w : FieldMap K} {η : K}
    (tangent : weight w η a ≠ 0 → mode w a ⬝ᵥ u = 0) :
    integralZ unitZ (blend w η a (fun θ => f (θ+u))) =
      integralZ unitZ (blend w η a f) := by
  unfold blend
  rw [integralZ_add, integralZ_add, integralZ_const_mul, integralZ_const_mul,
    integralZ_sub, integralZ_sub, unitZ_translate u hf l]
  by_cases h : weight w η a = 0
  · rw [h, zero_mul, zero_mul]
  have k := covers (tangent h) (by linarith only [mode_pos h])
  congr 3
  refine Eq.trans ?_ (unitZ_translate ((mode w a 0)⁻¹ • u)
    (periodic_tilt hf (mode_integer h)) ((lifts_tilt _).post l))
  refine integralZ_congr fun _ _ => ?_
  rw [tilt_add, k]

theorem recover {w : FieldMap K} {η y : K}
    (ok : (∀ θ, f θ = y) ∨
      ((∀ i, IntK (w a i)) ∧ 1 ≤ w a 0 ∧
      w (sweep a ((w a 0)⁻¹ • w a) η) 0 ≤ 0 ∧
      ∀ θ, w a ⬝ᵥ θ = 0 → f θ = y))
    (θ : A K) :
    blend w η a f θ = y := by
  rw [blend]
  rcases ok with hold | ⟨m, pos, ex, e⟩
  · rw [hold, hold, sub_self, mul_zero, add_zero]
  · rw [mode_int m, e _ (normal ..), retain m pos ex, one_mul]
    abel

theorem waveTilt {W a b : ℝ} {m θ : K → A K} (hm : Wave W a m) (ht : Wave W b θ) :
    Wave W (a+b) (fun t => tilt (m t) (θ t)) := by
  refine Wave.pi fun i => ((hm.apply 0).mul (ht.apply i)).sub ?_
  split
  · exact .sum fun j _ => (hm.apply j).mul (ht.apply j)
  · exact .zero

theorem drawTilt {x : A K × A K} :
    DrawsAt (fun x => tilt x.1 x.2) (fun x => tilt x.1 x.2) x := by
  have h := DrawsAt.id (a:=x)
  refine .pi fun i => ((h.fst.apply 0).mul (h.snd.apply i)).sub ?_
  split
  · exact .sum fun j _ => (h.fst.apply j).mul (h.snd.apply j)
  · exact .zero

end Harmonic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island
