module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismField

/-!
# Assembling matching fields

Used in constructing WKB histories and in evaluating them (cf. PRS III.E).
We match a field on the exterior with fields on the vertex diamonds.

* `Site.Plotted` packages the elementary topology of the covering. The
  active diamonds in scope are open and don't intersect each other. Each
  belongs to just one period in its chamber, useful to assemble with
  echoes.
* `quilt`, `sew`: the gluing algorithm, including echoes and (when called
  for) support properties.
* `quilt_slow` includes cylindrical estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section
noncomputable section

/-! ## Covering by exterior and packet diamonds -/

namespace Site

open Set Cyl Control.Optic

/-- Diamond in physical Cartesian space. The unit of length is that of the
local chart (scaled again for each packet). -/
def diamond (s : Site) (i : UnitID) (T : ℝ) : Set (V 4) :=
  putAt i.origin '' s.way.diamond i T

theorem diamond_mono (s : Site) (i : UnitID) {T U : ℝ} (h : T ≤ U) :
    s.diamond i T ⊆ s.diamond i U :=
  image_mono (s.way.diamond_mono i h)

theorem diamond_X (s : Site) (i : UnitID) (T : ℝ) :
    s.diamond i T ⊆ X := by
  rintro _ ⟨_, _, rfl⟩
  exact putAt_ne _ _

/-- Entire focal tile in Cartesian coordinates, for wider safety margins. -/
def tile (s : Site) (i : UnitID) : Set (V 4) :=
  putAt i.origin '' s.way.tile i

def tiles (s : Site) : Set (V 4) :=
  {x | ∃ i, s.has i ∧ x ∈ s.tile i}

/-- Covering properties of active packet diamonds. -/
structure Plotted (s : Site) : Prop where
  ticks : 2 ≤ s.ticks
  exterior_X : s.exterior ⊆ X
  open_exterior : IsOpen s.exterior
  exterior_iff {b y} (hy : y ∈ Way.field) :
    putAt b y ∈ s.exterior ↔ y ∈ s.way.exterior b
  dy_exterior {k : ℤ} {x} :
    dy (k * s.ticks) x ∈ s.exterior ↔ x ∈ s.exterior
  cover {x} (hx : x ≠ 0) :
    x ∈ s.exterior ∨ ∃ i, s.has i ∧ x ∈ s.diamond i (8 * Way.L)
  open_diamond {i T} (hi : s.has i) (ht : T ≤ Way.maxT) :
    IsOpen (s.diamond i T)
  diamond_unique {i j x} (hi : s.has i) (hj : s.has j)
    (hx : x ∈ s.diamond i Way.maxT) (hy : x ∈ s.diamond j Way.maxT) :
    i = j
  dy_diamond {i T} (hi : s.has i) (ht : T ≤ Way.maxT) {k : ℤ} {x} :
    dy (k * s.ticks) x ∈ s.diamond (i.shift (k * s.ticks)) T ↔ x ∈ s.diamond i T
  diamond_put {i T b y} (hi : s.has i) (ht : T ≤ Way.maxT)
    (hx : putAt b y ∈ s.diamond i T) (hy : rad (sp y) ≤ 0.14) :
    b = i.origin ∧ y ∈ s.way.diamond i T
  diamond_zone {i T x} (hi : s.has i) (ht : T ≤ Way.maxT)
    (hx : x ∈ s.diamond i T) {b} :
    x ∈ zone b 0.12 ↔ b = i.origin
  diamond_home {i T} (hi : s.has i) (ht : T ≤ Way.maxT)
    {y} (hy : y ∈ s.way.diamond i T) :
    s.home i ↔ y 0 ∈ Icc 0 s.period

namespace Plotted

variable {s : Site} (h : s.Plotted) {i : UnitID} {T : ℝ} {b : Bool} {x y : V 4}
include h

theorem pos : 0 < s.ticks :=
  lt_of_lt_of_le (by decide) h.ticks

theorem dy_tick : dy s.ticks x ∈ s.exterior ↔ x ∈ s.exterior := by
  simpa only [one_mul] using h.dy_exterior (k := 1) (x := x)

theorem chamber_cover (hy : rad (sp y) ≤ 0.14) :
    putAt b y ∈ s.exterior ∨
      ∃ i, s.has i ∧ b = i.origin ∧ y ∈ s.way.diamond i (8 * Way.L) := by
  rcases h.cover (putAt_ne b y) with hx | ⟨i, hi, hx⟩
  · exact .inl hx
  · have ht : 8 * Way.L ≤ Way.maxT := by norm_num [Way.L, Way.maxT]
    exact .inr ⟨i, hi, h.diamond_put hi ht hx hy⟩

theorem strip_cover (hy : rad (sp y) ≤ 0.14) (hy' : y 0 ∈ Icc 0 s.period) :
    putAt b y ∈ s.exterior ∨
      ∃ i, s.home i ∧ b = i.origin ∧ y ∈ s.way.diamond i (8 * Way.L) := by
  rcases h.chamber_cover (b := b) hy with hx | ⟨i, hi, hb, hx⟩
  · exact .inl hx
  · have ht : 8 * Way.L ≤ Way.maxT := by norm_num [Way.L, Way.maxT]
    exact .inr ⟨i, (h.diamond_home hi ht hx).2 hy', hb, hx⟩

theorem reduce_home (hi : s.has i) : s.home (i.reduce s.ticks) :=
  ⟨hi, i.reduce_home h.pos⟩

theorem diamond_reduce (hi : s.has i) (ht : T ≤ Way.maxT)
    (hx : x ∈ s.diamond i T) :
    dy (-(i.epoch s.ticks * s.ticks)) x ∈ s.diamond (i.reduce s.ticks) T := by
  rw [← h.dy_diamond (h.reduce_home hi).1 ht (k := i.epoch s.ticks),
    i.shift_reduce, ← dy_add, add_neg_cancel, dy_zero]
  exact hx

/-- On an active diamond the shape constraint is constant, read by the
corresponding home packet. -/
theorem diamond_shape_reduce (hi : s.has i) (ht : T ≤ Way.maxT)
    (hx : x ∈ s.diamond i T) (c : Cue) :
    x ∈ c.shape ↔ c.uses s (i.reduce s.ticks) := by
  unfold Cue.shape Cue.uses
  split
  · rw [h.diamond_zone hi ht hx]
    exact ⟨fun e => ⟨h.reduce_home hi, e.symm⟩, fun e => e.2.symm⟩
  · exact iff_of_true trivial (h.reduce_home hi)

theorem diamond_shape (hi : s.home i) (ht : T ≤ Way.maxT)
    (hx : x ∈ s.diamond i T) (c : Cue) :
    x ∈ c.shape ↔ c.uses s i := by
  rw [h.diamond_shape_reduce hi.1 ht hx, UnitID.reduce_eq hi.2]

end Plotted
end Site

end
end

public section
noncomputable section

/-! ## Basic rotation and twist facts -/

section
namespace Control.Optic

open Cyl

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem rotate_false (z : ℂ) (f : Duo E) :
    rotate z f false = z.re • f false - z.im • f true := by
  simp [rotate, Replay.probe]

theorem rotate_true (z : ℂ) (f : Duo E) :
    rotate z f true = z.im • f false + z.re • f true := by
  simp [rotate, Replay.probe]

theorem rotate_mul (z t : ℂ) (f : Duo E) :
    rotate (z * t) f = rotate z (rotate t f) := by
  funext b
  cases b <;> simp only [rotate_false, rotate_true, Complex.mul_re, Complex.mul_im] <;> module

theorem rotate_one (f : Duo E) : rotate 1 f = f := by
  funext b
  cases b <;> simp [rotate_false, rotate_true]

theorem rotate_zero (z : ℂ) : rotate z (0 : Duo E) = 0 := by
  funext b
  simp [rotate]

variable {s : Site} {c : Cue} {i : UnitID} {z : ℂ}
variable {Ω : Set (V 4)} {f : Duo (V 4 → E)}

theorem Cue.uses.home (h : c.uses s i) : s.home i := by
  unfold Cue.uses at h
  split at h
  · exact h.1
  · exact h

theorem Twist.power (h : Twist s z Ω f) (hz : z ≠ 0)
    (hΩ : ∀ {k : ℤ} {x}, dy (k * s.ticks) x ∈ Ω ↔ x ∈ Ω)
    (k : ℤ) {x} (hx : x ∈ Ω) (b : Bool) :
    f b (dy (k * s.ticks) x) = rotate (z ^ k) (fun c => f c x) b := by
  let u (n : ℤ) : Duo E := fun c => f c (dy (n * s.ticks) x)
  let v (n : ℤ) : Duo E := rotate (z ^ n) (fun c => f c x)
  have succ (n : ℤ) : u (n + 1) = v (n + 1) ↔ u n = v n := by
    have up : u (n + 1) = rotate z (u n) := by
      funext c
      dsimp only [u]
      rw [add_comm, add_mul, one_mul, dy_add]
      exact h _ (hΩ.mpr hx) _
    have vp : v (n + 1) = rotate z (v n) := by
      unfold v
      rw [add_comm, zpow_add₀ hz, zpow_one, rotate_mul]
    rw [up, vp]
    refine ⟨fun he => ?_, congrArg _⟩
    have he' := congrArg (rotate z⁻¹) he
    rwa [← rotate_mul, ← rotate_mul, inv_mul_cancel₀ hz, rotate_one, rotate_one] at he'
  suffices u k = v k from congrFun this b
  induction k using Int.induction_on with
  | zero => simp [u, v, rotate_one]
  | succ n ih => exact (succ _).2 ih
  | pred n ih =>
    rw [← succ, sub_add_cancel]
    exact ih

end Control.Optic
end

/-! ## Sewn -/

namespace Control.Optic

open Set Cyl Ultra

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (s : Site) (c : Cue) (z : ℂ) (T : ℝ)
variable (e : Duo (V 4 → E)) (f : UnitID → Duo (V 4 → E))

open Classical in
private def patch (i : UnitID) (x : V 4) : Duo E :=
  if c.uses s (i.reduce s.ticks) then
    rotate (z ^ (i.epoch s.ticks)) (fun b =>
      f (i.reduce s.ticks) b (dy (-(i.epoch s.ticks * s.ticks)) x))
  else 0

open Classical in
/-- Assemble a field from exterior and diamond fields (all in Cartesian
coordinates). Does not require specifying the size of diamonds in use.

When off the exterior, read from the diamond field of the corresponding
home vertex by echo. Extend by zero in unused diamonds. -/
def quilt : Duo (V 4 → E) := fun b x =>
  if x ∈ s.exterior then e b x
  else if h : ∃ i, s.has i ∧ x ∈ s.diamond i Way.maxT then
    patch s c z f h.choose x b
  else 0

theorem quilt_exterior {x} (hx : x ∈ s.exterior) (b : Bool) :
    quilt s c z e f b x = e b x :=
  ite_eq_left hx

/-- Properties of a successfully glued field. -/
structure Sewn : Prop where
  shape (b x) : x ∉ c.shape → quilt s c z e f b x = 0
  twist : Twist s z X (quilt s c z e f)
  diamond {i} (hi : c.uses s i) {x} (hx : x ∈ s.diamond i T) (b) :
    quilt s c z e f b x = f i b x
  void (b) : quilt s c z e f b 0 = 0

variable {s c z T e f}

private theorem patch_echo (hs : s.Plotted) (hz : z ≠ 0)
    (i : UnitID) (x : V 4) (k : ℤ) :
    patch s c z f (i.shift (k * s.ticks)) (dy (k * s.ticks) x) =
      rotate (z ^ k) (patch s c z f i x) := by
  unfold patch
  rw [i.reduce_shift_mul, i.epoch_shift_mul k hs.pos]
  split
  · rw [← rotate_mul, ← zpow_add₀ hz, add_comm k]
    simp only [← dy_add, add_mul, neg_add, neg_add_cancel_right]
  · exact (rotate_zero _).symm

private theorem quilt_patch (hs : s.Plotted)
    {x} (hx : x ∉ s.exterior) {i} (hi : s.has i)
    (hd : x ∈ s.diamond i Way.maxT) :
    (fun b => quilt s c z e f b x) = patch s c z f i x := by
  have h : ∃ j, s.has j ∧ x ∈ s.diamond j Way.maxT := ⟨_, hi, hd⟩
  funext b
  rw [quilt, ite_eq_right hx, dite_eq_left h,
    hs.diamond_unique h.choose_spec.1 hi h.choose_spec.2 hd]

private theorem quilt_zero (hs : s.Plotted) (b : Bool) :
    quilt s c z e f b 0 = 0 := by
  have h : 0 ∉ X := fun h => h rfl
  rw [quilt, ite_eq_right (fun hx => h (hs.exterior_X hx)), dite_eq_right]
  rintro ⟨i, _, hd⟩
  exact h (s.diamond_X _ _ hd)

/-- Matching on overlaps suffices. -/
theorem sew (hs : s.Plotted) (hz : z ≠ 0) (ht : T ∈ Icc (8 * Way.L) Way.maxT)
    (he : Twist s z s.exterior e)
    (he' : ∀ x ∈ s.exterior, x ∉ c.shape → ∀ b, e b x = 0)
    (hmatch : ∀ i, c.uses s i → ∀ x ∈ s.diamond i T,
      x ∈ s.exterior → ∀ b, f i b x = e b x) :
    Sewn s c z T e f := by
  have cov {x} (h : x ∈ X) (hx : x ∉ s.exterior) :
      ∃ i, s.has i ∧ x ∈ s.diamond i Way.maxT := by
    obtain ⟨i, hi, hd⟩ := (hs.cover h).resolve_left hx
    exact ⟨_, hi, s.diamond_mono _ (ht.1.trans ht.2) hd⟩
  refine ⟨?_, ?_, ?_, quilt_zero hs⟩
  · intro b x h
    obtain rfl | h0 := eq_or_ne x 0
    · exact quilt_zero hs b
    by_cases hx : x ∈ s.exterior
    · rw [quilt_exterior _ _ _ _ _ hx]
      exact he' _ hx h b
    obtain ⟨i, hi, hd⟩ := cov h0 hx
    refine (congrFun (quilt_patch hs hx hi hd) b).trans ?_
    rw [hs.diamond_shape_reduce hi le_rfl hd] at h
    rw [patch, ite_eq_right h]
    rfl
  · intro x h
    by_cases hx : x ∈ s.exterior
    · intro b
      simp only [quilt_exterior _ _ _ _ _ (hs.dy_tick.mpr hx), quilt_exterior _ _ _ _ _ hx]
      exact he _ hx _
    obtain ⟨i, hi, hd⟩ := cov h hx
    have hd' := (hs.dy_diamond hi le_rfl (k := 1)).mpr hd
    rw [one_mul] at hd'
    have hi' : s.has (i.shift s.ticks) := hi
    suffices (fun b => quilt s c z e f b (dy s.ticks x)) =
        rotate z (fun b => quilt s c z e f b x) from congrFun this
    rw [quilt_patch hs hx hi hd, quilt_patch hs (hs.dy_tick.not.mpr hx) hi' hd']
    simpa only [one_mul, zpow_one] using patch_echo (c := c) (f := f) hs hz i x 1
  · intro i hi x hd b
    by_cases hx : x ∈ s.exterior
    · rw [quilt_exterior _ _ _ _ _ hx, hmatch i hi x hd hx]
    refine (congrFun (quilt_patch hs hx hi.home.1 (s.diamond_mono _ ht.2 hd)) b).trans ?_
    rw [patch, UnitID.reduce_eq hi.home.2, ite_eq_left hi, Tag.epoch_eq_zero hi.home.2]
    simp only [zero_mul, neg_zero, zpow_zero, dy_zero, rotate_one]

end

open scoped FastInstances FastInstances.Normed

/-- Gluing preserves slow jet estimates, given tame bounds on just
the home diamonds in use. -/
theorem quilt_slow [FieldAPI]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : Theater} {r : Ask} {T : Hy ℝ}
    {e : Hy (Duo (V 4 → E))} {f : Hy (UnitID → Duo (V 4 → E))}
    (hw : Ev w.site.Plotted) (hw' : w.Fair)
    (hz : Ev (1 ≤ ‖r.z‖)) (hz' : ‖r.z‖ ≲[Budget.level 1] 1)
    (ht : Ev (T ∈ Icc (8 * Way.L) Way.maxT))
    (he : Slow w r e)
    (hmatch : Ev (∀ i, r.cue.uses w.site i → ∀ x ∈ w.site.diamond i T,
      x ∈ w.site.exterior → ∀ b, f i b x = e b x))
    (hf : ∀ i : Hy UnitID, Ev (r.cue.uses w.site i) →
      ∀ x : Hy (V 4), Ev (x ∈ w.site.diamond i T) →
        ∀ b : Bool, CJ w.scale.sub 1 (f i b) x) :
    Wide w r (quilt w.site r.cue r.z e f) ∧ Ev (Sewn w.site r.cue r.z T e f) := by
  have v : Wind w r := ⟨hw', hz, hz'⟩
  have hs : Ev (Sewn w.site r.cue r.z T e f) := by
    filter_upwards [hw, v.ne, ht, he.twist, he.support, hmatch] with _ a b c d g h
    exact sew a b c d g h
  let u : Hy (Duo (V 4 → E)) := quilt w.site r.cue r.z e f
  have hu : Ev (Twist w.site r.z X u) := hs.mono fun h => h.twist
  suffices Price w r X 1 u by
    refine ⟨⟨⟨hu, hs.mono (fun h x _ hx b => h.shape b x hx), ?_⟩,
      hs.mono fun h => h.void⟩, hs⟩
    exact fun b x hx => by simpa only [one_mul] using this b x hx
  apply (v.price_all hu).mpr
  intro c b y hr hy
  have hr' : Ev (rad (sp y) ≤ 0.14) := hr.mono fun h => h.trans (by norm_num)
  let x : Hy (V 4) := putAt c y
  have cov : Ev (x ∈ w.site.exterior ∨ ∃ i, w.site.home i ∧ x ∈ w.site.diamond i T) := by
    filter_upwards [hw, hr', hy, ht] with _ hw hr hy ht
    rcases hw.strip_cover (b := c) hr hy with hx | ⟨i, hi, hb, hd⟩
    · exact .inl hx
    · exact .inr ⟨i, hi, y, w.site.way.diamond_mono i ht.1 hd,
        congrArg (fun d => putAt d y) hb.symm⟩
  rcases ev_or.mp cov with hx | h
  · refine CJ.change ((he.jets b x hx).mono (v.weight_tile hr' hy (c := c)).1) ?_
    filter_upwards [hw, hx] with _ hw hx
    filter_upwards [hw.open_exterior.mem_nhds hx] with z hz
    exact quilt_exterior _ _ _ _ _ hz b
  obtain ⟨i, hi⟩ := ev_exists.mp h
  obtain ⟨hi, hd⟩ := ev_and.mp hi
  by_cases ha : Ev (r.cue.uses w.site i)
  · refine CJ.change (hf i ha x hd b) ?_
    filter_upwards [hs, hw, hi, ht, hd, ha] with _ hs hw hi ht hd ha
    filter_upwards [(hw.open_diamond hi.1 ht.2).mem_nhds hd] with z hz
    exact hs.diamond ha hz b
  · have H : CJ w.scale.sub 1 (fun _ => (0 : E)) x := JAt.zero
    refine CJ.change H ?_
    filter_upwards [hs, hw, hi, ht, hd, ev_not.mpr ha] with _ hs hw hi ht hd ha
    filter_upwards [(hw.open_diamond hi.1 ht.2).mem_nhds hd] with z hz
    exact hs.shape b z ((hw.diamond_shape hi ht.2 hz _).not.mpr ha)

end Control.Optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
