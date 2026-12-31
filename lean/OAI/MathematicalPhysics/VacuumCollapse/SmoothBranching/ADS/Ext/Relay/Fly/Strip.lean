module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Alternating strips

We use strips to light the glider wings, with two overlapping sets
(i.e., copies of the wings). Strip width shrinks in proportion to
depth. The centers are well-separated within each color; they can
hold parameters which change discretely between strips. This allows
quantization (in both periodic directions) and quantized choices
of the slip tilt / phase mask.

Here `Tape` cuts out the apertures (also our means of trimming
entire strips from an end). `Ink` decorates them for the WKB
construction. Activation shade `t.shade r i x` has a plateau
on width `r-.1`, tapers on width `r`, and is analytic for relative
depth changes small on the scale of a strip. Each wing can use
several shades by radius for marking different levels of activity.

Here we give both the real construction and the symbolic version
together with their dictionary; no iteration parameters needed yet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Strip

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped KArith
open Ultra ZoomCalc

/-! ## Real strip centers -/

def center (e : ℝ) (i : Bool) (c : ℝ) : Prop :=
  ∃ n : ℤ, c = (1+e/2)^(2*n + (i.toNat : ℤ))

section
variable {e x c d : ℝ} {i : Bool}

theorem center.pos (h : center e i c) (he : 0 < e) : 0 < c := by
  obtain ⟨n, rfl⟩ := h
  exact zpow_pos (by karith [he]) _

theorem center_exists (he : 0 < e) (hx : 0 < x) :
    ∃ i c, center e i c ∧ |100*(x-c)| ≤ 25*e*c := by
  have h1 : 1 < 1+e/2 := by karith [he]
  have h0 : 0 < 1+e/2 := zero_lt_one.trans h1
  have h (n : ℤ) : ∃ i, center e i ((1+e/2)^n) := by
    by_cases h : n%2 = 0
    · refine ⟨false, n/2, congrArg ((1+e/2)^·) ?_⟩
      change n = _ + 0
      omega
    · refine ⟨true, n/2, congrArg ((1+e/2)^·) ?_⟩
      change n = _ + 1
      omega
  obtain ⟨n, hx₁, hx₂⟩ := exists_mem_Ico_zpow hx h1
  by_cases hx : 100*(x-(1+e/2)^n) ≤ 25*e*(1+e/2)^n
  · obtain ⟨i, hi⟩ := h n
    exact ⟨_, _, hi, (abs_of_nonneg (by karith [hx₁])).le.trans hx⟩
  obtain ⟨i, hi⟩ := h (n+1)
  refine ⟨_, _, hi, ?_⟩
  rw [abs_of_nonpos (by karith [hx₂]), zpow_add₀ h0.ne', zpow_one]
  karith [lt_of_not_ge hx, he*he*zpow_pos h0 n]

theorem center.sep (h : center e i c) (h' : center e i d) (he : 0 < e) (hcd : c < d) :
    c*(1+e) ≤ d := by
  have h1 : 1 ≤ 1+e/2 := by karith [he]
  have h0 : 0 < 1+e/2 := lt_of_lt_of_le zero_lt_one h1
  have hc := h.pos he
  calc c*(1+e)
    _ ≤ c*(1+e/2)^2 := by karith [hc*he*he]
    _ ≤ d := by
      obtain ⟨n, rfl⟩ := h; obtain ⟨m, rfl⟩ := h'
      have : n < m :=
        lt_of_not_ge <| fun e => hcd.not_ge (zpow_le_zpow_right₀ h1 (by omega))
      rw [← zpow_ofNat, ← zpow_add₀ h0.ne']
      exact zpow_le_zpow_right₀ h1 (by omega)

private theorem center.disjoint (h : center e i c) (h' : center e i d)
    (he : 0 < e) (hs : 100*e < 1)
    (hx : |100*(x-c)| < 49*e*c)
    (hx' : |100*(x-d)| < 49*e*d) :
    ¬ c < d := by
  intro hcd
  have : d < c*(1+e) := by
    karith [(abs_lt.mp hx).2, (abs_lt.mp hx').1, hs*hcd, hcd]
  exact this.not_ge (h.sep h' he hcd)

theorem center.uniq (h : center e i c) (h' : center e i d)
    (he : 0 < e) (hs : 100*e < 1)
    (hx : |100*(x-c)| < 49*e*c)
    (hx' : |100*(x-d)| < 49*e*d) :
    c = d :=
  le_antisymm (not_lt.mp (h'.disjoint h he hs hx' hx))
    (not_lt.mp (h.disjoint h' he hs hx hx'))

private theorem size {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {e x c : F} (hc : 0 < c) (hs : 100*e < 1)
    (hx : |100*(x-c)| < 49*e*c) :
    x ≤ 2*c ∧ c ≤ 2*x := by
  obtain ⟨a, b⟩ := abs_lt.mp hx
  exact ⟨by karith [hs*hc, hc, b], by karith [hs*hc, hc, a]⟩

end

/-! ## Applying data discretely by strip -/

/-- Palette geometry only. -/
structure Palette (F : Type) where
  width : F
  post : Bool → F → Prop

section
variable {F : Type} [Field F] [LinearOrder F]

def Palette.At (p : Palette F) (i : Bool) (x c : F) : Prop :=
  p.post i c ∧ |100*(x-c)| < 49 * p.width * c

open Classical in
/-- Use the prescription at the post on its strip; elsewhere, fall back. -/
def Palette.glue (p : Palette F) (i : Bool) (x : F) {α : Type}
    (a : α) (f : F → α) : α :=
  if h : ∃ c, p.At i x c then f h.choose else a

structure Palette.Good (p : Palette F) : Prop where
  pos : 0 < p.width
  small : 100 * p.width < 1
  post_pos {i c} : p.post i c → 0 < c
  cover {x} : 0 < x → ∃ i c, p.post i c ∧ |100*(x-c)| ≤ 25 * p.width * c
  uniq {x c d i} : p.At i x c → p.At i x d → c = d

variable {p : Palette F} {i : Bool} {x c : F}

theorem Palette.At.glue (h : p.At i x c) (hp : p.Good)
    {α : Type} (a : α) (f : F → α) :
    p.glue i x a f = f c := by
  have hs : ∃ c, p.At i x c := ⟨_, h⟩
  rw [Palette.glue, dite_eq_left hs, hp.uniq hs.choose_spec h]

theorem Palette.glue_off (h : ¬∃ c, p.At i x c)
    {α : Type} (a : α) (f : F → α) :
    p.glue i x a f = a := dite_eq_right h

theorem Palette.At.size [IsStrictOrderedRing F] (h : p.At i x c) (hp : p.Good) :
    x ≤ 2*c ∧ c ≤ 2*x :=
  Strip.size (hp.post_pos h.1) hp.small h.2

end

/-- Raw palette. -/
def raw (e : ℝ) : Palette ℝ := ⟨e, center e⟩

theorem raw_good {e} (he : 0 < e) (hs : 100*e < 1) : (raw e).Good :=
  ⟨he, hs, fun hc => center.pos hc he, center_exists he,
   fun h h' => center.uniq h.1 h'.1 he hs h.2 h'.2⟩

/-! ## Semantics from the real version

Here we must recover strip data *exactly* (eventually) from knowing
the representative of the argument of `glue` (merely up to
infinitely small errors). -/

section
variable [Zoom]

/-- Lift the palette. -/
def symbolic (e : K) (P : Hy (Palette ℝ)) : Palette K :=
  ⟨e, fun i c => 0 < c ∧ ∃ C : Hy ℝ, Reads c C ∧ Ev (P.post i C)⟩

structure Sound (e : K) (P : Hy (Palette ℝ)) : Prop where
  pos : 0 < e
  small : 100 * e < 1
  reads : Reads e P.width
  good : Ev P.Good
namespace Sound
variable {e : K} {P : Hy (Palette ℝ)} (hp : Sound e P)
variable {i : Bool} {x c d : K} {X C D : Hy ℝ}

theorem of_raw (pos : 0 < e) (small : 100*e < 1) {E : Hy ℝ} (r : Reads e E) :
    Sound e (raw E) :=
  ⟨pos, small, r,
    (((Reads.zero).ev_lt r pos).and
      (((Reads.ofNat 100).mul r).ev_lt .one small)).mono fun h => raw_good h.1 h.2⟩

private theorem reads_dist (rx : Reads x X) (rc : Reads c C) :
    Reads |100*(x-c)| |100*(X-C)| := ((Reads.ofNat 100).mul (rx.sub rc)).abs

include hp

theorem ev (rx : Reads x X) (rc : Reads c C) (post : Ev (P.post i C))
    (dist : |100*(x-c)| < 49*e*c) : Ev (P.At i X C) :=
  post.and ((reads_dist rx rc).ev_lt (((Reads.ofNat 49).mul hp.reads).mul rc) dist)

theorem ev_uniq (h : Ev (P.At i X C)) (h' : Ev (P.At i X D)) :
    Ev (C = D) :=
  (hp.good.and (h.and h')).mono fun h => h.1.uniq h.2.1 h.2.2

/-- Unique real representatives (up to exact eventual equality). -/
theorem post_uniq (hc : 0 < c) (r : Reads c C) (r' : Reads c D)
    (h : Ev (P.post i C)) (h' : Ev (P.post i D)) :
    Ev (C = D) :=
  have dist : |100*(c-c)| < 49*e*c := by
    rw [sub_self, mul_zero, abs_zero]; karith [hp.pos*hc]
  hp.ev_uniq (hp.ev r r h dist) (hp.ev r r' h' dist)

theorem uniq (h : (symbolic e P).At i x c) (h' : (symbolic e P).At i x d) :
    c = d := by
  obtain ⟨C, r, hc⟩ := h.1.2
  obtain ⟨D, s, hd⟩ := h'.1.2
  have evc := hp.ev (.rep x) r hc h.2
  have evd := hp.ev (.rep x) s hd h'.2
  exact (r.congr (hp.ev_uniq evc evd)).uniq s

theorem extract (hx : 0 < x) (rx : Reads x X) (h : Ev (P.At i X C)) :
    ∃ c, Reads c C ∧ (symbolic e P).post i c ∧ |100*(x-c)| ≤ 49*e*c := by
  have size : Ev (0 < C ∧ X ≤ 2*C ∧ C ≤ 2*X) :=
    (hp.good.and h).mono fun h => ⟨h.1.post_pos h.2.1, h.2.size h.1⟩
  have mod : Moderate C :=
    ((Reads.ofNat 2).mul rx).moderate.of_bound
      (.of_le (size.mono fun h => h.1.le) (size.mono fun h => h.2.2))
  obtain ⟨c, r⟩ := mod.exists_value
  have lower : x ≤ 2*c := rx.le ((Reads.ofNat 2).mul r) (size.mono fun h => h.2.1)
  refine ⟨_, r, ⟨by karith [hx, lower], _, r, h.mono fun h => h.1⟩, ?_⟩
  exact (reads_dist rx r).le (((Reads.ofNat 49).mul hp.reads).mul r)
    (h.mono fun h => h.2.le)

omit hp [Zoom] in
private theorem ev_bool {Q : Hy (Bool → Prop)} (h : Ev (∃ i, Q i)) :
    ∃ i, Ev (Q i) := by
  have : Ev (Q false ∨ Q true) := h.mono fun
    | ⟨false, h⟩ => .inl h
    | ⟨true, h⟩ => .inr h
  exact (ev_or.mp this).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)

private theorem cover (hx : 0 < x) (rx : Reads x X) :
    ∃ i c, (symbolic e P).post i c ∧ |100*(x-c)| ≤ 25*e*c := by
  have : Ev (∃ i C, P.post i C ∧ |100*(X-C)| ≤ 25*P.width*C) :=
    (hp.good.and ((Reads.zero).ev_lt rx hx)).mono fun h => h.1.cover h.2
  obtain ⟨i, h⟩ := ev_bool this
  obtain ⟨C, h⟩ := ev_exists.mp h
  have ev : Ev (P.At i X C) :=
    (hp.good.and h).mono fun ⟨g, post, dist⟩ =>
      ⟨post, dist.trans_lt (by karith [g.pos*g.post_pos post])⟩
  obtain ⟨c, rc, post, _⟩ := hp.extract hx rx ev
  exact ⟨_, _, post, (reads_dist rx rc).le (((Reads.ofNat 25).mul hp.reads).mul rc)
    (h.mono fun h => h.2)⟩

theorem symbolic_good : (symbolic e P).Good :=
  ⟨hp.pos, hp.small, fun h => h.1, fun hx => hp.cover hx (.rep _), hp.uniq⟩

theorem glue {α β : Type} [Reps α β] {a : α} {A : Hy β}
    {f : K → α} {F : Hy (ℝ → β)} (hx : 0 < x) (rx : Reads x X) (ra : Reads a A)
    (rf : ∀ c, (symbolic e P).post i c → |100*(x-c)| ≤ 49*e*c →
      ∀ C : Hy ℝ, Reads c C → Ev (P.post i C) → Reads (f c) (F C))
    (edge : ∀ c, (symbolic e P).post i c → |100*(x-c)| = 49*e*c → f c = a) :
    Reads ((symbolic e P).glue i x a f) (P.glue i X A F) := by
  by_cases h : ∃ c, (symbolic e P).At i x c
  · obtain ⟨c, h⟩ := h
    obtain ⟨C, r, post⟩ := h.1.2
    rw [h.glue hp.symbolic_good]
    exact (rf c h.1 h.2.le C r post).congr
      ((hp.good.and (hp.ev rx r post h.2)).mono fun h => (h.2.glue h.1 ..).symm)
  rw [Palette.glue_off h]
  by_cases g : Ev (∃ C, P.At i X C)
  · obtain ⟨C, g⟩ := ev_exists.mp g
    obtain ⟨c, r, p, d⟩ := hp.extract hx rx g
    rw [← edge c p (d.eq_or_lt.resolve_right (fun lt => h ⟨_, p, lt⟩))]
    exact (rf c p d C r (g.mono fun h => h.1)).congr
      ((hp.good.and g).mono fun h => (h.2.glue h.1 ..).symm)
  exact ra.congr ((ev_not.mpr g).mono fun h => (Palette.glue_off h ..).symm)

end Sound
/-! ## Snapping and holding on strips -/

/-- Canonical representative for reading data at posts.
Nothing depends on null-set choices there. -/
def pick (P : Hy (Palette ℝ)) (i : Bool) (c : K) : Hy ℝ :=
  @Classical.epsilon _ _ fun C : Hy ℝ => Reads c C ∧ Ev (P.post i C)

theorem pick_spec {e : K} {P : Hy (Palette ℝ)} {i : Bool} {c : K}
    (h : (symbolic e P).post i c) : Reads c (pick P i c) ∧ Ev (P.post i (pick P i c)) :=
  Classical.epsilon_spec h.2

/-- Real rounding (down) to step size `s`. -/
def snap (s x : ℝ) : ℝ := (⌊x/s⌋ : ℝ)*s

structure Snapped (s x y : K) : Prop where
  int : IntK (y / s)
  close : |y - x| ≤ s

private theorem floor_lift {x : K} {X : Hy ℝ} (h : Reads x X) :
    ∃ y : K, Reads y (fun [UIdx] => (⌊X⌋ : ℝ)) ∧ y ≤ x ∧ x ≤ y+1 := by
  have m : Moderate (X - (⌊X⌋ : ℝ)) := (Moderate.const 1).of_bound
    (.of_le (.of_forall (sub_nonneg.mpr (Int.floor_le _)))
      (.of_forall (by intro; karith [Int.lt_floor_add_one X])))
  have m' := h.moderate.sub m
  simp only [sub_sub_cancel] at m'
  obtain ⟨y, r⟩ := m'.exists_value
  exact ⟨_, r, r.le h (.of_forall (Int.floor_le _)),
    h.le (r.add .one) (.of_forall (Int.lt_floor_add_one _).le)⟩

theorem snap_lift {s x : K} {S X : Hy ℝ}
    (hs : 0 < s) (rs : Reads s S) (rx : Reads x X) :
    Reads (K.of (snap S X)) (snap S X) ∧ Snapped s x (K.of (snap S X)) := by
  obtain ⟨n, r, lo, hi⟩ := floor_lift (rx.div rs hs.ne')
  rw [show K.of (snap S X) = n*s from (r.mul rs).of_eq]
  refine ⟨r.mul rs, ?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [mul_div_cancel_right₀ _ hs.ne']
    exact ⟨⌊X/S⌋, r⟩
  · karith [(div_le_iff₀ hs).mp hi]
  · karith [(le_div_iff₀ hs).mp lo, hs]

end

/-! ## Tapered activation; ends can be trimmed one post at a time -/

/-- Palette with lower/upper trims. Duty may switch directly
from on to off across a cut. -/
structure Tape (A : Type) extends Palette A where
  low : A
  high : A
  duty : Bool → A → Prop
  step : A → A

namespace Tape

section
variable {A : Type} [Field A] [LinearOrder A] (t : Tape A)

structure Good : Prop extends t.toPalette.Good where
  step_range (x) : t.step x ∈ Set.Icc 0 1
  step_zero {x} : x ≤ 0 → t.step x = 0
  step_one {x} : 1 ≤ x → t.step x = 1
  low : 0 < t.low
  bound {i c} : t.post i c → t.duty i c → c ∈ Set.Icc t.low t.high
  core {i c} : t.post i c → c ∈ Set.Ioo t.low t.high → t.duty i c

/-- Guard inequality; nominal width parameter 49.
We'll use a variety of radii between 27 and 47. -/
def Guard (r : A) (i : Bool) (x c : A) : Prop :=
  t.post i c ∧ t.duty i c ∧ |100*(x-c)| < r*t.width*c

/-- Transverse coordinate. -/
def coord (x c : A) := 100*(x-c) / (t.width*c)

/-- Basic taper, 1 in radius `r-.1`, 0 outside `r` (for `r ≥ 26`). -/
def taper (r x c : A) : A :=
  t.step (r^2 - t.coord x c ^ 2)

open Classical in
/-- Paint one stripe per post. -/
def paint (f : A → A) (r : A) (i : Bool) (x : A) : A :=
  t.glue i x 0 fun c => if t.duty i c then t.taper r x c * f c else 0

def shade (r : A) (i : Bool) := t.paint (fun _ => 1) r i

variable [IsStrictOrderedRing A] {t}
variable {r s x c : A} {i : Bool}

theorem Guard.mono (h : t.Guard r i x c) (g : t.Good) (hrs : r ≤ s) :
    t.Guard s i x c :=
  ⟨h.1, h.2.1, h.2.2.trans_le (by karith [hrs*g.pos*g.post_pos h.1])⟩

omit [IsStrictOrderedRing A] in
theorem Guard.here (h : t.Guard 49 i x c) : t.At i x c :=
  ⟨h.1, h.2.2⟩

omit [IsStrictOrderedRing A] in
theorem Guard.paint (h : t.Guard 49 i x c) (g : t.Good) (f : A → A) (s : A) :
    t.paint f s i x = t.taper s x c * f c := by
  rw [Tape.paint, h.here.glue g.toGood, ite_eq_left h.2.1]

omit [IsStrictOrderedRing A] in
theorem Guard.shade (h : t.Guard 49 i x c) (g : t.Good) (s : A) :
    t.shade s i x = t.taper s x c := by
  rw [Tape.shade, h.paint g, mul_one]

theorem Guard.coord (h : t.Guard r i x c) (g : t.Good) : |t.coord x c| < r := by
  have h0 := mul_pos g.pos (g.post_pos h.1)
  rw [Tape.coord, abs_div, abs_of_pos h0, div_lt_iff₀ h0, ← mul_assoc]
  exact h.2.2

theorem Guard.taper_one (h : t.Guard r i x c) (g : t.Good)
    (hs : 26 ≤ s) (hr : r + 1/10 ≤ s) :
    t.taper s x c = 1 := by
  have h' : |t.coord x c| ≤ s-1/10 := by karith [hr, h.coord g]
  exact g.step_one (by karith [sq_le_sq.mpr (h'.trans (le_abs_self _)), hs])

theorem Good.taper_zero (g : t.Good) (hc : t.post i c)
    (hr : 0 ≤ r) (hx : r*t.width*c ≤ |100*(x-c)|) : t.taper r x c = 0 := by
  refine g.step_zero (sub_nonpos.mpr (sq_le_sq.mpr ?_))
  have hp := mul_pos g.pos (g.post_pos hc)
  rw [coord, abs_of_nonneg hr, abs_div, abs_of_pos hp, le_div_iff₀ hp, ← mul_assoc]
  exact hx

theorem Guard.lower (h : t.Guard 49 i x c) (g : t.Good) : t.low ≤ 2*x :=
  (g.bound h.1 h.2.1).1.trans (h.here.size g.toGood).2

omit [IsStrictOrderedRing A] in
theorem paint_blank (f : A → A) (h : ¬ ∃ c, t.Guard 49 i x c) :
    t.paint f r i x = 0 := by
  unfold paint Palette.glue
  split
  · rename_i ha
    dsimp only
    rw [ite_eq_right]
    exact fun hc => h ⟨_, ha.choose_spec.1, hc, ha.choose_spec.2⟩
  · rfl

theorem Good.paint_below (g : t.Good) (f : A → A) (hl : 2*x < t.low) :
    t.paint f r i x = 0 :=
  paint_blank f fun ⟨_, hc⟩ => hl.not_ge (hc.lower g)

theorem Good.paint_zero (g : t.Good) (hr : 0 ≤ r) (f : A → A) (h : ¬ ∃ c, t.Guard r i x c) :
    t.paint f r i x = 0 := by
  by_cases a : ∃ c, t.Guard 49 i x c
  · obtain ⟨c, hc⟩ := a
    rw [hc.paint g, g.taper_zero hc.1 hr, zero_mul]
    exact not_lt.mp fun hx => h ⟨_, hc.1, hc.2.1, hx⟩
  · exact paint_blank _ a

theorem Good.range (g : t.Good) (r i x) : t.shade r i x ∈ Set.Icc 0 1 := by
  by_cases a : ∃ c, t.Guard 49 i x c
  · obtain ⟨c, hc⟩ := a
    rw [hc.shade g]
    exact g.step_range _
  · rw [shade, paint_blank _ a]
    exact ⟨le_rfl, zero_le_one⟩

theorem Good.active (g : t.Good) (hr : 0 ≤ r) (h : t.shade r i x ≠ 0) :
    ∃ c, t.Guard r i x c :=
  by_contra fun hn => h (g.paint_zero hr _ hn)

end

/-- Real construction. -/
def real (e l h : ℝ) : Tape ℝ :=
  ⟨raw e, l, h, fun _ c => c ∈ Set.Icc l h, Real.smoothTransition⟩

theorem real_good {e l h} (he : 0 < e) (hs : 100*e < 1) (hl : 0 < l) :
    (real e l h).Good :=
  ⟨raw_good he hs, fun x => ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩,
    fun h => Real.smoothTransition.zero_of_nonpos h,
    fun h => Real.smoothTransition.one_of_one_le h, hl,
    fun _ h => h, fun _ h => Set.Ioo_subset_Icc_self h⟩

variable [Zoom]

def lift (e l h : K) (T : Hy (Tape ℝ)) : Tape K :=
  ⟨symbolic e T.toPalette, l, h, fun i c => Ev (T.duty i (pick T.toPalette i c)),
    K.smoothTransition⟩

structure Link (e l h : K) (T : Hy (Tape ℝ)) : Prop where
  palette : Sound e T.toPalette
  low : Reads l T.low
  high : Reads h T.high
  pos : 0 < l
  step : Models K.smoothTransition T.step
  good : Ev T.Good

namespace Link
variable {e l h : K} {T : Hy (Tape ℝ)} (b : Link e l h T)

theorem of_real {E L H : Hy ℝ} (re : Reads e E) (rl : Reads l L) (rh : Reads h H)
    (he : 0 < e) (hs : 100*e < 1) (hl : 0 < l) :
    Link e l h (real E L H) := by
  refine ⟨Sound.of_raw he hs re, rl, rh, hl, fun _ _ _ hx => hx.smoothTransition, ?_⟩
  have s : Ev (100*E < 1) := ((Reads.ofNat 100).mul re).ev_lt .one hs
  exact ((re.ev_pos he).and (s.and (rl.ev_pos hl))).mono fun h => real_good h.1 h.2.1 h.2.2

include b

theorem lift_good : (lift e l h T).Good where
  toGood := b.palette.symbolic_good
  step_range x := ⟨K.smoothTransition.nonneg x, K.smoothTransition.le_one x⟩
  step_zero := K.smoothTransition.zero_of_nonpos
  step_one := K.smoothTransition.one_of_one_le
  low := b.pos
  bound {i c} hc hd := by
    obtain ⟨rc, p⟩ := pick_spec hc
    have ev := (b.good.and (p.and hd)).mono
      (q := pick T.toPalette i c ∈ Set.Icc T.low T.high)
      fun h => h.1.bound h.2.1 h.2.2
    exact ⟨b.low.le rc (ev.mono fun h => h.1), rc.le b.high (ev.mono fun h => h.2)⟩
  core hc hl := by
    obtain ⟨rc, p⟩ := pick_spec hc
    have hd := (b.low.ev_lt rc hl.1).and (rc.ev_lt b.high hl.2)
    exact (b.good.and (p.and hd)).mono fun h => h.1.core h.2.1 h.2.2

variable {i : Bool} {r x c : K} {R X C : Hy ℝ}

theorem taper (rr : Reads r R) (rx : Reads x X) (rc : Reads c C) (hc : 0 < c) :
    Reads ((lift e l h T).taper r x c) (T.taper R X C) :=
  let dist := ((Reads.ofNat 100).mul (rx.sub rc)).div (b.palette.reads.mul rc)
    (mul_pos b.palette.pos hc).ne'
  b.step.reads_univ ((rr.pow 2).sub (dist.pow 2))

theorem paint {f : K → K} {F : Hy (ℝ → ℝ)} (rr : Reads r R) (rx : Reads x X)
    (hr : r ∈ Set.Icc 0 49)
    (rf : ∀ c, (lift e l h T).post i c → (lift e l h T).duty i c →
      |100*(x-c)| ≤ 49*e*c → Reads (f c) (F (pick T.toPalette i c))) :
    Reads ((lift e l h T).paint f r i x) (T.paint F R i X) := by
  classical
  by_cases hx : 2*x < l
  · rw [b.lift_good.paint_below _ hx]
    exact Reads.zero.congr ((b.good.and (((Reads.ofNat 2).mul rx).ev_lt b.low hx)).mono
      fun h => (h.1.paint_below _ h.2).symm)
  have xpos : 0 < x := by karith [b.pos, not_lt.mp hx]
  unfold Tape.paint
  apply b.palette.glue xpos rx .zero
  · intro c hc hx C rc p
    obtain ⟨rD, pD⟩ := pick_spec hc
    have he := b.palette.post_uniq hc.1 rc rD p pD
    split
    · rename_i hd
      exact ((b.taper rr rx rD hc.1).mul (rf c hc hd hx)).congr
        ((he.and hd).mono fun h => by rw [h.1, ite_eq_left h.2])
    · rename_i hd
      exact Reads.zero.congr
        ((he.and (ev_not.mpr hd)).mono fun h => by rw [h.1, ite_eq_right h.2])
  · intro c hc hx
    rw [b.lift_good.taper_zero hc hr.1, zero_mul, ite_self]
    change r*e*c ≤ _
    karith [hr.2 * b.palette.pos * hc.1, hx]

theorem shade (rr : Reads r R) (hr : r ∈ Set.Icc 0 49) (i : Bool) :
    Models ((lift e l h T).shade r i) (T.shade R i) :=
  fun _ _ _ rx => b.paint rr rx hr (fun _ _ _ _ => .one)

end Link
end Tape
/-! ## Quantized glider tilts

Write `x` for depth (linearly rescaled pitch), `ω` for the velocity
ratio (here, minus the ratio of the t and z components of the
launch covector). The tile needs a constant z coefficient `axial`
and a piecewise-constant time coefficient `time`, while the launch
covector has those two components in the ratio `1 : -ω`.
Specifically we want, in the strip:
```
  launch = tilt * d(tile) + d(base)
  d(tile) = axial dz + time dt
  d(base) = -slip dt
```
We solve exactly in the ratio, then use this freedom to set the
overall scale of the launch covector (it only determines the rate
on each geodesic). As long as `-ω*axial` *almost* reaches `time`,
missing by very close to `slip`, the tilt is near one.

The `time` and `slip` values are fixed by real rounding, changing
only between strips. We describe an individual wing and color
here; its mate will be set up by symmetry.

Usage:

* Build with `Tape.real` (strip step, low, high) and
  `Ink.make` (parameters as for `Quantized`).
* Lift with `Tape.lift`, `Ink.lift`; see `Tape.Link.of_real` and
  `Ink.quantize`. The latter gives both quantization (snap
  coefficients on posts) and modeling. Note the real rounding in
  `make` depends only on the post and raw data. Accordingly K
  versions use `Ink.lift` with the specific Hy version of the
  construction. Its argument `i` should always be the same palette
  color as will be used with the tape.
* Need also size estimates (`Quantized.ready`), then
  `Ready.field` gives the exact ratio identity and the applied
  coefficients have modeling lemmas in `Ink.Link`.
* For arc estimates see the last section.
-/

/-- Tilt data for one color. -/
structure Ink (A : Type) where
  axial : A
  time : A → A
  slip : A → A

namespace Ink

def make (w v f a : ℝ) (ω : ℝ → ℝ) : Ink ℝ :=
  let z := snap w a
  { axial := z
    time := fun c => snap w (f*c - ω c*z)
    slip := fun c => snap v (f*c) }
section
variable {A : Type} [Field A] [LinearOrder A] (k : Ink A) (t : Tape A)

/-- Time coefficient for the tile. -/
def tick := t.paint k.time 47

/-- Minus the time coefficient for the base. -/
def lag := t.paint k.slip 47

/-- Tilt, interpolated down the outer shoulder of the strip. -/
def tilt (i : Bool) (x u : A) : A :=
  1 + t.paint (fun c => k.slip c / (k.time c + u*k.axial) - 1) 47 i x

end

variable [Zoom]

def lift (P : Hy (Palette ℝ)) (I : Hy (Ink ℝ)) (i : Bool) : Ink K where
  axial := K.of I.axial
  time c := K.of (I.time (pick P i c))
  slip c := K.of (I.slip (pick P i c))

/-- Quantization guarantees, given:

* `w`: the step for tile coefficients
* `v`: the step for base coefficients
* `f`: relative slant (so the nominal slip at depth `x` is `f*x`)
* `a`: target z coefficient
-/
structure Quantized (k : Ink K) (t : Tape K) (i : Bool) (w v f a : K)
    (ω : K → K) : Prop where
  axial : Snapped w a k.axial
  time {c} : t.post i c → t.duty i c → Snapped w (f*c - ω c*k.axial) (k.time c)
  slip {c} : t.post i c → t.duty i c → Snapped v (f*c) (k.slip c)

structure Link (k : Ink K) (t : Tape K) (i : Bool)
    (I : Hy (Ink ℝ)) (P : Hy (Palette ℝ)) : Prop where
  axial : Reads k.axial I.axial
  time {c} : t.post i c → t.duty i c → Reads (k.time c) (I.time (pick P i c))
  slip {c} : t.post i c → t.duty i c → Reads (k.slip c) (I.slip (pick P i c))

variable {w v f a e l h : K} {ω : K → K} {T : Hy (Tape ℝ)}
variable {W V F A : Hy ℝ} {Ω : Hy (ℝ → ℝ)}

theorem quantize (i : Bool) (rw : Reads w W) (rv : Reads v V)
    (rf : Reads f F) (ra : Reads a A) (hw : 0 < w) (hv : 0 < v)
    (b : Tape.Link e l h T) (rω : ModelsOn ω Ω (Set.Icc l h)) :
    let I : Hy (Ink ℝ) := make W V F A Ω
    let k := lift T.toPalette I i
    let t := Tape.lift e l h T
    k.Quantized t i w v f a ω ∧ k.Link t i I T.toPalette := by
  intro I k t
  have ⟨rz, sz⟩ := snap_lift hw rw ra
  have time {c} (hc : t.post i c) (hd : t.duty i c) :=
    let rc := (pick_spec hc).1
    snap_lift hw rw ((rf.mul rc).sub ((rω (b.lift_good.bound hc hd) rc).mul rz))
  have slip {c} (hc : t.post i c) :=
    snap_lift hv rv (rf.mul (pick_spec hc).1)
  exact ⟨⟨sz, fun p d => (time p d).2, fun p _ => (slip p).2⟩,
    rz, fun p d => (time p d).1, fun p _ => (slip p).1⟩

variable {k : Ink K} {t : Tape K} {i : Bool} {I : Hy (Ink ℝ)}

/-- Quantization much finer than the nominal slip. -/
structure Ready (k : Ink K) (t : Tape K) (i : Bool) (f : K) (ω : K → K) : Prop where
  good : t.Good
  pos : 0 < f
  den {c x} : t.Guard 50 i x c →
    |k.time c + ω x*k.axial - f*c| ≤ (f*c)/10000
  slip {c} : t.post i c → t.duty i c → |k.slip c - f*c| ≤ (f*c)/10000

theorem Quantized.ready (q : k.Quantized t i w v f a ω) (g : t.Good)
    (hf : 0 < f) (hw : w ≤ f*t.low/20000) (hv : v ≤ f*t.low/10000)
    (slow : ∀ {x c}, t.Guard 50 i x c → |(ω x-ω c)*k.axial| ≤ f*c/20000) :
    k.Ready t i f ω := by
  have large {c} (p : t.post i c) (d : t.duty i c) : f*t.low ≤ f*c :=
    mul_le_mul_of_nonneg_left (g.bound p d).1 hf.le
  refine ⟨g, hf, ?_, ?_⟩
  · intro c x h
    have s := (q.time h.1 h.2.1).close
    have id : k.time c + ω x*k.axial - f*c =
        k.time c - (f*c - ω c*k.axial) + (ω x-ω c)*k.axial := by karith
    rw [id]
    exact (abs_add_le ..).trans ((add_le_add s (slow h)).trans
      (by karith [hw, large h.1 h.2.1]))
  · intro c p d
    exact (q.slip p d).close.trans (by karith [hv, large p d])

variable {c x : K}

namespace Ready
variable (q : k.Ready t i f ω)
include q

theorem den_pos (h : t.Guard 50 i x c) :
    0 < k.time c + ω x*k.axial := by
  karith [(abs_le.mp (q.den h)).1, q.pos*q.good.post_pos h.1]

theorem error (h : t.Guard 50 i x c) :
    |k.slip c / (k.time c + ω x*k.axial) - 1| ≤ 1/1000 := by
  have d := q.den_pos h
  rw [div_sub_one d.ne', abs_div, abs_of_pos d, div_le_iff₀ d]
  refine (abs_sub_le _ (f*c) _).trans ?_
  rw [abs_sub_comm (f*c)]
  refine (add_le_add (q.slip h.1 h.2.1) (q.den h)).trans ?_
  karith [d, (abs_le.mp (q.den h)).1]

theorem tilt_close (x : K) : |k.tilt t i x (ω x) - 1| ≤ 1/1000 := by
  rw [tilt, add_sub_cancel_left]
  by_cases h : ∃ c, t.Guard 49 i x c
  · obtain ⟨c, h⟩ := h
    rw [h.paint q.good, abs_mul]
    have : t.taper 47 x c ∈ Set.Icc 0 1 := q.good.step_range _
    rw [abs_of_nonneg this.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) this.2).trans
      (q.error (h.mono q.good (by karith)))
  · rw [Tape.paint_blank _ h, abs_zero]
    karith

theorem field (h : t.Guard 46 i x c) :
    k.tick t i x = k.time c ∧ k.lag t i x = k.slip c ∧
      k.tilt t i x (ω x) * (k.time c + ω x*k.axial) = k.slip c := by
  have one : t.taper 47 x c = 1 := h.taper_one q.good (by karith) (by karith)
  have p (a : K → K) : t.paint a 47 i x = a c := by
    rw [(h.mono q.good (by karith : (46 : K) ≤ 49)).paint q.good, one, one_mul]
  rw [tilt, p]
  refine ⟨p _, p _, ?_⟩
  rw [add_sub_cancel]
  exact div_mul_cancel₀ _ (q.den_pos (h.mono q.good (by karith))).ne'

end Ready

namespace Link
variable (hk : k.Link (Tape.lift e l h T) i I T.toPalette) (b : Tape.Link e l h T)

private theorem radius : (47 : K) ∈ Set.Icc 0 49 := ⟨by karith, by karith⟩

include hk b

theorem tick : Models (k.tick (Tape.lift e l h T) i) (I.tick T i) :=
  fun _ _ _ rx => b.paint (.ofNat 47) rx radius (fun _ p d _ => hk.time p d)

theorem lag : Models (k.lag (Tape.lift e l h T) i) (I.lag T i) :=
  fun _ _ _ rx => b.paint (.ofNat 47) rx radius (fun _ p d _ => hk.slip p d)

theorem tilt (rw : Models ω Ω) (q : k.Ready (Tape.lift e l h T) i f ω) :
    Models (fun x => k.tilt (Tape.lift e l h T) i x (ω x))
      (fun X => I.tilt T i X (Ω X)) := by
  intro x _ X rx
  refine Reads.one.add (b.paint (.ofNat 47) rx radius ?_)
  intro c p d near
  have h' : (Tape.lift e l h T).Guard 50 i x c := by
    refine ⟨p, d, near.trans_lt ?_⟩
    change 49*e*c < 50*e*c
    karith [b.palette.pos*b.lift_good.post_pos p]
  exact ((hk.slip p d).div
    ((hk.time p d).add ((rw.reads_univ rx).mul hk.axial)) (q.den_pos h').ne').sub .one

end Link
end Ink

/-! ## Sharp and broad analyticity

Forcing the analyticity tests by ensuring they see just one post
(per color), even when relative depth accuracy is all we can
afford.
-/

section
variable [Zoom] {t : Tape K} {i : Bool} {r s x y c : K}

namespace Tape

/-- Sufficiently small displacement relative to local strip width. -/
def Fine (t : Tape K) (x y : K) : Prop :=
  ∀ ⦃i c⦄, t.Guard 49 i x c →
    |1000*(y-x)| < t.width*c

theorem Guard.shift (h : t.Guard r i x c) (g : t.Good) (hr : r ≤ 49)
    (hs : r+1/10 ≤ s) (hf : t.Fine x y) : t.Guard s i y c := by
  obtain ⟨a, b⟩ := abs_lt.mp h.2.2
  obtain ⟨c, d⟩ := abs_lt.mp (hf (h.mono g hr))
  refine ⟨h.1, h.2.1, abs_lt.mpr ⟨?_, ?_⟩⟩
  · karith [a, c, hs*g.pos*g.post_pos h.1]
  · karith [b, d, hs*g.pos*g.post_pos h.1]

theorem Good.fine (g : t.Good) {p : ℝ} (h : High p (y-x))
    (low : Low p (t.width * max x t.low)) : t.Fine x y := by
  intro i c hc
  have hx := (hc.here.size g.toGood).1
  have cpos := g.post_pos hc.1
  have hl := (g.bound hc.1 hc.2.1).1
  have m : max x t.low ≤ 2*c := max_le hx (by karith [hl, cpos])
  have k : High p (2000*(y-x)) := by
    simpa only [zero_add] using (Price.ofNat 2000).mul_high h
  have lt := k.abs_lt low
  rw [abs_of_pos (mul_pos g.pos (g.low.trans_le (le_max_right ..)))] at lt
  obtain ⟨a, b⟩ := abs_lt.mp lt
  exact abs_lt.mpr ⟨by karith [a, g.pos*m], by karith [b, g.pos*m]⟩

theorem Good.fine_abs (g : t.Good) {p : ℝ} (h : High p (y-x))
    (low : Low p (t.width * t.low)) : t.Fine x y := by
  apply g.fine h
  refine low.of_abs_le ?_
  rw [abs_of_pos (mul_pos g.pos g.low)]
  exact (mul_le_mul_of_nonneg_left (le_max_right ..) g.pos.le).trans (le_abs_self _)

/-- Arc of depths sufficiently narrow for the tape. -/
structure Ray (t : Tape K) (X : K → K) : Prop where
  good : t.Good
  step : t.step = K.smoothTransition
  arc : Arc X
  fine : ∀ a ∈ delta, ∀ b ∈ delta, t.Fine (X a) (X b)

namespace Ray

variable {X : K → K} (h : t.Ray X)
include h

theorem guard {a : K} (ha : a ∈ delta)
    (hr : r ≤ 49) (hg : t.Guard r i (X a) c) (hs : r + 1/10 ≤ s) :
    ∀ b ∈ delta, t.Guard s i (X b) c :=
  fun _ hb => hg.shift h.good hr hs (h.fine _ ha _ hb)

theorem coord (c : K) : Arc (fun a => t.coord (X a) c) := by
  simp only [Tape.coord, div_eq_mul_inv]
  exact ((Arc.const _).mul (h.arc.sub (.const _))).mul (.const _)

variable [ElemTheory]

theorem taper (hg : ∀ a ∈ delta, t.Guard 49 i (X a) c) (r : K) :
    Arc (fun a => t.taper r (X a) c) := by
  simp only [Tape.taper, h.step]
  refine ((Arc.const _).sub ((h.coord _).pow _)).smoothTransition ?_
  have p (a) (ha : a ∈ delta) : Price 0 (t.coord (X a) c ^ 2) := by
    simpa only [mul_zero] using ((Price.ofNat 49).of_abs_le
      (((hg a ha).coord h.good).le.trans (le_abs_self _))).pow 2
  intro a ha
  rw [sub_sub_sub_cancel_left]
  exact (p _ High.zero).sub (p a ha)

theorem paint (hr : r ∈ Set.Icc 0 48) {F : K → K → K}
    (hf : ∀ c, (∀ a ∈ delta, t.Guard 49 i (X a) c) → Arc (fun a => F a c)) :
    Arc (fun a => t.paint (F a) r i (X a)) := by
  obtain ⟨h₀, h₁⟩ := hr
  by_cases he : ∃ a ∈ delta, ∃ c, t.Guard r i (X a) c
  · obtain ⟨a, ha, c, hc⟩ := he
    have g := h.guard ha (by karith [h₁]) hc (by karith [h₁] : r+1/10 ≤ 49)
    exact ((h.taper g r).mul (hf c g)).congr fun _ ha => ((g _ ha).paint h.good _ r).symm
  · exact (Arc.const 0).congr fun a ha =>
      (h.good.paint_zero h₀ _ (fun e => he ⟨a, ha, e⟩)).symm

theorem shade (hr : r ∈ Set.Icc 0 48) (i) : Arc (fun a => t.shade r i (X a)) :=
  h.paint hr fun _ _ => .const _

omit h [ElemTheory] in
private theorem radius : (47 : K) ∈ Set.Icc 0 48 := ⟨by karith, by karith⟩

theorem tick (k : Ink K) (i) : Arc (fun a => k.tick t i (X a)) :=
  h.paint radius fun _ _ => .const _

theorem lag (k : Ink K) (i) : Arc (fun a => k.lag t i (X a)) :=
  h.paint radius fun _ _ => .const _

end Ray
end Tape

namespace Ink.Ready

variable {k : Ink K} {f : K} {ω : K → K} (q : k.Ready t i f ω)

/-- The tilting denominators are well-determined also in valuation. -/
theorem den_exact (q : k.Ready t i f ω)
    (h : t.Guard 50 i x c) {p : ℝ} (hp : ExactPrice p (f*c)) :
    ExactPrice p (k.time c + ω x*k.axial) := by
  obtain ⟨a, b⟩ := abs_le.mp (q.den h)
  have pos := q.den_pos h
  constructor
  · have upper : Price p (f*c + f*c) := hp.price.add hp.price
    refine upper.of_abs_le ?_
    rw [abs_of_pos pos]
    exact le_trans (by karith [b, pos]) (le_abs_self _)
  · intro high
    refine hp.low ((high.add high).of_abs_le ?_)
    rw [abs_of_pos (mul_pos q.pos (q.good.post_pos h.1))]
    exact le_trans (by karith [a, pos]) (le_abs_self _)

include q in
theorem arc [ArcTheory] [ElemTheory] {X : K → K}
    (h : t.Ray X) (hω : Arc (fun a => ω (X a))) :
    Arc (fun a => k.tilt t i (X a) (ω (X a))) := by
  unfold Ink.tilt
  refine (Arc.const _).add (h.paint Tape.Ray.radius fun c g => ?_)
  obtain ⟨p, hp⟩ := exists_exact
    (mul_pos q.pos (q.good.post_pos (g 0 High.zero).1)).ne'
  have d a ha := q.den_exact ((g a ha).mono q.good (by karith)) hp
  exact ((Arc.const _).div ((Arc.const _).add (hω.mul (.const _)))
    (fun a ha => (d a ha).price) (d 0 High.zero).low).sub (.const _)

end Ink.Ready
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Strip
