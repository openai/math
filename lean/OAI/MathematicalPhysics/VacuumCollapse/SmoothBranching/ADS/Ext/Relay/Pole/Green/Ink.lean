module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.ExtraSmall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetZinc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Basis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Making a polar sleeve

We will arrange for the cap pencil to acquire a slab, bounded
approximately by two values of rescaled radius. More precisely,
in normalized coordinates on the small cap, the radius coordinate
is replaced by the corresponding ray label, which is very close.

Here we give the score and depth formulas at a point (real or zoom).
To have a globally defined sleeve, we introduce a frame cutoff; beyond
the frame we can forget the pencil-specific inputs to the formulas.

See ADS `rgeo`.

# The two currencies

A polar sleeve gets an arm-priced retreat in either direction.
These lengths are near microscopic on the scale of the slab.
They are still large enough compared to the costs of
the year-to-year changes.

Here is bookkeeping for these fees, including the clearance scale
for wide valuations. Cf. `Calendar` and the lane calendar margins.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Green

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.Brace

section
open scoped ZoomCalc.ZRead
open Ultra ZoomCalc
open scoped ZoomCalc.Fast

/-! ## The formulas -/

/-- Prices for a year. -/
structure Rate (A : Type) where
  ep : A
  gamma : A
  /-- Retreat. -/
  E : Bool → A

/-- Coordinates not involving the pencil:
radius in slab coordinates, scaled transverse coordinate,
and signed axial coordinate. -/
structure Signet (A : Type) where
  X : A
  u : A
  axis : A

/-- Add the pencil data at the point. -/
structure Ink (A : Type) where
  stamp : Signet A
  /-- Slab label. -/
  z : A
  /-- Spatial derivative in units of radial derivative
  (including also the temporal component). -/
  n : V4 A

def tag (i : Bool) : Panel := if i then .upper else .lower

@[simp] theorem tag_top (i : Bool) : (tag i).top = i := by cases i <;> rfl

section
variable {A : Type} [Field A] [LinearOrder A]

/-- `true` stands for upper arm throughout. -/
def aim (i : Bool) (z : A) : A := if i then z else -z

def clip (t : A) : A := min 30 (max (-70) t)
def trim (t : A) : A := min 1 (max 0 t)

namespace Signet
variable (s : Signet A)

/-- Margin on the frame. -/
def margin : A := min (0.66 - |s.X|) (min (0.52 - s.u) (s.axis - 2.1))

/-- Where to pay attention to the slab label. -/
def vis : A := trim (2 + 100 * s.margin)

/-- Fixed neighborhood of an arm. -/
def eye (P : Panel) : A :=
  if P = .wide then 0
  else trim (200 * min s.margin (min (0.02 - |0.5 - aim P.top s.X|) (0.29 - s.u)))

end Signet

namespace Rate
variable (r : Rate A)

/-- Depth as a function of slab label. -/
def depth (i : Bool) (z : A) : A := r.ep * (0.5 - aim i z)

/-- Wide variant (upper arm) uses a different width. -/
def wage (w i : Bool) : A := if w && i then r.gamma else r.E i

/-- Tapered depth for extension by zero. -/
def D (k : Ink A) (i : Bool) : A := k.stamp.vis * r.depth i k.z

/-- Score as a function of the slab label, without cutoffs. -/
def score (w : Bool) (z : A) : A :=
  min (clip (r.depth true z / r.wage w true - 50))
    (clip (r.depth false z / r.wage w false - 50))

/-- Valuation with cutoffs.
The depth taper doesn't matter to this field; beyond the frame
it's already constant. -/
def val (w : Bool) (k : Ink A) : A :=
  min (clip (10000 * k.stamp.margin)) (r.score w k.z)

end Rate

def Ink.normal (k : Ink A) : V4 A := k.stamp.vis • k.n

def paint (r : Rate A) (k : V4 A → Ink A) : Sleeve A where
  val w x := r.val w (k x)
  apron x := r.val false (k x)
  panel P :=
    { depth := fun x => r.D (k x) P.top
      retreat := fun _ => r.E P.top
      eye := fun x => (k x).stamp.eye P
      normal := fun x => (k x).normal }

end

/-! ## Frame -/

section
variable {A : Type} [Field A] [LinearOrder A] [IsStrictOrderedRing A]

theorem clip_mem (t : A) : clip t ∈ Set.Icc (-70) 30 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left ..⟩

theorem trim_mem (t : A) : trim t ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left ..⟩

theorem Signet.eye_mem (s : Signet A) (P : Panel) : s.eye P ∈ Set.Icc 0 1 := by
  unfold eye; split
  · exact ⟨le_rfl, zero_le_one⟩
  · exact trim_mem _

theorem Signet.vis_off {s : Signet A} (h : s.margin ≤ -0.02) : s.vis = 0 := by
  unfold vis trim
  rw [max_eq_left (by linarith only [h]), min_eq_right zero_le_one]

theorem Signet.vis_on {s : Signet A} (h : -0.01 ≤ s.margin) : s.vis = 1 :=
  min_eq_left (le_max_of_le_right (by linarith only [h]))

namespace Rate
variable (r : Rate A) (w : Bool)

theorem score_mem (z : A) : r.score w z ∈ Set.Icc (-70) 30 :=
  ⟨le_min (clip_mem _).1 (clip_mem _).1, min_le_of_left_le (clip_mem _).2⟩

theorem val_mem (k : Ink A) : r.val w k ∈ Set.Icc (-70) 30 :=
  ⟨le_min (clip_mem _).1 (score_mem ..).1, min_le_of_left_le (clip_mem _).2⟩

theorem blank {k : Ink A} (h : k.stamp.margin ≤ -0.007) : r.val w k = -70 := by
  refine le_antisymm (min_le_of_left_le ?_) (val_mem ..).1
  exact min_le_of_right_le (max_le le_rfl (by linarith only [h]))

theorem core {k : Ink A} (h : 0.003 ≤ k.stamp.margin) :
    r.val w k = r.score w k.z :=
  min_eq_right ((r.score_mem w k.z).2.trans <|
    le_min le_rfl (le_max_of_le_right (by linarith only [h])))

end Rate

theorem dark_depth {k : Ink A} (r : Rate A) (i : Bool)
    (h : k.stamp.margin ≤ -0.02) : r.D k i = 0 := by
  rw [Rate.D, Signet.vis_off h, zero_mul]

theorem dark_normal {k : Ink A} (h : k.stamp.margin ≤ -0.02) : k.normal = 0 := by
  rw [Ink.normal, Signet.vis_off h, zero_smul]

theorem dark_val {k : Ink A} (r : Rate A) (w : Bool)
    (h : k.stamp.margin ≤ -0.02) : r.val w k = -70 :=
  Rate.blank _ _ (h.trans (by norm_num))

end

/-! ## Representation -/

variable [Zoom]

structure Signet.Link (s : Signet K) (s' : Hy (Signet ℝ)) : Prop where
  X : Reads s.X s'.X
  u : Reads s.u s'.u
  axis : Reads s.axis s'.axis

/-- Where we ask for pencil data. -/
def Signet.local (s : Signet K) : Prop := -0.03 ≤ s.margin

/-- A link asking only for local representation of the pencil data. -/
structure Ink.Link (k : Ink K) (k' : Hy (Ink ℝ)) : Prop where
  stamp : k.stamp.Link k'.stamp
  z : k.stamp.local → Reads k.z k'.z
  n : k.stamp.local → Reads k.n k'.n

structure Rate.Link (r : Rate K) (r' : Hy (Rate ℝ)) : Prop where
  ep : Reads r.ep r'.ep
  gamma : Reads r.gamma r'.gamma
  E (i) : Reads (r.E i) (r'.E i)

theorem Rate.represent (r : Rate K) : ∃ r' : Hy (Rate ℝ), r.Link r' :=
  ⟨⟨rep r.ep, rep r.gamma, fun i => rep (r.E i)⟩, .rep _, .rep _, fun _ => .rep _⟩

/-- Buffers between scales. -/
structure Rate.Bounds (r : Rate K) : Prop where
  pos (i) : 0 < r.E i
  low (i) : r.E i ≤ r.gamma / 1000
  small : r.gamma ≤ r.ep / 10^8

variable {s : Signet K} {s' : Hy (Signet ℝ)}
variable {r : Rate K} {r' : Hy (Rate ℝ)}
variable {k : Ink K} {k' : Hy (Ink ℝ)}

theorem Rate.Bounds.gamma (b : r.Bounds) : 0 < r.gamma := by
  linarith only [b.pos true, b.low true]

theorem Rate.Bounds.ep (b : r.Bounds) : 0 < r.ep := by
  linarith only [b.gamma, b.small]

theorem Rate.Bounds.wage (b : r.Bounds) (w i : Bool) : 0 < r.wage w i := by
  unfold Rate.wage
  split
  · exact b.gamma
  · exact b.pos i

namespace Signet.Link
variable (h : s.Link s')
include h

theorem margin : Reads s.margin s'.margin := by
  unfold Signet.margin
  zread [h.X, h.u, h.axis, @read_sci]

theorem vis : Reads s.vis s'.vis := by
  unfold Signet.vis trim
  zread [h.margin]

theorem eye (P) : Reads (s.eye P) (s'.eye P) := by
  unfold Signet.eye trim aim
  zread [h.margin, h.X, h.u, @read_sci]

theorem dark (g : ¬ s.local) : s.margin ≤ -0.02 ∧ Ev (s'.margin ≤ -0.02) := by
  have hg : s.margin < -0.02 := (lt_of_not_ge g).trans (by brace)
  have c : Reads (-0.02 : K) (-0.02) := by zread [@read_sci]
  exact ⟨hg.le, (h.margin.ev_lt c hg).mono (fun h => h.le)⟩

end Signet.Link

namespace Ink.Link
variable (h : k.Link k')
include h

theorem normal : Reads k.normal k'.normal := by
  by_cases g : k.stamp.local
  · exact h.stamp.vis.smul (h.n g)
  obtain ⟨a,b⟩ := h.stamp.dark g
  rw [dark_normal a]
  exact Reads.zero.congr (b.mono fun hb => (dark_normal hb).symm)

theorem depth (l : r.Link r') (g : k.stamp.local) (i) :
    Reads (r.depth i k.z) (r'.depth i k'.z) := by
  unfold Rate.depth aim
  zread [l.ep, h.z g, @read_sci]

theorem D (l : r.Link r') (i) : Reads (r.D k i) (r'.D k' i) := by
  by_cases g : k.stamp.local
  · exact h.stamp.vis.mul (h.depth l g i)
  obtain ⟨a,b⟩ := h.stamp.dark g
  rw [dark_depth _ _ a]
  exact Reads.zero.congr (b.mono fun hb => (dark_depth _ _ hb).symm)

theorem val (l : r.Link r') (b : r.Bounds) (w) : Reads (r.val w k) (r'.val w k') := by
  have f (i) : Reads (r.wage w i) (r'.wage w i) := by
    unfold Rate.wage; zread [l.gamma, l.E i]
  by_cases g : k.stamp.local
  · unfold Rate.val Rate.score clip
    zread [h.stamp.margin, h.depth l g, f]
    all_goals exact (b.wage w _).ne'
  obtain ⟨a,e⟩ := h.stamp.dark g
  rw [dark_val _ _ a]
  have c : Reads (-70 : K) (-70) := by zread
  exact c.congr (e.mono fun hb => (dark_val _ _ hb).symm)

end Ink.Link

theorem paint_link {f : V4 K → Ink K} {f' : Hy (V4 ℝ → Ink ℝ)}
    (l : r.Link r') (b : r.Bounds)
    (h : ∀ ⦃x⦄ ⦃x' : Hy (V4 ℝ)⦄, Reads x x' → (f x).Link (f' x')) :
    (paint r f).Link (paint r' f') where
  val w := by intro _ _ _ hx; exact (h hx).val l b w
  apron := by intro _ _ _ hx; exact (h hx).val l b false
  panel P :=
    { depth := by intro _ _ _ hx; exact (h hx).D l P.top
      retreat := by intro _ _ _ _; exact l.E P.top
      eye := by intro _ _ _ hx; exact (h hx).stamp.eye P
      normal := by intro _ _ _ hx; exact (h hx).normal }

section
variable {A A' : Type} [Reps A A']

/-- Uniform liftability for a family of requests. -/
def Packet (f : A → Ink K) : Prop :=
  ∃ f' : Hy (A' → Ink ℝ), ∀ ⦃x⦄ ⦃x' : Hy A'⦄, Reads x x' → (f x).Link (f' x')

namespace Packet
variable {f : A → Ink K}

variable (h : Packet f)
include h

theorem val (b : r.Bounds) (w) : Lifts (fun x => r.val w (f x)) := by
  obtain ⟨g,t⟩ := h
  obtain ⟨r',l⟩ := r.represent
  refine ⟨fun x => r'.val w (g x), ?_⟩
  intro _ _ _ hx
  exact (t hx).val l b w

theorem D (r : Rate K) (i) : Lifts (fun x => r.D (f x) i) := by
  obtain ⟨g,t⟩ := h
  obtain ⟨r',l⟩ := r.represent
  refine ⟨fun x => r'.D (g x) i, ?_⟩
  intro _ _ _ hx
  exact (t hx).D l i

theorem eye (P) : Lifts (fun x => (f x).stamp.eye P) := by
  obtain ⟨g,t⟩ := h
  refine ⟨fun x => (g x).stamp.eye P, ?_⟩
  intro _ _ _ hx
  exact (t hx).stamp.eye P

theorem normal : Lifts (fun x => (f x).normal) := by
  obtain ⟨g,t⟩ := h
  refine ⟨fun x => (g x).normal, ?_⟩
  intro _ _ _ hx
  exact (t hx).normal

end Packet
end

/-- Criterion for preserving all output fields. -/
structure Same (k l : Ink K) : Prop where
  stamp : k.stamp = l.stamp
  inside : k.stamp.local → k.z = l.z ∧ k.n = l.n

namespace Same

variable {l : Ink K} (h : Same k l)
include h

private theorem cases : k = l ∨ (k.stamp.margin ≤ -0.02 ∧ l.stamp.margin ≤ -0.02) := by
  by_cases g : k.stamp.local
  · left
    have u := h.inside g
    change Ink.mk k.stamp k.z k.n = Ink.mk l.stamp l.z l.n
    rw [h.stamp, u.1, u.2]
  · right
    have a := (lt_of_not_ge g).le.trans (show (-0.03 : K) ≤ -0.02 by brace)
    exact ⟨a, h.stamp ▸ a⟩

theorem normal : k.normal = l.normal := by
  rcases h.cases with rfl|⟨a,b⟩
  · rfl
  · rw [dark_normal a, dark_normal b]

theorem D (r : Rate K) (i) : r.D k i = r.D l i := by
  rcases h.cases with rfl|⟨a,b⟩
  · rfl
  · rw [dark_depth _ _ a, dark_depth _ _ b]

theorem val (r : Rate K) (w) : r.val w k = r.val w l := by
  rcases h.cases with rfl|⟨a,b⟩
  · rfl
  · rw [dark_val _ _ a, dark_val _ _ b]

end Same

/-! ## Variations -/

/-- Scalars effectively the same. -/
def Blur (a b : K) : Prop := High 0 (a-b)

namespace Blur

variable {x x' y y' a : K}

theorem refl (a : K) : Blur a a := by rw [Blur, sub_self]; exact .zero

theorem symm (h : Blur x x') : Blur x' x := High.sub_symm h

theorem neg (h : Blur x x') : Blur (-x) (-x') := by
  rw [Blur, neg_sub_neg]
  exact h.symm

theorem sub (h : Blur x x') (g : Blur y y') : Blur (x-y) (x'-y') := by
  rw [Blur, sub_sub_sub_comm]
  exact High.sub h g

theorem abs (h : Blur x x') : Blur |x| |x'| :=
  High.of_abs_le h (abs_abs_sub_abs_le_abs_sub ..)

theorem mul (h : Blur x x') (g : Price 0 a) : Blur (a*x) (a*x') := by
  rw [Blur, ← mul_sub]
  exact zero_add (0 : ℝ) ▸ g.mul_high h

theorem max_left (h : Blur x x') (y : K) : Blur (max y x) (max y x') := by
  rw [max_comm y, max_comm y]
  exact High.of_abs_le h (abs_max_sub_max_le_abs ..)

theorem min_left (h : Blur x x') (y : K) : Blur (min y x) (min y x') := by
  simpa only [neg_sup, neg_neg] using (h.neg.max_left (-y)).neg

theorem min (h : Blur x x') (g : Blur y y') : Blur (min x y) (min x' y') := by
  apply High.sub_trans _ (g.min_left x')
  rw [min_comm _ y, min_comm x' y]
  exact h.min_left y

theorem clip (h : Blur x x') : Blur (clip x) (clip x') :=
  (h.max_left _).min_left _

theorem aim (h : Blur x x') (i) : Blur (aim i x) (aim i x') := by
  cases i
  · exact h.neg
  · exact h

end Blur

structure Haze (s t : Signet K) : Prop where
  X : Blur s.X t.X
  u : Blur s.u t.u
  axis : Blur s.axis t.axis

namespace Haze
variable {t : Signet K} (h : Haze s t)
include h

theorem margin : Blur s.margin t.margin :=
  Blur.min (.sub (.refl _) h.X.abs) (.min (.sub (.refl _) h.u) (.sub h.axis (.refl _)))

theorem eye (P) : Blur (s.eye P) (t.eye P) := by
  unfold Signet.eye
  split
  · exact .refl _
  unfold trim
  apply Blur.min_left
  apply Blur.max_left
  exact .mul
    (h.margin.min (.min
      (.sub (.refl _) (Blur.abs (.sub (.refl _) (h.X.aim P.top))))
      (.sub (.refl _) h.u))) (.ofNat _)

end Haze

namespace Rate
variable {z z' : K}

/-- Variation would be small even on either retreat scale. -/
def quiet (r : Rate K) (z z' : K) : Prop :=
  ∀ w i, High 0 (r.ep * (z-z') / r.wage w i)

namespace quiet
variable (h : r.quiet z z')
include h

theorem drift (w i) : High 0 ((r.depth i z - r.depth i z') / r.wage w i) := by
  rw [depth, depth, ← mul_sub, sub_sub_sub_cancel_left]
  cases i
  · change High _ (_ * (-z' - -z) / _)
    rw [neg_sub_neg]
    exact h ..
  · change High _ (_ * (z' - z) / _)
    rw [← neg_sub, mul_neg, neg_div]
    exact (h ..).neg

theorem score (w) : Blur (r.score w z) (r.score w z') := by
  have f (i) : Blur (r.depth i z / r.wage w i) (r.depth i z' / r.wage w i) := by
    rw [Blur, ← sub_div]
    exact h.drift ..
  exact Blur.min (.clip (.sub (f _) (.refl _))) (.clip (.sub (f _) (.refl _)))

end quiet

theorem quiet.val {l : Ink K} (h : r.quiet k.z l.z) (t : Haze k.stamp l.stamp)
    (w) : Blur (r.val w k) (r.val w l) :=
  Blur.min (.clip (.mul t.margin (.ofNat _))) (h.score w)

end Rate

/-! ## The arms -/

theorem aim_abs (i) (x : K) : |aim i x| = |x| := by
  cases i
  · exact abs_neg _
  · rfl

theorem aim_not (i) (x : K) : aim (!i) x = -aim i x := by
  cases i
  · exact (neg_neg _).symm
  · rfl

theorem aim_dist (i) (x y : K) : |aim i x - aim i y| = |x-y| := by
  cases i
  · change |-x - -y| = _
    rw [neg_sub_neg, abs_sub_comm]
  · rfl

theorem bit_mul (i) (x : K) : bitSign i * x = -aim i x := by
  cases i
  · exact (one_mul _).trans (neg_neg _).symm
  · exact neg_one_mul _

namespace Signet

/-- Choose an arm by hemisphere in slab radius. -/
def arm (s : Signet K) : Bool := decide (0 ≤ s.X)

theorem aim_arm (s : Signet K) : aim s.arm s.X = |s.X| := by
  by_cases h : 0 ≤ s.X
  · rw [arm, decide_eq_true h, abs_of_nonneg h]
    rfl
  · rw [arm, decide_eq_false h, abs_of_neg (lt_of_not_ge h)]
    rfl

theorem arm_eq {i} (h : 0 < aim i s.X) : s.arm = i := by
  cases i
  · exact decide_eq_false (not_le_of_gt (neg_pos.mp h))
  · exact decide_eq_true h.le

theorem «local».X (h : s.local) : |s.X| ≤ 0.69 := by
  unfold Signet.local margin at h; brace [h]

theorem «local».u (h : s.local) : s.u ≤ 0.55 := by
  unfold Signet.local margin at h; brace [h]

theorem «local».axis (h : s.local) : 2.07 ≤ s.axis := by
  unfold Signet.local margin at h; brace [h]

theorem eye_pos {P} (he : 0 < s.eye P) :
    P ≠ .wide ∧ s.local ∧ s.u ≤ 0.29 ∧ aim P.top s.X ∈ Set.Icc 0.48 0.52 := by
  unfold eye at he
  split at he
  · exact absurd he (lt_irrefl _)
  refine ⟨by assumption, ?_⟩
  have a := (lt_max_iff.mp (lt_min_iff.mp he).2).resolve_left (lt_irrefl _)
  unfold Signet.local
  have b := pos_of_mul_pos_right a (by brace)
  brace [b]

theorem see {i} (hx : aim i s.X ∈ Set.Icc 0.49 0.51)
    (hu : s.u ≤ 0.28) (ha : 2.2 ≤ s.axis) :
    s.eye (tag i) = 1 := by
  have a : tag i ≠ .wide := by cases i <;> decide
  have x : |s.X| ≤ 0.51 := by brace [aim_abs i s.X, hx]
  rw [eye, ite_eq_right a, tag_top, trim, margin]
  exact min_eq_left (le_max_of_le_right (by brace [hx,x,hu,ha]))

/-- Part where cutoffs don't matter. -/
def clear (s : Signet K) : Prop := 0.003 ≤ s.margin

theorem clear_of (hx : |s.X| ≤ 0.65) (hu : s.u ≤ 0.51) (ha : 2.2 ≤ s.axis) :
    s.clear := by
  unfold clear margin; brace [hx,hu,ha]

end Signet

namespace Rate

variable {z z' : K} {i w : Bool}

theorem wage_now (r : Rate K) (i) : r.wage false i = r.E i := rfl

theorem le_arm (r : Rate K) (w z i) :
    r.score w z ≤ clip (r.depth i z / r.wage w i - 50) := by
  cases i
  · exact min_le_right ..
  · exact min_le_left ..

theorem frame (h : -70 < r.val w k) : k.stamp.local := by
  by_contra f
  have a := lt_of_not_ge f
  rw [blank _ _ (by brace [a])] at h
  exact lt_irrefl _ h

namespace Bounds
variable (b : r.Bounds)
include b

theorem wage_le (w i) : r.wage w i ≤ r.gamma := by
  unfold Rate.wage; split
  · exact le_rfl
  · exact (b.low i).trans (by linarith only [b.gamma])

theorem depth_le_iff {a : K} :
    a ≤ r.depth i z ↔ aim i z ≤ 0.5 - a / r.ep := by
  rw [depth, mul_comm, ← div_le_iff₀ b.ep, le_sub_comm]

/-- Having both depths. -/
theorem from_deep {a} (ha : a ≤ 30)
    (h : ∀ i, (a+50) * r.wage w i ≤ r.depth i z) :
    a ≤ r.score w z := by
  have f (i) := le_sub_iff_add_le.mpr ((le_div_iff₀ (b.wage w i)).mpr (h i))
  exact le_min (le_min ha (le_max_of_le_right (f _)))
    (le_min ha (le_max_of_le_right (f _)))

theorem depth_of {a} (h : a ≤ r.score w z) (ha : -70 < a) (i) :
    (a+50) * r.wage w i ≤ r.depth i z := by
  apply (le_div_iff₀ (b.wage w i)).mp
  have t := le_min_iff.mp (h.trans (le_arm r w z i))
  exact le_sub_iff_add_le.mp ((le_max_iff.mp t.2).resolve_left (not_le.mpr ha))

theorem inside (h : -70 < r.val w k) : |k.z| ≤ 0.500001 := by
  have g : -70 < r.score w k.z := h.trans_le (min_le_right ..)
  have f (i) : aim i k.z ≤ 0.500001 := by
    have a := (mul_le_mul_of_nonneg_right
      (add_le_add_left g.le 50) (b.wage w i).le).trans (b.depth_of le_rfl g i)
    exact (b.depth_le_iff.mp a).trans (by
      rw [sub_le_comm, le_div_iff₀ b.ep]
      linarith only [b.wage_le w i, b.small, b.ep])
  exact abs_le.mpr ⟨neg_le.mp (f false), f true⟩

theorem big_arm (w) (hz : aim i z ≤ 0.499) :
    30 ≤ clip (r.depth i z / r.wage w i - 50) := by
  apply le_min le_rfl
  apply le_max_of_le_right
  rw [le_sub_iff_add_le, le_div_iff₀ (b.wage w i), b.depth_le_iff]
  exact hz.trans (by
    rw [le_sub_comm, div_le_iff₀ b.ep]
    linarith only [b.wage_le w i, b.small, b.ep])

theorem rich (w) (c : k.stamp.clear) (hz : |k.z| ≤ 0.499) :
    30 ≤ r.val w k := by
  rw [core _ _ c]
  obtain ⟨l,u⟩ := abs_le.mp hz
  exact le_min (b.big_arm w u) (b.big_arm w (neg_le.mp l))

theorem score_arm (w) (hz : -0.49 ≤ aim i z) :
    r.score w z = clip (r.depth i z / r.wage w i - 50) := by
  have f : aim (!i) z ≤ 0.499 := by
    rw [aim_not]; brace [hz]
  cases i
  · exact min_eq_right ((clip_mem _).2.trans (b.big_arm w f))
  · exact min_eq_left ((clip_mem _).2.trans (b.big_arm w f))

/-- Going out on one arm, even beyond the frame. -/
theorem outward {l : Ink K} (w) (c : k.stamp.clear)
    (hz : -0.49 ≤ aim i k.z) (h : aim i k.z ≤ aim i l.z) :
    r.val w l ≤ r.val w k := by
  rw [core r w c, b.score_arm w hz]
  refine (min_le_right ..).trans ((le_arm r w l.z i).trans ?_)
  have d : r.depth i l.z ≤ r.depth i k.z :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left h _) b.ep.le
  exact min_le_min_left _ <| max_le_max_left _ <|
    sub_le_sub_right (div_le_div_of_nonneg_right d (b.wage w i).le) _

end Bounds
end Rate

/-! ## Setting the frame on physical space -/

open Zinc (p ep)
open AxK (srad cylrad shiftT)
variable [Grain]

/-- Scaled radius for the polar slab. -/
def X (h : Hall K) (x : V4 K) : K := (h.R x - 0.116) / ep

/-- Sine coordinate `u`, suitably extended through the center. -/
def sine (x : V4 K) : K := cylrad x / max 2 (srad x) / p

/-- Axial coordinate, positive on this hemisphere. -/
def axial (b : Bool) (x : V4 K) : K := bitSign b * x 3

def stamp (h : Hall K) (b : Bool) (x : V4 K) : Signet K :=
  ⟨X h x, sine x, axial b x⟩

def stampRaw (spin : ℝ) (b : Bool) (x : V4 ℝ) : Signet ℝ :=
  ⟨((Ax.srad x - 3)/spin - 0.116) / Grain.ep, Ax.cylrad x / max 2 (Ax.srad x) / Grain.p,
    bitSign b * x 3⟩

theorem p_pos : 0 < p := by
  simpa only [map_zero] using K.real_strictMono Grain.pos

theorem ep_pos : 0 < ep := by
  simpa only [map_zero] using K.real_strictMono Grain.ep_pos

theorem p_tiny : p ≤ 1 / 10^120 := by
  have h := K.real_strictMono.monotone Grain.tiny
  rwa [map_div₀, map_one, map_pow, map_ofNat] at h

theorem p_seed : Brace.Initial 120 p := ⟨p_pos, by simpa only [one_div] using p_tiny⟩

theorem ep_eq : ep = p.sqrt * p := by
  rw [ep, p, Grain.ep, map_mul, K.sqrt_real]

theorem ep_band : ep ∈ Set.Icc (p^2) p := by
  rw [ep_eq]
  have h : p.sqrt ∈ Set.Icc p 1 := by
    brace p_seed
  brace [h] p_seed

theorem ep_tiny : ep ≤ 1 / 10^120 := ep_band.2.trans p_tiny

theorem p_exact : ExactPrice 0 p := ExactPrice.real Grain.pos.ne'
theorem ep_exact : ExactPrice 0 ep := ExactPrice.real Grain.ep_pos.ne'

theorem R_eq (h : Hall K) (x) : h.R x = 0.116 + ep * X h x := by
  rw [X, mul_div_cancel₀ _ ep_pos.ne', add_sub_cancel]

variable {h : Hall K} {x y : V4 K} {b : Bool}

theorem R_mem (a : |X h x| ≤ 1) : h.R x ∈ Set.Icc 0.115 0.117 := by
  rw [R_eq]; brace [a,ep_tiny,ep_pos]

structure Thin (h : Hall K) : Prop where
  spin : 0 < h.s
  small : h.s ≤ 0.001

omit [Grain] in
theorem Thin.srad_eq (w : Thin h) (x) : srad x = 3 + h.s * h.R x := by
  rw [Hall.R, mul_div_cancel₀ _ w.spin.ne', add_sub_cancel]
  rfl

theorem Thin.shell (w : Thin h) (a : |X h x| ≤ 1) :
    srad x ∈ Set.Icc 2.99 3.01 := by
  rw [w.srad_eq]; brace [R_mem a, w.spin, w.small]

theorem Thin.floor (w : Thin h) (a : |X h x| ≤ 1) : 2 ≤ srad x := by
  brace [w.shell a]

variable [AxK.Theory]

theorem stamp_shift (h : Hall K) (b) (t x) :
    stamp h b (shiftT t x) = stamp h b x := by
  simp only [stamp, sine, X, Hall.R, axial]
  rw [show Hall.radius (shiftT t x) = Hall.radius x from AxK.srad_shiftT ..,
    AxK.srad_shiftT, AxK.cylrad_shiftT]
  rfl

theorem sine_nonneg (x) : 0 ≤ sine x :=
  div_nonneg (div_nonneg (AxK.cylrad_nonneg _) (by brace)) p_pos.le

omit [AxK.Theory] in
theorem cyl_eq (hr : 2 ≤ srad x) : cylrad x = srad x * (p * sine x) := by
  rw [sine, mul_div_cancel₀ _ p_pos.ne', max_eq_right hr, mul_div_cancel₀ _ (by brace [hr])]

theorem lat_identity (hr : 2 ≤ srad x) :
    1 - (Zinc.lat x)^2 = (p * sine x)^2 := by
  unfold Zinc.lat sine
  change 1 - (x 3 / max 2 (srad x))^2 = _
  rw [mul_div_cancel₀ _ p_pos.ne', max_eq_right hr, div_pow, div_pow,
    sub_eq_iff_eq_add, ← add_div, ← AxK.srad_sq',
    div_self (pow_ne_zero _ (by brace [hr]))]

theorem sine_eq (hr : 2 ≤ srad x) : sine x = Zinc.u x := by
  have ha : Room.Zones.ray x 3 = Zinc.lat x := by
    change (srad x)⁻¹ * x 3 = x 3 / max 2 (srad x)
    rw [max_eq_right hr, div_eq_inv_mul]
  rw [Zinc.u, ha, lat_identity hr, K.sqrt_sq (mul_nonneg p_pos.le (sine_nonneg _)),
    mul_div_cancel_left₀ _ p_pos.ne']

theorem cut_flat [Peaks] (hr : 2 ≤ srad x) (hx : sine x ≤ 0.39) :
    Zinc.cut x = 0.116 - 0.32 * ep := by
  have a : ((sine x)^2 - 0.39^2) / (0.42^2 - 0.39^2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (pow_le_pow_left₀ (sine_nonneg _) hx _)) (by brace)
  unfold Zinc.cut Zinc.shape
  simp only [lat_identity hr]
  rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 p_pos.ne'),
    max_eq_left (min_le_of_right_le a), mul_zero, add_zero, sub_zero, mul_one]

omit [Grain] [AxK.Theory] in
theorem axial_abs (b) (x) : |axial b x| = |x 3| := by
  rw [axial, bit_mul, abs_neg, aim_abs]

omit [Grain] [AxK.Theory] in
theorem axial_exists (x : V4 K) : ∃ b, 0 ≤ axial b x := by
  rcases le_total 0 (x 3) with h|h
  · exact ⟨false, by rw [axial, show (bitSign false : K) = 1 from rfl, one_mul]; exact h⟩
  · exact ⟨true, by rw [axial, bit_mul]; exact neg_nonneg.mpr h⟩

omit [Grain] [AxK.Theory] in
theorem axial_uni {c} (h : 0 < axial b x) (g : 0 ≤ axial c x) : b = c := by
  cases b <;> cases c
  · rfl
  · simp only [axial, bitSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
      neg_nonneg] at h g
    exact (not_lt_of_ge g h).elim
  · simp only [axial, bitSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
      neg_pos] at h g
    exact (not_lt_of_ge g h).elim
  · rfl

theorem Thin.axis (w : Thin h) (a : |X h x| ≤ 1) (c : sine x ≤ 2)
    (g : 0 ≤ axial b x) : 2.97 ≤ axial b x := by
  have t : cylrad x ≤ 0.01 := by
    rw [cyl_eq (w.floor a)]
    brace [w.shell a, c, sine_nonneg x] p_seed
  have r : (axial b x)^2 = (srad x)^2 - (cylrad x)^2 := by
    rw [← sq_abs, axial_abs, sq_abs, AxK.srad_sq', add_sub_cancel_left]
  rw [← K.sqrt_sq g, r]
  brace [w.shell a, t, AxK.cylrad_nonneg x]

omit [Grain] in
theorem high_srad {t} (hs : High t (x-y)) : High t (srad x - srad y) :=
  let ⟨_,a,b⟩ := hs; ⟨_,a,AxK.price_srad_sub b⟩

theorem Thin.link (w : Thin h) (b) {x' : Hy (V4 ℝ)} (hx : Reads x x')
    {spin : Hy ℝ} (hs : Reads h.s spin) :
    (stamp h b x).Link (stampRaw spin b x') := by
  have a := AxK.model_srad trivial hx
  have c := AxK.model_cylrad trivial hx
  unfold stamp stampRaw
  constructor
  · exact (((a.sub (.ofNat _)).div hs w.spin.ne').sub (read_sci ..)).div
      (.real _) ep_pos.ne'
  · exact (c.div (Reads.max (.ofNat _) a) (by brace)).div (.real _) p_pos.ne'
  · unfold axial bitSign; zread [hx]

theorem Thin.packet (w : Thin h) (b) (z : K × V4 K → K) (n : K × V4 K → V4 K)
    (hz : LiftsOn z {x | (stamp h b x.2).local})
    (hn : LiftsOn n {x | (stamp h b x.2).local}) :
    Packet (fun x => ⟨stamp h b x.2, z x, n x⟩) := by
  refine ⟨fun p => ⟨stampRaw (rep h.s) b p.2, hz.model p, hn.model p⟩, fun _ _ hp => ?_⟩
  exact ⟨w.link b hp.snd (.rep _), fun a => hz.models a hp, fun a => hn.models a hp⟩

/-! ## Frame variations -/

omit [Grain] [AxK.Theory] in
private theorem hyp_leg {a b r : K} (hr : 0 ≤ r) (h : r^2 = a^2 + b^2) :
    |a| ≤ r ∧ |b| ≤ r :=
  ⟨(sq_le_sq₀ (abs_nonneg _) hr).mp (by rw [sq_abs, h]; exact le_add_of_nonneg_right (sq_nonneg _)),
   (sq_le_sq₀ (abs_nonneg _) hr).mp (by rw [sq_abs, h]; exact le_add_of_nonneg_left (sq_nonneg _))⟩

omit [Grain] [AxK.Theory] in
private theorem hyp_bound {a b a' b' r r' : K}
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (h : r^2 = a^2+b^2) (h' : r'^2 = a'^2+b'^2) :
    |r-r'| ≤ |a-a'| + |b-b'| := by
  rcases (add_nonneg hr hr').eq_or_lt with e|e
  · have t : r = r' := by linarith only [hr,hr',e]
    rw [t, sub_self, abs_zero]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨u,v⟩ := hyp_leg hr h
  obtain ⟨u',v'⟩ := hyp_leg hr' h'
  apply le_of_mul_le_mul_left _ e
  rw [mul_add, ← abs_of_pos e, ← abs_mul, ← sq_sub_sq, abs_of_pos e,
    h,h', add_sub_add_comm, sq_sub_sq, sq_sub_sq]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le ..).trans (add_le_add u u')) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le ..).trans (add_le_add v v')) (abs_nonneg _)

open ZoomCalc.Cart (size high_size)
open ZoomCalc.BigZ (abs_apply_le_size size_vector_le)
variable [GenericTheory]

def spatial (x y : V4 K) : K := size (Hall.spatialPart (x-y))

omit [Grain] [AxK.Theory] in
theorem spatial_le (x y) : spatial x y ≤ size (x-y) :=
  size_vector_le (Cart.size_nonneg _) (fun i => abs_apply_le_size _ i.succ)

omit [Grain] in
theorem cyl_lip (x y) : |cylrad x-cylrad y| ≤ 2 * spatial x y := by
  rw [two_mul]
  exact (hyp_bound (AxK.cylrad_nonneg _) (AxK.cylrad_nonneg _)
    (AxK.cylrad_sq _) (AxK.cylrad_sq _)).trans
    (add_le_add (abs_apply_le_size (Hall.spatialPart (x-y)) 0)
      (abs_apply_le_size (Hall.spatialPart (x-y)) 1))

omit [Grain] in
theorem srad_lip (x y) : |srad x-srad y| ≤ 3 * spatial x y := by
  rw [show (3 : K) = 2 + 1 by brace, add_mul, one_mul]
  exact (hyp_bound (AxK.srad_nonneg _) (AxK.srad_nonneg _)
    (AxK.srad_sq' _) (AxK.srad_sq' _)).trans
    (add_le_add (cyl_lip _ _) (abs_apply_le_size (Hall.spatialPart (x-y)) 2))

omit [Grain] [AxK.Theory] in
theorem axial_lip (b x y) : |axial b x - axial b y| ≤ spatial x y := by
  rw [axial, axial, ← mul_sub, bit_mul, abs_neg, aim_abs]
  exact abs_apply_le_size (Hall.spatialPart (x-y)) 2

theorem sine_lip (x y) : |sine x-sine y| ≤ 5 * spatial x y / p := by
  unfold sine
  rw [← sub_div, abs_div, abs_of_pos p_pos]
  apply div_le_div_of_nonneg_right _ p_pos.le
  let a := max 2 (srad x)
  let d := max 2 (srad y)
  let u := cylrad y / d
  have da : 2 ≤ a := le_max_left ..
  have dd : 2 ≤ d := le_max_left ..
  have hu : |u| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (AxK.cylrad_nonneg _) (by brace [dd]))]
    exact (div_le_one (by brace [dd])).mpr ((AxK.cylrad_le y).trans (le_max_right ..))
  have f : |a-d| ≤ |srad x - srad y| := by
    unfold a d; rw [max_comm 2, max_comm 2]; exact abs_max_sub_max_le_abs ..
  have t : |cylrad y - a*u| ≤ 3 * spatial x y := by
    rw [← show d*u = cylrad y from mul_div_cancel₀ _ (by brace [dd]),
      ← sub_mul, abs_mul, abs_sub_comm d a]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans
      (f.trans (srad_lip x y))

  change |cylrad x/a - u| ≤ _
  rw [div_sub' (by brace [da]), abs_div, show (5 : K) = 2 + 3 by brace, add_mul]
  exact (div_le_self (abs_nonneg _) (by brace [da])).trans
    ((abs_sub_le _ _ _).trans (add_le_add (cyl_lip x y) t))

omit [AxK.Theory] [GenericTheory] in
theorem X_gap (h : Hall K) (x y) : |X h x - X h y| = |h.R x - h.R y| / ep := by
  rw [X, X, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos ep_pos]

/-- Variation for estimating depth in a different currency
than Cartesian lengths. We use this when tame in radial motion. -/
theorem haze (b) (hs : High 0 (x-y)) (hr : Blur (h.R x) (h.R y)) :
    Haze (stamp h b x) (stamp h b y) where
  X := by
    change High 0 (X h x - X h y)
    unfold X
    rw [← sub_div, sub_sub_sub_cancel_right]
    simpa only [sub_self] using High.div hr ep_exact.low
  axis := by
    change Blur (axial b x) (axial b y)
    rw [axial, axial, bit_mul, bit_mul]
    exact Blur.neg (Blur.aim (hs.apply 3) b)
  u := by
    have gi : High 0 (spatial x y) := high_size.mpr
      (high_pi_iff.mpr (fun i => hs.apply i.succ))
    have f : High 0 (5 * spatial x y / p) := by
      simpa only [sub_self, add_zero] using ((Price.ofNat 5).mul_high gi).div p_exact.low
    exact f.of_abs_le ((sine_lip x y).trans (le_abs_self _))

structure Soft (h : Hall K) (x y : V4 K) : Prop where
  X : |X h x - X h y| ≤ 1e-6
  sine : |sine x - sine y| ≤ 1e-6
  axis (b : Bool) : |axial b x - axial b y| ≤ 1e-6

theorem soft_of (hs : spatial x y ≤ p^3) (hr : |h.R x - h.R y| ≤ p^3) : Soft h x y where
  X := by
    rw [X_gap]
    brace [hr,ep_band] p_seed
  sine := (sine_lip ..).trans (by brace [hs] p_seed)
  axis b := (axial_lip ..).trans (by brace [hs] p_seed)

theorem soft (hs : High 0 (x-y)) (hr : Blur (h.R x) (h.R y)) : Soft h x y := by
  have t : Low 0 (p^3) := by simpa only [mul_zero] using p_exact.low.pow 3
  have a : 0 < p^3 := pow_pos p_pos _
  have f := (high_size.mpr hs).abs_lt t
  rw [abs_of_pos a] at f
  have g := High.abs_lt hr t
  rw [abs_of_pos a] at g
  exact soft_of ((spatial_le ..).trans ((le_abs_self _).trans f.le)) g.le

omit [AxK.Theory] [GenericTheory] in
theorem Soft.symm (g : Soft h x y) : Soft h y x :=
  ⟨by rw [abs_sub_comm]; exact g.X,
   by rw [abs_sub_comm]; exact g.sine,
   fun b => by rw [abs_sub_comm]; exact g.axis b⟩

omit [Grain] in
theorem Thin.radius (w : Thin h) (x y) : |h.R x - h.R y| ≤ 3 * size (x-y) / h.s := by
  rw [Hall.R, Hall.R, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos w.spin]
  apply div_le_div_of_nonneg_right _ w.spin.le
  exact (srad_lip ..).trans (mul_le_mul_of_nonneg_left (spatial_le ..) (by brace))

variable [Request] [Design] [Block]

/-- Budget for these variations. -/
structure Draft (h : Hall K) : Prop extends Thin h where
  long : h.d ^ Block.s 255 ≤ p^3
  short : 3 * h.d ^ Block.s 650 / h.s ≤ p^3

theorem Draft.soft (w : Draft h) {q : Zinc.Query} {z}
    (hz : z ∈ Zinc.nudge h q) : Soft h z.2 q.x.2 := by
  rcases hz with rfl|⟨_,d⟩|⟨_,a,c⟩
  · exact Green.soft (by rw [sub_self]; exact .zero) (.refl _)
  · have f : 3 * size (z.2 - q.x.2) / h.s ≤ p^3 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left d (by brace)) w.spin.le).trans
        w.short
    refine soft_of ((spatial_le ..).trans ?_) ((w.radius ..).trans f)
    have a := (div_le_iff₀ w.spin).mp f
    refine (le_of_mul_le_mul_left ?_ (show (0 : K) < 3 by brace))
    apply a.trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by brace [w.small]) (pow_nonneg p_pos.le _)
  · exact soft_of (a.trans w.long) (c.trans w.long)

end

/-! ## The two currencies -/

open Ultra ZoomCalc Stage Silo
open Zinc (ep p gamma)
open Calendar (Tag Stamp)

section

def pick {A : Type} (a : Swatch A) (i : Bool) : A :=
  if i then a.narrow else a.pole

variable [Request] [Design] [Forecast] [Block] [Grain]

def payRaw (p : Print) : Rate ℝ :=
  ⟨Grain.ep, p.hall.d ^ s 272, pick p.year.width⟩

variable [Zoom]

def pay (h : Hall K) (a : Almanac K) : Rate K :=
  ⟨ep, gamma h, pick a.width⟩

def rate (b : Brochure) : Rate K :=
  pay b.hall b.slip.toAlmanac

theorem pay_link {p : Hy Print} {h : Hall K} {a : Almanac K}
    (lh : h.Link p.hall) (la : a.Link p.year) : (pay h a).Link (payRaw p) where
  ep := .real _
  gamma := lh.d.pow _
  E i := by
    cases i
    · exact la.width.pole
    · exact la.width.narrow

/-- Restrained environment, in its own scale.
`d` may have **zero** price (so we don't use prices for
all these bounds). -/
structure Small (h : Hall K) (dw : ℝ) : Prop where
  coins : h.Coins dw
  tiny : h.d ≤ p^30 / 1000
  spin : h.s ∈ Set.Icc (h.d ^ s 410) h.d
  open_zone {x} : |X h x| ≤ 1 → 2 * h.d ^ s 603 < h.level x ∧ h.off x ≤ -1

structure Weight (b : Brochure) (dw : ℝ) : Prop where
  small : Small b.hall dw
  tailored : b.slip.Tailored
  patterns : b.slip.Patterns dw
  link : (rate b).Link (payRaw b.print)

structure Stack (c : Coupon) : Prop where
  day (d) : Weight (c.day d) c.dw
  hall (d) : (c.day d).hall = c.y.hall
  solo : c.pair = false → c.z = c.y
  fees : c.pair → c.y.slip.Interlace c.z.slip

variable {dw : ℝ}

namespace Small
omit [Forecast]
variable {h : Hall K} (g : Small h dw)
include g

theorem pos : 0 < h.d := g.coins.d.pos

theorem minuscule : h.d ≤ 1e-100 :=
  g.tiny.trans (by brace p_seed)

theorem one : h.d ≤ 1 :=
  g.minuscule.trans (by brace)

theorem thin : Thin h := ⟨g.coins.s.pos, g.spin.2.trans (g.minuscule.trans (by brace))⟩

theorem pow_le {k : ℕ} (hk : 1 ≤ k) : h.d ^ k ≤ h.d := by
  simpa only [pow_one] using pow_le_pow_of_le_one g.pos.le g.one hk

theorem ep_margin {k : ℕ} (hk : 1 ≤ k) : h.d ^ k ≤ ep / 10^10 :=
  (g.pow_le hk).trans (g.tiny.trans (by brace [ep_band] p_seed))

theorem gamma_stamp : Stamp (dw * s 272) (gamma h) := g.coins.d.pow _

theorem level {x} (hx : |X h x| ≤ 1) {k : ℕ} (hk : s 603 ≤ k) :
    2 * h.d ^ k < h.level x :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one g.pos.le g.one hk) (by brace)).trans_lt
    (g.open_zone hx).1

theorem far {x} (hx : |X h x| ≤ 1) : Zinc.far h x :=
  (le_mul_of_one_le_left (pow_nonneg g.pos.le _) (by brace)).trans
    (g.level hx (by price [])).le

theorem draft : Draft h where
  toThin := g.thin
  long := (g.pow_le (k := s 255) (by price [])).trans (g.tiny.trans (by brace p_seed))
  short := by
    rw [div_le_iff₀ g.coins.s.pos]
    calc
      _ ≤ 3 * h.d ^ (1 + s 410) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one g.pos.le g.one (by price [])) (by brace)
      _ = 3 * h.d * h.d ^ s 410 := by rw [pow_add, pow_one, mul_assoc]
      _ ≤ p^3 * h.s := mul_le_mul (by brace [g.tiny,g.pos] p_seed) g.spin.1
        (pow_nonneg g.pos.le _) (pow_nonneg p_pos.le _)

end Small

namespace Weight

variable {b : Brochure} (g : Weight b dw)
include g

theorem stamp (i) : Stamp (pick b.slip.fee i) ((rate b).E i) := by
  cases i
  · exact g.tailored.stamps.pole
  · exact g.tailored.stamps.narrow

theorem narrow_pole : b.slip.fee.narrow < b.slip.fee.pole :=
  (Calendar.margin_mul g.tailored.narrow_pos).trans g.tailored.narrow_pole

theorem fee_le (i) : pick b.slip.fee i ≤ b.slip.fee.pole := by
  cases i
  · exact le_rfl
  · exact g.narrow_pole.le

theorem fees (i) : dw * s 272 < pick b.slip.fee i := by
  have n : dw * s 272 < b.slip.fee.narrow :=
    g.patterns.past_lb.trans (by
      have h : b.slip.fee.past < b.slip.fee.wide := by
        linarith only [g.tailored.past_pos,g.tailored.past_wide]
      exact h.trans ((Calendar.margin_mul g.tailored.wide_pos).trans g.tailored.wide_narrow))
  cases i
  · exact n.trans g.narrow_pole
  · exact n

theorem bounds : (rate b).Bounds where
  pos i := (g.stamp i).pos
  low i := by
    have t : Stamp 0 (1000 : K) := Tag.of_exact
      (by simpa only [map_ofNat] using ExactPrice.real (by norm_num : (1000:ℝ) ≠ 0)) (by brace)
    exact ((g.stamp i).lt (g.small.gamma_stamp.div t)
      (by simpa only [sub_zero] using g.fees i)).le
  small := (g.small.ep_margin (k := s 272) (by price [])).trans
    (div_le_div_of_nonneg_left ep_pos.le (by brace) (by brace))

/-- A little-oh movement measured at even the lower-arm width
will pay on either arm, either valuation. -/
theorem quiet {z z' : K} (h : High b.slip.fee.pole (z-z')) :
    (rate b).quiet z z' := by
  intro w i
  have t : Low b.slip.fee.pole ((rate b).wage w i) := by
    unfold Rate.wage; split
    · exact g.small.gamma_stamp.low.mono (g.fees false).le
    · exact (g.stamp i).low.mono (g.fee_le i)
  simpa only [zero_add,sub_self] using! (ep_exact.price.mul_high h).div t

end Weight

namespace Stack
variable {m : Coupon} (g : Stack m)
include g

theorem y : Weight m.y m.dw := g.day false
theorem z : Weight m.z m.dw := g.day true

theorem gamma_eq (d) : (rate (m.day d)).gamma = gamma m.y.hall :=
  congrArg gamma (g.hall d)

theorem narrow (hp : m.pair) : m.y.slip.fee.narrow < m.z.slip.fee.narrow := by
  linarith only [(g.fees hp).narrow, g.y.tailored.narrow_pos]

theorem pole_after (hp : m.pair) : m.z.slip.fee.pole = m.y.slip.x * c 84 := by
  rw [g.z.tailored.pole_after (g.fees hp).age_ne_zero, (g.fees hp).old]

end Stack

namespace Weight
variable {b : Brochure} (g : Weight b dw)
include g

theorem pole_bound : b.slip.fee.pole < b.slip.x * c 84 := by
  eprice [g.tailored.pole_upper,g.tailored.old_mul,g.tailored.old_pos]

end Weight

namespace Stack
variable {m : Coupon} (g : Stack m)
include g

theorem pole (hp : m.pair) : m.y.slip.fee.pole < m.z.slip.fee.pole :=
  (g.pole_after hp).symm ▸ g.y.pole_bound

theorem shrink (hp : m.pair) (i) : High 0 ((rate m.z).E i / (rate m.y).E i) := by
  have t : pick m.y.slip.fee i < pick m.z.slip.fee i := by
    cases i
    · exact g.pole hp
    · exact g.narrow hp
  exact ((g.z.stamp i).div (g.y.stamp i)).price.high (sub_pos.mpr t)

/-- Bound at the pole even one year later. -/
theorem pole_bound (d) : (m.day d).slip.fee.pole ≤ m.y.slip.x * c 84 := by
  cases d
  · exact g.y.pole_bound.le
  cases hp : m.pair
  · rw [Coupon.day, ite_eq_left rfl, g.solo hp]
    exact g.y.pole_bound.le
  · exact (g.pole_after hp).le

end Stack

/-! ## Small motions

Here and henceforth, viewer motion is measured in the same
currency as the spacetime variables.
-/

open Room (Pin)
open AxK (srad)

/-- High-priced motion in the cap coordinates: controlled in
Cartesian coordinates *and* in the rescaled radius. -/
structure HighCap (h : Hall K) (t : ℝ) (x y : Pin) : Prop where
  pin : High t (x-y)
  radial : High t (h.R x.2 - h.R y.2)

def surface (dw : ℝ) : ℝ :=
  dw * (s 400 - (s 300 : ℝ) / 2)

namespace HighCap
omit [Forecast]
variable {h : Hall K} {x y : Pin} {t : ℝ}

omit [Request] [Design] [Block] [Grain] in
theorem mono (a : HighCap h t x y) {u : ℝ} (le : u ≤ t) :
    HighCap h u x y :=
  ⟨a.pin.mono le, a.radial.mono le⟩

omit [Request] [Design] [Block] [Grain] in
theorem symm (a : HighCap h t x y) : HighCap h t y x :=
  ⟨a.pin.sub_symm, a.radial.sub_symm⟩

variable [AxK.Theory]

theorem of_pin (g : Small h dw) {u} (a : Price u (x-y))
    (ht : t < u) (hs : t + surface dw < u) : HighCap h t x y where
  pin := a.high ht
  radial := by
    unfold Hall.R
    rw [← sub_div, sub_sub_sub_cancel_right]
    exact ((AxK.price_srad_sub a.snd).div g.coins.s.low).high (lt_sub_iff_add_lt.mpr hs)

variable [GenericTheory]

omit [Request] [Design] [Block] in
theorem soft (a : HighCap h 0 x y) : Soft h x.2 y.2 :=
  Green.soft a.pin.snd a.radial

omit [Request] [Design] [Block] in
theorem haze (a : HighCap h 0 x y) (b) : Haze (stamp h b x.2) (stamp h b y.2) :=
  Green.haze b a.pin.snd a.radial

end HighCap

/-- Standard movement fee here: enough to pay for motion
even at either arm's retreat width. Generous also in year
comparisons: this fee in one year suffices for even the
next year's pole width. -/
def wage (b : Brochure) : ℝ := b.slip.x * c 92

namespace Weight
variable {b : Brochure} (g : Weight b dw)
include g

theorem dw_cases : dw = 0 ∨ dw = 1 :=
  g.patterns.d_cases.imp And.left And.left

theorem surface_lt : surface dw < b.slip.x := by
  have a : surface dw ≤ dw * s 790 := by
    unfold surface
    rcases g.dw_cases with rfl|rfl <;> price []
  have h := g.patterns.x_base
  have t : b.slip.x / b.slip.page.v 245 < b.slip.x := by
    eprice [b.slip.pos]
  exact a.trans_lt (h.trans t)

theorem highCap [AxK.Theory] {x y : Pin} (hp : Price (wage b) (x-y)) :
    HighCap b.hall (b.slip.x * c 84) x y := by
  apply HighCap.of_pin g.small hp <;> unfold wage
  · eprice [b.slip.pos]
  · eprice [b.slip.pos,g.surface_lt]

theorem high_pole [AxK.Theory] {x y : Pin} (hp : Price (wage b) (x-y)) :
    HighCap b.hall b.slip.fee.pole x y :=
  (g.highCap hp).mono g.pole_bound.le

theorem epoch {z} (h : Price (b.slip.x * b.slip.page.v 210) (z : K)) :
    High b.slip.fee.pole z :=
  h.high (g.pole_bound.trans (by eprice [b.slip.pos]))

end Weight

theorem Stack.high_pole {m : Coupon} (g : Stack m)
    [AxK.Theory] {x y : Pin} (hp : Price (wage m.y) (x-y)) (d) :
    HighCap (m.day d).hall (m.day d).slip.fee.pole x y := by
  rw [g.hall]
  exact (g.y.highCap hp).mono (g.pole_bound d)

end

/-! ## Environment -/

variable [Request] [Design] [Forecast] [Block] [Grain] [Margin] [ExtraSmall]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [Geod.RoundTheory] [Rider] [Province.Trust]

variable [AlmanacTables] [Zoom] [Desk] [Calendar]

variable {p' : Province}

theorem small (hp : p'.OK) : Small p'.hall Calendar.dw where
  coins := hp.conditions.coins
  tiny := by
    have ht := K.real_strictMono.monotone ExtraSmall.tiny
    rw [map_div₀, map_pow, map_ofNat] at ht
    exact hp.margin.trans ht
  spin := by
    have e := hp.depot
    rw [e.s_eq, ← e.pow_d, e.d_eq, ← season.one]
    constructor
    · exact season.anti (by price [])
    · exact season.anti (by price [])
  open_zone {x} hx := by
    have f : ¬ |p'.hall.R x - 0.005| ≤ 1e-14 := not_le_of_gt (by brace [R_mem hx])
    constructor
    · exact lt_of_not_ge fun h => f (hp.depot.main_tiny' h).1
    · exact (lt_of_not_ge (fun h => f (hp.depot.satellite_tiny h).1)).le

variable [Cash]

theorem weight (hp : p'.OK) {a : Stagebill} (ha : a.OK p') : Weight a.b Calendar.dw where
  small := ha.hall.symm ▸ small hp
  tailored := (Cash.audit hp ha).capital.tailored
  patterns := (Cash.audit hp ha).capital.patterns
  link := pay_link ha.edition.link ha.edition.date

theorem stack (hp : p'.OK) {e : Ensemble} (he : e.OK p') : Stack e.coupon where
  day d := by
    cases d
    · exact weight hp he.y
    · exact weight hp he.z
  hall d := by
    cases d
    · rfl
    · exact he.z.hall.trans he.y.hall.symm
  solo h := congrArg Stagebill.b (he.solo (by simp [show e.pair = false from h])).symm
  fees h := (Cash.move hp he h).interlace

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Green
