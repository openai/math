import OAI.Geometry.Manifold.CircleReparametrization
import OAI.Geometry.Manifold.Collars.EndCompression

/-!
Periodic time coordinates describe a mapping torus and the cylinder charts near the ends of its
page.
-/

/-! ## Covering a mapping torus -/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

variable {n : ℕ}

structure Suspension (P : OrientedManifold n) (M : OrientedManifold (n+1)) where
  deck : OrientedEmbedding P P
  deckSurjective : Surjective deck.f
  view : P.X × ℝ → M.X
  onto : Surjective view
  positive : Orientation.PreservesOrientation (Orientation.rightFirst P.orientation Orientation.realOrientation) M.orientation view
  compresses {x y} : |x.2 - y.2| < 1 → view x = view y → x = y
  shift (p t) : view (deck.f p, t+1) = view (p, t)

namespace Suspension
open Crossing

variable {P : OrientedManifold n} {M : OrientedManifold (n+1)}
variable (s : Suspension P M)

def Times (y : M.X) : Set ℝ := {t | ∃ x, s.view (x,t) = y}

lemma times_add_one (y t) : t+1 ∈ s.Times y ↔ t ∈ s.Times y := by
  constructor
  · rintro ⟨x, e⟩
    obtain ⟨x, rfl⟩ := s.deckSurjective x
    exact ⟨x, (s.shift ..).symm.trans e⟩
  · rintro ⟨x, e⟩
    exact ⟨_, (s.shift ..).trans e⟩

lemma offset (y) (t : ℝ) (z : ℤ) :
    t+z ∈ s.Times y ↔ t ∈ s.Times y := by
  induction z using Int.induction_on with
  | zero => simp
  | succ _ h =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, s.times_add_one, h]
  | pred n h =>
    rw [← h, ← s.times_add_one y (t+_), Int.cast_sub, Int.cast_one]
    ring_nf

lemma sweep (y : M.X) (a : ℝ) :
    ∃ t ∈ Ico a (a+1), t ∈ s.Times y := by
  obtain ⟨⟨x, t⟩, rfl⟩ := s.onto y
  exact ⟨t+⌈a-t⌉, ⟨by linarith [Int.le_ceil (a-t)],
    by linarith [Int.ceil_lt_add_one (a-t)]⟩, (s.offset ..).mpr ⟨_,rfl⟩⟩

def arc (A : Set ℝ) : Set M.X := {y | ∃ t ∈ A, t ∈ s.Times y}

lemma open_arc {A} (h : IsOpen A) : IsOpen (s.arc A) := by
  have e : s.arc A = s.view '' (Prod.snd ⁻¹' A) := by
    ext y
    exact ⟨fun ⟨t, ht, x, r⟩ => ⟨_, ht, r⟩, fun ⟨p, hp, r⟩ => ⟨_, hp, _, r⟩⟩
  rw [e]
  exact s.positive.regular.isOpenMap _ (h.preimage continuous_snd)

lemma gap (a b) :
    s.arc (Ioo b (a+1)) = (s.arc (Icc a b))ᶜ := by
  ext y
  constructor
  · rintro ⟨t, ht, x, e⟩ ⟨u, hu, z, k⟩
    have lt : u < t := hu.2.trans_lt ht.1
    have d : |t-u| < 1 := by rw [abs_lt]; constructor <;> linarith [hu.1,ht.2]
    exact lt.ne' (congrArg Prod.snd (s.compresses d (e.trans k.symm)))
  intro hy
  obtain ⟨t, ht, k⟩ := s.sweep y a
  have ht' : b < t :=
    lt_of_not_ge fun c => hy ⟨t, ⟨ht.1, c⟩, k⟩
  exact ⟨t, ⟨ht', ht.2⟩, k⟩

lemma closed_arc (a b) : IsClosed (s.arc (Icc a b)) := by
  rw [← isOpen_compl_iff, ← s.gap]
  exact s.open_arc isOpen_Ioo

def window (c : ℝ) : OrientedEmbedding (slab P) M where
  f p := s.view (p.1, 3*p.2.val/8 + c)
  inj := by
    rintro ⟨x, t⟩ ⟨y, u⟩ e
    have d : |3*t.val/8+c - (3*u.val/8+c)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [t.prop.1, t.prop.2, u.prop.1, u.prop.2]
    have k := Prod.mk.inj (s.compresses d e)
    exact Prod.ext k.1 (Subtype.ext (by linarith [k.2]))
  preservesOrientation := by
    rw [show (slab P).orientation = Orientation.rightFirst P.orientation
        Orientation.bandOrientation from Orientation.withBand_eq _]
    have a :
        Orientation.PreservesOrientation Orientation.realOrientation Orientation.realOrientation
          (fun t => 3*t/8 + c) :=
      Orientation.positive_real (by fun_prop) (by intro t; norm_num)
    exact ((Orientation.PreservesOrientation.identity _).prod
        (Orientation.positive_band_val.comp a)).comp s.positive

lemma range_window (c) :
    range (s.window c).f = s.arc (Ioo (c-3/8) (c+3/8)) := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, rfl⟩
    exact ⟨3*t.val/8+c, by constructor <;> linarith [t.prop.1, t.prop.2], x, rfl⟩
  rintro ⟨t, ht, x, e⟩
  refine ⟨(x, ⟨8*(t-c)/3, by constructor <;> linarith [ht.1, ht.2]⟩), ?_⟩
  change s.view (x, 3*(8*(t-c)/3)/8+c) = _
  rwa [show 3*(8*(t-c)/3)/8+c = t by ring]

lemma strip (c : ℝ) {d : ℝ} (hd : d < 1) :
    (s.window c).f '' {p | |p.2.val| ≤ d} =
      s.arc (Icc (c-3*d/8) (c+3*d/8)) := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, h, rfl⟩
    obtain ⟨a,b⟩ := abs_le.mp (show |t.val| ≤ d from h)
    exact ⟨3*t.val/8+c, by constructor <;> linarith, x, rfl⟩
  rintro ⟨t, ht, x, e⟩
  refine ⟨(x, ⟨8*(t-c)/3, by constructor <;> linarith [ht.1, ht.2]⟩),
    show |8*(t-c)/3| ≤ d by rw [abs_le]; constructor <;> linarith [ht.1,ht.2], ?_⟩
  change s.view (x, 3*(8*(t-c)/3)/8+c) = _
  rwa [show 3*(8*(t-c)/3)/8+c = t by ring]

lemma proper (c : ℝ) {d : ℝ} (hd : d < 1) :
    IsClosed ((s.window c).f '' {p | |p.2.val| ≤ d}) := by
  rw [s.strip _ hd]
  exact s.closed_arc ..

def um := s.window 0

def zm := s.window (1/2)

lemma strip_gap :
    range s.zm.f = (s.um.f '' {p | |p.2.val| ≤ 1/3})ᶜ := by
  rw [zm, s.range_window, um, s.strip _ (by norm_num), ← s.gap]
  norm_num

lemma meet (p) :
    s.um.f p ∈ range s.zm.f ↔ p ∈ range (xu P).f := by
  rw [s.strip_gap, mem_compl_iff, s.um.inj.mem_set_image, xu_iff, mem_ofPred_eq, not_le]

lemma meet_a (p) :
    s.um.f ((west P).f p) = s.zm.f ((east s.deck).f p) := by
  change s.view (p.1, 3*((p.2.val-2)/3)/8+0) =
    s.view (s.deck.f p.1, 3*((p.2.val+2)/3)/8 + 1/2)
  rw [show 3*((p.2.val+2)/3)/8 + 1/2 = 3*((p.2.val-2)/3)/8+0 + 1 by ring, s.shift]

lemma meet_b (p) :
    s.um.f ((east (OrientedEmbedding.refl P)).f p) = s.zm.f ((west P).f p) := by
  change s.view (p.1, 3*((p.2.val+2)/3)/8+0) =
    s.view (p.1, 3*((p.2.val-2)/3)/8 + 1/2)
  ring_nf

lemma overlap : Overlap (xu P) (xz s.deck) s.um s.zm where
  low := low P
  high := high s.deck s.deckSurjective
  cover := by
    rw [s.strip_gap]
    exact eq_univ_of_forall fun y => or_iff_not_imp_right.mpr
      (fun h => image_subset_range _ _ (not_not.mp h))
  intersection := by
    rintro _ ⟨⟨p, rfl⟩, h⟩
    obtain ⟨y, rfl⟩ := (s.meet p).mp h
    exact ⟨y, rfl⟩
  comm := by
    refine OrientedEmbedding.ext_fun (funext fun y => ?_)
    change s.um.f ((xu P).f y) = s.zm.f ((xz s.deck).f y)
    rcases cases_pair y with ⟨p,rfl⟩ | ⟨p,rfl⟩
    · rw [ua, za, s.meet_a]
    · rw [ub, zb, s.meet_b]

def cylinderCover : CylinderCover P M where
  X := pair P
  xu := xu P
  xz := xz s.deck
  um := s.um
  zm := s.zm
  comm := s.overlap.comm
  cutSquare := s.overlap.cutSquare
  ax := ax P
  bx := bx P
  cover := cover P
  disj := disj P
  monodromy := s.deck
  deckSurjective := s.deckSurjective
  uthirds := uthirds P
  zthirds := zthirds s.deck

/-- Postcompose by a diffeomorphism. -/
def post {N : OrientedManifold (n+1)} (j : OrientedEmbedding M N) (onto : Surjective j.f) :
    Suspension P N where
  deck := s.deck
  deckSurjective := s.deckSurjective
  view := j.f ∘ s.view
  onto := onto.comp s.onto
  positive := s.positive.comp j.preservesOrientation
  compresses h k := s.compresses h (j.inj k)
  shift p t := congrArg j.f (s.shift p t)

open Surface
open Skein.FramedCurve (spin spin_positive)

abbrev cylinder (Y : OrientedManifold 2) : OrientedManifold 3 where
  toOpenManifold := smoothCircle.prod Y.toOpenManifold
  orientation := Orientation.rightFirst Orientation.circleOrientation Y.orientation
  hausdorff := inferInstanceAs (T2Space (Circle × Y.X))
  secondCountable := inferInstanceAs (SecondCountableTopology (Circle × Y.X))

lemma spin_inj_of_sub_lt_one {t u : ℝ} (h : |t-u| < 1) (e : spin t = spin u) : t = u := by
  rw [abs_lt] at h
  by_contra k
  rcases lt_or_gt_of_ne k with a|a
  · exact PlanarIsotopy.spin_ne a (by linarith) e
  exact PlanarIsotopy.spin_ne a (by linarith) e.symm

def circle (Y : OrientedManifold 2) : Suspension Y (cylinder Y) where
  deck := OrientedEmbedding.refl _
  deckSurjective := surjective_id
  view p := (spin p.2, p.1)
  onto := by
    rintro ⟨t, p⟩
    obtain ⟨u, rfl⟩ := PlanarIsotopy.spin_surj t
    exact ⟨(p, u), rfl⟩
  positive := by
    let u := Orientation.rightFirst Orientation.realOrientation Y.orientation
    have k :
        Orientation.PreservesOrientation (Orientation.rightFirst Y.orientation
            Orientation.realOrientation) u Prod.swap := by
      simpa [u] using! Orientation.positive_swap Y.orientation Orientation.realOrientation
    exact k.comp (spin_positive.prod (.identity Y.orientation))
  compresses h e := Prod.ext (Prod.mk.inj e).2 (spin_inj_of_sub_lt_one h (Prod.mk.inj e).1)
  shift p t := Prod.ext (by simpa using PlanarIsotopy.spin_z t 1) rfl

end Suspension

end

end OAI.Geometry.Manifold.Collars.InteriorCuts

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

open Crossing

namespace Suspension
variable {n : ℕ} {P : OrientedManifold n} {M : OrientedManifold (n+1)} {A : Type}
  (s : Suspension P M)

/-- Descend a function invariant under simultaneous shift. -/
def desc (f : P.X × ℝ → A) (y : M.X) : A :=
  f (s.onto y).choose

private lemma normalize
    (f : P.X × ℝ → A)
    (g : ∀ p t, f (s.deck.f p, t+1) = f (p, t))
    (x : P.X × ℝ) (z : ℤ) :
    ∃ p, s.view (p, x.2+z) = s.view x ∧ f (p, x.2+z) = f x := by
  induction z using Int.induction_on with
  | zero => exact ⟨x.1,by simp,by simp⟩
  | succ _ h =>
    obtain ⟨p, e, d⟩ := h
    rw [Int.cast_add, Int.cast_one, ← add_assoc]
    exact ⟨_, (s.shift ..).trans e, (g ..).trans d⟩
  | pred _ h =>
    obtain ⟨p, e, d⟩ := h
    obtain ⟨p, rfl⟩ := s.deckSurjective p
    rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc]
    exact ⟨p,by rw [← s.shift, sub_add_cancel,e],
      by rw [← g,sub_add_cancel,d]⟩

lemma at_view (f : P.X × ℝ → A)
    (g : ∀ p t, f (s.deck.f p, t+1) = f (p, t))
    (x) : s.desc f (s.view x) = f x := by
  let y := (s.onto (s.view x)).choose
  obtain ⟨p, e, d⟩ := s.normalize f g y ⌈x.2-y.2⌉
  have k : |y.2+⌈x.2-y.2⌉-x.2| < 1 := by
    rw [abs_lt]
    constructor
    · linarith [Int.le_ceil (x.2-y.2)]
    · linarith [Int.ceil_lt_add_one (x.2-y.2)]
  exact d.symm.trans (congrArg f (s.compresses k
    (e.trans (s.onto _).choose_spec)))

variable (p : Isotopy P.toOpenManifold) (g : ∀ t x, s.deck.f (p.f t x) = p.f t (s.deck.f x))

private def onM (t : ℝ) :=
  s.desc (fun x => s.view (p.f t x.1, x.2))

include g
private lemma onM_view (t x) :
    s.onM p t (s.view x) = s.view (p.f t x.1, x.2) :=
  s.at_view _ (by intro z w; dsimp; rw [← g, s.shift]) x

private lemma injective (t) : Injective (s.onM p t) := by
  intro x y e
  obtain ⟨x, rfl⟩ := s.onto x
  obtain ⟨u, h, a, rfl⟩ := s.sweep y x.2
  rw [s.onM_view _ g, s.onM_view _ g] at e
  have d : |x.2-u| < 1 := by
    rw [abs_lt]; constructor <;> linarith [h.1, h.2]
  have k := Prod.mk.inj (s.compresses (by exact d) e)
  exact congrArg _ (Prod.ext (p.inj _ k.1) k.2)

def motion : Isotopy M.toOpenManifold where
  f := s.onM p
  start := by
    funext x
    obtain ⟨x, rfl⟩ := s.onto x
    rw [s.onM_view _ g, p.start]; rfl
  inj := s.injective p g
  regular := by
    rintro ⟨t, y⟩
    obtain ⟨x, rfl⟩ := s.onto y
    exact (p.prod (Isotopy.constant _)).at_chart s.positive.regular _
      (s.onM_view p g) t x

lemma motion_view (t x) :
    (s.motion p g).f t (s.view x) = s.view (p.f t x.1, x.2) :=
  s.onM_view _ g ..

end Suspension

open ExoticSphere.Pages.PlanarCurves ThreeEnds TopologicalSpace

variable {n : ℕ}

/-- Page suspension with radial collars. -/
structure PageSuspension (T : ThreeEnds n) (M : OrientedManifold 3) extends Suspension
    (page n) M where
  radial : T.PreservesEnds deck

namespace PageSuspension
variable {T : ThreeEnds n} {M : OrientedManifold 3} (c : PageSuspension T M)

def depth : M.X → ℝ :=
  c.toSuspension.desc (fun p => min (T.minDepth p.1) 4)

lemma depth_view (x) :
    c.depth (c.view x) = min (T.minDepth x.1) 4 :=
  c.toSuspension.at_view _ (fun p _ => c.radial.shallow p) x

lemma continuous_depth : Continuous c.depth := by
  have q := c.positive.regular.isOpenMap.isQuotientMap
    c.positive.regular.contMDiff.continuous c.onto
  apply q.continuous_iff.mpr
  rw [show c.depth ∘ c.view = _ from funext c.depth_view]
  exact (T.minDepth_continuous.comp continuous_fst).min continuous_const

lemma depth_u (y) :
    c.depth (c.um.f y) = min (T.minDepth y.1) 4 :=
  c.depth_view _

lemma depth_z (y) :
    c.depth (c.zm.f y) = min (T.minDepth y.1) 4 :=
  c.depth_view _

def endNeighborhood : Opens M.X :=
  ⟨range c.zm.f ∪ {y | c.depth y < 2},
    c.zm.embedding.isOpen_range.union (isOpen_lt c.continuous_depth continuous_const)⟩

abbrev V := openPart M c.endNeighborhood

abbrev vm := openInclusion M c.endNeighborhood

lemma inV (y) :
    y ∈ range c.vm.f ↔ y ∈ range c.zm.f ∨ c.depth y < 2 := by
  erw [Subtype.range_val]; rfl

def zv : OrientedEmbedding (pageCylinder n) c.V :=
  pull c.zm c.vm (fun y => (c.inV _).mpr (.inl (mem_range_self y)))

lemma zv_vm : c.zv.comp c.vm = c.zm :=
  pull_then ..

lemma zv_val (y) : (c.zv.f y).val = c.zm.f y :=
  congrArg (fun j => j.f y) c.zv_vm

lemma zv_range (y) : y ∈ range c.zv.f ↔ y.val ∈ range c.zm.f := by
  rw [← c.zv_vm]
  change _ ↔ c.vm.f y ∈ range (c.vm.f ∘ _)
  rw [range_comp, c.vm.inj.mem_set_image]

lemma high (y : c.V.X) (k : 2 ≤ c.depth y.val) :
    y ∈ range c.zv.f :=
  (c.zv_range y).mpr (((c.inV y.val).mp ⟨y, rfl⟩).resolve_right (not_lt.mpr k))

lemma deep : T.ClosedDeepInclusion c.zv := by
  have e : c.zv.f '' {p | 2 ≤ T.minDepth p.1} =
      {y | 2 ≤ c.depth y.val} := by
    ext y
    rw [mem_ofPred_eq]
    constructor
    · rintro ⟨p, h, rfl⟩
      rw [c.zv_val, c.depth_z]
      exact le_min h (by norm_num)
    intro h
    obtain ⟨p, rfl⟩ := c.high y h
    rw [c.zv_val, c.depth_z] at h
    exact ⟨p, h.trans (min_le_left ..), rfl⟩
  unfold ThreeEnds.ClosedDeepInclusion
  rw [e]
  exact isClosed_le continuous_const
    (c.continuous_depth.comp continuous_subtype_val)

abbrev W := c.deep.attachmentInterior

lemma openEnds_iff (p) :
    c.um.f p ∈ range c.vm.f ↔ p ∈ range T.into.f := by
  rw [c.inV, c.meet, xu_iff, c.depth_u, min_lt_iff]
  erw [Subtype.range_val]
  exact or_congr_right' (fun _ => or_iff_left (by norm_num))

def rv : OrientedEmbedding T.openEnds c.V :=
  pull (T.into.comp c.um) c.vm
    (fun y => (c.openEnds_iff _).mpr (mem_range_self y))

lemma rv_vm : c.rv.comp c.vm = T.into.comp c.um :=
  pull_then ..

lemma rv_val (y) : (c.rv.f y).val = c.um.f y.val :=
  congrArg (fun j => j.f y) c.rv_vm

lemma rv_range (y) : y ∈ range c.rv.f ↔ y.val ∈ range c.um.f := by
  constructor
  · rintro ⟨x, rfl⟩; rw [c.rv_val]; exact mem_range_self _
  rintro ⟨x, e⟩
  obtain ⟨p, rfl⟩ := (c.openEnds_iff x).mp ⟨y, e.symm⟩
  exact ⟨p, Subtype.ext ((c.rv_val p).trans e)⟩

lemma inner_meet (p : T.openEnds.X) :
    c.rv.f p ∈ range c.zv.f ↔ p ∈ range T.cross.f := by
  rw [c.zv_range, c.rv_val, c.meet, xu_iff, T.cross_iff]

lemma cover (y : c.V.X) : y ∈ range c.rv.f ∨ y ∈ range c.zv.f := by
  rw [c.rv_range, c.zv_range, ← mem_union, c.overlap.cover]
  trivial

lemma square :
    T.cross.comp c.rv = (xz c.deck).comp c.zv := by
  refine OrientedEmbedding.ext_fun (funext fun y => Subtype.ext ?_)
  change (c.rv.f (T.cross.f y)).val = (c.zv.f ((xz c.deck).f y)).val
  rw [c.rv_val, c.zv_val]
  change c.um.f ((T.cross.comp T.into).f y) = _
  rw [T.cross_into]
  exact congrArg (fun j => j.f y) c.overlap.comm

private lemma av (y) :
    c.rv.f (T.a.f ((sweep T.inset).f y)) =
      c.deep.east.f ((xz c.deck).f ((ax _).f y)) := by
  apply Subtype.ext
  change _ = (c.zv.f ((sweep T.inset).f _)).val
  rw [c.rv_val, c.zv_val, T.a_val, c.meet_a, za]
  exact congrArg _ (Prod.ext (c.radial.commute DepthProfile.thick 1 y.1) rfl)

private lemma bv (y) :
    c.rv.f (T.b.f ((sweep T.inset).f y)) =
      c.deep.east.f ((xz c.deck).f ((bx _).f y)) := by
  apply Subtype.ext
  change _ = (c.zv.f ((sweep T.inset).f _)).val
  rw [c.rv_val, c.zv_val, T.b_val, c.meet_b, zb]
  rfl

def gluingOfCompression (k : ComplementCompression T.cross c.rv c.zv) :
    CylinderGluing T.splitCylinder M where
  X := pair (page n)
  V := c.V
  xr := T.cross
  xz := xz c.deck
  rv := c.rv
  zv := c.zv
  um := c.um
  vm := c.vm
  upper_comm := c.square
  lower_comm := c.rv_vm
  cutSquare := by
    change CutSquare (T.cross.comp T.into) _ _ _
    rw [T.cross_into, c.zv_vm]
    exact c.overlap.cutSquare
  complementCompression := k
  ax := ax _
  bx := bx _
  cover := Crossing.cover _
  disj := disj _
  left_comm := rfl
  right_comm := rfl
  monodromy := c.deck
  deckSurjective := c.deckSurjective
  thirds := zthirds _
  W := c.W
  separatingCut := c.deep.separatingCut
  openCollar := rfl
  leftInset_comm := OrientedEmbedding.ext_fun (funext c.av)
  rightInset_comm := OrientedEmbedding.ext_fun (funext c.bv)

end PageSuspension

end

end OAI.Geometry.Manifold.Collars.InteriorCuts
