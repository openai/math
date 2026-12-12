import OAI.Geometry.ExoticSphere.Diagram.RegionEmbedding
import OAI.Geometry.Skein.FramedCurve.ProductHeight

/-!
Planar crossing stencils and their two smoothings lift to framed links over an oriented page.
-/

/-! Page A oriented, allowed area U open in A. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

variable {A : OpenManifold 2}

def productOrientation (p : Orientation.Field A) : Orientation.Field (A.prod R) :=
  Manifold.Orientation.rightFirst p Manifold.Orientation.realOrientation

open Manifold.Surface

def circleOrientation (p : Orientation.Field A) : Orientation.Field (A.prod smoothCircle) :=
  Manifold.Orientation.rightFirst p Manifold.Orientation.circleOrientation

structure DiagramInduction : Prop where
  project {A : OpenManifold 2} [T2Space A.X] [SecondCountableTopology A.X]
    {p : Orientation.Field A} {u : Set A.X} {v : Set ℝ} {P}
    (rules : GenerationRules (productOrientation p) (u ×ˢ v) P)
    (base : IsOpen u) (op : IsOpen v) (interval : OrdConnected v)
    (z : ℝ) (hz : z ∈ v)
    (level : ∀ {s} (h : ClosedCurve A s), s ⊆ u → P (h.layer z)) :
    ∀ t, t.s ⊆ u ×ˢ v → P t

  of_graphs {A : OpenManifold 2} [T2Space A.X] [SecondCountableTopology A.X]
    {p : Orientation.Field A} {u : Set A.X} {P}
    (rules : GenerationRules (circleOrientation p) (u ×ˢ univ) P) (base : IsOpen u)
    (graph : ∀ t : Ribbon (A.prod smoothCircle), ∀ s, ClosedCurve A s → s ⊆ u →
      ∀ z, (∀ x ∈ s, SmoothAt A smoothCircle z x) → t.s = (fun x => (x, z x)) '' s → P t) :
    ∀ t, t.s ⊆ u ×ˢ univ → P t

section Palette
variable {ι : Type}

/-- Coordinates around each crossing. `over` the planar set at **higher** level. -/
structure CrossingCharts (o : Orientation.Field A) («over» under : Set A.X)
    (pos : ι → Bool) (chart : ι → Base → A.X) : Prop where
  unique : Injective (fun i => chart i 0)
  cover : «over» ∩ under ⊆ range (fun i => chart i 0)
  positive (i) : Manifold.Orientation.PreservesOrientationAt planeOrientation o (chart i) (0 : Base)
  over_germ (i) : ∀ᶠ x in 𝓝 (0 : Base),
    chart i x ∈ «over» ↔ x.2 = if pos i then -x.1 else x.1
  under_germ (i) : ∀ᶠ x in 𝓝 (0 : Base),
    chart i x ∈ under ↔ x.2 = if pos i then x.1 else -x.1

def square (r : ℝ) : Set Base := Icc (-r) r ×ˢ Icc (-r) r

def window (r : ℝ) : Set Base := Ioo (-r) r ×ˢ Ioo (-r) r

/-- A positive smoothing of absolute value, equal to it near both ends. -/
structure SmoothedAbs (r : ℝ) (d : ℝ → ℝ) : Prop where
  smooth (x) : SmoothAt R R d x
  even (x) : d (-x) = d x
  pos (x) : 0 < d x
  collar (x) : r/2 ≤ |x| → d x = |x|
  small (x) : |x| < r → d x < r

/-- Through resolution index. -/
def smoothingIndex (pos : Bool) : Fin 3 := if pos then 0 else 2

def planarStencil (d : ℝ → ℝ) (pos : Bool) (j : Fin 3) (x : Base) : Prop :=
  if j = 1 then |x.1| = |x.2|
  else if j = smoothingIndex pos then |x.2| = d x.1 else |x.1| = d x.2

def projectedSupport (a : Ribbon (A.prod R)) : Set A.X := Prod.fst '' a.s

structure LocalResolutions [DecidableEq ι] [T2Space A.X]
    (o : Orientation.Field A) (u : Set A.X) (v : Set ℝ) («over» under : Set A.X)
    (pos : ι → Bool) (chart : ι → Base → A.X) (low high r : ℝ)
    (d : ℝ → ℝ) (a : (ι → Fin 3) → Ribbon (A.prod R)) : Prop where
  square_positive (i) : ∀ x ∈ square (2*r), Manifold.Orientation.PreservesOrientationAt planeOrientation o (chart i) x
  square_inj (i) : InjOn (chart i) (square (2*r))
  square_maps (i) : MapsTo (chart i) (square (2*r)) u
  square_sep : Pairwise (fun i j => Disjoint (chart i '' square (2*r)) (chart j '' square (2*r)))
  square_over (i) : ∀ x ∈ square (2*r), chart i x ∈ «over» ↔ x.2 = if pos i then -x.1 else x.1
  square_under (i) : ∀ x ∈ square (2*r), chart i x ∈ under ↔ x.2 = if pos i then x.1 else -x.1

  pos_radius : 0 < r
  smoothedAbs : SmoothedAbs r d

  outside (j) : ∀ x ∉ ⋃ i, chart i '' window r,
    x ∈ projectedSupport (a j) ↔ x ∈ «over» ∪ under
  inside (j i) : ∀ x ∈ square (2*r),
    chart i x ∈ projectedSupport (a j) ↔ planarStencil d (pos i) (j i) x

  stack : (a (fun _ => 1)).s = (under ×ˢ {low}) ∪ («over» ×ˢ {high})
  vertical (j) : (a j).Vertical
  sub (j) : (a j).s ⊆ u ×ˢ v
  cut (j i) : CrossingIn (productOrientation o) (u ×ˢ v) (fun t => a (update j i t))
  leaf (j) (h : ∀ i, j i ≠ 1) : ClosedCurve A (projectedSupport (a j))
  flat (j) (h : ∀ i, j i ≠ 1) : ∀ z ∈ v, MotionIn (u ×ˢ v) (a j) ((leaf j h).layer z)

end Palette

structure DrawCrossings : Prop where
  draw {A : OpenManifold 2} [T2Space A.X] [SecondCountableTopology A.X]
    {ι : Type} [Finite ι] [DecidableEq ι] {o : Orientation.Field A} {u : Set A.X} {v : Set ℝ}
    {«over» under pos chart} {low high : ℝ}
    (eyes : CrossingCharts o «over» under pos (ι := ι) chart) (top : ClosedCurve A «over») (bot : ClosedCurve A under)
    (base : IsOpen u) (op : IsOpen v) (interval : OrdConnected v)
    (sub₁ : «over» ⊆ u) (sub₂ : under ⊆ u) (lt : low < high) (lo : low ∈ v) (hi : high ∈ v) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ d a, LocalResolutions o u v «over» under pos chart low high r d a

namespace LocalResolutions

variable [T2Space A.X] {ι : Type} [DecidableEq ι] {o : Orientation.Field A} {u : Set A.X}
  {v : Set ℝ}
  {ov un : Set A.X} {pos : ι → Bool} {chart : ι → Base → A.X} {low high r : ℝ}
  {d : ℝ → ℝ} {a : (ι → Fin 3) → Ribbon (A.prod R)}

lemma print_sub (p : LocalResolutions o u v ov un pos chart low high r d a) (j) :
    projectedSupport (a j) ⊆ u :=
  image_subset_iff.mpr (fun _ m => (p.sub _ m).1)

local instance : T2Space (A.prod R).X := inferInstanceAs (T2Space (A.X × ℝ))

lemma stack_link (p : LocalResolutions o u v ov un pos chart low high r d a)
    (top : ClosedCurve A ov) (bot : ClosedCurve A un)
    (sep : Disjoint (bot.layer low).s (top.layer high).s) :
    a (fun _ => 1) = (bot.layer low).union (top.layer high) sep := by
  refine Ribbon.ext p.stack (fun x m => (p.vertical _ x m).trans ?_)
  rw [p.stack] at m
  rcases m with m|m
  · rw [Ribbon.union_left sep m, bot.layer_v _ m]
  · rw [Ribbon.union_right sep m, top.layer_v _ m]

end LocalResolutions

end Diagram

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

variable {r : ℝ}

lemma mem_square {x : Base} : x ∈ square r ↔ |x.1| ≤ r ∧ |x.2| ≤ r :=
  and_congr abs_le.symm abs_le.symm

lemma mem_window {x : Base} : x ∈ window r ↔ |x.1| < r ∧ |x.2| < r :=
  and_congr abs_lt.symm abs_lt.symm

lemma square_compact (r : ℝ) : IsCompact (square r) :=
  isCompact_Icc.prod isCompact_Icc

lemma window_open (r : ℝ) : IsOpen (window r) :=
  isOpen_Ioo.prod isOpen_Ioo

lemma window_sub (r : ℝ) : window r ⊆ square r :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

lemma square_lt {s} (h : r < s) : square r ⊆ window s :=
  fun _ h' => mem_window.mpr
    ⟨(mem_square.mp h').1.trans_lt h, (mem_square.mp h').2.trans_lt h⟩

lemma square_mono {s} (h : r ≤ s) : square r ⊆ square s :=
  fun _ h' => mem_square.mpr
    ⟨(mem_square.mp h').1.trans h, (mem_square.mp h').2.trans h⟩

lemma square_small {u : Set Base} (h : u ∈ 𝓝 (0 : Base)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), square r ⊆ u := by
  obtain ⟨s, p, g⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [gt_mem_nhds p] with r l
  refine fun x m => g ?_
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
  exact mem_window.mp (square_lt l m)

def mix (p x y : ℝ) : ℝ := (1-p)*x + p*y

lemma mix_convex {u} (h : Convex ℝ u) {p x y : ℝ} (s : p ∈ seg) (m : x ∈ u) (n : y ∈ u) :
    mix p x y ∈ u :=
  h m n (sub_nonneg.mpr s.2) s.1 (sub_add_cancel _ _)

lemma mix_smoothAt {n : ℕ} {M : OpenManifold n} {p x y : M.X → ℝ} {a}
    (hp : SmoothAt M R p a) (hx : SmoothAt M R x a) (hy : SmoothAt M R y a) :
    SmoothAt M R (fun b => mix (p b) (x b) (y b)) a :=
  (((smoothAt_const (B := R) (1 : ℝ)).sub hp).mul hx).add (hp.mul hy)

lemma real_bump {u v : Set ℝ} (hu : IsClosed u) (hv : IsClosed v) (h : Disjoint u v) :
    ∃ f : ℝ → ℝ, (∀ x, SmoothAt R R f x) ∧ (∀ x, f x ∈ seg) ∧
      f =ᶠ[𝓝ˢ u] 0 ∧ f =ᶠ[𝓝ˢ v] 1 := by
  let : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
  exact bump R hu hv h

lemma smoothedAbs_exists (p : 0 < r) : ∃ d, SmoothedAbs r d := by
  obtain ⟨f, s, m, z, u⟩ := real_bump (u := {0}) (v := Ici (r/2)) isClosed_singleton isClosed_Ici
    (disjoint_singleton_left.mpr (not_le.mpr (half_pos p)))
  have z0 : f =ᶠ[𝓝 (0 : ℝ)] 0 := z.filter_mono (nhds_le_nhdsSet rfl)
  let d := fun x : ℝ => mix (f |x|) (r/2) |x|
  refine ⟨d, ?_, by simp [d], ?_, ?_, ?_⟩
  · intro x
    change ℝ at x
    by_cases h : x = 0
    · subst x
      refine (smoothAt_const (r/2)).congr ?_
      have t : Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
      filter_upwards [t.eventually z0] with x q
      have : f |x| = 0 := q
      simp [d, this, mix]
    have a : SmoothAt R R (fun x : ℝ => (|x| : ℝ)) x := by
      rcases lt_or_gt_of_ne h with n|n
      · have e : (fun y => -y) =ᶠ[𝓝 x] abs :=
          eventually_of_mem (gt_mem_nhds n) fun _ k => (abs_of_neg k).symm
        exact smoothAt_id.neg.congr e
      · have e : id =ᶠ[𝓝 x] abs :=
          eventually_of_mem (lt_mem_nhds n) fun _ k => (abs_of_pos k).symm
        exact smoothAt_id.congr e
    exact mix_smoothAt (a.comp_smoothMap (s _)) (smoothAt_const _) a

  · intro x
    by_cases h : x = 0
    · have : f 0 = 0 := z0.eq_of_nhds
      simpa [h, d, this, mix] using half_pos p
    exact mix_convex (convex_Ioi 0) (m _) (half_pos p) (abs_pos.mpr h)
  · intro x hx
    have : f |x| = 1 := (u.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds
    simp [d, mix, this]
  · exact fun x => mix_convex (convex_Iio _) (m _) (half_lt_self p)

def scaleInterval (r t : ℝ) := r * rescaleUnit t

lemma dial_zero (r) : scaleInterval r 0 = -r := by simp [scaleInterval, rescaleUnit]

lemma dial_one (r) : scaleInterval r 1 = r := by unfold scaleInterval rescaleUnit; ring

lemma dial_inc (p : 0 < r) : StrictMono (scaleInterval r) :=
  fun _ _ l => mul_lt_mul_of_pos_left (by unfold rescaleUnit; linarith) p

lemma dial_deriv (r t : ℝ) : HasDerivAt (scaleInterval r) (r*2) t := by
  simpa only [mul_one] using! ((((hasDerivAt_id' t).const_mul 2).sub_const 1).const_mul r)

lemma dial_image (p : 0 < r) : scaleInterval r '' seg = Icc (-r) r := by
  have c : Continuous (scaleInterval r) :=
    continuous_iff_continuousAt.mpr (fun _ => (dial_deriv _ _).continuousAt)
  rw [← dial_zero r]
  conv => rhs; arg 2; rw [← dial_one r]
  refine Subset.antisymm ?_ (intermediate_value_Icc zero_le_one c.continuousOn)
  rintro _ ⟨t, m, rfl⟩
  exact ⟨(dial_inc p).monotone m.1, (dial_inc p).monotone m.2⟩

lemma dial_le (p : 0 < r) {t} (m : t ∈ seg) : |scaleInterval r t| ≤ r :=
  abs_le.mpr (show scaleInterval r t ∈ Icc (-r) r from (dial_image p) ▸ mem_image_of_mem
      (scaleInterval r) m)

lemma dial_lt (p : 0 < r) {t} (m : t ∈ Ioo 0 1) : |scaleInterval r t| < r :=
  abs_lt.mpr ⟨dial_zero _ ▸ dial_inc p m.1, (dial_inc p m.2).trans_eq (dial_one r)⟩

lemma dial_here (p : 0 < r) (t : ℝ) : LocalDiffeoAt R R (scaleInterval r) t := by
  have s : SmoothAt R R (scaleInterval r) t :=
    (smoothAt_const (B := R) r).mul
      (((smoothAt_const (B := R) (2 : ℝ)).mul smoothAt_id).sub (smoothAt_const (B := R) (1 : ℝ)))
  obtain ⟨q, e⟩ := Manifold.Collars.IncreasingDiffeo.extend_germ s (by rw [(dial_deriv ..).deriv]; positivity)
  exact (q.localDiffeoAt t).congr e.symm

/-- Lanes on diagonals. -/
def lane (d : ℝ → ℝ) (i : Fin 3) (b : Bool) (t : ℝ) : Base :=
  if i = 1 then (t, if b then -t else t)
  else if i = 0 then (t, if b then d t else -(d t))
  else (if b then -(d t) else d t, -t)

def track (i : Fin 3) (x : Base) := if i = 2 then -x.2 else x.1

variable {d : ℝ → ℝ}

lemma lane_left (d : ℝ → ℝ) (i b) : LeftInverse (track i) (lane d i b) := by
  intro t; fin_cases i <;> simp [lane, track]

lemma track_smoothAt (i) (x : Base) : SmoothAt floorPlane R (track i) x := by
  fin_cases i
  · exact smoothAt_fst
  · exact smoothAt_fst
  · exact smoothAt_snd.neg

lemma lane_cross {t s} :
    lane d 1 true t = lane d 1 false s ↔ t = 0 ∧ s = 0 := by
  simp [lane]
  constructor
  · rintro ⟨a, b⟩; constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; norm_num

namespace SmoothedAbs
variable (h : SmoothedAbs r d)
include h

lemma lane_imm (i : Fin 3) (b : Bool) (t : ℝ) :
    ImmersionAt R floorPlane (lane d i b) t := by
  refine ImmersionAt.of_comp ?_ ?_ (track_smoothAt i _)
  · rw [(lane_left d i b).id]; exact localDiffeoAt_id.immersionAt
  · fin_cases i <;> cases b
    · exact smoothAt_id.pair (h.smooth t).neg
    · exact smoothAt_id.pair (h.smooth t)
    · exact smoothAt_id.pair smoothAt_id
    · exact smoothAt_id.pair smoothAt_id.neg
    · exact (h.smooth t).pair smoothAt_id.neg
    · exact (h.smooth t).neg.pair smoothAt_id.neg

lemma lane_sep {i : Fin 3} (ne : i ≠ 1) (t s) :
    lane d i true t ≠ lane d i false s := by
  intro e
  have := h.pos t
  have := h.pos s
  fin_cases i
  · simp [lane] at e; linarith
  · exact ne rfl
  · simp [lane] at e; linarith

lemma style_lane (i b t) : planarStencil d true i (lane d i b t) := by
  fin_cases i <;> cases b <;> simp [lane, planarStencil, smoothingIndex, h.even, abs_of_pos (h.pos t)]

lemma lane_of_style (i) {x : Base} (m : planarStencil d true i x) :
    ∃ b, lane d i b (track i x) = x := by
  rcases x with ⟨x, y⟩
  fin_cases i <;> simp [planarStencil, smoothingIndex] at m
  · rcases (abs_eq (h.pos x).le).mp m with rfl|rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  · rcases abs_eq_abs.mp m.symm with rfl|rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rcases (abs_eq (h.pos y).le).mp m with rfl|rfl
    · exact ⟨false, by simp [lane, track, h.even]⟩
    · exact ⟨true, by simp [lane, track, h.even]⟩

lemma small' {t s} (large : r ≤ s) (lt : |t| < s) : |d t| < s := by
  rw [abs_of_pos (h.pos t)]
  rcases lt_or_ge |t| r with u|u
  · exact (h.small _ u).trans_le large
  rwa [h.collar t (by linarith [abs_nonneg t])]

lemma small_le {t s} (large : r ≤ s) (l : |t| ≤ s) : |d t| ≤ s := by
  rcases l.eq_or_lt with e|l
  · rw [abs_of_pos (h.pos t), h.collar t (by linarith [abs_nonneg t]), e]
  · exact (h.small' large l).le

lemma lane_square (i b) {t s} (large : r ≤ s) (l : |t| ≤ s) : lane d i b t ∈ square s := by
  fin_cases i <;> cases b <;> simp [lane, mem_square, l, h.small_le large l]

lemma lane_window (i b) {t s} (large : r ≤ s) (l : |t| < s) : lane d i b t ∈ window s := by
  fin_cases i <;> cases b <;> simp [lane, mem_window, l, h.small' large l]

lemma at_right {s} (p : 0 ≤ s) (large : r ≤ s) : d s = s := by
  rw [h.collar s (by rw [abs_of_nonneg p]; linarith), abs_of_nonneg p]

lemma tips {s} (p : 0 < s) (large : r ≤ s) :
    (lane d 0 true (-s) = lane d 1 true (-s) ∧
     lane d 0 true s = lane d 1 false s ∧
     lane d 0 false (-s) = lane d 1 false (-s) ∧
     lane d 0 false s = lane d 1 true s) ∧
    (lane d 2 true (-s) = lane d 1 true (-s) ∧
     lane d 2 true s = lane d 1 false (-s) ∧
     lane d 2 false (-s) = lane d 1 false s ∧
     lane d 2 false s = lane d 1 true s) := by
  simp [lane, h.even, h.at_right p.le large]

lemma lane_chunk {s} (p : 0 < s) (i b) :
    EmbeddedArc floorPlane .edge (lane d i b ∘ scaleInterval s) :=
  ⟨fun _ _ => (h.lane_imm ..).comp (dial_here p _).immersionAt,
    ((lane_left d i b).injective.comp (dial_inc p).injective).injOn⟩

end SmoothedAbs

lemma track_le (i) {x} (m : x ∈ square r) : |track i x| ≤ r := by
  have ⟨l, n⟩ := mem_square.mp m
  unfold track
  split
  · simpa
  · exact l

lemma track_lt (i) {x} (m : x ∈ window r) : |track i x| < r := by
  have ⟨l, n⟩ := mem_window.mp m
  unfold track
  split
  · simpa
  · exact l

lemma lane_dry (d : ℝ → ℝ) (i b) {t} (l : r ≤ |t|) : lane d i b t ∉ window r := by
  intro m
  have := track_lt i m
  rw [lane_left ..] at this
  exact this.not_ge l

lemma SmoothedAbs.off_style (h : SmoothedAbs r d) {x} (m : x ∉ window r) (i) :
    planarStencil d true i x ↔ |x.1| = |x.2| := by
  have q {u v : ℝ} (n : ¬ (|u| < r ∧ |v| < r)) :
      |u| = d v ↔ |u| = |v| := by
    rcases lt_or_ge |v| r with l|l
    · exact iff_of_false (fun e => n ⟨e.trans_lt (h.small _ l), l⟩)
        (fun e => n ⟨e.trans_lt l, l⟩)
    rw [h.collar _ (by linarith [abs_nonneg v])]
  rw [mem_window] at m
  fin_cases i
  · exact (q (mt And.symm m)).trans eq_comm
  · exact Iff.rfl
  · exact q m

/-- Input heights over diagonals. -/
structure BranchHeights (L : ℝ) (Z : Interval) (f : Bool → ℝ → ℝ) : Prop where
  smooth (b t) : |t| ≤ L → SmoothAt R R (f b) t
  maps (b t) : |t| ≤ L → f b t ∈ Z.op
  gap : f false 0 < f true 0

def LiftedDiagonals (f : Bool → ℝ → ℝ) (x : Base) (z : ℝ) : Prop :=
  (x.2 = -x.1 ∧ z = f true x.1) ∨ (x.2 = x.1 ∧ z = f false x.1)

structure MatchesStencil (r : ℝ) (d : ℝ → ℝ) (w : CrossingArcs) : Prop extends w.Proper where
  base : w.prism.base = square (2*r)
  floor : w.prism.floor = window (2*r)
  render (i) : ∀ x ∈ square (2*r),
    (∃ z, (x, z) ∈ w.trace i) ↔ planarStencil d true i x
  outside_window (i) : ∀ x ∉ window r, ∀ z,
    (x, z) ∈ w.trace i ↔ (x, z) ∈ w.trace 1

namespace BranchHeights
variable {Z : Interval} {f : Bool → ℝ → ℝ}

private lemma blend (p : 0 < r) (h : BranchHeights (2*r) Z f) :
    ∃ g : Base → ℝ,
      (∀ x ∈ square (2*r), SmoothAt floorPlane R g x) ∧
      MapsTo g (square (2*r)) Z.op ∧
      ∀ x ∉ window r, ∀ z, LiftedDiagonals f x z ↔ |x.1| = |x.2| ∧ z = g x := by

  obtain ⟨c, s, k, o, u⟩ := real_bump (u := Iic (-(r*r))) (v := Ici (r*r))
    isClosed_Iic isClosed_Ici (disjoint_left.mpr (fun x (a : x ≤ _) (b : _ ≤ x) =>
      by linarith [mul_pos p p]))
  let g := fun x : Base => mix (c (x.1 * x.2)) (f true x.1) (f false x.1)
  refine ⟨g, fun x m => mix_smoothAt ((smoothAt_fst.mul smoothAt_snd).comp_smoothMap (s _))
    (smoothAt_fst.comp_smoothMap (h.smooth _ _ (mem_square.mp m).1))
    (smoothAt_fst.comp_smoothMap (h.smooth _ _ (mem_square.mp m).1)), ?_, ?_⟩
  · intro x m
    exact mix_convex (convex_Ioo _ _) (k _) (h.maps _ _ (mem_square.mp m).1)
      (h.maps _ _ (mem_square.mp m).1)
  intro x n z
  by_cases e : |x.1| = |x.2|
  · have l : r ≤ |x.1| := le_of_not_gt (fun lt => n (mem_window.mpr ⟨lt,e ▸ lt⟩))
    have l' : r*r ≤ x.1*x.1 := by
      simpa [← sq] using mul_self_le_mul_self p.le l
    rw [and_iff_right e]
    have ne : x.1 ≠ -x.1 := by
      intro q
      have t : x.1 = 0 := by linarith
      rw [t, abs_zero] at l
      exact p.not_ge l
    rcases abs_eq_abs.mp e.symm with a|a

    · have q : c (x.1 * x.1) = 1 :=
        (u.filter_mono (nhds_le_nhdsSet l')).eq_of_nhds
      simp [LiftedDiagonals, a, ne, g, mix, q]
    · have q : c (-(x.1 * x.1)) = 0 :=
        (o.filter_mono (nhds_le_nhdsSet (neg_le_neg l'))).eq_of_nhds
      simp [LiftedDiagonals, a, Ne.symm ne, g, mix, q]
  · refine iff_of_false ?_ (fun m => e m.1)
    rintro (m|m)
    · exact e (by rw [m.1, abs_neg])
    exact e (by rw [m.1])

end BranchHeights

namespace CrossingStencil

variable {Z : Interval} {f : Bool → ℝ → ℝ}

def crossingPrism (p : 0 < r) (Z : Interval) : Prism :=
  let s : Interval := ⟨-(2*r), 2*r, by linarith⟩
  ⟨s, s, Z⟩

structure ChartData (r : ℝ) (d : ℝ → ℝ) (Z : Interval) (f : Bool → ℝ → ℝ) where
  size : 0 < r
  rd : SmoothedAbs r d
  sh : BranchHeights (2*r) Z f
  g : Base → ℝ
  smooth : ∀ x ∈ square (2*r), SmoothAt floorPlane R g x
  maps : MapsTo g (square (2*r)) Z.op
  framing_outside_window : ∀ x ∉ window r, ∀ z, LiftedDiagonals f x z ↔ |x.1| = |x.2| ∧ z = g x

namespace ChartData
variable (k : ChartData r d Z f)

def height (i : Fin 3) (b : Bool) (t : ℝ) :=
  if i = 1 then f b t else k.g (lane d i b t)

def arm (i : Fin 3) (b : Bool) : ℝ → Solid :=
  (fun t => (lane d i b t, k.height i b t)) ∘ scaleInterval (2*r)

def crossingArcs : CrossingArcs :=
  ⟨crossingPrism k.size Z, fun i => k.arm i true, fun i => k.arm i false⟩

include k in lemma double_radius_pos : 0 < 2*r := by linarith [k.size]
include k in lemma le_double_radius : r ≤ 2*r := by linarith [k.size]

lemma elbow (i b) : k.crossingArcs.prism.Elbow (k.arm i b) where
  smooth t m := by
    refine (dial_here k.double_radius_pos _).smoothAt.comp_smoothMap
      ((k.rd.lane_imm ..).smoothAt.pair ?_)
    unfold height
    by_cases e : i = 1
    · simpa only [ite_eq_left e] using! k.sh.smooth b _ (dial_le k.double_radius_pos m)
    · simp only [ite_eq_right e]
      exact (k.rd.lane_imm ..).smoothAt.comp_smoothMap
        (k.smooth _ (k.rd.lane_square _ _ k.le_double_radius (dial_le k.double_radius_pos m)))
  flat := k.rd.lane_chunk k.double_radius_pos i b
  maps := fun _ m => k.rd.lane_square _ _ k.le_double_radius (dial_le k.double_radius_pos m)
  inner := fun _ m => k.rd.lane_window _ _ k.le_double_radius (dial_lt k.double_radius_pos m)
  left := lane_dry d i b (t := scaleInterval (2*r) 0) (r := 2*r)
    (by rw [dial_zero, abs_neg]; exact le_abs_self _)
  right := lane_dry d i b (t := scaleInterval (2*r) 1) (r := 2*r)
    (by rw [dial_one]; exact le_abs_self _)
  height t m := by
    change k.height i b (scaleInterval (2*r) t) ∈ Z.op
    unfold height
    split
    · exact k.sh.maps _ _ (dial_le k.double_radius_pos m)
    · exact k.maps (k.rd.lane_square _ _ k.le_double_radius (dial_le k.double_radius_pos m))

lemma edge_z (i b) {t} (m : t = 0 ∨ t = 1) :
    (k.arm i b t).2 = k.g (k.arm i b t).1 := by
  change k.height i b (scaleInterval (2*r) t) = k.g (lane d i b (scaleInterval (2*r) t))
  unfold height
  by_cases e : i = 1
  · rw [ite_eq_left e, e]
    have l : r ≤ |scaleInterval (2*r) t| := by
      rcases m with rfl|rfl
      · rw [dial_zero, abs_neg]; exact k.le_double_radius.trans (le_abs_self _)
      · rw [dial_one]; exact k.le_double_radius.trans (le_abs_self _)
    refine ((k.framing_outside_window _ (lane_dry d 1 b l) _).mp ?_).2
    cases b
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  rw [ite_eq_right e]

lemma edge {i b j c t u} (m : t = 0 ∨ t = 1) (n : u = 0 ∨ u = 1)
    (e : lane d i b (scaleInterval (2*r) t) = lane d j c (scaleInterval (2*r) u)) :
    k.arm i b t = k.arm j c u := by
  refine Prod.ext e ?_
  rw [k.edge_z i b m, k.edge_z j c n]
  exact congrArg _ e

lemma proper : k.crossingArcs.Proper where
  «over» i := k.elbow i true
  under i := k.elbow i false
  separate i ne := by
    apply disjoint_left.mpr
    rintro _ ⟨t, _, rfl⟩ ⟨s, _, e⟩
    exact k.rd.lane_sep ne _ _ e.symm
  cross := by
    let c : ℝ := 1/2
    have z : scaleInterval (2*r) c = 0 := by dsimp [scaleInterval,rescaleUnit,c]; ring
    have m : c ∈ Ioo (0:ℝ) 1 := by norm_num [c]
    refine ⟨c, m, c, m, fun t _ s _ => (lane_cross (d := d)).trans ?_, ?_, ?_⟩
    · have iff (x) : scaleInterval (2*r) x = 0 ↔ x = c :=
        ⟨fun e => (dial_inc k.double_radius_pos).injective (e.trans z.symm), fun e => e ▸ z⟩
      exact and_congr (iff _) (iff _)
    · change f false (scaleInterval (2*r) c) < f true (scaleInterval (2*r) c)
      rw [z]; exact k.sh.gap
    · have a := dial_deriv (2*r) c
      have o : vel (k.crossingArcs.a 1) c = (2*r*2, -(2*r*2)) :=
        HasDerivAt.deriv (a.prodMk a.neg)
      have u : vel (k.crossingArcs.b 1) c = (2*r*2, 2*r*2) :=
        HasDerivAt.deriv (a.prodMk a)
      rw [o, u, det]
      dsimp
      nlinarith [mul_pos k.size k.size]

  later := by
    obtain ⟨⟨a, b, c, d'⟩, _⟩ := k.rd.tips k.double_radius_pos k.le_double_radius
    simp only [crossingArcs]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine k.edge (by simp) (by simp) ?_ <;>
      simp only [dial_zero, dial_one] <;> assumption
  earlier := by
    obtain ⟨_, a, b, c, d'⟩ := k.rd.tips k.double_radius_pos k.le_double_radius
    simp only [crossingArcs]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine k.edge (by simp) (by simp) ?_ <;>
      simp only [dial_zero, dial_one] <;> assumption

lemma mem {i} {x : Base} (m : x ∈ square (2*r)) {z} :
    (x, z) ∈ k.crossingArcs.trace i ↔ ∃ b t, lane d i b t = x ∧ z = k.height i b t := by
  constructor
  · rintro (⟨t,h,q⟩|⟨t,h,q⟩)
    · exact ⟨true, scaleInterval _ t, congrArg Prod.fst q, (congrArg Prod.snd q).symm⟩
    · exact ⟨false, scaleInterval _ t, congrArg Prod.fst q, (congrArg Prod.snd q).symm⟩
  · rintro ⟨b, t, rfl, rfl⟩
    have l := track_le i m
    rw [lane_left ..] at l
    obtain ⟨u, n, rfl⟩ : t ∈ scaleInterval (2*r) '' seg :=
      (dial_image k.double_radius_pos).symm ▸ abs_le.mp l
    cases b
    · exact Or.inr ⟨_, n, rfl⟩
    · exact Or.inl ⟨_, n, rfl⟩

lemma render (i) {x : Base} (m : x ∈ square (2*r)) :
    (∃ z, (x, z) ∈ k.crossingArcs.trace i) ↔ planarStencil d true i x := by
  constructor
  · rintro ⟨_, q⟩
    obtain ⟨_, _, rfl, _⟩ := (k.mem m).mp q
    exact k.rd.style_lane ..
  · intro h
    obtain ⟨b, e⟩ := k.rd.lane_of_style i h
    exact ⟨_, (k.mem m).mpr ⟨_, _, e, rfl⟩⟩

lemma pin {x : Base} (m : x ∈ square (2*r)) (z) :
    (x, z) ∈ k.crossingArcs.trace 1 ↔ LiftedDiagonals f x z := by
  rw [k.mem m]
  constructor
  · rintro ⟨b, t, rfl, rfl⟩
    cases b
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨e,rfl⟩|⟨e,rfl⟩)
    · exact ⟨true, x.1, Prod.ext rfl e.symm, rfl⟩
    · exact ⟨false, x.1, Prod.ext rfl e.symm, rfl⟩

lemma matchesStencil : MatchesStencil r d k.crossingArcs where
  toProper := k.proper
  base := rfl
  floor := rfl
  render _ _ := k.render _
  outside_window i x n z := by
    by_cases e : i = 1
    · exact e ▸ Iff.rfl
    by_cases m : x ∈ square (2*r)
    · rw [k.pin m, k.framing_outside_window x n z, ← k.rd.off_style n i, k.mem m]
      simp only [height, ite_eq_right e]
      constructor
      · rintro ⟨_, _, rfl, l⟩
        exact ⟨k.rd.style_lane .., l⟩
      · rintro ⟨s, rfl⟩
        obtain ⟨b, q⟩ := k.rd.lane_of_style i s
        exact ⟨_, _, q, congrArg _ q.symm⟩
    exact iff_of_false (fun h => m (k.proper.within i h).1) (fun h => m (k.proper.within 1 h).1)

end ChartData
end CrossingStencil

lemma BranchHeights.matchesStencil {Z : Interval} {f : Bool → ℝ → ℝ}
    (h : BranchHeights (2*r) Z f) (p : 0 < r) (rd : SmoothedAbs r d) :
    ∃ w : CrossingArcs, MatchesStencil r d w ∧ w.prism.z = Z ∧
      ∀ x ∈ square (2*r), ∀ z, (x, z) ∈ w.trace 1 ↔ LiftedDiagonals f x z := by
  obtain ⟨g, s, m, t⟩ := h.blend p
  let k : CrossingStencil.ChartData r d Z f := ⟨p, rd, h, g, s, m, t⟩
  exact ⟨_, k.matchesStencil, rfl, fun _ => k.pin⟩

end Diagram

end

end OAI.Geometry.ExoticSphere
