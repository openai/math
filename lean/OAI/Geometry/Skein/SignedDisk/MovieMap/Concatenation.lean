import OAI.Geometry.Skein.SignedDisk.MovieMap.Padding

/-!
Movie maps with regular end diagrams respect rescaling and concatenation in space and time.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {X Y Z : MovieMap.Tangle A B}

def diag (a : Scale) (b : PlanarRescaling) : Space →L[ℝ] Space :=
  (a.D.comp (.fst ..)).prod (b.D.comp (.snd ..))

variable (a : Scale) (b : PlanarRescaling) (f : Space →L[ℝ] TransversePlane)

lemma diag_eq (p : Space) :
    diag a b p = (a.radius * p.1, b.y.radius * p.2.1, b.z.radius * p.2.2) := rfl

lemma diag_onto : Surjective (diag a b) := by
  intro v
  obtain ⟨x, h⟩ := a.D_onto v.1
  obtain ⟨p, k⟩ := b.D_onto v.2
  exact ⟨(x, p), Prod.ext h k⟩

lemma diag0 :
    diag a b e₁ = a.radius • e₁ := by
  ext <;> simp [diag_eq, e₁]

lemma diag1 :
    diag a b e₂ = b.y.radius • e₂ := by
  ext <;> simp [diag_eq, e₂]

lemma diag2 :
    diag a b e₃ = b.z.radius • e₃ := by
  ext <;> simp [diag_eq, e₃]

lemma vx_diag :
    vx (f ∘L diag a b) = (b.y.radius * b.z.radius) * vx f := by
  simp [vx, diag1, diag2, det]; ring

lemma vy_diag :
    vy (f ∘L diag a b) = (b.z.radius * a.radius) * vy f := by
  simp [vy, diag2, diag0, det]; ring

lemma vz_diag :
    vz (f ∘L diag a b) = (a.radius * b.y.radius) * vz f := by
  simp [vz, diag0, diag1, det]; ring

lemma arrow_diag :
    diag a b (tangent (f ∘L diag a b)) =
      (a.radius*b.y.radius*b.z.radius) • tangent f := by
  ext <;> simp [diag_eq, tangent, vx_diag, vy_diag, vz_diag] <;> ring

lemma PlanarRescaling.inj (b : PlanarRescaling) : Injective b.atQ := LeftInverse.injective b.read_at

def Region (a : Scale) (b : PlanarRescaling) (s v : ConormalField Space) (u : ℝ) : Prop :=
  ∀ᶠ x in 𝓝 u, ∀ q, v (x, q) = s (a.atX x, b.atQ q) ∘L diag a b

variable {a b} {s v : ConormalField Space}
namespace Region

variable (h : Region a b s v u)

include h
lemma localize : ∀ᶠ x in 𝓝 u, Region a b s v x := eventually_eventually_nhds.mpr h

lemma here (q) : v (u, q) = s (a.atX u, b.atQ q) ∘L diag a b :=
  mem_of_mem_nhds h q

lemma mem {q} : q ∈ (curveData v).fiber u ↔ b.atQ q ∈ (curveData s).fiber (a.atX u) := by
  change v (u, q) ≠ 0 ↔ s _ ≠ 0
  rw [h.here]
  apply not_congr
  refine ⟨fun e => ?_, fun e => by rw [e]; rfl⟩
  apply ContinuousLinearMap.ext; intro w
  obtain ⟨w, rfl⟩ := diag_onto a b w
  exact DFunLike.congr_fun e w

lemma x_eq (q) :
    vx (v (u, q)) = (b.y.radius * b.z.radius) * vx (s (a.atX u, b.atQ q)) := by
  rw [h.here, vx_diag]

lemma zero_iff (q) : vx (v (u, q)) = 0 ↔ vx (s (a.atX u, b.atQ q)) = 0 := by
  rw [h.x_eq, mul_eq_zero, or_iff_right (mul_pos b.y.pos b.z.pos).ne']

lemma slope (q) :
    (curveData v).slope (u, q) =
      ((b.z.radius * a.radius)/(b.y.radius*b.z.radius)) * (curveData s).slope (a.atX u,
          b.atQ q) := by
  change vy (v (u, q)) / vx (v (u, q)) = _
  rw [h.here, vx_diag, vy_diag, mul_div_mul_comm]; rfl

lemma breaks {q} (k : (curveData s).simpleFold (a.atX u, b.atQ q)) :
    (curveData v).simpleFold (u, q) := by
  obtain ⟨m, d, l, p⟩ := k
  let g (z : Space) := (a.atX z.1, b.atQ z.2)
  have dg : HasFDerivAt g (diag a b) (u, q) :=
    ((a.has _).comp _ hasFDerivAt_fst).prodMk ((b.has _).comp _ hasFDerivAt_snd)
  have dm : DifferentiableAt ℝ m (g (u, q)) := d
  have dn := (dm.hasFDerivAt.comp (u, q) dg).const_mul (b.y.radius*b.z.radius)
  refine ⟨_, dn.differentiableAt, ?_, ?_⟩
  · filter_upwards [continuousAt_fst.eventually h.localize, dg.continuousAt.eventually l]
      with z hz lz e
    change _ * (m ∘ g) z = vx (v (z.1, z.2))
    rw [hz.x_eq]
    exact congrArg _ (lz (hz.mem.mp e))
  rw [dn.fderiv]
  change _ * fderiv ℝ m (g (u, q)) (diag a b (tangent (v (u, q)))) ≠ 0
  rw [h.here, arrow_diag, map_smul, smul_eq_mul]
  exact mul_ne_zero (mul_pos b.y.pos b.z.pos).ne'
    (mul_ne_zero (mul_pos (mul_pos a.pos b.y.pos) b.z.pos).ne' p)

lemma sharp (k : (curveData s).GenericAt (a.atX u)) : (curveData v).GenericAt u := by
  have y {p q : TransversePlane} (e : p.1 = q.1) : (b.atQ p).1 = (b.atQ q).1 := congrArg b.y.atX e
  constructor
  · intro p m z
    obtain ⟨i, d, t, c⟩ := k.fold _ (h.mem.mp m) ((h.zero_iff _).mp z)
    refine ⟨?_, h.breaks d, fun _ n e => mt (h.zero_iff _).mp (t _ (h.mem.mp n) (b.inj.ne e)),
            fun _ n _ n' g => b.inj (c (h.mem.mp n) (h.mem.mp n') (y g))⟩
    change vy (v (u, p)) ≠ 0
    rw [h.here, vy_diag]
    exact mul_ne_zero (mul_pos b.z.pos a.pos).ne' i
  intro p q m n d e
  obtain ⟨g, c⟩ := k.crossing _ _ (h.mem.mp m) (h.mem.mp n) (b.inj.ne d) (y e)
  rw [h.slope, h.slope]
  exact ⟨mt (mul_left_cancel₀ (div_pos (mul_pos b.z.pos a.pos) (mul_pos b.y.pos b.z.pos)).ne') g,
          fun _ i j l _ o r w => c _ (h.mem.mp i) (b.inj.ne j) (b.inj.ne l)
            _ (h.mem.mp o) (b.inj.ne r) (y w)⟩

lemma opt_eq (q) : signOption (vx (v (u, q))) = signOption (vx (s (a.atX u, b.atQ q))) := by
  have n := mul_pos b.y.pos b.z.pos
  simp [h.x_eq, signOption, n.ne', mul_pos_iff_of_pos_left n]

lemma clear_iff :
    RegularFiber (curveData v).curve u ↔ RegularFiber (curveData s).curve (a.atX u) := by
  constructor
  · rintro ⟨A, p, m, g, d⟩
    refine ⟨A, b.atQ ∘ p, ?_, fun _ _ t => b.y.mono (g t), fun i => (h.opt_eq _).symm.trans (d i)⟩
    ext q
    obtain ⟨q, rfl⟩ : q ∈ range b.atQ := ⟨_, b.at_read q⟩
    change b.atQ q ∈ (curveData s).fiber _ ↔ _
    rw [← h.mem, show (curveData v).fiber u = range p from m]
    simp [mem_range, b.inj.eq_iff]
  rintro ⟨A, p, m, g, d⟩
  refine ⟨A, b.read ∘ p, ?_, fun _ _ t => b.inv.y.mono (g t), ?_⟩
  · ext q
    change q ∈ (curveData v).fiber u ↔ _
    rw [h.mem, show (curveData s).fiber _ = range p from m]
    exact ⟨fun ⟨i, t⟩ => ⟨i, (congrArg b.read t).trans (b.read_at q)⟩,
      by rintro ⟨i,rfl⟩; exact ⟨i,(b.at_read _).symm⟩⟩
  intro i
  change signOption (vx (v (u, b.read (p i)))) = _
  rw [h.opt_eq, b.at_read]
  exact d i

end Region

lemma region_identityMap (g : ∀ᶠ x in 𝓝 u, ∀ q, v (x, q) = s (x, q)) :
    Region .one .one s v u := by
  filter_upwards [g] with x e q
  rw [e, Scale.one_at, PlanarRescaling.one_at]
  apply ContinuousLinearMap.ext
  intro p
  simp [diag_eq, PlanarRescaling.one, Scale.one]

lemma region_fit (X : MovieMap.Tangle A B) (a : Subinterval) (u) :
    Region a.inv .one X.field (X.fit a).field u := by
  apply Eventually.of_forall
  intro x q
  rw [PlanarRescaling.one_at]
  apply ContinuousLinearMap.ext
  intro p
  simp [diag_eq, PlanarRescaling.one, Scale.one]; rfl

lemma region_place (X : MovieMap.Tangle A B) (b : PlanarRescaling) (u) :
    Region .one b.inv X.field (X.place b).field u := by
  apply Eventually.of_forall
  intro x q
  rw [Scale.one_at]
  apply ContinuousLinearMap.ext
  intro p
  simp [diag_eq, Scale.one]; rfl

lemma Tangle.Sharp.fit (h : X.Sharp) (a : Subinterval) : (X.fit a).Sharp :=
  fun _ => (region_fit ..).sharp (h _)

lemma Tangle.Sharp.place (h : X.Sharp) (b : PlanarRescaling) : (X.place b).Sharp :=
  fun _ => (region_place ..).sharp (h _)

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box}  {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {X Y Z : MovieMap.Tangle A B}

lemma Movie.time_collaredAt (m : MovieMap.Movie X Y) (c : Subinterval) :
    CollaredAt (m.time c) ⟨c.lo, c.hi, -1, 1⟩ :=
  ⟨c.order, m.collaredAt.wide,
    fun t g => c.send_holds (m.collaredAt.bot _ (c.mono.le_iff_le.mp ((c.at_read t).le.trans g))),
    fun t g => c.send_holds (m.collaredAt.top _ (c.mono.le_iff_le.mp (g.trans (c.at_read t).ge))),
    (m.time c).collaredAt.west, (m.time c).collaredAt.east⟩

lemma Movie.fit_collaredAt (m : MovieMap.Movie X Y) (c : Subinterval) :
    CollaredAt (m.fit c) ⟨-1, 1, c.lo, c.hi⟩ := by
  refine ⟨m.collaredAt.span, c.order, (m.fit c).collaredAt.bot, (m.fit c).collaredAt.top, ?_, ?_⟩
  · rw [m.fit_w]
    exact fun t g => c.send_holds
      (m.collaredAt.west _ (c.mono.le_iff_le.mp ((c.at_read t).le.trans g)))
  rw [m.fit_e]
  exact fun t g => c.send_holds
    (m.collaredAt.east _ (c.mono.le_iff_le.mp (g.trans (c.at_read t).ge)))

lemma Movie.fit_one (m : MovieMap.Movie X Y) : (m.fit .one).field = m.field :=
  congrArg transpose (Scale.one_send _)

lemma Movie.place_one (m : MovieMap.Movie X Y) : (m.place .one).field = m.field := by
  change PlanarRescaling.one.rescalingMap.up.up.send _ = _
  rw [PlanarRescaling.rescalingMap_one]; rfl

lemma Movie.regular (m : MovieMap.Movie X Y) (s) : MovieMap.RegularBox m.wall s :=
  fun _ _ _ _ => m.movieFamily.toBoundedFamily.regularBoxLocal 0 _ _

variable {D} {j : CubeHom D x y} {m : MovieMap.Movie X Y}

lemma RepresentsLocalMap.agree {v} (p : RepresentsLocalMap D (surfaceData v) s j)
    {L R : OrientedBoundary} {U V' : MovieMap.Tangle L R} (n : MovieMap.Movie U V')
    (e : ∀ t ∈ times s, ∀ x ∈ width s, ∀ q, n.field (t, x, q) = v (t, x, q)) :
    RepresentsLocalMap D n.wall s j := by
  have g : area n.wall s = area (surfaceData v) s := by
    ext ⟨t, x, q⟩
    change ((t ∈ times s ∧ n.field (t, x, q) ≠ 0) ∧ x ∈ width s) ↔
      ((t ∈ times s ∧ v (t, x, q) ≠ 0) ∧ x ∈ width s)
    exact and_congr_left fun w => and_congr_right fun h => by rw [e t h x w]
  refine p.unframed (n.regular _) ⟨g.subset, ?_⟩ g
  rintro ⟨t, x, q⟩ ⟨⟨h, _⟩, w⟩
  exact ⟨.id, by rw [LinearMap.det_id]; exact zero_lt_one,
    DFunLike.congr_fun (e t h x w q).symm⟩

namespace RepresentsMap

lemma collaredAt (p : RepresentsMap D m j) (g : CollaredAt m s) :
    RepresentsLocalMap D m.wall s j := by
  let b : Box := ⟨min (-1) s.a, max 1 s.b, min (-1) s.l, max 1 s.r⟩
  have i : Inside full b :=
    Inside.mk' (min_le_left ..) (le_max_left ..) (min_le_left ..) (le_max_left ..)
  have k : Inside s b :=
    Inside.mk' (min_le_right ..) (le_max_right ..) (min_le_right ..) (le_max_right ..)
  exact (p.representsLocalMap.expand p.regularWithEnds i).shrink
    (g.regularWithEnds p.bot.sharp p.top.sharp) k

lemma within (p : RepresentsMap D m j) (g : CollaredAt m s) {s'} (i : Inside s s') :
    RepresentsLocalMap D m.wall s' j :=
  (p.collaredAt g).expand (g.regularWithEnds p.bot.sharp p.top.sharp) i

lemma via (p : RepresentsMap D m j)
    {X' Y' : MovieMap.Tangle A B} (n : MovieMap.Movie X' Y') (e : n.field = m.field) :
      RepresentsMap D n j := by
  unfold RepresentsMap Movie.wall; rw [e]; exact p

lemma time (p : RepresentsMap D m j) (a : Subinterval) : RepresentsMap D (m.time a) j :=
  p.deform (Deform.time ..).symm

lemma fit (p : RepresentsMap D m j) (a : Subinterval) : RepresentsMap D (m.fit a) j := by
  have h := moves (m.plot_const.fit (Subinterval.one.blend_plot a))
    (fun _ => p.bot.sharp.fit _) (fun _ => p.top.sharp.fit _) (j := j) (a := -1)
  rw [Subinterval.blend_left] at h
  exact Subinterval.blend_right .one a ▸ h (p.via _ (m.fit_one)) 1

lemma place (p : RepresentsMap D m j) (a : PlanarRescaling) : RepresentsMap D (m.place a) j := by
  have h := moves (m.plot_const.place (PlanarRescaling.one.blend_plot a))
    (fun _ => p.bot.sharp.place _) (fun _ => p.top.sharp.place _) (j := j) (a := -1)
  rw [PlanarRescaling.blend_left] at h
  exact PlanarRescaling.blend_right .one a ▸ h (p.via _ m.place_one) 1

lemma cat (p : RepresentsMap D m j) {n : MovieMap.Movie Y Z} {k : CubeHom D y z}
    (q : RepresentsMap D n k) (a : AdjacentIntervals) : RepresentsMap D (m.cat n a) (k ⋄ j) := by
  refine RepresentsLocalMap.vert (t := a.left.hi) ?_ ?_
  · refine ((p.time a.left).within (s' := ⟨-1, a.left.hi, -1, 1⟩) (m.time_collaredAt a.left)
      (Inside.mk' a.left.floor le_rfl le_rfl le_rfl)).agree _ ?_
    exact fun _ h x _ q => (m.mate n).left (h.2.trans a.gap) (x, q)
  refine ((q.time a.right).within (s' := ⟨a.left.hi, 1, -1, 1⟩) (n.time_collaredAt a.right)
    (Inside.mk' a.gap a.right.ceil le_rfl le_rfl)).agree _ ?_
  exact fun _ h x _ q => (m.mate n).right h.1 (x, q)

private lemma flip {v w : ConormalField SpaceTime} {t x : ℝ} {q}
    (h : v (x, t, q) = w (x, t, q)) :
    transpose v (t, x, q) = transpose w (t, x, q) :=
  congrArg (fun u : SpaceTime →L[ℝ] TransversePlane => u ∘L swapTimeSpace) h

lemma stack (p : RepresentsMap D m j)
    {u v : Word B C} {U L : MovieMap.Tangle B C} {n : MovieMap.Movie U L} {k : CubeHom D u v}
    (q : RepresentsMap D n k) (e : m.rightEdge = n.leftEdge) (a : AdjacentIntervals) :
    RepresentsMap D (m.stack n e a) (stackLayoutIso D j k) := by
  refine RepresentsLocalMap.row (u := a.left.hi) ?_ ?_
  · refine ((p.fit a.left).within (s' := ⟨-1, 1, -1, a.left.hi⟩) (m.fit_collaredAt a.left)
      (Inside.mk' le_rfl le_rfl a.left.floor le_rfl)).agree _ ?_
    exact fun t _ _ h q => flip ((m.side_mate n e).left (h.2.trans a.gap) (t, q))
  refine ((q.fit a.right).within (s' := ⟨-1, 1, a.left.hi, 1⟩) (n.fit_collaredAt a.right)
    (Inside.mk' le_rfl le_rfl a.gap a.right.ceil)).agree _ ?_
  exact fun t _ _ h q => flip ((m.side_mate n e).right h.1 (t, q))

end RepresentsMap

variable (D)
include D

lemma ReadsWord.fit (p : ReadsWord X x) (a : Subinterval) : ReadsWord (X.fit a) x :=
  ((RepresentsMap.still (D := D) p).fit a).bot

lemma ReadsWord.place (p : ReadsWord X x) (a : PlanarRescaling) : ReadsWord (X.place a) x :=
  ((RepresentsMap.still (D := D) p).place a).bot

lemma ReadsWord.stack (p : ReadsWord X x) {u : Word B C} {U : MovieMap.Tangle B C}
    (q : ReadsWord U u) (e : X.rightEnd = U.leftEnd) (a : AdjacentIntervals) :
    ReadsWord (X.stack U e a) (x.cat u) :=
  ((RepresentsMap.still (D := D) p).stack (RepresentsMap.still q) (congrArg productRegion e) a).bot

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
