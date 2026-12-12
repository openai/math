import OAI.Geometry.Skein.SignedDisk.MovieMap.Isotopy

/-!
Planar rescaling transports fields and their ends and commutes with gluing.
-/

/-! Axial placements in y,z. -/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

variable {J K E F : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B C : OrientedBoundary}

structure RescalingMap (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  read : E → E
  smooth : ContDiff ℝ ∞ read
  derivative : E → E →L[ℝ] E
  hasFDerivAt (p) : HasFDerivAt read (derivative p) p
  onto (p) : Surjective (derivative p)

namespace RescalingMap

lemma ext {a b : RescalingMap E} (e : ∀ p, a.read p = b.read p) : a = b := by
  rcases a with ⟨f, s, d, h, u⟩
  rcases b with ⟨g, t, D, k, v⟩
  have e' : f = g := funext e
  subst g
  have r : d = D := funext fun p => (h p).unique (k p)
  subst D; rfl

variable (a b : RescalingMap E)

/-- Composition in placement order. -/
def comp : RescalingMap E where
  read := b.read ∘ a.read
  smooth := b.smooth.comp a.smooth
  derivative p := b.derivative (a.read p) ∘L a.derivative p
  hasFDerivAt p := (b.hasFDerivAt _).comp p (a.hasFDerivAt _)
  onto _ := (b.onto _).comp (a.onto _)

def one : RescalingMap E :=
  ⟨id, contDiff_id, fun _ => .id ℝ E, hasFDerivAt_id, fun _ => surjective_id⟩

def send (s : ConormalField E) : ConormalField E :=
  fun p => s (a.read p) ∘L a.derivative p

lemma support_send {s : ConormalField E} {p} : p ∈ support (a.send s) ↔ a.read p ∈ support s := by
  refine ⟨follow_support (D := a.derivative p) rfl, fun m h => m ?_⟩
  apply ContinuousLinearMap.ext
  intro w; obtain ⟨v, rfl⟩ := a.onto p w
  exact DFunLike.congr_fun h v

def up : RescalingMap (ℝ × E) where
  read p := (p.1, a.read p.2)
  smooth := contDiff_fst.prodMk (a.smooth.comp contDiff_snd)
  derivative p := (ContinuousLinearMap.fst ℝ ℝ E).prod ((a.derivative p.2).comp (.snd ℝ ℝ E))
  hasFDerivAt p := hasFDerivAt_fst.prodMk ((a.hasFDerivAt p.2).comp p hasFDerivAt_snd)
  onto p := by
    intro w; obtain ⟨v, e⟩ := a.onto p.2 w.2; exact ⟨(w.1, v), Prod.ext rfl e⟩

lemma restrict_up (s : ConormalField (ℝ × E)) (x) :
    restrict (a.up.send s) x = a.send (restrict s x) := rfl

lemma up_holds {s : ConormalField (ℝ × E)} {v x} (h : IsProductAt s x v) :
    IsProductAt (a.up.send s) x (a.send v) := by
  intro p; apply ContinuousLinearMap.ext; intro w
  exact h.apply (a.read p) (w.1, a.derivative p w.2)

structure plot (view : E → TransversePlane) (p : J → RescalingMap E) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : J × E => (p z.1).read z.2)
  tight (S) : IsCompact S → ∃ T, IsCompact T ∧
    ∀ i x, view ((p i).read x) ∈ S → view x ∈ T

lemma plot.up {view : E → TransversePlane} {p : J → RescalingMap E} (h : plot view p) :
    plot (fun x => view x.2) (fun i => (p i).up) := by
  refine ⟨contDiff_snd.fst.prodMk
    (h.smooth.comp (contDiff_fst.prodMk contDiff_snd.snd)), fun S k => ?_⟩
  obtain ⟨T, t, g⟩ := h.tight S k
  exact ⟨T, t, fun i x => g i x.2⟩

end RescalingMap

lemma BoundedFamily.read {s : J → ConormalField E} {view : E → TransversePlane}
    (h : BoundedFamily view s)
    {p : J → RescalingMap E} (d : RescalingMap.plot view p) :
    BoundedFamily view (fun i => (p i).send (s i)) := by
  refine ⟨h.regularFamily.submersion (fun i => (p i).read) (fun i => (p i).derivative) d.smooth
    (fun i => (p i).hasFDerivAt) (fun i => (p i).onto) (fun _ _ => rfl), ?_⟩
  obtain ⟨S, c, g⟩ := h.uniformlyBounded
  obtain ⟨T, k, m⟩ := d.tight S c
  exact ⟨T, k, fun i x n => m i x (g i ((p i).support_send.mp n))⟩

lemma ProductEnds.read {ι : Type} {s : ι → ConormalField (ℝ × E)} (h : ProductEnds s)
    (p : ι → RescalingMap E) :
    ProductEnds (fun i => (p i).up.send (s i)) :=
  .of_rays fun b => (h.rays b).mono fun _ f i => (p i).up_holds (f i)

lemma TangleFamily.read {s : J → ConormalField Space} (h : TangleFamily s)
    {p : J → RescalingMap TransversePlane}
    (d : RescalingMap.plot id p) : TangleFamily (fun i => (p i).up.send (s i)) :=
  ⟨h.toBoundedFamily.read d.up, h.productEnds.read _⟩

lemma MovieFamily.read {s : J → ConormalField SpaceTime} (h : MovieFamily s)
    {p : J → RescalingMap TransversePlane}
    (d : RescalingMap.plot id p) : MovieFamily (fun i => (p i).up.up.send (s i)) :=
  ⟨h.toBoundedFamily.read d.up.up, h.productEnds.read _, h.side.read (fun i => (p i).up)⟩

lemma TransverseSlices.read {s : ConormalField (ℝ × E)} (h : TransverseSlices s)
    (p : RescalingMap E) :
    TransverseSlices (p.up.send s) := by
  intro t x m
  rw [p.restrict_up]
  exact (h t (p.read x) (p.up.support_send.mp m)).comp (p.onto x)

/-- Axis-aligned placement. -/
@[ext] structure PlanarRescaling where
  y : Scale
  z : Scale

namespace PlanarRescaling

variable (a b : PlanarRescaling)

def one : PlanarRescaling := ⟨.one, .one⟩

def comp : PlanarRescaling := ⟨a.y.comp b.y, a.z.comp b.z⟩

def inv : PlanarRescaling := ⟨a.y.inv, a.z.inv⟩

def atQ (p : TransversePlane) : TransversePlane := (a.y.atX p.1, a.z.atX p.2)

def D : TransversePlane →L[ℝ] TransversePlane :=
  (a.y.D.comp (.fst ℝ ℝ ℝ)).prod (a.z.D.comp (.snd ℝ ℝ ℝ))

lemma smooth : ContDiff ℝ ∞ a.atQ :=
  (a.y.smooth_const.atX contDiff_fst).prodMk (a.z.smooth_const.atX contDiff_snd)

lemma has (p) : HasFDerivAt a.atQ a.D p :=
  ((a.y.has p.1).comp p hasFDerivAt_fst).prodMk ((a.z.has p.2).comp p hasFDerivAt_snd)

abbrev read := a.inv.atQ

lemma D_onto : Surjective a.D := by
  intro q
  obtain ⟨x, r⟩ := a.y.D_onto q.1
  obtain ⟨z, s⟩ := a.z.D_onto q.2
  exact ⟨(x, z), Prod.ext r s⟩

lemma det_pos : 0 < a.D.toLinearMap.det := by
  change 0 < LinearMap.det (LinearMap.prodMap
    (a.y.radius • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (a.z.radius • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)))
  rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id,
    mul_one, mul_one]
  exact mul_pos (pow_pos a.y.pos _) (pow_pos a.z.pos _)

lemma read_at (p) : a.read (a.atQ p) = p :=
  Prod.ext (a.y.read_at _) (a.z.read_at _)

lemma at_read (p) : a.atQ (a.read p) = p :=
  Prod.ext (a.y.at_read _) (a.z.at_read _)

lemma comp_at (p) : (a.comp b).atQ p = a.atQ (b.atQ p) :=
  Prod.ext (a.y.comp_at ..) (a.z.comp_at ..)

def rescalingMap : RescalingMap TransversePlane :=
  ⟨a.read, a.inv.smooth, fun _ => a.inv.D, a.inv.has,
    fun _ => a.inv.D_onto⟩

abbrev dot := a.rescalingMap.send

abbrev strand := a.rescalingMap.up.send

abbrev movieField := a.rescalingMap.up.up.send

lemma rescalingMap_comp : (a.comp b).rescalingMap = a.rescalingMap.comp b.rescalingMap :=
  RescalingMap.ext fun _ => Prod.ext (a.y.comp_read ..) (a.z.comp_read ..)

lemma one_at (p) : one.atQ p = p :=
  Prod.ext (Scale.one_at _) (Scale.one_at _)

lemma rescalingMap_one : one.rescalingMap = .one := RescalingMap.ext fun p =>
  (one_at _).symm.trans (one.at_read p)

lemma support_dot {s : ConormalField TransversePlane} {p} :
    p ∈ support (a.dot s) ↔ a.read p ∈ support s :=
  a.rescalingMap.support_send

lemma support_strand {s : ConormalField Space} {x p} :
    (x, p) ∈ support (a.strand s) ↔ (x, a.read p) ∈ support s := a.rescalingMap.up.support_send

lemma support_movieField {s : ConormalField SpaceTime} {t x p} :
    (t, x, p) ∈ support (a.movieField s) ↔ (t, x, a.read p) ∈ support s :=
      a.rescalingMap.up.up.support_send

lemma boundaryOfType_dot {s : ConormalField TransversePlane} (h : HasBoundary s A) :
    HasBoundary (a.dot s) A := by
  obtain ⟨pts, m, o, e⟩ := h
  refine ⟨a.atQ ∘ pts, ?_, fun _ _ r => a.y.mono (o r), fun i => ?_⟩
  · ext p; rw [support_dot, m]
    constructor
    · rintro ⟨i, k⟩; exact ⟨i, (congrArg a.atQ k).trans (a.at_read p)⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, (a.read_at _).symm⟩
  have k : (a.dot s ((a.atQ ∘ pts) i)).toLinearMap =
      (s (pts i)).toLinearMap.comp a.inv.D.toLinearMap := by
    change (s (a.read (a.atQ (pts i))) ∘L a.inv.D).toLinearMap = _
    rw [read_at]; rfl
  rw [k, LinearMap.det_comp]
  specialize e i
  split at e
  · rw [ite_eq_left (by assumption)]
    exact mul_pos e a.inv.det_pos
  · rw [ite_eq_right (by assumption)]
    exact mul_neg_of_neg_of_pos e a.inv.det_pos

lemma via_strand {s : ConormalField Space} (h : PreservesOrder s A) :
    PreservesOrder (a.strand s) A :=
  fun x => ⟨a.boundaryOfType_dot (h x).1,
    fun _ m => a.support_dot.mpr ((h x).2 _ (a.support_strand.mp m))⟩

structure plot (p : J → PlanarRescaling) : Prop where
  y : Scale.smooth (fun i => (p i).y)
  z : Scale.smooth (fun i => (p i).z)
  tight (S) : IsCompact S → ∃ T, IsCompact T ∧ ∀ i, MapsTo (p i).atQ S T

lemma plot_const : plot (fun _ : J => a) :=
  ⟨a.y.smooth_const, a.z.smooth_const,
    fun _ c => ⟨_, c.image a.smooth.continuous, fun _ => mapsTo_image _ _⟩⟩

lemma plot.comp {p : J → PlanarRescaling} (h : plot p) {f : K → J} (d : ContDiff ℝ ∞ f) :
    plot (p ∘ f) := by
  refine ⟨h.y.comp d, h.z.comp d, fun S c => ?_⟩
  obtain ⟨T, k, g⟩ := h.tight S c
  exact ⟨T, k, fun _ => g _⟩

lemma plot.rescalingMap {p : J → PlanarRescaling} (h : plot p) :
    RescalingMap.plot id (fun i => (p i).rescalingMap) := by
  refine ⟨((h.y.inv.comp contDiff_fst).atX contDiff_snd.fst).prodMk
    ((h.z.inv.comp contDiff_fst).atX contDiff_snd.snd), fun S c => ?_⟩
  obtain ⟨T, k, g⟩ := h.tight S c
  refine ⟨T, k, fun i x m => ?_⟩
  rw [← (p i).at_read x]
  exact g i m

def blend (t : ℝ) : PlanarRescaling :=
  ⟨a.y.blend b.y t, a.z.blend b.z t⟩

lemma blend_left : a.blend b (-1) = a :=
  PlanarRescaling.ext (Scale.blend_left ..) (Scale.blend_left ..)

lemma blend_right : a.blend b 1 = b :=
  PlanarRescaling.ext (Scale.blend_right ..) (Scale.blend_right ..)

lemma blend_at (t p) : (a.blend b t).atQ p = mix (a.atQ p) (b.atQ p) t :=
  Prod.ext (Scale.blend_at ..) (Scale.blend_at ..)

lemma blend_plot : plot (a.blend b) := by
  refine ⟨Scale.blend_smooth .., Scale.blend_smooth .., fun S c => ?_⟩
  let f (z : TransversePlane × ℝ) := (1-z.2) • a.atQ z.1 + z.2 • b.atQ z.1
  have d : Continuous f := ((continuous_const.sub continuous_snd).smul
    (a.smooth.continuous.comp continuous_fst)).add
      (continuous_snd.smul (b.smooth.continuous.comp continuous_fst))
  exact ⟨_, (c.prod isCompact_Icc).image d, fun t p m =>
    ⟨(p, weight t), ⟨m, weight_mem t⟩, (blend_at ..).symm⟩⟩

end PlanarRescaling

variable {X Y : Tangle A B}

def Tangle.place (X : Tangle A B) (a : PlanarRescaling) : Tangle A B :=
  ⟨a.strand X.field, X.tangleFamily.read a.plot_const.rescalingMap,
    a.boundaryOfType_dot X.west, a.boundaryOfType_dot X.east⟩

def Movie.place (m : Movie X Y) (a : PlanarRescaling) : Movie (X.place a) (Y.place a) :=
  ⟨a.movieField m.field, m.movieFamily.read a.plot_const.rescalingMap,
    a.via_strand m.west, a.via_strand m.east,
    by have e := congrArg a.strand m.bottom; exact e,
    by have e := congrArg a.strand m.top_eq; exact e⟩

def Isotopy.place (m : Isotopy X Y) (a : PlanarRescaling) : Isotopy (X.place a) (Y.place a) :=
  ⟨m.toMovie.place a, m.transverseSlices.read _⟩

lemma Tangle.IsFamily.place {X : J → Tangle A B} (h : Tangle.IsFamily X)
    {p : J → PlanarRescaling} (d : PlanarRescaling.plot p) :
    Tangle.IsFamily (fun i => (X i).place (p i)) := h.tangleFamily.read d.rescalingMap

lemma Movie.IsFamily.place {X Y : J → Tangle A B} {m : ∀ i, Movie (X i) (Y i)}
    (h : Movie.IsFamily m) {p : J → PlanarRescaling} (d : PlanarRescaling.plot p) :
    Movie.IsFamily (fun i => (m i).place (p i)) := h.movieFamily.read d.rescalingMap

lemma Tangle.place_one (X : Tangle A B) : X.place .one = X := by
  apply Tangle.ext
  change PlanarRescaling.one.rescalingMap.up.send X.field = _
  rw [PlanarRescaling.rescalingMap_one]; rfl

lemma Tangle.place_place (X : Tangle A B) (a b : PlanarRescaling) :
    (X.place b).place a = X.place (a.comp b) := by
  apply Tangle.ext
  change _ = (a.comp b).rescalingMap.up.send X.field
  rw [PlanarRescaling.rescalingMap_comp]; rfl

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

variable {J K E F : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B C : OrientedBoundary}

@[ext] structure Ends (A : OrientedBoundary) where
  field : ConormalField TransversePlane
  edge : HasBoundary field A

namespace Ends

abbrev plot (X : J → Ends A) := BoundedFamily id (fun i => (X i).field)

variable (X : Ends A)

def pts : Fin A.n → TransversePlane := X.edge.choose

lemma marked : support X.field = range X.pts := X.edge.choose_spec.1

lemma support_pt (i) : X.pts i ∈ support X.field := X.marked ▸ mem_range_self _

lemma increasing : StrictMono (fun i => (X.pts i).1) := X.edge.choose_spec.2.1

lemma char (i) :
    if A.directions i then 0 < (X.field (X.pts i)).toLinearMap.det
      else (X.field (X.pts i)).toLinearMap.det < 0 :=
  X.edge.choose_spec.2.2 i

lemma ker {p} (m : p ∈ support X.field) : Injective (X.field p) :=
  (LinearMap.injective_iff_surjective (f := (X.field p).toLinearMap)).mpr (X.edge.rank m)

lemma via {ι : Type} [Finite ι] (x : J → Ends A) (p : J → ι → TransversePlane)
    (m : ∀ j, support (x j).field = range (p j))
    (inj : ∀ j, Injective (p j))
    (d : ∀ i, ContDiff ℝ ∞ (fun j => p j i))
    (c : ∀ i, ContDiff ℝ ∞ (fun j => (x j).field (p j i)))
    (b : ∃ S, IsCompact S ∧ ∀ j i, p j i ∈ S) : plot x := by
  have a (j q i) : q ≠ p j i → ∀ᶠ z in 𝓝 (j, q), z.2 ≠ p z.1 i :=
    fun e => (isOpen_ne_fun continuous_snd ((d i).continuous.comp continuous_fst)).eventually_mem e
  obtain ⟨S, k, r⟩ := b
  refine ⟨?_, S, k, ?_⟩
  · intro j q
    refine ⟨fun n => ?_, (x j).edge.rank, fun mp => ?_⟩
    · have u (i) := a j q i (fun e => n (show q ∈ support (x j).field from
        (m j).symm ▸ ⟨i, e.symm⟩))
      filter_upwards [eventually_all.mpr u] with z g
      change z.2 ∉ support (x z.1).field
      rw [m]; rintro ⟨i, e⟩; exact g i e.symm
    · change q ∈ support (x j).field at mp
      rw [m] at mp
      obtain ⟨i, rfl⟩ := mp
      have u (l : {l : ι // l ≠ i}) := a j (p j i) l.1
        (fun e => l.2 (inj j e.symm))
      have loc : ∀ᶠ z in 𝓝 (j, p j i), z.2 ∈ support (x z.1).field → z.2 = p z.1 i := by
        filter_upwards [eventually_all.mpr u] with z g
        rw [m]
        rintro ⟨l, e⟩
        by_cases k : l = i
        · subst l; exact e.symm
        exact (g ⟨l, k⟩ e.symm).elim
      let f (z : J × TransversePlane) := (x z.1).field (p z.1 i) (z.2 - p z.1 i)
      refine ⟨f, smoothNear_of_contDiff (((c i).comp contDiff_fst).clm_apply
        (contDiff_snd.sub ((d i).comp contDiff_fst))), ?_, ?_⟩
      · filter_upwards [loc] with z h
        have mm : p z.1 i ∈ support (x z.1).field := (m z.1).symm ▸ mem_range_self _
        unfold f
        rw [map_eq_zero_iff _ ((x z.1).ker mm), sub_eq_zero]
        exact ⟨h, fun e => e.symm ▸ mm⟩
      · filter_upwards [loc] with ⟨t, w⟩ h hm
        obtain rfl : w = p t i := h hm
        exact ((x t).field (p t i)).hasFDerivAt.comp (p t i)
          ((hasFDerivAt_id _).sub_const (p t i)) |>.fderiv
  · intro j
    rw [m]
    rintro _ ⟨i, rfl⟩
    exact r j i

lemma plot_const : plot (fun _ : J => X) :=
  via _ (fun _ => X.pts) (fun _ => X.marked)
    (fun _ _ _ e => X.increasing.injective (congrArg Prod.fst e))
    (fun _ => contDiff_const) (fun _ => contDiff_const)
    ⟨_, (finite_range X.pts).isCompact, fun _ _ => mem_range_self _⟩

def strand : Tangle A A :=
  ⟨productRegion X.field, ⟨X.plot_const.productRegion, productEnds_productRegion
        (fun _ => X.field)⟩, X.edge, X.edge⟩

def pointField {ι : Type} (p : ι → TransversePlane) (d : ι → TransversePlane →L[ℝ] TransversePlane) :
    ConormalField TransversePlane :=
  fun x => if h : x ∈ range p then d (Classical.choose h) else 0

lemma pointField_apply {ι : Type} {p : ι → TransversePlane} (h : Injective p)
    (d : ι → TransversePlane →L[ℝ] TransversePlane) (i) : pointField p d (p i) = d i := by
  unfold pointField
  rw [dite_eq_left (mem_range_self i)]
  exact congrArg d (h (Classical.choose_spec (mem_range_self i)))

def build (p : Fin A.n → TransversePlane) (d : Fin A.n → TransversePlane →L[ℝ] TransversePlane)
    (h : StrictMono (fun i => (p i).1))
    (c : ∀ i, if A.directions i then 0 < (d i).toLinearMap.det else (d i).toLinearMap.det < 0) :
    Ends A where
  field := pointField p d
  edge := by
    have k : Injective p := fun _ _ e => h.injective (congrArg Prod.fst e)
    refine ⟨p, ?_, h, fun i => by rw [pointField_apply k]; exact c i⟩
    ext x; constructor
    · intro m; by_contra n; exact m (dite_eq_right n)
    · rintro ⟨i, rfl⟩
      rw [mem_support, pointField_apply k]
      intro e; specialize c i
      rw [e, show (0 : TransversePlane →L[ℝ] TransversePlane).toLinearMap = 0 from rfl,
          LinearMap.det_zero,
        zero_pow (Module.finrank_pos (R := ℝ) (M := TransversePlane)).ne'] at c
      split at c <;> exact lt_irrefl _ c

def empty : Ends nil :=
  ⟨0,Fin.elim0,by ext x; exact ⟨fun n => (n rfl).elim, by rintro ⟨i,_⟩; exact Fin.elim0 i⟩,
    fun {i} => Fin.elim0 i, fun i => Fin.elim0 i⟩

end Ends

def Tangle.source (X : Tangle A B) : Ends A := ⟨_, X.west⟩

def Tangle.target (X : Tangle A B) : Ends B := ⟨_, X.east⟩

def Tangle.empty : Tangle nil nil := Ends.empty.strand

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

variable {J K E F : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B C : OrientedBoundary}

namespace AdjacentIntervals

abbrev row (a : AdjacentIntervals) (s t : ConormalField SpaceTime) :=
  transpose (a.join (transpose s) (transpose t))

lemma row_send (a : AdjacentIntervals) (b : Scale) (s t : ConormalField SpaceTime) :
    a.row (b.send s) (b.send t) = b.send (a.row s t) := rfl

lemma row_productRegion (a : AdjacentIntervals) (s t : ConormalField Space) :
    a.row (productRegion s) (productRegion t) = productRegion (a.join s t) := rfl

lemma row_add (a : AdjacentIntervals) (s t u v : ConormalField SpaceTime) :
    a.row (s+u) (t+v) = a.row s t + a.row u v := by
  change transpose (a.join (transpose s + transpose u) (transpose t + transpose v)) = _
  rw [join_add]; rfl

lemma row_sub (a : AdjacentIntervals) (s t u v : ConormalField SpaceTime) :
    a.row (s-u) (t-v) = a.row s t - a.row u v := by
  rw [eq_sub_iff_add_eq, ← row_add, sub_add_cancel, sub_add_cancel]

lemma interchange (a b : AdjacentIntervals) (s t u v : ConormalField SpaceTime) :
    a.row (b.join s u) (b.join t v) = b.join (a.row s t) (a.row u v) := by
  unfold join
  rw [row_sub, row_add, row_send, row_send, row_productRegion]; rfl

end AdjacentIntervals

namespace Movie

variable {X Y Z : Tangle A B}

variable {U V' W : Tangle B C}
  (m : Movie X Y) (n : Movie Y Z) (p : Movie U V') (q : Movie V' W)

lemma match_cat (h : m.rightEdge = p.leftEdge) (k : n.rightEdge = q.leftEdge)
    (b : AdjacentIntervals) :
    (m.cat n b).rightEdge = (p.cat q b).leftEdge := by
  have f := congrArg₂ b.join h k
  exact f

lemma stack_cat (h : m.rightEdge = p.leftEdge) (k : n.rightEdge = q.leftEdge)
    (a b : AdjacentIntervals) :
    (m.cat n b).stack (p.cat q b) (m.match_cat n p q h k b) a =
      (m.stack p h a).cat (n.stack q k a) b :=
  Movie.ext (a.interchange b m.field p.field n.field q.field)

end Movie

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
