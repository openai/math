import OAI.Geometry.Manifold.CylinderOrientations
import OAI.Geometry.Skein.FramedFamily.OrientedIsomorphisms
import OAI.Geometry.Skein.TangentDirections
import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.LocalStrands

/-!
A positive axial coordinate straightens a strand in a neighborhood of a crossing.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open Manifold.TangentOrientation Manifold.Cutting
variable {n k : ℕ} {A B : OpenManifold n} {K : OpenManifold k} {u : Orientation.Field A}
  {v : Orientation.Field B}

lemma slice_positive {f} {z : K.X × A.X}
    (h : SmoothAt (K.prod A) B f z) (b : Manifold.Orientation.PreservesOrientationAt u v
        (fun y => f (z.1, y)) z.2) :
    ∀ᶠ q : K.X × A.X in 𝓝 z, Manifold.Orientation.PreservesOrientationAt u v
      (fun y => f (q.1, y)) q.2 := by
  have g : SmoothAt ((K.prod A).prod A) B
      (fun s => f (s.1.1, s.2)) (z, z.2) :=
    PlotAt.post (PlotAt.post smoothAt_fst smoothAt_fst |>.pair smoothAt_snd) h
  filter_upwards [Manifold.Orientation.stable_positiveAt u v (P := K.prod A)
      (fun q y => f (q.1, y)) Prod.snd (p := z) g.atPoint smoothAt_snd.atPoint b.regular,
    localDiffeoAt_slice_near h b.regular] with q e a
  exact (e a).mpr b

lemma slice_germ {p : P} {x : A.X} {f : P → A.X → K.X} {g : P.E × A.X → K.X}
    {s : Set P.E} (e : ∀ᶠ z : P × A.X in 𝓝 (p, x), z.1.val ∈ s →
      g (z.1.val, z.2) = f z.1 z.2) :
    ∀ᶠ z : P × A.X in 𝓝 (p, x), z.1.val ∈ s →
      (fun y => g (z.1.val, y)) =ᶠ[𝓝 z.2] f z.1 := by
  filter_upwards [eventually_eventually_nhds.mpr e] with z e m
  have t : Tendsto (Prod.mk z.1) (𝓝 z.2) (𝓝 z) :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact (t.eventually e).mono fun _ k => k m

lemma plot_positive {p : P} {x : A.X} {f}
    (h : PlotAt A B f p x) (b : Manifold.Orientation.PreservesOrientationAt u v (f p) x) :
    ∀ᶠ z : P × A.X in 𝓝 (p, x), Manifold.Orientation.PreservesOrientationAt u v (f z.1) z.2 := by
  apply eventually_prod_of_pieces
  filter_upwards [h] with s k i
  obtain ⟨g, h, e⟩ := k i
  filter_upwards [slice_germ (K := B) e, (PlotAt.pv (A := A)).eventually (slice_positive h
    (b.germ ((slice_germ (K := B) e).self_of_nhds i).symm))] with z e h m
  exact h.germ (e m)

abbrev coordinateField : Orientation.Field PortSpace :=
  Manifold.Orientation.rightFirst (Manifold.Collars.euclidean 2).orientation
    Manifold.Orientation.realOrientation

abbrev coordinateOrientation : ModelOrientation PortCoordinates 3 :=
  coordinateField.field (0 : PortCoordinates)

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

/-! Offsets and triangular coordinate maps. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open Manifold.TangentOrientation Manifold.Cutting FramedInsertion

abbrev ChartSpace : OpenManifold 3 := .self PortCoordinates PortSpace.atlas.dim

abbrev chartOrientation : Orientation.Field ChartSpace :=
  AtlasOrientation.VectorSpace.constant ChartSpace.atlas.dim coordinateOrientation

def lineDirection (i : Bool) : PortCoordinates :=
  (pair ((if i then 1/4 else -(1/4)), 0), 1)

def up : PortCoordinates := (pair (0, 1), 0)

abbrev axialProjection := ContinuousLinearMap.snd ℝ Plane ℝ

def run (i : Bool) : PortCoordinates →L[ℝ] ℝ where
  toFun v := if i then v.2 / 2 + 2 * v.1 0 else v.2 / 2 - 2 * v.1 0
  map_add' a b := by cases i <;> simp <;> ring
  map_smul' a b := by cases i <;> simp <;> ring
  cont := by cases i <;> dsimp <;> fun_prop

lemma run_eq (i) (v : PortCoordinates) :
    run i v = if i then v.2 / 2 + 2 * v.1 0 else v.2 / 2 - 2 * v.1 0 := rfl

def altitude : PortCoordinates →L[ℝ] ℝ where
  toFun v := v.1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

lemma run_lineDirection (i j) : run i (lineDirection j) = if i = j then 1 else 0 := by
  cases i <;> cases j <;> norm_num [run_eq, lineDirection, pair_fst]

lemma run_self (i) : run i (lineDirection i) = 1 := (run_lineDirection ..).trans (ite_eq_left rfl)

lemma run_up (i) : run i up = 0 := by cases i <;> norm_num [run_eq, up, pair_fst]

lemma alt_lineDirection (i) : altitude (lineDirection i) = 0 := rfl

lemma alt_up : altitude up = 1 := rfl

lemma axialProjection_lineDirection (i) : axialProjection (lineDirection i) = 1 := rfl

lemma portCoordinates_ext {v w : PortCoordinates}
    (r : ∀ i, run i v = run i w) (z : altitude v = altitude w) : v = w := by
  have a := r false
  have b := r true
  simp only [run_eq, Bool.false_eq_true,↓reduceIte] at a b
  apply Prod.ext
  · ext i
    fin_cases i
    · change v.1 0 = w.1 0
      linarith
    · exact z
  · linarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Admissible initial coordinate derivative for the two wires. -/
structure PositiveCoordinates (o : ModelOrientation E 3) (w : Bool → E →L[ℝ] Plane)
    (f : E →L[ℝ] PortCoordinates) : Prop where
  pos : OrientedIso o coordinateOrientation f
  positiveProjection (i) : OrientedIso o coordinateOrientation ((w i).prod (axialProjection.comp f))
  along (i v) : w i v = 0 → f v = axialProjection (f v) • lineDirection i

variable [FiniteDimensional ℝ E]

lemma exists_axial_coordinate_iff (dim : Module.finrank ℝ E = 3)
    {o : ModelOrientation E 3} {w : E →L[ℝ] Plane} {a : E →L[ℝ] ℝ}
    (h : OrientedIso o coordinateOrientation (w.prod a)) {v : E} (z : w v = 0) (e : a v = 1)
    (b : E →L[ℝ] ℝ) :
    OrientedIso o coordinateOrientation (w.prod b) ↔ 0 < b v :=
  (h.pivot dim (b-a) v (M := w.prod b) (by
    intro y
    simp [z,e])).1.trans (by simp [e])

namespace PositiveCoordinates
variable {o : ModelOrientation E 3} {w : Bool → E →L[ℝ] Plane}
  {f g : E →L[ℝ] PortCoordinates}

omit [FiniteDimensional ℝ E] in
lemma tangent_direction (h : PositiveCoordinates o w f) (i : Bool) :
    ∃ v, f v = lineDirection i ∧ w i v = 0 := by
  obtain ⟨v, a⟩ := (h.positiveProjection i).bij.2 (0, 1)
  change (w i v, axialProjection (f v)) = (0, 1) at a
  obtain ⟨z, t⟩ := Prod.mk.inj a
  exact ⟨v, (h.along _ _ z).trans (by rw [t, one_smul]), z⟩

variable (dim : Module.finrank ℝ E = 3)
include dim

lemma transverse_bijective (h : PositiveCoordinates o w f) (i : Bool) :
    Bijective ((w i).prod ((run i).comp f)) := by
  obtain ⟨v, t, z⟩ := h.tangent_direction i
  apply ((exists_axial_coordinate_iff dim (h.positiveProjection i) z (show axialProjection (f v) = 1 by rw [t]; rfl)
    ((run i).comp f)).mpr ?_).bij
  simp [t, run_self]

lemma relevel (h : OrientedIso o coordinateOrientation f)
    (top : ∀ v, altitude (g v) = altitude (f v))
    (rails : ∀ i, ∃ v, f v = lineDirection i ∧ ∃ r : ℝ, 0 < r ∧ g v = r • lineDirection i) :
    OrientedIso o coordinateOrientation g := by
  let d (i) := (run i).comp g - (run i).comp f
  let f' := f + (d false).smulRight (lineDirection false)
  have eq v : g v = f' v + d true v • lineDirection true := by
    apply portCoordinates_ext
    · rintro (_|_) <;> simp [f',d,run_lineDirection]
    · simp [f', alt_lineDirection, top]
  have b : OrientedIso o coordinateOrientation f' := by
    obtain ⟨v, e, r, p, a⟩ := rails false
    apply (h.pivot dim (d false) v (M := f') (fun _ => by rw [e]; rfl)).1.mpr
    simpa [d, a, e, run_self] using p
  obtain ⟨v, e, r, p, a⟩ := rails true
  have u : f' v = lineDirection true := by simp [f',d,a,e,run_lineDirection]
  apply (b.pivot dim (d true) v (M := g) (fun y => by rw [u]; exact eq y)).1.mpr
  simpa [d, a, e, run_self] using p

lemma redirect (h : PositiveCoordinates o w f) (k : ∀ i,
    OrientedIso o coordinateOrientation ((w i).prod (axialProjection.comp g)))
    (r : ∀ i v, w i v = 0 → g v = axialProjection (g v) • lineDirection i) :
    OrientedIso o coordinateOrientation
      (g + (altitude.comp f - altitude.comp g).smulRight up) := by
  apply relevel dim h.pos
  · simp [alt_up]
  · intro i
    obtain ⟨v, a, b⟩ := h.tangent_direction i
    have p := (exists_axial_coordinate_iff dim (h.positiveProjection i) b
      (show axialProjection (f v) = 1 by rw [a]; rfl) _).mp (k i)
    exact ⟨v, a, axialProjection (g v), p, by
      rw [add_apply]
      have z : altitude (g v) = 0 := by rw [r i v b,map_smul,alt_lineDirection,smul_zero]
      simp only [ContinuousLinearMap.smulRight_apply, sub_apply,
        ContinuousLinearMap.comp_apply, a, z, alt_lineDirection, sub_self, zero_smul]
      rw [add_zero]; exact r i v b⟩

lemma blend (h : PositiveCoordinates o w f) (k : PositiveCoordinates o w g)
    {a b : ℝ} (t : 0 ≤ a) (u : 0 ≤ b) (e : a + b = 1) :
    PositiveCoordinates o w (a • f + b • g) := by
  set c := a • f + b • g with dc
  have r i : OrientedIso o coordinateOrientation ((w i).prod (axialProjection.comp c)) := by
    obtain ⟨v, j, z⟩ := h.tangent_direction i
    have ch := exists_axial_coordinate_iff dim (h.positiveProjection i) z (show axialProjection (f v) = 1 by rw [j]; rfl)
    have p : 0 < axialProjection (g v) := (ch _).mp (k.positiveProjection i)
    apply (ch _).mpr
    simp only [c, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, map_add, map_smul, j, axialProjection_lineDirection, smul_eq_mul, mul_one]
    rcases u.eq_or_lt with m|m
    · rw [← m] at e ⊢
      linarith
    exact add_pos_of_nonneg_of_pos t (mul_pos m p)
  have l i v (z : w i v = 0) : c v = axialProjection (c v) • lineDirection i := by
    change a • f v + b • g v = axialProjection (a • f v + b • g v) • _
    rw [map_add, map_smul, map_smul, add_smul, smul_assoc, smul_assoc,
      ← h.along i v z, ← k.along i v z]

  refine ⟨?_, r, l⟩
  have W := OrientedIso.blend dim (redirect dim h r l) (redirect dim k r l)
      (altitude.comp g - altitude.comp f) up (by intro y; simp; module) a b t u e
  convert W using 1
  apply ContinuousLinearMap.ext
  intro y
  simp only [add_apply, smul_apply, smul_add,
    ContinuousLinearMap.smulRight_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_smul]
  have endgame :
      a * (altitude (f y) - altitude (c y)) + b * (altitude (g y) - altitude (c y)) = 0 := by
    simp only [dc, add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
    linear_combination -(a * altitude (f y) + b * altitude (g y)) * e
  rw [add_add_add_comm, ← add_smul, e, one_smul, ← add_smul, endgame, zero_smul, add_zero]

end PositiveCoordinates
end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

/-! Initial oriented axes. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open Manifold.TangentOrientation Manifold.Cutting

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = 3)
include dim

lemma exists_axial_coordinate (o : ModelOrientation E 3) {w : E →L[ℝ] Plane} (s : Surjective w) :
    ∃ a : E →L[ℝ] ℝ, OrientedIso o coordinateOrientation (w.prod a) := by
  let W := w.toLinearMap
  have p := W.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr s, finrank_top, show Module.finrank ℝ Plane =
      2 from (TangleCategory.Euclidean 2).atlas.dim, dim] at p
  let e : LinearMap.ker W ≃ₗ[ℝ] ℝ :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_self]; omega)
  obtain ⟨f, r⟩ := e.toLinearMap.exists_extend
  let a := f.toContinuousLinearMap
  have i : Injective (w.prod a) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    let z : LinearMap.ker W := ⟨v, LinearMap.mem_ker.mpr (congrArg Prod.fst h)⟩
    have h1 : e z = 0 := (DFunLike.congr_fun r z).symm.trans (congrArg Prod.snd h)
    exact congrArg Subtype.val ((map_eq_zero_iff e e.injective).mp h1)
  have b : Bijective (w.prod a) := ⟨i, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (w.prod a).toLinearMap) (dim.trans PortSpace.atlas.dim.symm)).mp i⟩
  rcases OrientedIso.cases dim o coordinateOrientation b with j|j
  · exact ⟨_, j⟩
  refine ⟨-a, ?_⟩
  obtain ⟨v, h⟩ := b.2 (0, 1)
  have q : OrientedIso (-o) (-coordinateOrientation) (w.prod (-a)) := by
    apply (j.pivot dim (-a-a) v _).2.mpr
    · have hv : a v = 1 := congrArg Prod.snd h
      norm_num [hv]
    · intro y; rw [h]; simp
  simpa only [neg_neg o, neg_neg coordinateOrientation] using q.neg

private lemma commutingSquare {v : Bool → E} (i : LinearIndependent ℝ v) :
    ∃ e : E ≃ₗ[ℝ] PortCoordinates, ∀ j, e (v j) = lineDirection j := by
  have ri : LinearIndependent ℝ lineDirection := by
    apply Fintype.linearIndependent_iff.mpr
    intro f s j
    have p := congrArg (run j) s
    cases j <;> simpa [run_lineDirection] using p
  let a : E ≃ₗ[ℝ] PortCoordinates :=
    LinearEquiv.ofFinrankEq _ _ (dim.trans PortSpace.atlas.dim.symm)
  have ii : LinearIndependent ℝ (a ∘ v) := i.map' a.toLinearMap
    (LinearMap.ker_eq_bot.mpr a.injective)
  obtain ⟨e, g⟩ := Submodule.exists_linearEquiv_restrict_eq
    (ii.linearCombinationEquiv.symm.trans ri.linearCombinationEquiv)
  refine ⟨a.trans e, fun j => ?_⟩
  have h := g (ii.linearCombinationEquiv (Finsupp.single j 1))
  simpa [LinearIndependent.linearCombinationEquiv_apply_coe] using h.symm

private lemma frame (o : ModelOrientation E 3) {v : Bool → E} (i : LinearIndependent ℝ v) :
    ∃ f : E →L[ℝ] PortCoordinates, OrientedIso o coordinateOrientation f ∧ ∀ j, f (v j) =
      lineDirection j := by
  obtain ⟨e, h⟩ := commutingSquare dim i
  let f := e.toLinearMap.toContinuousLinearMap
  have r j : f (v j) = lineDirection j := h j
  have b : Bijective f := e.bijective
  rcases OrientedIso.cases dim o coordinateOrientation b with t|t
  · exact ⟨f, t, r⟩
  let u := altitude.comp f
  obtain ⟨z, g⟩ := b.2 up
  let f' := f + (-u-u).smulRight up
  have t' := (t.pivot dim (-u-u) z (M := f') (by intro; rw [g]; rfl)).2.mpr
      (by norm_num [u, g, alt_up])
  exact ⟨f',by simpa only [neg_neg o,neg_neg coordinateOrientation] using t'.neg,
    fun j => by simp [f',u,r,alt_lineDirection]⟩

lemma positiveCoordinates_exists (o : ModelOrientation E 3) {w : Bool → E →L[ℝ] Plane}
    (s : ∀ i, Surjective (w i))
    (ind : ∀ z, w false z = 0 → w true z = 0 → z = 0) :
    ∃ f, PositiveCoordinates o w f := by
  choose a h using fun i => exists_axial_coordinate dim o (s i)
  choose v t using fun i => (h i).bij.2 (0, 1)
  have z i : w i (v i) = 0 := by have e := congrArg Prod.fst (t i); exact e
  have r i : a i (v i) = 1 := by have e := congrArg Prod.snd (t i); exact e
  have independent : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c e i
    have l : c false • v false = -(c true • v true) := by
      simpa [add_comm, add_eq_zero_iff_eq_neg] using e
    have g := ind (c false • v false) (by simp [z]) (by rw [l]; simp [z])
    have g' : c true • v true = 0 := neg_eq_zero.mp (l.symm.trans g)
    cases i
    · simpa [r] using congrArg (a false) g
    · simpa [r] using congrArg (a true) g'
  obtain ⟨f, b, u⟩ := CollisionExtension.frame dim o independent
  have sg i : OrientedIso o coordinateOrientation ((w i).prod (axialProjection.comp f)) :=
    (exists_axial_coordinate_iff dim (h i) (z i) (r i) _).mpr (by simp [u, axialProjection_lineDirection])
  refine ⟨f, b, sg, ?_⟩
  intro i y k
  rw [← u, ← map_smul]
  apply congrArg f
  exact (sg i).bij.1
    (by simp [ContinuousLinearMap.prod_apply, k, z, u, axialProjection_lineDirection])

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

/-! Flat crossing coordinates. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

variable {A : OpenManifold 3} {p : P} {x : A.X}

/-- Scalar coordinate with prescribed jet. -/
structure HeightCoordinate (p : P) (x : A.X) (f : P → A.X → ℝ) (a : ModelSpace A →L[ℝ] ℝ) :
    Prop where
  plot : PlotAt A R f p x
  base : f p x = 0
  der : derivAt A R (f p) x = a

lemma heightCoordinate_exists (p : P) (x : A.X) (a : ModelSpace A →L[ℝ] ℝ) :
    ∃ f, HeightCoordinate p x f a := by
  obtain ⟨f, b, e, h⟩ := realize_d x R.atlas.dim 0 a
  exact ⟨fun _ => f, .const b, e, h⟩

lemma HeightCoordinate.level {f a g b} (t : HeightCoordinate p x f a) (k : HeightCoordinate p x g b)
    {w} (h : Filament w p x) (hx : w p x ≠ 0)
    (dial : Bijective ((w p x).prod b)) (horizontal : ∀ v, w p x v = 0 → a v = 0) :
    ∃ r : P → ℝ → ℝ, PlotAt R R r p 0 ∧ r p 0 = 0 ∧
      HeightCoordinate p x (fun q y => f q y - r q (g q y)) a ∧
      ∀ᶠ z : P × A.X in 𝓝 (p, x), w z.1 z.2 ≠ 0 →
        f z.1 z.2 - r z.1 (g z.1 z.2) = 0 := by
  obtain ⟨u, s⟩ := h.strand hx k.plot (by rw [k.der]; exact dial)
  let r q t := f q (u q t)
  have sf := t.plot.smoothGerm.self_of_nhds
  have sr : PlotAt R R r p (g p x) :=
    PlotAt.comp (A := R) (B := A) (C := R) (p := p) (x := g p x) (g := f) (f := u) (show PlotAt A R f p (u p (g p x)) from by rw [s.1]; exact t.plot) s.2.1
  have comp := sr.comp k.plot
  refine ⟨r, k.base ▸ sr, (congrArg (r p) k.base.symm).trans ((congrArg (f p) s.1).trans t.base),
    ⟨t.plot.sub comp,by simp only [r,s.1,sub_self],?_⟩,?_⟩
  · have dg := k.plot.smoothGerm.self_of_nhds
    have dr : derivAt R R (r p) (g p x) = 0 := s.stationary h sf
      (by rw [t.der]; exact horizontal)
    rw [sf.d_sub comp.smoothGerm.self_of_nhds, t.der]
    change (show ModelSpace A →L[ℝ] ModelSpace R from a) - derivAt A R (r p ∘ g p) x = a
    erw [sr.smoothGerm.self_of_nhds.d_comp dg, dr, ContinuousLinearMap.zero_comp, sub_zero]
  · filter_upwards [s.gather k.plot] with y e z
    simp only [r, e z, sub_self]

def shift (e : ℝ) (i : Bool) := cond i 0 e

def linePoint (i : Bool) (e : ℝ) (t : ℝ) : PortCoordinates :=
  t • lineDirection i + shift e i • up

def OnLine (i : Bool) (e : ℝ) (v : PortCoordinates) :=
  v = linePoint i e (axialProjection v)

open Manifold.TangentOrientation Manifold.Cutting

structure Straightening (o : Orientation.Field A) (w : Bool → P → Frame A)
    (p : P) (x : A.X) (q : P → A.X → PortCoordinates) (e : P → ℝ) : Prop where
  plot : PlotAt A ChartSpace q p x
  diff : PlotValAt R e p
  base : q p x = 0
  center : e p = 0
  positiveCoordinates : PositiveCoordinates (o.field x) (fun i => w i p x) (derivAt A ChartSpace (q p) x)
  lines (i) : ∀ᶠ z : P × A.X in 𝓝 (p, x),
    w i z.1 z.2 ≠ 0 → OnLine i (e z.1) (q z.1 z.2)

lemma axialProjection_linePoint (i e t) : axialProjection (linePoint i e t) = t := by
  simp [linePoint, axialProjection, lineDirection, up]

variable {o : Orientation.Field A} {w : Bool → P → Frame A}

lemma from_tones {D : ModelSpace A →L[ℝ] PortCoordinates}
    (s : PositiveCoordinates (o.field x) (fun i => w i p x) D)
    {f : Bool → P → A.X → ℝ} {g : P → A.X → ℝ}
    (a : ∀ i, HeightCoordinate p x (f i) ((run i).comp D))
    (b : HeightCoordinate p x g (altitude.comp D))
    {e : P → ℝ}
    (diff : PlotValAt R e p) (c : e p = 0)
    (lines : ∀ i, ∀ᶠ z : P × A.X in 𝓝 (p, x), w i z.1 z.2 ≠ 0 →
      f (!i) z.1 z.2 = 0 ∧ g z.1 z.2 = shift (e z.1) i) :
    ∃ q e, Straightening o w p x q e := by
  let q u y := f false u y • lineDirection false + f true u y • lineDirection true + g u y • up
  have pp : PlotAt A ChartSpace q p x :=
    (((a false).plot.smul (.fixed (B := ChartSpace) (lineDirection false))).add
      ((a true).plot.smul (.fixed (B := ChartSpace) (lineDirection true)))).add
      (b.plot.smul (.fixed (B := ChartSpace) up))
  have rp i : run i ∘ q p = f i p := by
    cases i <;> ext <;> simp [q, run_lineDirection, run_up]
  have ap : altitude ∘ q p = g p := by
    ext; simp [q, alt_lineDirection, alt_up]
  have sq : SmoothAt A ChartSpace (q p) x := pp.smoothGerm.self_of_nhds
  have dq : derivAt A ChartSpace (q p) x = D := by
    ext1 v
    apply portCoordinates_ext
    · intro i
      exact DFunLike.congr_fun
        (((sq.d_post (run i) R.atlas.dim).symm.trans
          (congrArg (fun r => derivAt A R r x) (rp i))).trans (a i).der) v
    · exact DFunLike.congr_fun
        (((sq.d_post altitude R.atlas.dim).symm.trans
          (congrArg (fun r => derivAt A R r x) ap)).trans b.der) v
  refine ⟨q, e, pp, diff, ?_, c, dq.symm ▸ s, ?_⟩
  · simp only [q, (a false).base, (a true).base, b.base, zero_smul, add_zero]
  · intro i
    filter_upwards [lines i] with z h m
    have t : q z.1 z.2 = linePoint i (e z.1) (f i z.1 z.2) := by
      obtain ⟨u, v⟩ := h m
      cases i
      · change f true _ _ = _ at u
        unfold linePoint q
        rw [u, v, zero_smul, add_zero]
      · change f false _ _ = _ at u
        unfold linePoint q
        rw [u, v, zero_smul, zero_add]
    unfold OnLine
    rw [t, axialProjection_linePoint]

lemma straightening (o : Orientation.Field A) (h : ∀ i, Filament (w i) p x) (m : ∀ i, w i p x ≠ 0)
    (ind : ∀ z, w false p x z = 0 → w true p x z = 0 → z = 0) :
    ∃ q e, Straightening o w p x q e := by
  obtain ⟨D, s⟩ := positiveCoordinates_exists A.atlas.dim (o.field x) (w := fun i => w i p x)
    (fun i => (h i).surj (m i)) ind
  have stage i : ∃ f, HeightCoordinate p x f ((run i).comp D) ∧
      ∀ᶠ z : P × A.X in 𝓝 (p, x), w (!i) z.1 z.2 ≠ 0 → f z.1 z.2 = 0 := by
    obtain ⟨_, b⟩ := heightCoordinate_exists p x ((run i).comp D)
    obtain ⟨_, c⟩ := heightCoordinate_exists p x ((run (!i)).comp D)
    obtain ⟨_, _, _, t, k⟩ := b.level c (h (!i)) (m (!i)) (s.transverse_bijective A.atlas.dim _) (by
      intro v e
      change run i (D v) = _
      rw [s.along _ _ e,map_smul,run_lineDirection,ite_eq_right (by cases i <;> decide),smul_zero])
    exact ⟨_, t, k⟩
  choose f a l using stage
  have cz i v (z : w i p x v = 0) : altitude (D v) = 0 := by
    rw [s.along _ _ z, map_smul, alt_lineDirection, smul_zero]
  obtain ⟨_, b⟩ := heightCoordinate_exists p x (altitude.comp D)
  obtain ⟨_, _, _, c, u⟩ := b.level (a false) (h false) (m false)
    (s.transverse_bijective A.atlas.dim false) (cz false)
  obtain ⟨r, sr, r0, d, v⟩ := c.level (a true) (h true) (m true)
    (s.transverse_bijective A.atlas.dim true) (cz true)
  refine from_tones s a d (e := fun q => 0 - r q 0) ?_ (by rw [r0, sub_self]) ?_
  · exact (PlotAt.fixed (0 : ℝ)).sub sr.at_fixed
  · rintro (_|_)
    · filter_upwards [l true, u] with z m k i
      exact ⟨m i, by rw [m i, k i]; rfl⟩
    · filter_upwards [l false, v] with z m k i
      exact ⟨m i, k i⟩

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
