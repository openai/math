import OAI.Geometry.ExoticSphere.AnnularWords.AngularCoordinates
import OAI.Geometry.Skein.FramedCurve.Union
import OAI.Geometry.Skein.TorusSlopes.PrimitiveVectors

/-!
Primitive lattice directions at ordered heights define framed links in a torus band.
-/

/-! ## Slope stacks -/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Geometry.Manifold.Gluing OAI.Geometry.Manifold.Cutting OAI.Geometry.Manifold.TorusGluing
  OAI.Geometry.Manifold.Surface
open Set Function Filter _root_.Topology OAI.Geometry.Skein.FramedFamily
  OAI.Geometry.ExoticSphere.Decomposition OAI.Geometry.Skein.FramedCurve

section
variable {k m n : ℕ} {A : OpenManifold k} {B : OpenManifold m} {b : B.X}

lemma Geometry.Skein.FramedFamily.immersionAt_level (A : OpenManifold k) (b : B.X) (x : A.X) :
    ImmersionAt A (A.prod B) (fun x => (x, b)) x := by
  refine ImmersionAt.of_comp (g := Prod.fst) ?_ (smoothAt_id.pair (smoothAt_const _)) smoothAt_fst
  change ImmersionAt A A id x
  exact localDiffeoAt_id.immersionAt

open OAI.Geometry.Skein OAI.Geometry.Skein.TangleCategory in
lemma Geometry.Skein.FramedFamily.velocityAlong_level {x : A.X} (v : ModelSpace B) {s : Set A.X}
    (hx : x ∈ s) :
    VelocityAlong A B (fun _ => b) (fun _ => v) s x := by
  obtain ⟨c, hc⟩ : ∃ c : PartialDiffeo B (TangleCategory.Euclidean m), b ∈ c.source :=
    B.atlas.exists_euclidean_chart _
  exact VelocityAlong.peel (smoothAt_const _).smoothGermWithin hx
    (localDiffeoAt_partialDiffeo c hc).immersionAt
    (velocityAlong_vec (smoothAt_const _).smoothGermWithin (smoothAt_const _).smoothGermWithin)

variable [T2Space A.X] [T2Space B.X] {s : Set A.X}

private local instance : T2Space (A.prod B).X := inferInstanceAs (T2Space (A.X × B.X))

lemma Geometry.Skein.FramedCurve.CompactCurve.flat_level (hs : CompactCurve A s) (b : B.X)
    {v : ModelSpace B} (hne : v ≠ 0) :
    TransverseField (A.prod B) ((fun x => (x, b)) '' s) (fun _ => (0, v)) := by
  refine hs.transverseField_image (fun x _ => immersionAt_level _ _ _) ?_ ?_ ?_
  · exact (fun _ _ _ _ h => congrArg Prod.fst h)
  · exact fun x hx => (VelocityAlong.zero smoothAt_id.smoothGermWithin).pair
      (velocityAlong_level _ hx)
  · intro x _ u _
    change derivAt A (A.prod B) (fun x => (id x, b)) x u ≠ _
    rw [smoothAt_id.d_pair (smoothAt_const _), d_const]
    exact fun e => hne (congrArg Prod.snd e).symm

/-- Generic vertically-framed curve. -/
def Geometry.Skein.FramedCurve.Ribbon.horizontal (hs : CompactCurve A s)
    (hm : ∀ x ∈ s, InteriorPoint A s x) (b : B.X)
    (v : ModelSpace B) (hne : v ≠ 0) : Ribbon (A.prod B) :=
  Ribbon.ofTransverseField _ _ (hs.flat_level b hne) (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hm x hx).map (immersionAt_level _ _ _) <| compact_map hs.compact
      (fun z _ => (immersionAt_level _ _ z).continuous.continuousWithinAt)
      (fun _ _ _ _ e => congrArg Prod.fst e) hx)

end
namespace Geometry.Skein.TorusSlopes

abbrev thickenedTorus := ExoticSphere.AnnularWords.models.torus.cylinder.inside

def slopeMap (p : ℤ × ℤ) (x : Circle) : Circle × Circle :=
  (x ^ p.1, x ^ p.2)

def translatedSlope (p : ℤ × ℤ) (a : Circle × Circle) (h : Band) (z : Circle) : thickenedTorus.X :=
  (a * slopeMap p z, h)

lemma slopeMap_neg (p : ℤ × ℤ) (x : Circle) :
    slopeMap (-p) x = slopeMap p x⁻¹ := by simp [slopeMap]

lemma Primitive.bezoutRelation {p : ℤ × ℤ} (h : Primitive p) : ∃ a b, p.1*a + p.2*b = 1 :=
  ⟨_, _, (Int.gcd_eq_gcd_ab ..).symm.trans (by rw [show Int.gcd p.1 p.2 = 1 from h]; rfl)⟩

lemma smooth_power {m : ℕ} {M : OpenManifold m} {f : M.X → Circle}
    (hf : M.atlas.SmoothMap smoothCircle.atlas f) (z : ℤ) :
    M.atlas.SmoothMap smoothCircle.atlas (fun x => f x ^ z) := by
  cases z with
  | ofNat n => exact ContMDiff.pow hf n
  | negSucc n => exact ContMDiff.inv (ContMDiff.pow hf (n+1))

lemma embeddedLoop_slope {p : ℤ × ℤ} (hp : Primitive p) (base : Circle × Circle) :
    EmbeddedArc (smoothCircle.prod smoothCircle) .loop (fun z => base * slopeMap p z) := by
  obtain ⟨a, b, h⟩ := hp.bezoutRelation
  let f : Circle → Circle × Circle := fun z => base * slopeMap p z
  have sf : smoothCircle.atlas.SmoothMap (smoothCircle.atlas.prod smoothCircle.atlas) f :=
    ((contMDiff_const (c := base.1)).mul (smooth_power (M := smoothCircle) contMDiff_id p.1)).prodMk
      (contMDiff_const.mul (smooth_power (M := smoothCircle) contMDiff_id p.2))
  let r := fun x => (base⁻¹*x).1^a * (base⁻¹*x).2^b
  have sr : (smoothCircle.atlas.prod smoothCircle.atlas).SmoothMap smoothCircle.atlas r :=
    (smooth_power (M := smoothCircle.prod smoothCircle) (contMDiff_const.mul contMDiff_fst) a).mul
      (smooth_power (M := smoothCircle.prod smoothCircle) (contMDiff_const.mul contMDiff_snd) b)
  have ret : LeftInverse r f := by
    intro z
    simp [r, f, slopeMap, ← zpow_mul, ← zpow_add, h]
  exact ⟨fun z _ => ImmersionAt.of_comp (f := f) (g := r) (A := smoothCircle)
      (B := smoothCircle.prod smoothCircle) (C := smoothCircle)
     (localDiffeoAt_id.immersionAt.congr (Eventually.of_forall (fun z => (ret z).symm)))
    (smoothAt_of_global sf z) (smoothAt_of_global sr _), ret.injective.injOn⟩

structure FramedSlope where
  slope : ℤ × ℤ
  base : Circle × Circle
  height : Band
  normalSpeed : ℝ
  primitive : Primitive slope
  nonzero : normalSpeed ≠ 0

private local instance : T2Space (smoothCircle.prod smoothCircle).X :=
  inferInstanceAs (T2Space (Circle × Circle))
private local instance : T2Space openBand.X := inferInstanceAs (T2Space Band)

namespace FramedSlope
variable (a : FramedSlope)

def point (z : Circle) : thickenedTorus.X := (a.base * slopeMap a.slope z, a.height)

def link : Ribbon thickenedTorus.toOpenManifold :=
  Ribbon.horizontal (B := openBand) (embeddedLoop_slope a.primitive a.base).curveSet
    (by rintro _ ⟨z, _, rfl⟩; exact (embeddedLoop_slope a.primitive a.base).interiorPoint trivial (not_false))
    a.height a.normalSpeed a.nonzero

lemma link_s : a.link.s = range a.point := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, -, rfl⟩, rfl⟩; exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩; exact ⟨_, ⟨z, trivial, rfl⟩, rfl⟩

lemma link_v {x} (hx : x ∈ a.link.s) : a.link.v x = (0, a.normalSpeed) :=
  indicator_of_mem hx (fun _ => (0, a.normalSpeed))

lemma point_mem (z) : a.point z ∈ a.link.s :=
  a.link_s ▸ mem_range_self _

lemma snd {x} (hx : x ∈ a.link.s) : (x : _ × _).2 = a.height := by
  rcases a.link_s ▸ hx with ⟨_, rfl⟩
  rfl

lemma disjoint_of_height_ne {b : FramedSlope} (hne : a.height ≠ b.height) :
    Disjoint a.link.s b.link.s :=
  Set.disjoint_left.mpr fun _ ha hb => hne ((a.snd ha).symm.trans (b.snd hb))

def rev : FramedSlope := { a with slope := -a.slope, primitive := a.primitive.neg }

lemma point_rev (z) : a.rev.point z = a.point z⁻¹ := by simp [point, rev, slopeMap_neg]

lemma link_rev : a.rev.link = a.link := by
  have hs : a.rev.link.s = a.link.s := by
    rw [link_s, link_s]
    apply subset_antisymm
    · rintro _ ⟨z, rfl⟩; exact ⟨_, (point_rev ..).symm⟩
    · rintro _ ⟨z, rfl⟩; exact ⟨z⁻¹, by simp [point_rev]⟩
  exact Ribbon.ext hs fun _ hx => by rw [link_v _ hx, link_v _ (hs ▸ hx)]; rfl

end FramedSlope

structure OrderedSlopes where
  framedSlopes : List FramedSlope
  heights_increasing : framedSlopes.Pairwise (fun a b => a.height < b.height)

namespace OrderedSlopes
variable (s : OrderedSlopes)

def slopes : List (ℤ × ℤ) := s.framedSlopes.map FramedSlope.slope

def Before (t : OrderedSlopes) : Prop :=
  ∀ a ∈ s.framedSlopes, ∀ b ∈ t.framedSlopes, a.height < b.height

def nil : OrderedSlopes := ⟨[], by simp⟩

def one (a : FramedSlope) : OrderedSlopes := ⟨[a], by simp⟩

def join (t : OrderedSlopes) (h : s.Before t) : OrderedSlopes :=
  ⟨s.framedSlopes ++ t.framedSlopes, List.pairwise_append.mpr ⟨s.heights_increasing,
        t.heights_increasing, h⟩⟩

lemma slopes_join {t} {h} : (s.join t h).slopes = s.slopes ++ t.slopes :=
  List.map_append

lemma uniq {a b} (ha : a ∈ s.framedSlopes) (hb : b ∈ s.framedSlopes) (e : a.height = b.height) :
    a = b := by
  let : Std.Symm (fun a b : FramedSlope => a.height ≠ b.height) :=
    ⟨fun _ _ h => h.symm⟩
  have p : s.framedSlopes.Pairwise (fun a b => a.height ≠ b.height) :=
    s.heights_increasing.imp (fun h => h.ne)
  by_contra ne
  exact p.forall ha hb ne e

private local instance : Finite {a // a ∈ s.framedSlopes} := s.framedSlopes.finite_toSet

lemma sep : Ribbon.PairwiseDisjoint (fun a : {a // a ∈ s.framedSlopes} => a.val.link) :=
  fun a b ne => a.val.disjoint_of_height_ne fun e => ne
    (Subtype.ext (s.uniq a.property b.property e))

def link : Ribbon thickenedTorus.toOpenManifold :=
  Ribbon.many _ s.sep

lemma mem_link {x} : x ∈ s.link.s ↔ ∃ a ∈ s.framedSlopes, x ∈ a.link.s := by
  simp only [link, Ribbon.many_s, mem_iUnion, Subtype.exists, exists_prop]

lemma link_s : s.link.s = ⋃ a ∈ s.framedSlopes, a.link.s := by
  ext
  rw [mem_link]
  simp only [mem_iUnion, exists_prop]

lemma link_v {a} (ha : a ∈ s.framedSlopes) {x} (hx : x ∈ a.link.s) :
    s.link.v x = (0, a.normalSpeed) :=
  (Ribbon.many_v s.sep (i := ⟨a, ha⟩) hx).trans (a.link_v hx)

lemma ext {s t : OrderedSlopes} (h : s.framedSlopes = t.framedSlopes) : s = t := by
  cases s; cases t; congr

lemma link_nil : nil.link = Ribbon.empty _ :=
  Ribbon.ext (by rw [link_s]; change _ = ∅; simp [nil])
    (by rw [link_s]; simp [nil])

lemma link_one (a : FramedSlope) : (one a).link = a.link :=
  Ribbon.ext (by rw [link_s]; simp [one]) (by
    rw [link_s]; change EqOn _ _ (⋃ b ∈ [a], b.link.s)
    simp
    exact fun _ hx => ((one a).link_v (show a ∈ [a] by simp) hx).trans (a.link_v hx).symm)

variable {s} {t : OrderedSlopes}

lemma Before.lt (h : s.Before t) {x y} (hx : x ∈ s.link.s) (hy : y ∈ t.link.s) :
    (x : _ × Band).2 < (y : _ × Band).2 := by
  obtain ⟨a, ha, hx⟩ := s.mem_link.mp hx
  obtain ⟨b, hb, hy⟩ := t.mem_link.mp hy
  rw [a.snd hx, b.snd hy]
  exact h a ha b hb

lemma Before.disjoint (h : s.Before t) : Disjoint s.link.s t.link.s :=
  Set.disjoint_left.mpr fun _ hx hy => (h.lt hx hy).false

lemma link_join (h : s.Before t) :
    (s.join t h).link = s.link.union t.link h.disjoint := by
  apply Ribbon.ext
  · ext
    rw [mem_link, Ribbon.union_s, mem_union, mem_link, mem_link]
    simp only [join, List.mem_append,
      or_and_right, exists_or]
  · intro x hx
    obtain ⟨a, ha, hx⟩ := mem_link _ |>.mp hx
    rw [link_v _ ha hx]
    cases List.mem_append.mp ha with
    | inl m =>
      rw [Ribbon.union_left _ (s.mem_link.mpr ⟨a, m, hx⟩), link_v _ m hx]
    | inr m =>
      rw [Ribbon.union_right _ (t.mem_link.mpr ⟨a, m, hx⟩), link_v _ m hx]

lemma cases (s : OrderedSlopes) :
    s = nil ∨ ∃ a t h, s = (one a).join t h := by
  rcases s with ⟨_|⟨a,t⟩,st⟩
  · exact Or.inl rfl
  · have k := List.pairwise_cons.mp st
    exact Or.inr ⟨a, ⟨t, k.2⟩, by simpa [Before, one] using k.1, rfl⟩

end OrderedSlopes
end Geometry.Skein.TorusSlopes

namespace Geometry.Skein.FramedCurve.Ribbon

private lemma unit_embeddedArc : EmbeddedArc smoothCircle .loop id :=
  ⟨fun _ _ => localDiffeoAt_id.immersionAt, injOn_id _⟩

private local instance : T2Space smoothCircle.X := inferInstanceAs (T2Space Circle)
variable {n : ℕ}

/-- Axial circle with a constant frame vector. -/
def axial (Y : OpenManifold n) [T2Space Y.X] (p : Y.X) (v : ModelSpace Y) (hv : v ≠ 0) :
    Ribbon (smoothCircle.prod Y) :=
  horizontal unit_embeddedArc.curveSet
    (by rintro _ ⟨x, m, rfl⟩; exact unit_embeddedArc.interiorPoint m not_false) p v hv

variable {Y : OpenManifold n} [T2Space Y.X] {p : Y.X} {v : ModelSpace Y} {hv : v ≠ 0}

lemma axial_s : (axial Y p v hv).s = {x | x.2 = p} := by
  ext x
  constructor
  · rintro ⟨_, _, rfl⟩; exact rfl
  · rcases x with ⟨x, q⟩
    rintro (e : q = p)
    subst q
    exact ⟨_, ⟨_, trivial, rfl⟩, rfl⟩

lemma axial_v {x} (hx : x ∈ (axial Y p v hv).s) : (axial Y p v hv).v x = (0, v) :=
  indicator_of_mem hx (fun _ => (0, v))

end Geometry.Skein.FramedCurve.Ribbon

end

end OAI

/-! ## Slopes in the standard torus band -/

namespace OAI.Geometry.Skein.TorusSlopes

noncomputable section

set_option backward.isDefEq.respectTransparency false

open ExoticSphere.Charge.Collar Manifold.TorusGluing Manifold.Gluing Manifold.Cutting
  Manifold.Surface
open ExoticSphere.Decomposition FramedFamily FramedCurve Set Function Filter _root_.Topology

def verticalVector (dz : ℝ) : ModelSpace thickenedTorus.toOpenManifold := (0, dz)

section Vertical

lemma localDiffeoAt_band (x : Band) : LocalDiffeoAt openBand R Subtype.val x :=
  (Manifold.Orientation.positive_band_val.pointwise _).regular

lemma d_band (x : Band) :
    derivAt openBand R Subtype.val x = ContinuousLinearMap.id ℝ ℝ :=
  mfderiv_extChartAt_self (I := openBand.atlas.I) (x := x)

/-- Vertical vector fields in any family. -/
lemma along_vertical {n k : ℕ} {M : OpenManifold n} {P : OpenManifold k}
    {f : P.X → M.X × Band} {s x} {v : P.X → ℝ}
    (hf : SmoothGermWithin P (M.prod openBand) f s x)
    (hx : x ∈ s) (hv : SmoothGermWithin P R v s x) :
    VelocityAlong P (M.prod openBand) f (fun y => (0, v y)) s x := by
  refine (VelocityAlong.zero hf.fst).pair (C := openBand) (g := fun y => (f y).2) (w := v) ?_
  refine VelocityAlong.peel hf.snd hx (localDiffeoAt_band _).immersionAt ?_
  simp_rw [d_band]
  exact velocityAlong_vec ((localDiffeoAt_band _).smoothAt.compOn hf.snd hx) hv

lemma d_vertical {m n : ℕ} {M : OpenManifold m} {N : OpenManifold n}
    {f : M.X → N.X} {g : Band → Band} {z : M.X × Band}
    (hf : SmoothAt M N f z.1) (hg : SmoothAt openBand openBand g z.2) (dz : ℝ) :
    derivAt (M.prod openBand) (N.prod openBand) (Prod.map f g) z (0, dz) =
      (0, derivAt openBand openBand g z.2 dz) := by
  have a := smoothAt_fst (A := M) (B := openBand) (z := z)
  have b := smoothAt_snd (A := M) (B := openBand) (z := z)
  have e := (hf.comp a).d_pair (hg.comp b)
  rw [hf.d_comp a, hg.d_comp b, d_fst, d_snd] at e
  change derivAt (M.prod openBand) (N.prod openBand) (Prod.map f g) z = _ at e
  rw [e]
  exact Prod.ext (map_zero (derivAt M N f z.1)) rfl

/-- Transport directional derivatives of height changes. -/
lemma d_height {f : Band → Band} {g : ℝ → ℝ} {x : Band}
    (hf : SmoothAt openBand openBand f x) (hg : SmoothAt R R g x.val)
    (e : Subtype.val ∘ f = g ∘ Subtype.val) (dz : ℝ) :
    derivAt openBand openBand f x dz = dz * deriv g x.val := by
  have h := (localDiffeoAt_band _).smoothAt.d_comp hf
  rw [e, hg.d_comp (localDiffeoAt_band _).smoothAt, d_band, d_band] at h
  change derivAt R R g _ = derivAt openBand openBand f _ at h
  rw [← h, d_self]
  nth_rw 1 [show dz = dz • (1 : ℝ) from (mul_one _).symm]
  exact map_smul (fderiv ℝ g x.val) ..

end Vertical

section Loop
variable {m : ℕ} {M : OpenManifold m} [T2Space M.X]
local instance : T2Space (M.prod openBand).X := inferInstanceAs (T2Space (M.X × Band))

end Loop

section Sail

variable (p q : TorusLabel) (z w : Circle)

lemma slopeMap_one : slopeMap p 1 = 1 := by ext : 1 <;> simp [slopeMap]

lemma slopeMap_zero : slopeMap 0 z = 1 := by ext : 1 <;> simp [slopeMap]

lemma slopeMap_neg_inv : slopeMap (-p) z = (slopeMap p z)⁻¹ := by ext : 1 <;> simp [slopeMap]

lemma slopeMap_add : slopeMap (p+q) z = slopeMap p z * slopeMap q z := by
  simp [slopeMap, zpow_add, Prod.mk_mul_mk]

lemma slopeMap_move (t : TorusMatrix) : slopeMap (transform t p) z = t.act (slopeMap p z) := by
  simp only [slopeMap, transform, TorusMatrix.act, zpow_add, ← zpow_mul]
  rw [mul_comm t.a, mul_comm t.b, mul_comm t.c, mul_comm t.d]

lemma slopeMap_firstSlope : slopeMap firstSlope z = (z, 1) := by simp [slopeMap, firstSlope]

lemma slopeMap_secondSlope : slopeMap secondSlope z = (1,z) := by simp [slopeMap, secondSlope]

/-- Character with degree `intersectionNumber q p` on direction q. -/
def normalCoordinate (a : Angles) : Circle := a.2 ^ p.1 / a.1 ^ p.2

lemma normalCoordinate_slopeMap :
    normalCoordinate p (slopeMap q z) = z ^ intersectionNumber q p := by
  simp only [normalCoordinate, slopeMap, ← zpow_mul, intersectionNumber, zpow_sub, div_eq_mul_inv]

variable {p q}

lemma Primitive.injective (hp : Primitive p) : Injective (slopeMap p) := by
  obtain ⟨q, hq⟩ := hp.bezout
  apply LeftInverse.injective (g := fun a => (normalCoordinate q a)⁻¹)
  intro z
  dsimp
  rw [normalCoordinate_slopeMap, meet_skew, hq, zpow_neg, zpow_one, inv_inv]

lemma smooth_slopeMap (p : TorusLabel) :
    smoothCircle.atlas.SmoothMap smoothTorus.atlas (slopeMap p) :=
  fun _ => (BoundaryDegree.contMDiffAt_zpow (A := circleStructure) contMDiffAt_id p.1).prodMk
    (BoundaryDegree.contMDiffAt_zpow (A := circleStructure) contMDiffAt_id p.2)

lemma smooth_normalCoordinate (p : TorusLabel) :
    smoothTorus.atlas.SmoothMap smoothCircle.atlas (normalCoordinate p) :=
  fun _ => (BoundaryDegree.contMDiffAt_zpow (A := smoothTorus.atlas) contMDiffAt_snd p.1).div
    (BoundaryDegree.contMDiffAt_zpow (A := smoothTorus.atlas) contMDiffAt_fst p.2)

lemma Primitive.immersion (hp : Primitive p) :
    ImmersionAt smoothCircle smoothTorus (slopeMap p) z := by
  obtain ⟨q, hq⟩ := hp.bezout
  have h : normalCoordinate (-q) ∘ slopeMap p = id := by
    funext u
    rw [comp_apply, normalCoordinate_slopeMap, meet_neg_right, meet_skew, hq, neg_neg, zpow_one]
    rfl
  have sf : SmoothAt smoothCircle smoothTorus (slopeMap p) z :=
    smoothAt_of_global (smooth_slopeMap p) _
  refine ⟨sf, LeftInverse.injective (g := derivAt smoothTorus smoothCircle (normalCoordinate (-q))
        (slopeMap p z)) ?_⟩
  have e := (show SmoothAt smoothTorus smoothCircle (normalCoordinate (-q)) (slopeMap p z) from
    smoothAt_of_global (smooth_normalCoordinate _) _).d_comp sf
  rw [h, d_id] at e
  intro v
  exact DFunLike.congr_fun e.symm v

lemma positive_rotate (a : Angles) :
    Manifold.Orientation.PreservesOrientation ExoticSphere.AnnularWords.models.torus.orientation
      ExoticSphere.AnnularWords.models.torus.orientation (fun x : Angles => a * x) :=
  (Manifold.Orientation.positive_rotation a.1).prod (Manifold.Orientation.positive_rotation a.2)

lemma Primitive.immersion_mul (hp : Primitive p) (a : Angles) :
    ImmersionAt smoothCircle smoothTorus (fun z => a * slopeMap p z) z :=
  (LocalDiffeoAt.immersionAt ((positive_rotate a).pointwise _).regular).comp (hp.immersion z)

lemma chunk_run (hp : Primitive p) (a : Angles) (h : Band) :
    EmbeddedArc thickenedTorus.toOpenManifold .loop (translatedSlope p a h) where
  reg u _ := by
    have i := hp.immersion_mul u a
    have c : SmoothAt smoothCircle openBand (fun _ => h) u := smoothAt_const _
    refine ⟨i.smoothAt.pair c, ?_⟩
    change Injective (derivAt smoothCircle (smoothTorus.prod openBand)
        (fun z => (a * slopeMap p z, h)) u)
    rw [i.smoothAt.d_pair c]
    exact fun _ _ e => i.inj (congrArg Prod.fst e)
  inj := fun _ _ _ _ e => hp.injective (mul_left_cancel (a := a) (congrArg Prod.fst e))

local instance : T2Space smoothTorus.X := inferInstanceAs (T2Space Angles)

end Sail

section Turn

variable (t u : TorusMatrix)

lemma send_mul (a b : Angles) : t.act (a*b) = t.act a * t.act b := by
  apply Prod.ext <;>
    simp only [TorusMatrix.act, Prod.fst_mul, Prod.snd_mul, mul_zpow] <;>
    exact mul_mul_mul_comm ..

/-- Height switch under a `TorusMatrix`. -/
def signedHeight (x : Band) : Band :=
  ⟨t.det * x.val, by
    obtain ⟨l, r⟩ := x.prop
    rcases det_or t with h|h
    · simp [h]
    rw [h, Int.cast_neg, Int.cast_one, neg_one_mul]
    exact ⟨by linarith, by linarith⟩⟩

lemma signedHeight_val (x) : (signedHeight t x).val = t.det * x.val := rfl

lemma signedHeight_mul (x) : signedHeight (t*u) x = signedHeight t (signedHeight u x) :=
  Subtype.ext (by simp only [signedHeight_val, det_mul, Int.cast_mul, mul_assoc])

lemma signedHeight_id {t} (ht : TorusMatrix.det t = 1) : signedHeight t = id := by
  funext x
  apply Subtype.ext
  rw [signedHeight_val, ht, Int.cast_one, one_mul]
  rfl

lemma signedHeight_one : signedHeight 1 = id := signedHeight_id det_one

lemma signedHeight_neg {t} (ht : TorusMatrix.det t = -1) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation.neg (signedHeight t) := by
  apply Manifold.Orientation.positive_band_val.neg.of_comp_left Subtype.val_injective
  exact Manifold.Orientation.positive_band_val.comp
    (Manifold.Orientation.negative_real (f := fun x : ℝ => t.det * x) (by fun_prop)
      (fun x => by simp [ht]))

lemma signedHeight_localDiffeoAt (x) : LocalDiffeoAt openBand openBand (signedHeight t) x := by
  rcases det_or t with h|h
  · rw [signedHeight_id h]
    exact ((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.bandOrientation).pointwise _).regular
  exact ((signedHeight_neg h).pointwise _).regular

lemma signedHeight_d (x) (dz : ℝ) :
    derivAt openBand openBand (signedHeight t) x dz = (t.det : ℝ) * dz := by
  rw [d_height (g := fun x : ℝ => t.det * x) (signedHeight_localDiffeoAt t x).smoothAt _ rfl]
  · simp [mul_comm]
  · rw [smoothAt_self_iff]
    exact Eventually.of_forall fun _ => (contDiff_const.mul contDiff_id).contDiffAt

def turn : Manifold.Collars.OrientedEmbedding thickenedTorus thickenedTorus where
  f := Prod.map t.act (signedHeight t)
  inj := t.diffeomorph.injective.prodMap (LeftInverse.injective (g := signedHeight t⁻¹)
    (fun _ => by rw [← signedHeight_mul, inv_mul_cancel, signedHeight_one]; rfl))
  preservesOrientation := by
    rw [Manifold.Collars.cylinder_orientation, ExoticSphere.AnnularWords.models.torus_dir']
    rcases det_or t with h|h
    · rw [signedHeight_id h]
      exact (Manifold.Orientation.positive_turn (by omega : 0 < t.det)).neg.prod
        (.identity Manifold.Orientation.bandOrientation)
    · have p :=
        (Manifold.Orientation.negative_turn (by omega : t.det < 0)).neg.prod (signedHeight_neg h)
      rw [Manifold.Orientation.rightFirst_neg_left]
      rwa [Manifold.Orientation.rightFirst_neg_right, Manifold.Orientation.rightFirst_neg_left _ _,
          Manifold.TangentOrientation.AtlasOrientation.neg_neg] at p

lemma turn_apply (x) : (turn t).f x = (t.act x.1, signedHeight t x.2) := rfl

lemma turn_chart (x) :
    ((turn t).f x).1 = t.act x.1 ∧ ((turn t).f x).2.val = t.det * x.2.val :=
  ⟨rfl, rfl⟩

lemma turn_one_apply (x) : (turn 1).f x = x := by
  rw [turn_apply, TorusMatrix.one_act, signedHeight_one]; rfl

lemma turn_mul_apply (x) :
    (turn (t*u)).f x = (turn t).f ((turn u).f x) := by
  rw [turn_apply, TorusMatrix.mul_act, signedHeight_mul]; rfl

lemma turn_inv' (x) : (turn t).f ((turn t⁻¹).f x) = x := by
  rw [← turn_mul_apply, mul_inv_cancel, turn_one_apply]

lemma turn_surjective : Surjective (turn t).f :=
  RightInverse.surjective (turn_inv' t)

lemma turn_run (p a h z) :
    (turn t).f (translatedSlope p a h z) = translatedSlope (transform t p) (t.act a)
      (signedHeight t h) z := by
  rw [turn_apply, translatedSlope, translatedSlope, slopeMap_move, send_mul]

lemma turn_verticalVector (x dz) :
    derivAt thickenedTorus.toOpenManifold thickenedTorus.toOpenManifold (turn t).f x
      (verticalVector dz) = verticalVector (t.det * dz) := by
  exact (d_vertical (M := smoothTorus) (N := smoothTorus) (z := x)
    (LocalDiffeoAt.smoothAt (t.isLocalDiffeomorph _)) (signedHeight_localDiffeoAt t _).smoothAt _).trans (Prod.ext rfl (signedHeight_d ..))

end Turn

namespace FramedSlope

variable (t : TorusMatrix) (a : FramedSlope)

def twisted : FramedSlope where
  slope := transform t a.slope
  base := t.act a.base
  height := signedHeight t a.height
  normalSpeed := t.det * a.normalSpeed
  primitive := a.primitive.map _
  nonzero := mul_ne_zero
    (by rcases det_or t with h|h <;> simp [h]) a.nonzero

lemma turn_point (z) : (turn t).f (a.point z) = (a.twisted t).point z :=
  turn_run ..

lemma turn_link_s : (turn t).f '' a.link.s = (a.twisted t).link.s := by
  rw [link_s, link_s, ← range_comp]
  exact congrArg range (funext (a.turn_point t))

lemma turn_link_v (x) (hx : x ∈ a.link.s) :
    derivAt thickenedTorus.toOpenManifold thickenedTorus.toOpenManifold (turn t).f x (a.link.v x) =
      (a.twisted t).link.v ((turn t).f x) := by
  have hx' : (turn t).f x ∈ (a.twisted t).link.s :=
    (turn_link_s ..) ▸ mem_image_of_mem _ hx
  rw [link_v _ hx, link_v _ hx']
  exact turn_verticalVector ..

lemma turn_link {i j} : a.link.map (turn t).f i j = (a.twisted t).link := by
  apply Ribbon.ext (turn_link_s ..)
  rintro _ ⟨x, hx, rfl⟩
  rw [Ribbon.map_v hx]
  exact turn_link_v _ _ _ hx

end FramedSlope

end

end OAI.Geometry.Skein.TorusSlopes
