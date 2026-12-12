import OAI.Geometry.ExoticSphere.VertexCharge.PeripheralClasses
import OAI.Geometry.Manifold.Collars.EmbeddingExtension

/-!
Shortening collars in a pair of pants or a cable piece gives a truncated vertex model.
-/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace ExoticSphere.Pages.PlanarCurves
open Decomposition
open Set Function Filter _root_.Topology

structure EndProfile where
  path : Manifold.Collars.IncreasingDiffeo
  base : 0 ≤ path 0
  far : ∀ t ≥ 4, path t = t

instance : CoeFun EndProfile (fun _ => ℝ → ℝ) := ⟨fun t => t.path⟩

def EndProfile.id : EndProfile := ⟨.refl, le_rfl, fun _ _ => rfl⟩

lemma EndProfile.bounds (p : EndProfile) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 8) :
    p d ∈ Ioc (0 : ℝ) 8 :=
  ⟨p.base.trans_lt (p.path.strict hd.1), (p.path.mono hd.2).trans (p.far 8 (by norm_num)).le⟩

lemma EndProfile.exists_of_base {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 4) :
    ∃ p : EndProfile, p 0 = b := by
  obtain ⟨p, L, R⟩ :=
    Manifold.Collars.IncreasingDiffeo.splice' (.translate b) .refl (a := 0) (b := 4) (by norm_num)
    (by change 0 + b < 4; simpa using hb.2)
  have e : p 0 = b := (L 0 le_rfl).trans (zero_add _)
  exact ⟨⟨p, e.symm ▸ hb.1, R⟩, e⟩

abbrev EndProfiles (n : ℕ) := Option (Fin n) → EndProfile

namespace EndProfiles
variable {n : ℕ} (q : EndProfiles n)

open Classical in
private def move (x : (page n).X) : (page n).X :=
  if h : ∃ i, ∃ a : Circle × ℝ, a.2 ∈ Ioc (0 : ℝ) 8 ∧ cuff i a = x then
    let a := h.choose_spec.choose
    cuff h.choose (a.1, q h.choose a.2)
  else x

variable (hn : n ≤ 3)
include hn

private lemma move_cuff (i : Option (Fin n)) (z : Circle)
    {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 8) :
    q.move (cuff i (z, d)) = cuff i (z, q i d) := by
  have h : ∃ j, ∃ a : Circle × ℝ, a.2 ∈ Ioc (0 : ℝ) 8 ∧ cuff j a = cuff i (z, d) :=
    ⟨i, (z, d), hd, rfl⟩
  have e := h.choose_spec.choose_spec
  obtain ⟨hi, ha⟩ := cuff_inj hn e.1 hd e.2
  rw [move, dite_eq_left h]
  dsimp only
  rw [ha, hi]

private lemma move_far (x : (page n).X)
    (hx : ∀ i : Option (Fin n), 4 ≤ depth i x.1) : q.move x = x := by
  unfold move
  split
  next h =>
    have e := h.choose_spec.choose_spec
    dsimp only
    rw [(q _).far _ (by rw [← depth_cuff hn h.choose e.1, e.2]; exact hx _)]
    exact e.2
  rfl

private lemma present (x : (page n).X) :
    (∀ i : Option (Fin n), 8 < depth i x.1) ∨
      (∃ (i : Option (Fin n)) (z : Circle) (d : ℝ),
        d ∈ Ioc (0:ℝ) 8 ∧ cuff i (z,d) = x) := by
  by_cases h : ∀ i : Option (Fin n), 8 < depth i x.1
  · exact .inl h
  push Not at h
  obtain ⟨i, h⟩ := h
  obtain ⟨z, hz⟩ := exists_collar_coordinate hn i x h
  exact .inr ⟨i, z, _, ⟨depth_pos x.property i, h⟩, hz⟩

private lemma far' (x : (page n).X)
    (hx : ∀ i : Option (Fin n), 8 < depth i x.1) : q.move x = x :=
  move_far _ hn _ fun i => (by norm_num : (4 : ℝ) ≤ 8).trans (hx i).le

private lemma move_inj : Injective q.move := by
  intro x y e
  rcases present hn x with hx|⟨i,z,d,hd,rfl⟩ <;>
    rcases present hn y with hy|⟨j,w,t,ht,rfl⟩
  · simpa only [far' q hn x hx, far' q hn y hy] using e
  · rw [far' q hn x hx, move_cuff _ hn _ _ ht] at e
    have g := hx j
    rw [e, depth_cuff hn _ ((q j).bounds ht)] at g
    exact (g.not_ge ((q j).bounds ht).2).elim
  · rw [move_cuff _ hn _ _ hd, far' q hn y hy] at e
    have g := hy i
    rw [← e, depth_cuff hn _ ((q i).bounds hd)] at g
    exact (g.not_ge ((q i).bounds hd).2).elim
  rw [move_cuff _ hn _ _ hd, move_cuff _ hn _ _ ht] at e
  obtain ⟨rfl, p⟩ := cuff_inj hn ((q i).bounds hd) ((q j).bounds ht) e
  rw [Prod.mk.injEq] at p
  rw [p.1, (q i).path.inj p.2]

private lemma move_pos :
    Manifold.Orientation.PreservesOrientation (page n).orientation (page n).orientation q.move := by
  apply Manifold.Orientation.positive_of
  intro x
  by_cases hx : ∀ i : Option (Fin n), 4 < depth i x.1
  · apply ((Manifold.Orientation.PreservesOrientation.identity _).pointwise x).germ
    have h : ∀ᶠ y in 𝓝 x, ∀ i : Option (Fin n), 4 < depth i y.1 :=
      eventually_all.mpr fun i =>
        ((depth_continuous i).comp continuous_subtype_val).continuousAt.eventually
          (eventually_gt_nhds (hx i))
    exact h.mono fun _ hy => (q.move_far hn _ (fun i => (hy i).le)).symm
  push Not at hx
  obtain ⟨i, hx⟩ := hx
  set d := depth i x.1
  have hd : d ∈ Ioo (0 : ℝ) 8 := ⟨depth_pos x.property i, hx.trans_lt (by norm_num)⟩
  have wd : d ∈ Ioc (0 : ℝ) 8 := ⟨hd.1, hd.2.le⟩
  obtain ⟨z, hz⟩ := exists_collar_coordinate hn i x wd.2
  change cuff i (z, d) = x at hz
  rw [← hz]
  apply (positiveAt_cuff hn i wd).of_comp_right
  apply ((((Manifold.Orientation.PreservesOrientation.identity _).prod
          (q i).path.positive).pointwise (z, d)).comp
    (positiveAt_cuff hn i ((q i).bounds wd))).germ
  filter_upwards [continuous_snd.continuousAt.eventually
    (isOpen_Ioo.mem_nhds hd)] with ⟨w, t⟩ ht
  exact (q.move_cuff hn i w ⟨ht.1, ht.2.le⟩).symm

def place : Manifold.Collars.OrientedEmbedding (page n) (page n) :=
  ⟨q.move, q.move_pos hn, q.move_inj hn⟩

lemma place_cuff (i : Option (Fin n)) (z : Circle)
    {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 8) :
    (q.place hn).f (cuff i (z, d)) = cuff i (z, q i d) := move_cuff q hn i z hd

lemma place_far (x : (page n).X)
    (hx : ∀ i : Option (Fin n), 4 ≤ depth i x.1) :
    (q.place hn).f x = x := move_far q hn x hx

lemma range_place (x : (page n).X) :
    x ∈ range (q.place hn).f ↔ ∀ i : Option (Fin n), q i 0 < depth i x.1 := by
  have deep (i) : q i 0 < 8 :=
    ((q i).path.strict (by norm_num : (0 : ℝ) < 8)).trans_eq ((q i).far 8 (by norm_num))
  constructor
  · rintro ⟨x, rfl⟩ i
    rcases present hn x with hx|⟨j,z,d,hd,rfl⟩
    · rw [show (q.place hn).f x = x from far' q hn _ hx]
      exact (deep i).trans (hx i)
    rw [q.place_cuff hn _ _ hd]
    by_contra! h
    have eji := depth_unique hn (h.trans (deep i).le)
      ((depth_cuff hn _ ((q j).bounds hd)).le.trans ((q j).bounds hd).2)
    subst j
    rw [depth_cuff hn _ ((q i).bounds hd)] at h
    exact ((q i).path.strict hd.1).not_ge h
  intro h
  rcases present hn x with hx|⟨j,z,d,hd,rfl⟩
  · exact ⟨x, far' q hn _ hx⟩
  specialize h j
  rw [depth_cuff hn _ hd] at h
  obtain ⟨t, rfl⟩ := (q j).path.onto d
  exact ⟨cuff j (z, t), q.place_cuff hn _ _
    ⟨(q j).path.strict.lt_iff_lt.mp h,
      (q j).path.strict.le_iff_le.mp (hd.2.trans ((q j).far 8 (by norm_num)).ge)⟩⟩

lemma place_id (x : (page n).X) :
    (place (fun _ => EndProfile.id) hn).f x = x := by
  rcases present hn x with hx|⟨j,z,d,hd,rfl⟩
  · exact far' (fun _ => EndProfile.id) hn _ hx
  exact place_cuff (fun _ => EndProfile.id) hn j z hd

end EndProfiles
end ExoticSphere.Pages.PlanarCurves

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticSphere.VertexCharge
open Decomposition Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TorusGluing
open Incidence
open Set Function

abbrev torusBandModel : Manifold.Collars.OrientedManifold 3 where
  toOpenManifold := smoothTorus.prod openBand
  orientation := oriTorusBand
  hausdorff := inferInstanceAs (T2Space TorusBand)
  secondCountable := inferInstanceAs (SecondCountableTopology TorusBand)

lemma tail_angles :
    Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
      Manifold.Orientation.circleOrientation = Manifold.Orientation.torusOrientation.neg := by
  rw [Manifold.Orientation.torusOrientation, Manifold.Orientation.leftFirst,
      Manifold.Orientation.withSign_no _ (by decide),
      Manifold.TangentOrientation.AtlasOrientation.neg_neg]

lemma rescaledBand_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation rescaledBand := by
  apply Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
  exact positive_radius.comp (Manifold.Orientation.positive_real (f := fun x => x/16-1)
      (by fun_prop)
    (fun x => by rw [(((hasDerivAt_id' x).div_const 16).sub_const 1).deriv]; norm_num))

lemma pantsCollar_pos :
    Manifold.Orientation.PreservesOrientation oriTorusBand pantsBundle.orientation pantsCollar := by
  have h :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          Manifold.Orientation.circleOrientation Manifold.Orientation.circleOrientation)
        (Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
          Manifold.Orientation.circleOrientation) cableTurn.act := by
    rw [tail_angles]
    exact (Manifold.Orientation.positive_turn (by decide)).neg
  exact (h.prod rescaledBand_pos).comp (pageCollar_pos (by decide) none)

def pantsCollarPlacement : Manifold.Collars.OrientedEmbedding torusBandModel pantsBundle :=
  ⟨pantsCollar, pantsCollar_pos, pantsCollar_open.injective⟩

def diskCollarPlacement : Manifold.Collars.OrientedEmbedding torusBandModel diskBundle :=
  ⟨diskCollar, diskCollar_pos, diskCollar_open.injective⟩

lemma pantsCollar_coords (a m : Circle) (w : Band) :
    pantsCollar ((a, m), w) = (m⁻¹, Pages.PlanarCurves.cuff none (a*m^2, radius w/4)) := by
  have e : cableTurn.act (a, m) = (m⁻¹, a*m^2) := by
    norm_num [TorusMatrix.act, cableTurn]
  simp only [pantsCollar, comp_apply, Prod.map_apply, e, pageCollar, productChart, collarPoint,
      rescaledBand]
  rw [show 4 * (1 + (radius w / 16 - 1)) = radius w / 4 by ring]

abbrev outerDepth (p : pantsBundle.X) := Pages.PlanarCurves.depth (n := 2) none p.2.val

lemma outerDepth_pantsCollar (z : TorusBand) : outerDepth (pantsCollar z) = radius z.2 / 4 := by
  rcases z with ⟨⟨a, m⟩, w⟩
  rw [pantsCollar_coords]
  exact Pages.PlanarCurves.depth_cuff (by decide) _
    ⟨div_pos (radius_mem w).1 (by norm_num), by
      dsimp only; linarith [(radius_mem w).2]⟩

lemma radius_surj {r} (hr : r ∈ Ioo (0 : ℝ) 1) : ∃ w : Band, radius w = r := by
  refine ⟨⟨2*r-1, by constructor <;> linarith [hr.1, hr.2]⟩, ?_⟩
  dsimp [radius]
  ring

lemma pantsCollar_range (p : pantsBundle.X) : p ∈ range pantsCollar ↔ outerDepth p < 1/4 := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [outerDepth_pantsCollar]
    linarith [(radius_mem z.2).2]
  intro h
  obtain ⟨θ, hθ⟩ := Pages.PlanarCurves.exists_collar_coordinate (n := 2) (by decide) none p.2
    (h.le.trans (by norm_num))
  have lo : 0 < outerDepth p := Pages.PlanarCurves.depth_pos p.2.property none
  obtain ⟨w, hw⟩ := radius_surj (r := outerDepth p * 4) ⟨by linarith, by linarith⟩
  exact ⟨((θ / p.1⁻¹^2, p.1⁻¹), w), by
    rw [pantsCollar_coords, inv_inv, div_mul_cancel, hw, mul_div_cancel_right₀ _ (by norm_num)]
    exact Prod.ext rfl hθ⟩

def boundaryDepth (q : Pages.PlanarCurves.EndProfile) : Pages.PlanarCurves.EndProfiles 2
  | none => q
  | some _ => .id

def trimOuterCollar (q : Pages.PlanarCurves.EndProfile) :
    Manifold.Collars.OrientedEmbedding pantsBundle pantsBundle :=
  { f := Prod.map id ((boundaryDepth q).place (by decide)).f
    preservesOrientation := (Manifold.Orientation.PreservesOrientation.identity _).prod ((boundaryDepth q).place (by decide)).preservesOrientation
    inj := injective_id.prodMap ((boundaryDepth q).place (by decide)).inj }

lemma trimOuterCollar_range (q : Pages.PlanarCurves.EndProfile) (p : pantsBundle.X) :
    p ∈ range (trimOuterCollar q).f ↔ q 0 < outerDepth p := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ((boundaryDepth q).range_place (by decide) _).mp ⟨x.2, rfl⟩ none
  intro h
  obtain ⟨y, hy⟩ := ((boundaryDepth q).range_place (by decide) p.2).mpr (by
    rintro (_|i)
    · exact h
    · exact Pages.PlanarCurves.depth_pos p.2.property _)
  exact ⟨(p.1, y), Prod.ext rfl hy⟩

lemma trimOuterCollar_cuff (q : Pages.PlanarCurves.EndProfile) (x y : Circle) (i : Label)
    {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 8) :
    (trimOuterCollar q).f (x, Pages.PlanarCurves.cuff i (y, d)) =
      (x, Pages.PlanarCurves.cuff i (y, boundaryDepth q i d)) :=
  Prod.ext rfl ((boundaryDepth q).place_cuff (by decide) i y hd)

structure TruncatedVertex (Y : Manifold.Collars.OrientedManifold 3) where
  pantsEmbedding : Manifold.Collars.OrientedEmbedding pantsBundle Y
  tube : Manifold.Collars.OrientedEmbedding diskBundle Y
  cover : ∀ y, y ∈ range pantsEmbedding.f ∨ y ∈ range tube.f
  q : Pages.PlanarCurves.EndProfile
  endpt : q 1 = 1/4
  tube_core_avoids_pants (p : diskBundle.X) : ‖p.2.val‖ ≤ 4 * q 0 → tube.f p ∉ range pantsEmbedding.f
  neck (a m : Circle) (d : OpenUnit) (z : orientedOpenDisk.X)
      (hz : z.val = (4 * q d.val) • (m : ℂ)) :
    tube.f (a, z) = pantsEmbedding.f (m⁻¹, Pages.PlanarCurves.cuff none (a*m^2, d.val))

namespace TruncatedVertex
variable {Y : Manifold.Collars.OrientedManifold 3} (M : TruncatedVertex Y)

lemma flange :
    Manifold.Collars.CompatibleOverlap (trimOuterCollar M.q) pantsCollarPlacement M.pantsEmbedding
      (diskCollarPlacement.comp M.tube) := by
  refine ⟨?_, ?_⟩
  · intro x
    rw [trimOuterCollar_range]
    rcases lt_or_ge (M.q 0) (outerDepth x) with h|h
    · exact .inl h
    right
    apply (pantsCollar_range x).mpr
    rw [← M.endpt]
    exact h.trans_lt (M.q.path.strict zero_lt_one)
  · rintro x ⟨⟨a, m⟩, w⟩
    rcases le_or_gt (radius w / 4) (M.q 0) with h|h
    · apply Manifold.Collars.CompatibleOverlap.iff_of_neither
      · rw [trimOuterCollar_range, show pantsCollarPlacement.f = pantsCollar from rfl,
            outerDepth_pantsCollar]
        exact h.not_gt
      · apply M.tube_core_avoids_pants
        change ‖(polarInclusion (m, w)).val‖ ≤ _
        rw [polarInclusion_norm]
        dsimp only
        linarith
    obtain ⟨d, hd⟩ := M.q.path.onto (radius w / 4)
    have hh : d ∈ Ioo (0 : ℝ) 1 := by
      rw [mem_Ioo, ← M.q.path.strict.lt_iff_lt, hd]
      refine ⟨h, M.q.path.strict.lt_iff_lt.mp ?_⟩
      rw [hd, M.endpt]
      linarith [(radius_mem w).2]
    apply Manifold.Collars.CompatibleOverlap.iff_of_pair (z :=
        (m⁻¹, Pages.PlanarCurves.cuff none (a*m^2, d)))
    · rw [show pantsCollarPlacement.f = pantsCollar from rfl, pantsCollar_coords,
          trimOuterCollar_cuff _ _ _ _
        ⟨hh.1,hh.2.le.trans (by norm_num)⟩]
      rw [show boundaryDepth M.q none = M.q from rfl, hd]
    · symm
      apply M.neck a m ⟨d, hh⟩
      change _ = (4*M.q d) • (m : ℂ)
      rw [hd, mul_div_cancel₀ _ (by norm_num)]
      rfl

def base : Manifold.Collars.OrientedEmbedding pantsBundle Y := M.flange.place

lemma base_pantsEmbedding (x) : M.base.f ((trimOuterCollar M.q).f x) = M.pantsEmbedding.f x :=
  M.flange.left x

lemma base_pantsCollar (z) : M.base.f (pantsCollar z) = M.tube.f (diskCollar z) :=
  M.flange.right z

def vertexModel (b : Bool) (h : b = true) : VertexModel Y b where
  base := M.base
  tube _ := M.tube
  bypass _ a := by
    rintro ⟨x, e⟩
    rcases M.flange.cover x with ⟨x,rfl⟩|⟨z,rfl⟩
    · rw [M.base_pantsEmbedding] at e
      refine M.tube_core_avoids_pants (a, diskCenter) ?_ ⟨_, e⟩
      change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]
      linarith [M.q.base]
    rw [show pantsCollarPlacement.f = pantsCollar from rfl, M.base_pantsCollar] at e
    exact (diskCollar_range (a, diskCenter)).mp ⟨z, M.tube.inj e⟩ rfl
  cover y := by
    rcases M.cover y with ⟨x,rfl⟩|⟨⟨a,z⟩,rfl⟩
    · exact .inl ⟨_, M.base_pantsEmbedding x⟩
    by_cases hz : z = diskCenter
    · exact .inr ⟨h, a, by rw [hz]⟩
    obtain ⟨p, hp⟩ := (diskCollar_range (a, z)).mpr hz
    rw [← hp]
    exact .inl ⟨_, M.base_pantsCollar p⟩
  overlap _ a z m r hr hz := by
    have er : ‖z.val‖ = r := by simp [hz,abs_of_pos hr]
    obtain ⟨w, rfl⟩ := radius_surj ⟨hr, er ▸ z.property⟩
    rw [← pantsCollar_coords, M.base_pantsCollar]
    exact congrArg M.tube.f (Prod.ext rfl (Subtype.ext hz))

end TruncatedVertex
end ExoticSphere.VertexCharge

end

end OAI.Geometry
