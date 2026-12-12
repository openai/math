import OAI.Geometry.ExoticSphere.Sweep.VerticalAdjustment
import OAI.Geometry.Skein.RegularLevels

/-!
Construct planar boxes about isolated critical zeros with controlled intersections along their
edges.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.FramedInsertion

abbrev square := bar ×ˢ bar

lemma square_compact : IsCompact square := isCompact_Icc.prod isCompact_Icc

variable {Y : OpenManifold 2}

structure GraphChart (Y : OpenManifold 2) (f : Y.X → ℝ) where
  toFun : ℝ × ℝ → Y.X
  here : ∀ z ∈ square, LocalDiffeoAt Grid Y toFun z
  inj : InjOn toFun square
  blank : ∀ x ∈ bar, ∀ y, Wall y → f (toFun (x, y)) ≠ 0
  wall : ∀ x, Wall x → ∀ y ∈ bar, f (toFun (x, y)) = 0 →
    LocalDiffeoAt R R (fun y => f (toFun (x, y))) y

namespace GraphChart

private lemma chart (p : Y.X) :
    ∃ c : ℝ × ℝ → Y.X, c (0, 0) = p ∧ LocalDiffeoAt Grid Y c (0, 0) := by
  obtain ⟨c, cp⟩ := Y.atlas.exists_euclidean_chart p
  let a : Skein.Euclidean 2 := c p
  have h : LocalDiffeoAt Y (TangleCategory.Euclidean 2) c p :=
    localDiffeoAt_partialDiffeo (A := Y) (B := TangleCategory.Euclidean 2) c cp
  let v := pair.symm a
  let l (z : ℝ × ℝ) := pair (z.1 + v.1, z.2 + v.2)
  have n (w : ℝ × ℝ) : MapsTangent Grid (0, 0) w (TangleCategory.Euclidean 2) l (pair w) := by
    have i := mapsTangent_id Grid (0, 0) w
    exact ((i.fst.add (mapsTangent_const R v.1)).pack (i.snd.add (mapsTangent_const R v.2))).revise
      (congrArg pair (Prod.ext (add_zero _) (add_zero _)))
  have j : LocalDiffeoAt Grid (TangleCategory.Euclidean 2) l (0, 0) :=
    (n (0, 0)).smoothAt.localDiffeoAt
    (show Bijective _ from
      (show ⇑(derivAt Grid (TangleCategory.Euclidean 2) l (0, 0)) = pair from funext fun w => (n w).deriv_eq).symm ▸
        pair.bijective)
  have e : l (0, 0) = a := by
    change pair ((0 : ℝ) + v.1, (0 : ℝ) + v.2) = _
    rw [zero_add, zero_add]
    exact pair.apply_symm_apply _
  exact ⟨h.inv ∘ l, (congrArg h.inv e).trans h.at_inv,
    (show LocalDiffeoAt (TangleCategory.Euclidean 2) Y h.inv (l (0,0)) by rw [e]; exact h.localDiffeoAt_inv).comp j⟩

/-- Find opposite points avoiding zero in an open set above the horizontal. -/
private lemma opposite {f : ℝ × ℝ → ℝ} {u : Set (ℝ × ℝ)}
    (hu : IsOpen u) (ne : u.Nonempty)
    (h : ∀ z, z ∈ u ∨ -z ∈ u → SmoothAt Grid R f z ∧
      (f z = 0 → Surjective (derivAt Grid R f z))) :
    ∃ z ∈ u, f z ≠ 0 ∧ f (-z) ≠ 0 := by
  have often (z) (hz : z ∈ u ∨ -z ∈ u) : ∃ᶠ y in 𝓝 z, f y ≠ 0 := by
    by_contra he
    have e : f =ᶠ[𝓝 z] fun _ => 0 :=
      (not_frequently.mp he).mono fun _ i => not_not.mp i
    obtain ⟨v, hv⟩ := (h z hz).2 e.eq_of_nhds (1 : ℝ)
    erw [d_congr e, d_const (A := Grid) (B := R) (0 : ℝ)] at hv
    exact (show (0 : ℝ) ≠ 1 from zero_ne_one) hv
  obtain ⟨z, hz⟩ := ne
  obtain ⟨w, fw, hw⟩ := ((often z (.inl hz)).and_eventually (hu.mem_nhds hz)).exists
  have t : Tendsto Neg.neg (𝓝 (-w)) (𝓝 w) := by
    simpa only [neg_neg] using (continuous_neg.tendsto (-w))
  obtain ⟨y, fy, hy, gy⟩ := ((often (-w) (.inr (by rwa [neg_neg]))).and_eventually
    (t.eventually ((show ∀ᶠ v in 𝓝 w, v ∈ u from hu.mem_nhds hw).and ((h w (.inl hw)).1.continuous.eventually_ne fw)))).exists
  exact ⟨-y, hy, gy, by rwa [neg_neg]⟩

private def shear (r : ℝ) (v : ℝ × ℝ) (z : ℝ × ℝ) :=
  (r*z.1 + v.1*z.2, v.2*z.2)

private lemma shear_inj {r : ℝ} {v : ℝ × ℝ} (hr : r ≠ 0) (hv : v.2 ≠ 0) :
    Injective (shear r v) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ e
  obtain rfl : y = y' := mul_left_cancel₀ hv (congrArg Prod.snd e)
  exact Prod.ext (mul_left_cancel₀ hr (add_right_cancel (congrArg Prod.fst e))) rfl

private lemma shear_here {r : ℝ} {v : ℝ × ℝ} (hr : r ≠ 0) (hv : v.2 ≠ 0) (z) :
    LocalDiffeoAt Grid Grid (shear r v) z := by
  have n (w : ℝ × ℝ) : MapsTangent Grid z w Grid (shear r v) (shear r v w) := by
    have i := mapsTangent_id Grid z w
    exact ((i.fst.scale r).add (i.snd.scale v.1)).pair (i.snd.scale v.2)
  refine (n (0, 0)).smoothAt.localDiffeoAt_inj ?_ rfl
  exact fun x y e => shear_inj hr hv ((n x).deriv_eq.symm.trans (e.trans (n y).deriv_eq))

private lemma pull_surj {f : Y.X → ℝ} {c : ℝ × ℝ → Y.X} {z}
    (here : LocalDiffeoAt Grid Y c z) (h : SmoothAt Y R f (c z))
    (s : Surjective (derivAt Y R f (c z))) :
    Surjective (derivAt Grid R (f ∘ c) z) := by
  rw [h.d_comp here.smoothAt]
  exact s.comp here.bij.2

/-- `GraphChart` in any neighborhood of any point isolated among critical zeros. -/
theorem small (f : Y.X → ℝ) (p : Y.X) (h : SmoothAt Y R f p)
    (isolated : ∀ᶠ z in 𝓝 p, z ≠ p → f z = 0 → Surjective (derivAt Y R f z))
    {u} (hu : u ∈ 𝓝 p) :
    ∃ t : GraphChart Y f, t.toFun (0, 0) = p ∧ MapsTo t.toFun square u := by
  obtain ⟨c, e, j⟩ := chart p
  obtain ⟨r, r0, i⟩ := j.inj
  have cp : Tendsto c (𝓝 (0, 0)) (𝓝 p) := e ▸ j.continuous
  obtain ⟨D, sub, od, d0⟩ := mem_nhds_iff.mp (inter_mem r0 (inter_mem j.near
    (cp (inter_mem hu (inter_mem h.near isolated)))))
  have cd : InjOn c D := i.mono (fun _ hx => (sub hx).1)
  have k z (hz : z ∈ D) :
      LocalDiffeoAt Grid Y c z ∧ c z ∈ u ∧ SmoothAt Y R f (c z) ∧
        (z ≠ (0, 0) → f (c z) = 0 → Surjective (derivAt Y R f (c z))) := by
    obtain ⟨-, a, b, g, q⟩ := sub hz
    exact ⟨a, b, g, fun ne => q fun l => ne (cd hz d0 (l.trans e.symm))⟩
  let F : ℝ × ℝ → ℝ := f ∘ c
  have fs z (hz : z ∈ D) : SmoothAt Grid R F z :=
    (k _ hz).2.2.1.comp (k _ hz).1.smoothAt
  -- Choose v, with the whole segment staying in D.
  let p₀ : ℝ × ℝ := (0, 0)
  have near : ∀ᶠ v in 𝓝 p₀, ∀ y ∈ bar, shear 1 v (0, y) ∈ D := by
    refine tube isCompact_Icc (p := fun (v, y) => shear 1 v (0, y) ∈ D) ?_
    intro y _
    have ct : Continuous (fun z : (ℝ × ℝ) × ℝ => shear 1 z.1 (0, z.2)) := by
      unfold shear
      fun_prop
    exact ct.continuousAt (od.mem_nhds (by simpa [shear, p₀] using d0))
  obtain ⟨u₀, us, uo, u0⟩ := mem_nhds_iff.mp near
  let u₁ := u₀ ∩ {z | z.2 ≠ 0}
  have ou : IsOpen u₁ :=
    uo.inter (isClosed_eq continuous_snd continuous_const).isOpen_compl
  have nu : u₁.Nonempty := by
    have t : Tendsto (fun y : ℝ => (0, y)) (𝓝[>] 0) (𝓝 p₀) :=
      (continuousAt_const.prodMk continuousAt_id).mono_left nhdsWithin_le_nhds
    obtain ⟨y, hy, uy⟩ := (show ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y ∧ (0, y) ∈ u₀ from
      inter_mem self_mem_nhdsWithin (t (uo.mem_nhds u0))).exists
    exact ⟨(0, y), uy, hy.ne'⟩
  have good : ∀ z, z ∈ u₁ ∨ -z ∈ u₁ → z ∈ D ∧ z.2 ≠ 0 := by
    rintro z (hz|hz)
    · refine ⟨?_, hz.2⟩
      simpa [shear] using (us hz.1 1 (by constructor <;> norm_num))
    · refine ⟨?_, neg_ne_zero.mp hz.2⟩
      simpa [shear] using (us hz.1 (-1) (by constructor <;> norm_num))
  obtain ⟨v, vu, av, bv⟩ := opposite (f := F) ou nu (fun z hz => by
    obtain ⟨dz, ne⟩ := good z hz
    obtain ⟨a, -, g, q⟩ := k z dz
    exact ⟨fs z dz, fun e => pull_surj a g (q (fun l => ne (congrArg Prod.snd l)) e)⟩)
  have vn : v.2 ≠ 0 := vu.2
  have line : ∀ y ∈ bar, shear 1 v (0, y) ∈ D := us vu.1
  have gap (y) (hy : Wall y) : F (shear 1 v (0, y)) ≠ 0 := by
    rcases hy with rfl|rfl
    · rw [show shear 1 v (0, -1) = -v by ext <;> simp [shear]]
      exact bv
    · simpa [shear] using av
  let σ (z : ℝ × (ℝ × ℝ)) := shear z.1 v z.2
  have ct : Continuous σ := by unfold σ shear; fun_prop
  have σ₀ (z) : σ (0,z) = shear 1 v (0,z.2) := by simp [σ,shear]
  have fit : ∀ᶠ r : ℝ in 𝓝 0, MapsTo (shear r v) square D := by
    refine tube square_compact (p := fun z => σ z ∈ D) ?_
    intro z hz
    exact ct.continuousAt (od.mem_nhds ((σ₀ z).symm ▸ line _ hz.2))
  have clear : ∀ᶠ r : ℝ in 𝓝 0, ∀ z ∈ bar ×ˢ {y | Wall y}, F (shear r v z) ≠ 0 := by
    refine tube (isCompact_Icc.prod Wall.compact) (p := fun z => F (σ z) ≠ 0) ?_
    intro z hz
    have wy : Wall z.2 := hz.2
    have g : σ (0, z) ∈ D := (σ₀ z).symm ▸ line _ wy.mem
    exact ((fs _ g).continuous.comp ct.continuousAt).eventually_ne
      (show F (σ (0, z)) ≠ 0 by rw [σ₀]; exact gap _ wy)
  let φ := F ∘ shear 1 v
  obtain ⟨l, b, ⟨ln, bp⟩, safe⟩ := mem_nhds_iff_exists_Ioo_subset.mp (fit.and clear)
  obtain ⟨w, works, wp, wb⟩ := (dense_wall φ).exists_between bp
  obtain ⟨fits, blank⟩ := safe (show w ∈ Ioo l b from ⟨ln.trans wp, wb⟩)
  have wn := wp.ne'
  refine ⟨⟨c ∘ shear w v,
    fun z hz => (k _ (fits hz)).1.comp (shear_here wn vn z),
    fun _ hz _ hz' e => shear_inj wn vn (cd (fits hz) (fits hz') e),
    fun x hx y hy => blank (x, y) ⟨hx, hy⟩,
    ?_⟩,
    ?_, fun z hz => (k _ (fits hz)).2.1⟩
  · intro x hx y hy zero
    have eq t : shear 1 v (w*x,t) = shear w v (x,t) := by simp [shear]
    have ex t : φ (w*x, t) = f (c (shear w v (x, t))) := congrArg F (eq t)
    change LocalDiffeoAt R R (fun t => f (c (shear w v (x, t)))) y
    refine LocalDiffeoAt.congr (A := R) (B := R) (f := fun t => φ (w*x, t)) ?_
      (Eventually.of_forall ex)
    have z₁ : shear 1 v (w*x,y) ∈ D := by rw [eq]; exact fits ⟨hx.mem,hy⟩
    have j := shear_here one_ne_zero vn (w*x, y)
    have z₂ : φ (w*x, y) = 0 := (ex y).trans zero
    refine works x hx y ((fs _ z₁).comp (B := Grid) (C := R) (g := F) j.smoothAt)
      (pull_surj (Y := Grid) (f := F) j (fs _ z₁) (pull_surj (k _ z₁).1 (k _ z₁).2.2.1
        ((k _ z₁).2.2.2 ?_ z₂))) z₂
    rw [eq]
    intro e
    have : (x, y) = (0, 0) := shear_inj wn vn (e.trans (by simp [shear]))
    exact hx.ne (congrArg Prod.fst this)
  · change c (shear w v (0, 0)) = p
    simpa [shear]

end GraphChart

variable {m : ℕ}

structure CorrectedChart (A : OpenManifold m) (Y : OpenManifold 2) (F : A.X × Y.X → ℝ)
    (p : A.X) (t : GraphChart Y (fun y => F (p, y))) where
  patch : (A.X × ℝ) × ℝ → Y.X
  smoothAt : ∀ q z, z ∈ square → SmoothAt (Graph.Patch A) Y patch ((q, z.1), z.2)
  here : ∀ q z, z ∈ square → LocalDiffeoAt Grid Y (fun z => patch ((q, z.1), z.2)) z
  inj : ∀ q, InjOn (fun z : ℝ × ℝ => patch ((q, z.1), z.2)) square
  sub : ∀ q, MapsTo (fun z : ℝ × ℝ => patch ((q, z.1), z.2)) square (t.toFun '' square)
  mid : ∀ q y, patch ((q, 0), y) = t.toFun (0, y)
  top : ∀ q x y, Wall y → patch ((q, x), y) = t.toFun (x, y)
  close : ∀ x, Wall x → ∀ᶠ a in 𝓝 (p, x), ∀ y ∈ bar,
    AgreesNearZeros (fun z : (A.X × ℝ) × ℝ => F (z.1.1, patch z)) (fun z => F (p, t.toFun (x, z.2))) (a, y)

namespace GraphChart
variable {A : OpenManifold m} {F : A.X × Y.X → ℝ} {p : A.X}
variable [T2Space A.X] [SecondCountableTopology A.X]

lemma correct (t : GraphChart Y (fun y => F (p, y)))
    (h : ∀ y, SmoothAt (A.prod Y) R F (p, y)) :
    Nonempty (CorrectedChart A Y F p t) := by
  let r (z : (A.X × ℝ) × ℝ) := F (z.1.1, t.toFun (z.1.2, z.2))
  obtain ⟨s, sm, sc⟩ := verticalAdjustment_both (F := r) p 0
    (fun i => i.ne rfl)
    (fun x hx y hy =>
      (h _).comp (A := Graph.Patch A) (smoothAt_fst.fst.pair
        ((t.here _ ⟨hx.mem, hy⟩).smoothAt.comp (smoothAt_fst.snd.pair smoothAt_snd))))
    (by
      intro x hx y hy e
      refine ⟨⟨?_, ?_⟩, t.wall _ hx y hy e⟩
      · refine lt_of_le_of_ne hy.1 ?_
        rintro rfl
        exact (t.blank x hx.mem _ (.inl rfl)) e
      · refine lt_of_le_of_ne hy.2 ?_
        rintro rfl
        exact (t.blank x hx.mem _ (.inr rfl)) e)
  let map q (z : ℝ × ℝ) := (z.1, s.val ((q, z.1), z.2))
  have stay q : MapsTo (map q) square square :=
    fun _ hz => ⟨hz.1, s.stay _ hz.2⟩
  have reg q (z : ℝ × ℝ) : LocalDiffeoAt Grid Grid (map q) z := by
    have i : SmoothAt Grid R (fun z => s.val ((q, z.1), z.2)) z :=
      (s.smoothAt _).comp (((smoothAt_const q).pair smoothAt_fst).pair smoothAt_snd)
    exact i.localDiffeoAt_over (s.vert (q, z.1) z.2)
  have im q : Injective (map q) := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ e
    obtain rfl : x = x' := congrArg Prod.fst e
    exact Prod.ext rfl ((s.mono _).injective (congrArg Prod.snd e))
  refine ⟨{
    patch := fun z => t.toFun (z.1.2, s.val z)
    smoothAt := fun q z hz =>
      (t.here _ (stay q hz)).smoothAt.comp (A := Graph.Patch A)
        (smoothAt_fst.snd.pair (s.smoothAt _))
    here := fun q z hz => (t.here _ (stay q hz)).comp (reg _ _)
    inj := fun q _ hz _ hz' e => im q (t.inj (stay q hz) (stay q hz') e)
    sub := fun q _ hz => ⟨_, stay q hz, rfl⟩
    mid := fun q y => congrArg t.toFun (Prod.ext rfl (sm q y))
    top := ?_
    close := sc }⟩
  intro q x y hy
  refine congrArg t.toFun (Prod.ext rfl (s.off _ _ ?_))
  rcases hy with rfl|rfl <;> norm_num [Band]

end GraphChart

structure GraphFamily (A : OpenManifold m) (Y : OpenManifold 2) where
  g : A.X → FramedInsertion.Graph Y
  time : A.X → OpenUnit
  smooth : Graph.Smoothly A g
  smooth_time : ∀ p, SmoothAt A openUnitInterval time p

variable {A : OpenManifold m}

namespace GraphFamily
variable (D : GraphFamily A Y)

def low (z : A.X × Y.X) :=
  (D.g z.1).timeWeight * ((D.time z.1).val - ((D.g z.1).height z.2).val)

lemma low_eq_zero {p y} : D.low (p, y) = 0 ↔ D.time p = (D.g p).height y := by
  change _ * (_ - _) = (0 : ℝ) ↔ _
  rw [mul_eq_zero, or_iff_right (D.g p).timeWeight_ne_zero, sub_eq_zero, Subtype.val_inj]

def slicePhase (p : A.X) (x : (SurfaceBand Y).X) := (D.g p).definingMap (x, D.time p)

def slice (p : A.X) := (D.g p).slice (D.time p)

lemma smoothAt_low (z) : SmoothAt (A.prod Y) R D.low z :=
  ((D.smooth.timeWeight _).comp smoothAt_fst).mul
    (((smoothAt_pos.mp (D.smooth_time _)).comp smoothAt_fst).sub
        (smoothAt_pos.mp (D.smooth.height z)))

lemma low_surj {p y} (h : (D.g p).slope y ≠ 0) :
    Surjective (derivAt Y R (fun y => D.low (p, y)) y) := by
  intro r
  let t := (D.g p).timeWeight
  change ℝ at r
  obtain ⟨v, hv⟩ := (D.g p).slope_surj h (-(r/t))
  have n : MapsTangent Y y v R (fun y => ((D.g p).height y).val) (-(r/t)) :=
    ((mapsTangent_self ((D.g p).reg y)).pos).revise hv
  refine ⟨v, (((mapsTangent_const R (D.time p).val).sub n).scale t).deriv_eq.trans ?_⟩
  change t * (0 - -(r/t)) = r
  rw [zero_sub, neg_neg, mul_div_cancel₀ _ (D.g p).timeWeight_ne_zero]

abbrev SpatialChart (p : A.X) := GraphChart Y (fun y => D.low (p, y))

lemma spatialChart [T1Space Y.X] (p)
    (fin : {y | D.time p = (D.g p).height y ∧ (D.g p).slope y = 0}.Finite)
    (y₀ : Y.X) {u} (hu : u ∈ 𝓝 y₀) :
    ∃ t : D.SpatialChart p, t.toFun (0, 0) = y₀ ∧ MapsTo t.toFun square u := by
  apply GraphChart.small _ _ (D.smoothAt_low _).slice _ hu
  filter_upwards [((fin.sdiff (t := {y₀})).isClosed.isOpen_compl).mem_nhds
    (x := y₀) (fun h => h.2 rfl)]
    with y hy ne e
  exact D.low_surj (fun h => hy ⟨⟨D.low_eq_zero.mp e, h⟩, ne⟩)

def stretchVal (r : ℝ) (p : A.X) (z : ℝ) :=
  (D.g p).depth.val + (r * (D.g p).depthWeight⁻¹) * z

def stretch (r : ℝ) (p : A.X) (z : ℝ) : Band :=
  if h : D.stretchVal r p z ∈ Band then ⟨_, h⟩ else 0

lemma stretch_val {r p z} (h : D.stretchVal r p z ∈ Band) :
    (D.stretch r p z).val = D.stretchVal r p z :=
  congrArg Subtype.val (dite_eq_left h)

lemma smoothAt_stretchVal (r) (a) :
    SmoothAt (A.prod R) R (fun a => D.stretchVal r a.1 a.2) a :=
  ((smoothAt_band.mp (D.smooth.depth _)).comp smoothAt_fst).add
    (((smoothAt_const _).mul
      (((D.smooth.depthWeight _).comp smoothAt_fst).inv (D.g _).depthWeight_ne_zero)).mul smoothAt_snd)

lemma smoothAt_stretch {r} {a : A.X × ℝ}
    (h : D.stretchVal r a.1 a.2 ∈ Band) :
    SmoothAt (A.prod R) openBand (fun a => D.stretch r a.1 a.2) a := by
  refine smoothAt_band.mpr ((D.smoothAt_stretchVal r a).congr ?_)
  filter_upwards [(D.smoothAt_stretchVal r a).continuous
      ((show IsOpen Band from isOpen_Ioo).mem_nhds h)] with b hb
  exact (D.stretch_val hb).symm

lemma stretch_small (p) {u} (hu : u ∈ 𝓝 (D.g p).depth) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ z ∈ bar,
      D.stretchVal r p z ∈ Band ∧ D.stretch r p z ∈ u := by
  have ou : Subtype.val '' u ∈ 𝓝 (D.g p).depth.val :=
    (band_localDiffeoAt _).map ▸ image_mem_map hu
  have e : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z ∈ bar, D.stretchVal r p z ∈ Subtype.val '' u := by
    refine tube (p := fun (r, z) => D.stretchVal r p z ∈ _) isCompact_Icc ?_
    intro z _
    have t : Tendsto (fun a : ℝ × ℝ => D.stretchVal a.1 p a.2)
        (𝓝 (0, z)) (𝓝 (D.g p).depth.val) := by
      have c : Continuous (fun a : ℝ × ℝ => D.stretchVal a.1 p a.2) := by
        unfold stretchVal; fun_prop
      simpa [stretchVal] using c.tendsto (0, z)
    exact t ou
  obtain ⟨r, e, hr⟩ := ((e.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin)).exists
  refine ⟨r, hr.ne', fun z hz => ?_⟩
  obtain ⟨w, wu, ew⟩ := e z hz
  have h : D.stretchVal r p z ∈ Band := ew ▸ w.prop
  exact ⟨h, (Subtype.ext (ew.trans (D.stretch_val h).symm) : w = _) ▸ wu⟩

lemma stretch_inj {r} (hr : r ≠ 0) {p} {y z}
    (hy : D.stretchVal r p y ∈ Band) (hz : D.stretchVal r p z ∈ Band)
    (e : D.stretch r p y = D.stretch r p z) : y = z :=
  mul_left_cancel₀ (mul_ne_zero hr (inv_ne_zero (D.g p).depthWeight_ne_zero))
    (add_left_cancel
      (((D.stretch_val hy).symm.trans (congrArg Subtype.val e)).trans (D.stretch_val hz)))

lemma slopeAndRay_stretch {r p z} (h : D.stretchVal r p z ∈ Band) (v : ℝ) :
    MapsTangent R z v openBand (D.stretch r p)
      ((r * (D.g p).depthWeight⁻¹) * v : ℝ) := by
  have n : MapsTangent R z v R (D.stretchVal r p)
      ((r * (D.g p).depthWeight⁻¹) * v : ℝ) :=
    ((mapsTangent_const R _).add ((mapsTangent_id R z v).scale _)).revise (zero_add _)
  refine mapsTangent_band (n.congr ?_)
  filter_upwards [n.smoothAt.continuous ((show IsOpen Band from isOpen_Ioo).mem_nhds h)]
    with y hy
  exact (D.stretch_val hy).symm

lemma here_stretch {r p z} (hr : r ≠ 0) (h : D.stretchVal r p z ∈ Band) :
    LocalDiffeoAt R openBand (D.stretch r p) z :=
  (D.slopeAndRay_stretch h 0).smoothAt.localDiffeoAt_inj
    (fun (v w : ℝ) e => show v = w from mul_left_cancel₀ (mul_ne_zero hr
          (inv_ne_zero (D.g p).depthWeight_ne_zero))
      (((D.slopeAndRay_stretch h v).deriv_eq.symm.trans e).trans (D.slopeAndRay_stretch h w).deriv_eq)) rfl

end GraphFamily

abbrev ClosedBox := Grid.prod R

abbrev cube := square ×ˢ bar

lemma cube_compact : IsCompact cube := square_compact.prod isCompact_Icc

namespace GraphFamily
variable (D : GraphFamily A Y)

structure ChartData (p : A.X) where
  graphChart : D.SpatialChart p
  correction : CorrectedChart A Y D.low p graphChart
  r : ℝ
  nz : r ≠ 0
  safe : ∀ z ∈ bar, D.stretchVal r p z ∈ Band

namespace ChartData
variable {D} {p : A.X} (l : D.ChartData p)

def correctedSurfacePatch (q : A.X) (z : ℝ × ℝ) := l.correction.patch ((q, z.1), z.2)

def send (q : A.X) (z : ClosedBox.X) : (SurfaceBand Y).X :=
  (l.correctedSurfacePatch q z.1, D.stretch l.r q z.2)

def Small (q : A.X) := ∀ z ∈ bar, D.stretchVal l.r q z ∈ Band

lemma near_small : ∀ᶠ q in 𝓝 p, l.Small q := by
  refine tube (p := fun z => D.stretchVal l.r z.1 z.2 ∈ Band)
    (show IsCompact bar from isCompact_Icc) ?_
  intro z hz
  exact (D.smoothAt_stretchVal l.r (p, z)).continuous
    ((show IsOpen Band from isOpen_Ioo).mem_nhds (l.safe z hz))

lemma smoothAt {q} (h : l.Small q) {z} (hz : z ∈ cube) :
    SmoothAt (A.prod ClosedBox) (SurfaceBand Y) (fun a => l.send a.1 a.2) (q, z) :=
  ((l.correction.smoothAt q _ hz.1).comp
    ((smoothAt_fst.pair smoothAt_snd.fst.fst).pair smoothAt_snd.fst.snd)).pair
    ((D.smoothAt_stretch (a := (q, z.2)) (h z.2 hz.2)).comp (A := A.prod ClosedBox)
      (B := A.prod R) (f := fun a => (a.1, a.2.2)) (x := (q, z))
      (smoothAt_fst.pair smoothAt_snd.snd))

lemma here {q} (h : l.Small q) {z} (hz : z ∈ cube) :
    LocalDiffeoAt ClosedBox (SurfaceBand Y) (l.send q) z :=
  (l.correction.here q _ hz.1).prod (D.here_stretch l.nz (h z.2 hz.2))

lemma inj {q} (h : l.Small q) :
    InjOn (l.send q) cube :=
  fun _ hz _ hz' e => Prod.ext
    (l.correction.inj q hz.1 hz'.1 (congrArg Prod.fst e))
    (D.stretch_inj l.nz (h _ hz.2) (h _ hz'.2) (congrArg Prod.snd e))

lemma mid (q : A.X) :
    l.send q ((0, 0), 0) = (l.graphChart.toFun (0, 0), (D.g q).depth) := by
  have e : D.stretchVal l.r q 0 = (D.g q).depth.val := by simp [stretchVal]
  exact Prod.ext (l.correction.mid q _)
    (Subtype.ext ((D.stretch_val (by rw [e]; exact (D.g q).depth.prop)).trans e))

lemma slicePhase_send {q} {z : ClosedBox.X} (h : D.stretchVal l.r q z.2 ∈ Band) :
    D.slicePhase q (l.send q z) = pair (D.low (q, l.correctedSurfacePatch q z.1), l.r * (show ℝ from z.2)) := by
  refine congrArg pair (Prod.ext rfl ?_)
  change (D.g q).depthWeight * ((D.stretch l.r q z.2).val - _) = l.r * (show ℝ from z.2)
  rw [D.stretch_val h, stretchVal, add_sub_cancel_left, ← mul_assoc,
    mul_comm _ (l.r * _), mul_assoc l.r, inv_mul_cancel₀ (D.g q).depthWeight_ne_zero, mul_one]

lemma slicePhase_send_eventuallyEq {q} (h : l.Small q) {z} (hz : z ∈ cube) :
    (fun a : A.X × ClosedBox.X => D.slicePhase a.1 (l.send a.1 a.2))
      =ᶠ[𝓝 (q, z)] fun a => pair (D.low (a.1, l.correctedSurfacePatch a.1 a.2.1), l.r * (show ℝ from a.2.2)) := by
  have ct : ContinuousAt (fun a : A.X × ClosedBox.X => D.stretchVal l.r a.1 a.2.2) (q, z) :=
    (D.smoothAt_stretchVal l.r (q, z.2)).continuous.comp
      (f := fun a : A.X × ClosedBox.X => (a.1, a.2.2)) (x := (q, z)) (continuousAt_fst.prodMk (continuousAt_snd.comp continuousAt_snd))
  filter_upwards [ct ((show IsOpen Band from isOpen_Ioo).mem_nhds (h _ hz.2))]
    with a ha
  exact l.slicePhase_send ha

end ChartData

/-- Tiny as desired, capturing a given point of the graph. -/
theorem exists_chartInNeighborhood [T2Space A.X] [SecondCountableTopology A.X] [T1Space Y.X]
    (p : A.X)
    (fin : {y | D.time p = (D.g p).height y ∧ (D.g p).slope y = 0}.Finite)
    (y₀ : Y.X) {u} (hu : u ∈ 𝓝 (y₀, (D.g p).depth)) :
    ∃ l : D.ChartData p, l.graphChart.toFun (0, 0) = y₀ ∧
      ∀ᶠ q in 𝓝 p, MapsTo (l.send q) cube u := by
  obtain ⟨o, no, oo, ho⟩ := mem_nhds_iff.mp hu
  obtain ⟨v, vn, w, wn, vw⟩ := mem_nhds_prod_iff.mp (oo.mem_nhds ho)
  obtain ⟨t, m, h⟩ := D.spatialChart p fin y₀ vn
  obtain ⟨r, nz, s⟩ := D.stretch_small p wn
  obtain ⟨c⟩ := t.correct (fun y => D.smoothAt_low _)
  let l : D.ChartData p := ⟨t, c, r, nz, fun z hz => (s z hz).1⟩
  refine ⟨l, m, tube cube_compact (p := fun a => l.send a.1 a.2 ∈ u) ?_⟩
  intro z hz
  obtain ⟨a, ha, ea⟩ := c.sub p hz.1
  have correctedSurfacePatch : l.correctedSurfacePatch p z.1 ∈ v := (show t.toFun a = l.correctedSurfacePatch p z.1 from ea) ▸ h ha
  have m : l.send p z ∈ o := vw ⟨correctedSurfacePatch, (s z.2 hz.2).2⟩
  exact (l.smoothAt l.safe hz).continuous (mem_of_superset (oo.mem_nhds m) no)

end GraphFamily

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
