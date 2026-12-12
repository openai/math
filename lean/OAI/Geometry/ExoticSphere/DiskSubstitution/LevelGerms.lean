import OAI.Analysis.PositiveDeterminant.SmoothPath
import OAI.Geometry.ExoticSphere.DiskSubstitution.DiskLayouts
import OAI.Geometry.Skein.FramedFamily.DiffeomorphismStability

/-!
Charts that preserve levels near a slice retain this property under composition and local inversion.
-/

/-! ## Clear germs -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching
namespace Equator
open scoped ContDiff
local notation "δ" => derivAt ambientSpace ambientSpace

section Conversion

variable {k : ℕ} {P : OpenManifold k} {x : P.X} {f : P.X → Solid}

lemma vector (h : SmoothAt P ambientSpace f x) : SmoothAt P (vec Solid) f x :=
  (h.fst.fst.prodVec h.fst.snd).prodVec h.snd

lemma unvector (h : SmoothAt P (vec Solid) f x) : SmoothAt P ambientSpace f x :=
  ((h.post _ contDiff_fst.fst R.atlas.dim).pair
    (h.post _ contDiff_fst.snd R.atlas.dim)).pair (h.post _ contDiff_snd R.atlas.dim)

lemma delta (h : SmoothAt P ambientSpace f x) :
    derivAt P ambientSpace f x = derivAt P (vec Solid) f x := by
  have a := h.fst.fst.d_pair h.fst.snd
  have b := h.fst.fst.d_prodVec h.fst.snd
  exact (h.fst.d_pair h.snd).trans
    ((congrArg (fun L : ModelSpace P →L[ℝ] Base => L.prod (derivAt P R (fun y => (f y).2) x))
      (a.trans b.symm)).trans
      ((h.fst.fst.prodVec h.fst.snd).d_prodVec h.snd).symm)

end Conversion

variable {f g : Solid → Solid} {x : Solid}

def PreservesPlaneAt (f : Solid → Solid) (x : Solid) : Prop :=
  x.2 = 0 → Disk.Barrel.PlanarAt f x

def PreservesPlane (f : Solid → Solid) : Prop := ∀ x, PreservesPlaneAt f x

lemma PreservesPlaneAt.congr (h : PreservesPlaneAt f x) (e : f =ᶠ[𝓝 x] g) :
    PreservesPlaneAt g x := by
  intro l
  exact ⟨by rw [← e.eq_of_nhds]; exact (h l).level,
    by rw [← d_congr e]; exact (h l).up⟩

lemma PreservesPlaneAt.comp (h : PreservesPlaneAt g (f x)) (k : PreservesPlaneAt f x)
    (hg : SmoothAt ambientSpace ambientSpace g (f x)) (hf : SmoothAt ambientSpace ambientSpace f
        x) :
    PreservesPlaneAt (g ∘ f) x := by
  intro l
  obtain ⟨l', u, r, e⟩ := k l
  obtain ⟨l'', v, s, b⟩ := h l'
  refine ⟨l'', u*v, mul_pos r s, ?_⟩
  erw [hg.d_comp hf, ContinuousLinearMap.comp_apply, e, map_smul, b, mul_smul]

lemma preservesPlane_id : PreservesPlane id :=
  fun _ l => ⟨l, 1, zero_lt_one, by rw [d_id, one_smul]; rfl⟩

section

/-- Plane inclusion. -/
def equator (b : Base) : Solid := (b, 0)

def proj (f : Solid → Solid) : Base → Base :=
  Prod.fst ∘ f ∘ equator

lemma smooth_equator (b) : SmoothAt floorPlane ambientSpace equator b :=
  smoothAt_id.pair (smoothAt_const _)

lemma ct_equator : Continuous equator :=
  continuous_id.prodMk continuous_const

lemma equator_eq (l : x.2 = 0) : equator x.1 = x := Prod.ext rfl l.symm

lemma d_equator (b v) : derivAt floorPlane ambientSpace equator b v = equator v := by
  unfold equator
  change derivAt floorPlane ambientSpace (fun z => (id z, (0 : ℝ))) _ _ = _
  rw [(smoothAt_id (A := floorPlane)).d_pair (smoothAt_const (B := R) _), d_id, d_const]
  rfl

variable {b : Base}

lemma proj_smooth (h : SmoothAt ambientSpace ambientSpace f (equator b)) :
    SmoothAt floorPlane floorPlane (proj f) b :=
  (h.comp (smooth_equator _)).fst

lemma proj_germ (u : ∀ᶠ y in 𝓝 (equator b), PreservesPlaneAt f y) :
    equator ∘ proj f =ᶠ[𝓝 b] f ∘ equator :=
  (ct_equator.continuousAt.eventually u).mono
    fun _ i => equator_eq (i rfl).level

lemma proj_d (h : SmoothAt ambientSpace ambientSpace f (equator b))
    (u : ∀ᶠ y in 𝓝 (equator b), PreservesPlaneAt f y) (v) :
    δ f (equator b) (equator v) = equator (derivAt floorPlane floorPlane (proj f) b v) := by
  have e := DFunLike.congr_fun
    (d_congr (A := floorPlane) (B := ambientSpace) (proj_germ u).symm) v
  erw [h.d_comp (smooth_equator _), ContinuousLinearMap.comp_apply, d_equator,
    (smooth_equator _).d_comp (proj_smooth h), ContinuousLinearMap.comp_apply, d_equator] at e
  exact e

lemma proj_here (h : LocalDiffeoAt ambientSpace ambientSpace f (equator b))
    (u : ∀ᶠ y in 𝓝 (equator b), PreservesPlaneAt f y) :
    LocalDiffeoAt floorPlane floorPlane (proj f) b := by
  refine (proj_smooth h.smoothAt).localDiffeoAt_inj ?_ rfl
  intro v w e
  have a : equator v = equator w := h.bij.1 (by rw [proj_d h.smoothAt u, proj_d h.smoothAt u, e])
  exact (Prod.mk.inj a).1

end

lemma preservesPlaneAt_left (h : LocalDiffeoAt ambientSpace ambientSpace f x)
    (s : g ∘ f =ᶠ[𝓝 x] id) (l : x.2 = 0) (u : PreservesPlaneAt f x) :
    Disk.Barrel.PlanarAt g (f x) := by
  obtain ⟨_, t, r, e⟩ := u l
  have w := DFunLike.congr_fun (((h.of_left s).smoothAt.d_comp h.smoothAt).symm.trans
    (d_congr s)) vertical
  erw [d_id, ContinuousLinearMap.comp_apply, e, map_smul] at w
  refine ⟨by rw [show g (f x) = x from s.eq_of_nhds]; exact l,
    t⁻¹, inv_pos.mpr r, ?_⟩
  exact ((inv_smul_smul₀ r.ne' _).symm.trans (congrArg (t⁻¹ • ·) w))

lemma preservesPlaneAt_inverse_near (h : LocalDiffeoAt ambientSpace ambientSpace f x)
    (s : g ∘ f =ᶠ[𝓝 x] id) (l : x.2 = 0)
    (u : ∀ᶠ y in 𝓝 x, PreservesPlaneAt f y) :
    ∀ᶠ y in 𝓝 (f x), PreservesPlaneAt g y := by
  obtain ⟨b, rfl⟩ : ∃ b, equator b = x := ⟨_, equator_eq l⟩
  have a : ∀ᶠ c in 𝓝 (proj f b), Disk.Barrel.PlanarAt g (equator c) := by
    apply (proj_here h u).lift
    filter_upwards [proj_germ u, ct_equator.continuousAt.eventually
      ((h.near.and s.eventuallyEq_nhds).and u)]
      with c (e : equator (proj f c) = _) ⟨⟨w, r⟩, k⟩
    rw [e]
    exact preservesPlaneAt_left w r rfl k
  filter_upwards [continuous_fst.continuousAt.eventually a] with y p ly
  exact equator_eq ly ▸ p

lemma preservesPlane_inverse (e : Diffeo ambientSpace ambientSpace) (u : PreservesPlane e) :
    PreservesPlane e.symm := by
  let s := {b : Base | (e.symm (equator b)).2 = 0}
  have a : IsClosed s :=
    isClosed_eq (e.symm.continuous.comp ct_equator).snd continuous_const
  have L (b) : Disk.Barrel.PlanarAt e (equator b) := u _ rfl
  have m (b) : proj e b ∈ s := by
    have l : equator (proj e b) = e (equator b) := equator_eq (L b).level
    rw [show proj e b ∈ s ↔ (e.symm (equator (proj e b))).2 = 0 from Iff.rfl,
      l, e.symm_apply_apply]
    rfl
  have d : IsOpen s := by
    refine isOpen_iff_mem_nhds.mpr fun b l => ?_
    let c := (e.symm (equator b)).1
    have x : equator c = e.symm (equator b) := equator_eq l
    have y : proj e c = b :=
      (congrArg Prod.fst ((congrArg e x).trans (e.apply_symm_apply _)) :
        (e (equator c)).1 = (equator b).1)
    rw [← y, ← (proj_here (localDiffeoAt_diffeo e (equator c)) (Eventually.of_forall u)).map]
    exact (Eventually.of_forall m : ∀ᶠ j in 𝓝 c, proj e j ∈ s)
  have z : IsClopen s := ⟨a, d⟩
  intro y ly
  obtain ⟨b, rfl⟩ : ∃ b, equator b = y := ⟨_, equator_eq ly⟩
  have k : b ∈ s := by rw [z.eq_univ ⟨_,m 0⟩]; trivial
  rw [← e.apply_symm_apply (equator b)]
  exact preservesPlaneAt_left (localDiffeoAt_diffeo e _) (Eventually.of_forall e.symm_apply_apply) k
    (u _)

end Equator
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching
namespace Equator
open scoped ContDiff
local notation "δ" => derivAt ambientSpace ambientSpace

def blend (t : ℝ) (x y : Solid) : Solid :=
  (1 - t) • x + t • y

lemma blend_zero (x y) : blend 0 x y = x := by simp [blend]

lemma blend_one (x y) : blend 1 x y = y := by simp [blend]

lemma blend_self (t x) : blend t x x = x := by simp [blend, ← add_smul]

lemma smooth_blend {n} {P : OpenManifold n} {z : P.X} {w : P.X → ℝ} {f g : P.X → Solid}
    (t : SmoothAt P R w z)
    (h : SmoothAt P ambientSpace f z) (k : SmoothAt P ambientSpace g z) :
    SmoothAt P ambientSpace (fun y => blend (w y) (f y) (g y)) z :=
  unvector ((((smoothAt_const _).sub t).smul (vector h)).add (t.smul (vector k)))

variable {x : Solid} {f g : Solid → Solid} {w : Solid → ℝ}

private lemma d_weight {v : Solid} (t : SmoothAt ambientSpace R w x)
    (h : SmoothAt ambientSpace ambientSpace f x)
    (a : derivAt ambientSpace R w x v = 0) :
    derivAt ambientSpace (vec Solid) (fun y => w y • f y) x v =
      w x • δ f x v := by
  rw [delta h, t.d_smul (vector h)]
  erw [add_apply, ContinuousLinearMap.smulRight_apply, a, zero_smul, add_zero]
  rfl

lemma d_blend {v : Solid} (t : SmoothAt ambientSpace R w x)
    (h : SmoothAt ambientSpace ambientSpace f x) (k : SmoothAt ambientSpace ambientSpace g x)
    (a : derivAt ambientSpace R w x v = 0) :
    δ (fun y => blend (w y) (f y) (g y)) x v =
      blend (w x) (δ f x v) (δ g x v) := by
  have c := smoothAt_const (A := ambientSpace) (B := R) (x := x) (1 : ℝ)
  have d : derivAt ambientSpace R (fun y => (1 : ℝ) - w y) x v = 0 := by
    erw [c.d_sub t, d_const, sub_apply, a]
    exact sub_self (0 : ℝ)
  erw [delta (smooth_blend t h k)]
  unfold blend
  erw [((c.sub t).smul (vector h)).d_add (t.smul (vector k)),
    add_apply, d_weight t k a, d_weight (c.sub t) h d]

lemma preservesPlaneAt_blend (t : SmoothAt ambientSpace R w x)
    (h : SmoothAt ambientSpace ambientSpace f x) (k : SmoothAt ambientSpace ambientSpace g x)
    (b : w x ∈ Icc 0 1) (a : derivAt ambientSpace R w x vertical = 0)
    (l : x.2 = 0)
    (u : PreservesPlaneAt f x) (v : PreservesPlaneAt g x) :
    Disk.Barrel.PlanarAt (fun y => blend (w y) (f y) (g y)) x := by
  obtain ⟨p, r, rp, e⟩ := u l
  obtain ⟨q, s, sp, d⟩ := v l
  constructor
  · change (1-w x) * (f x).2 + w x * (g x).2 = 0
    rw [p, q, mul_zero, mul_zero, add_zero]
  · refine ⟨(1-w x)*r + w x*s, ?_, ?_⟩
    · rcases b.1.eq_or_lt with m|m
      · simpa [← m] using rp
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr b.2) rp.le) (mul_pos m sp)
    · erw [d_blend t h k a, e, d, blend, add_smul ((1-w x)*r), mul_smul, mul_smul]

lemma even_bump {K : Set Solid} (l : x.2 = 0) (m : K ∈ 𝓝 x) :
    ∃ w : Solid → ℝ, (∀ y, SmoothAt ambientSpace R w y) ∧
      (∀ y, w y ∈ Icc 0 1) ∧
      (∀ y, y.2 = 0 → derivAt ambientSpace R w y vertical = 0) ∧
      (∀ y ∉ K, w y = 0) ∧ w =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨U, u, V, v, r⟩ := mem_nhds_prod_iff.mp m
  have u' := mem_interior_iff_mem_nhds.mpr u
  have v' := mem_interior_iff_mem_nhds.mpr v
  let : T2Space R.X := inferInstanceAs (T2Space ℝ)
  let : T2Space floorPlane.X := inferInstanceAs (T2Space Base)
  let : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
  let : SecondCountableTopology floorPlane.X := inferInstanceAs (SecondCountableTopology Base)
  obtain ⟨f, s, a, e, h⟩ := bump floorPlane isOpen_interior.isClosed_compl isClosed_singleton
    (disjoint_compl_left_iff_subset.mpr (singleton_subset_iff.mpr u'))
  obtain ⟨g, t, b, d, k⟩ := bump R isOpen_interior.isClosed_compl isClosed_singleton
    (disjoint_compl_left_iff_subset.mpr (singleton_subset_iff.mpr v'))
  rw [nhdsSet_singleton] at h k
  refine ⟨fun y => f y.1 * g y.2, fun _ =>
    ((s _).comp smoothAt_fst).mul ((t _).comp smoothAt_snd), ?_, ?_, ?_, ?_⟩
  · exact fun y => ⟨mul_nonneg (a _).1 (b _).1, (mul_le_of_le_one_left (b _).1 (a _).2).trans
        (b _).2⟩
  · intro y ly
    have G : g =ᶠ[𝓝 y.2] fun _ => (1 : ℝ) := by rw [ly,← l]; exact k
    have q : (fun z : Solid => (f z.1 : ℝ) * g z.2) =ᶠ[𝓝 y] f ∘ Prod.fst := by
      filter_upwards [continuous_snd.continuousAt.eventually G] with z (eq : g z.2 = (1 : ℝ))
      rw [eq, mul_one]; rfl
    erw [d_congr q, (s _).d_comp smoothAt_fst, ContinuousLinearMap.comp_apply, d_fst]
    exact map_zero _
  · intro y n
    by_cases i : y.1 ∈ interior U
    · have j : y.2 ∉ interior V :=
        fun z => n (r ⟨interior_subset i, interior_subset z⟩)
      exact mul_eq_zero.mpr (.inr ((d.filter_mono (nhds_le_nhdsSet j)).eq_of_nhds))
    exact mul_eq_zero.mpr (.inl ((e.filter_mono (nhds_le_nhdsSet i)).eq_of_nhds))
  · filter_upwards [continuous_fst.continuousAt.eventually h,
      continuous_snd.continuousAt.eventually k] with y (p : f y.1 = (1 : ℝ))
      (q : g y.2 = (1 : ℝ))
    rw [p, q, one_mul]

end Equator
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

/-! ## Realizing paths of clear germs -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching
namespace Equator
open scoped ContDiff

local instance : T2Space ambientSpace.X := inferInstanceAs (T2Space Solid)

def Above (U : Set Solid) (x : Solid) (f g : Solid → Solid) : Prop :=
  ∃ w : CompactIsotopy ambientSpace, w.Within U ∧ PreservesPlane (w.f 1) ∧
    w.f 1 ∘ f =ᶠ[𝓝 x] g

namespace Above

variable {f g h : Solid → Solid} {U : Set Solid} {x : Solid}

lemma refl : Above U x f f :=
  ⟨_, CompactIsotopy.within_refl, preservesPlane_id, EventuallyEq.refl _ _⟩

lemma symm (k : Above U x f g) : Above U x g f :=
  let ⟨w, a, s, e⟩ := k
  ⟨_, a.symm, preservesPlane_inverse _ s, e.mono fun _ m =>
    (congrArg (w.f 1).symm m.symm).trans ((w.f 1).symm_apply_apply _)⟩

lemma trans (k : Above U x f g) (l : Above U x g h) : Above U x f h :=
  let ⟨w, a, s, e⟩ := k
  let ⟨r, b, t, eqn⟩ := l
  ⟨_, a.trans b, fun _ => (t _).comp (s _) (r.localDiffeoAt _ _).smoothAt
      (w.localDiffeoAt _ _).smoothAt,
    (e.fun_comp _).trans eqn⟩

variable {F : ℝ → Solid → Solid} {p : ℝ}

private lemma ambient (hsmooth : ∀ y, SmoothAt (R.prod ambientSpace) ambientSpace
      (fun z => F z.1 z.2) (p, y))
    (base : ∀ y, F p y = y)
    (c : IsCompact U)
    (fixed : ∀ q, ∀ y ∉ U, F q y = y) :
    ∀ᶠ q in 𝓝 p, ∃ w : CompactIsotopy ambientSpace, w.Within U ∧
      (w.f 1 : Solid → Solid) = F q := by
  classical
  let ok (q) := ∃ g : Diffeo ambientSpace ambientSpace, ∀ y, g y = F q y
  have h : ∀ᶠ q in 𝓝 p, ok q := by
    have a := diffeoNearId_open (mem_univ p)
      (fun y => (hsmooth y).smoothGermWithin) base c (Eventually.of_forall fixed)
    rw [nhdsWithin_univ] at a; exact a
  let g (q) := if t : ok q then t.choose else (CompactIsotopy.refl ambientSpace).f 1
  have e {q} (t : ok q) (y) : g q y = F q y := by
    unfold g; rw [dite_eq_left t]
    exact t.choose_spec _
  have b (y) : g p y = y :=
    (e h.self_of_nhds _).trans (base y)
  have s (y) : SmoothAt (R.prod ambientSpace) ambientSpace (fun z => g z.1 z.2) (p, y) :=
    (hsmooth y).congr ((continuous_fst.continuousAt.eventually h).mono
      fun _ t => (e t _).symm)
  have k (q) : ∀ y ∉ U, g q y = y := by
    intro y n
    by_cases t : ok q
    · exact (e t _).trans (fixed q y n)
    unfold g; rw [dite_eq_right t]; rfl
  filter_upwards [compactIsotopy_near c b k s, h] with q a m
  obtain ⟨w, u, r⟩ := a
  exact ⟨_, u, by rw [r]; exact funext (e m)⟩

variable {I : Set ℝ}

/-- Near the identity. -/
lemma near_id (l : x.2 = 0) (u : U ∈ 𝓝 x)
    (s : SmoothAt (R.prod ambientSpace) ambientSpace (fun z => F z.1 z.2) (p, x))
    (a : F p =ᶠ[𝓝 x] id)
    (b : ∀ᶠ z in 𝓝 (p, x), z.1 ∈ I → PreservesPlaneAt (F z.1) z.2) :
    ∀ᶠ q in 𝓝[I] p, Above U x id (F q) := by
  obtain ⟨D, d, V, v, m⟩ := mem_nhds_prod_iff.mp (s.near.and b)
  obtain ⟨K, c, k, j₀⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem u (inter_mem v a)))
  have j := j₀.trans interior_subset
  rw [mem_interior_iff_mem_nhds] at k
  obtain ⟨w, r, t, h, z, e⟩ := even_bump l k
  let G (q) (y) := blend (w y) y (F q y)
  have fixed q y (n : y ∉ K) : G q y = y := by
    rw [show G q y = blend (w y) y (F q y) from rfl, z y n, blend_zero]
  have base (y) : G p y = y := by
    by_cases n : y ∈ K
    · have i : F p y = y := (j n).2.2
      simp [G, i, blend_self]
    exact fixed p y n
  have hsmooth (y) : SmoothAt (R.prod ambientSpace) ambientSpace (fun z => G z.1 z.2) (p, y) := by
    by_cases n : y ∈ K
    · exact smooth_blend ((r _).comp smoothAt_snd) smoothAt_snd
        (m (show (p, y) ∈ D ×ˢ V from ⟨mem_of_mem_nhds d, (j n).2.1⟩)).1
    exact smoothAt_snd.congr ((show ∀ᶠ z in 𝓝 (p, y), z.2 ∉ K from
      (continuous_snd.continuousAt (x := (p, y))) (c.isClosed.isOpen_compl.mem_nhds n)).mono
        fun _ no => (fixed _ _ no).symm)
  filter_upwards [(ambient hsmooth base c fixed).filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds d, self_mem_nhdsWithin] with q f dp qp
  obtain ⟨R, i, g⟩ := f
  refine ⟨R, i.mono (fun _ n => (j n).1), ?_, ?_⟩
  · rw [g]
    intro y
    by_cases n : y ∈ K
    · intro ly
      obtain ⟨sy, by'⟩ := m (show (q, y) ∈ D ×ˢ V from ⟨dp, (j n).2.1⟩)
      exact preservesPlaneAt_blend (r y) smoothAt_id sy.slice (t y) (h y ly) ly
        (preservesPlane_id _) (by' qp)
    refine (preservesPlane_id y).congr ?_
    filter_upwards [c.isClosed.isOpen_compl.mem_nhds n] with y' no
    exact (fixed q y' no).symm
  · rw [g]
    filter_upwards [e] with y (wy : w y = 1)
    change blend _ _ _ = _
    rw [id_eq, wy, blend_one]

/-- At a clear germ. -/
lemma near (l : x.2 = 0) (mp : p ∈ I)
    (h : LocalDiffeoAt ambientSpace ambientSpace (F p) x)
    (u : U ∈ 𝓝 (F p x))
    (s : SmoothAt (R.prod ambientSpace) ambientSpace (fun z => F z.1 z.2) (p, x))
    (b : ∀ᶠ z in 𝓝 (p, x), z.1 ∈ I → PreservesPlaneAt (F z.1) z.2) :
    ∀ᶠ q in 𝓝[I] p, Above U x (F p) (F q) := by
  have a : ∀ᶠ y in 𝓝 x, PreservesPlaneAt (F p) y :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually b).mono fun _ m => m mp
  let y := F p x
  have ly : y.2 = 0 := (a.self_of_nhds l).level
  let J := fun z : ℝ × Solid => (z.1, h.inv z.2)
  have r : SmoothAt (R.prod ambientSpace) (R.prod ambientSpace) J (p, y) :=
    smoothAt_fst.pair (h.localDiffeoAt_inv.smoothAt.comp smoothAt_snd)
  have e : J (p, y) = (p, x) := Prod.ext rfl h.at_inv
  rw [← e] at s b
  have t : ∀ᶠ z in 𝓝 (p, y), z.1 ∈ I → PreservesPlaneAt (F z.1 ∘ h.inv) z.2 := by
    filter_upwards [r.continuous.eventually (s.near.and b),
      continuous_snd.continuousAt.eventually
        (h.localDiffeoAt_inv.smoothAt.near.and (preservesPlaneAt_inverse_near h h.left l a))]
      with z ⟨s', b'⟩ ⟨k, c⟩ m
    exact (b' m).comp c s'.slice k
  have c := s.comp (f := J) (x := (p, y)) (A := R.prod ambientSpace) (B := R.prod ambientSpace) r
  filter_upwards [near_id (F := fun q => F q ∘ h.inv) ly u c h.right t]
    with q w
  obtain ⟨W, i, n, e⟩ := w
  exact ⟨_, i, n, (e.comp_tendsto h.continuous).trans (h.left.fun_comp _)⟩

lemma along (l : x.2 = 0) (d : IsPreconnected I)
    (h : ∀ t ∈ I, LocalDiffeoAt ambientSpace ambientSpace (F t) x)
    (u : ∀ t ∈ I, U ∈ 𝓝 (F t x))
    (s : ∀ t ∈ I, SmoothAt (R.prod ambientSpace) ambientSpace (fun z => F z.1 z.2) (t, x))
    (b : ∀ t ∈ I, ∀ᶠ z in 𝓝 (t, x), z.1 ∈ I → PreservesPlaneAt (F z.1) z.2)
    {q} (mp : p ∈ I) (mq : q ∈ I) :
    Above U x (F p) (F q) := by
  let v t := Above U x (F p) (F t)
  have loc (t) (m : t ∈ I) : ∀ᶠ r in 𝓝[I] t, v r = v t :=
    (near l m (h t m) (u t m) (s t m) (b t m)).mono
      fun _ w => propext ⟨fun k => k.trans w.symm, fun k => k.trans w⟩
  exact cast (germ_const d loc mp mq) refl

end Above
end Equator
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

/-! ## Up to any positive clear germ -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching
namespace Equator
open scoped ContDiff
local notation "δ" => derivAt ambientSpace ambientSpace

abbrev Map := Solid →L[ℝ] Solid

def diag (P : Base →L[ℝ] Base) (r : ℝ) : Map :=
  P.prodMap (r • .id ℝ ℝ)

lemma diag_upward (P r) : diag P r vertical = r • vertical := by
  refine Prod.ext ((map_zero P).trans ?_) rfl
  exact (smul_zero _).symm

lemma diag_det (P r) : (diag P r).det = P.det * r := by
  change LinearMap.det (P.toLinearMap.prodMap (r • (.id : ℝ →ₗ[ℝ] ℝ))) = _
  rw [LinearMap.det_prodMap, LinearMap.det_smul]
  simp [ContinuousLinearMap.det]

def linear (x : Solid) (L : Map) : Solid → Solid :=
  fun y => x + L (y - x)

lemma linear_center (x L) : linear x L x = x := by simp [linear]

lemma linear_id (x) : linear x (.id ℝ _) = id := by
  funext y
  change x + (y - x) = y
  abel

variable {x : Solid}

lemma linear_smooth (x L y) : SmoothAt ambientSpace ambientSpace (linear x L) y := by
  let a := vector (smoothAt_id (A := ambientSpace) (x := y))
  let b := smoothAt_const (A := ambientSpace) (B := vec Solid) (x := y) x
  exact unvector (b.add ((a.sub b).post L L.contDiff rfl))

lemma linear_d (x L y) : δ (linear x L) y = L := by
  have i := smoothAt_id (A := ambientSpace) (x := y)
  let a := vector i
  let b := smoothAt_const (A := ambientSpace) (B := vec Solid) (x := y) x
  rw [delta (linear_smooth x L y)]
  have e := b.d_add ((a.sub b).post L L.contDiff rfl)
  erw [(a.sub b).d_post L rfl, a.d_sub b, d_const, ← delta i, d_id, sub_zero, zero_add] at e
  exact e

lemma linear_here (x) {L : Map} (h : 0 < L.det) (y) :
    LocalDiffeoAt ambientSpace ambientSpace (linear x L) y :=
  (linear_smooth x L y).localDiffeoAt (by
    rw [linear_d]; exact (L.toLinearMap.equivOfDetNeZero h.ne').bijective)

lemma linear_preservesPlane (l : x.2 = 0) (P) {r} (h : 0 < r) :
    PreservesPlane (linear x (diag P r)) := by
  intro y ly
  constructor
  · change x.2 + r * (y.2 - x.2) = 0
    rw [l, ly, sub_self, mul_zero, zero_add]
  · exact ⟨r, h, by rw [linear_d]; exact diag_upward _ _⟩

lemma linear_family (x : Solid) {P : ℝ → Base →L[ℝ] Base} {a : ℝ → ℝ}
    (c : ContDiff ℝ ∞ P) (d : ContDiff ℝ ∞ a) (z) :
    SmoothAt (R.prod ambientSpace) ambientSpace
      (fun u => linear x (diag (P u.1) (a u.1)) u.2) z := by
  let f := fun u : ℝ × Solid => linear x (diag (P u.1) (a u.1)) u.2
  have s : ContDiff ℝ ∞ f :=
    contDiff_const.add
      (((c.comp contDiff_fst).clm_apply (contDiff_snd.sub contDiff_const).fst).prodMk
       ((d.comp contDiff_fst).mul (contDiff_snd.sub contDiff_const).snd))
  exact unvector ((smoothAt_fst.prodVec (vector smoothAt_snd)).post f s rfl)

variable {U : Set Solid}

lemma linear_above (l : x.2 = 0) (m : U ∈ 𝓝 x)
    (P : Base →L[ℝ] Base) {r : ℝ} (h : 0 < r)
    (d : 0 < (diag P r).det) :
    Above U x id (linear x (diag P r)) := by
  rw [diag_det] at d
  obtain ⟨p, s, i, j, k, -⟩ := Analysis.PositiveDeterminant.exists_smooth_path_of_det_pos
    (pos_of_mul_pos_left d h.le)
  let a := fun t : ℝ => (1-t) + t*r
  have a0 : a 0 = 1 := by simp [a]
  have a1 : a 1 = r := by simp [a]
  have b : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have u : ∀ t ∈ Icc 0 1, 0 < a t := by
    intro t n
    rcases n.1.eq_or_lt with e|e
    · rw [← e, a0]; exact zero_lt_one
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr n.2) (mul_pos e h)
  have w := Above.along (U := U) (F := fun t => linear x (diag (p t) (a t)))
    l isPreconnected_Icc
    (fun t n => linear_here x (by rw [diag_det]; exact mul_pos (k t) (u t n)) _)
    (fun _ _ => by rw [linear_center]; exact m)
    (fun _ _ => linear_family x s b _)
    (fun _ _ => Eventually.of_forall fun _ n => linear_preservesPlane l _ (u _ n) _)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have e : diag (.id ℝ _) 1 = .id ℝ _ :=
    ContinuousLinearMap.ext fun _ => Prod.ext rfl (one_mul _)
  rwa [i, j, a0, a1, e, linear_id] at w

variable {f g : Solid → Solid}

lemma interpolate (l : x.2 = 0) (m : U ∈ 𝓝 x)
    (h : LocalDiffeoAt ambientSpace ambientSpace f x)
    (k : LocalDiffeoAt ambientSpace ambientSpace g x)
    (e : f x = x) (e' : g x = x)
    (p : ∀ᶠ y in 𝓝 x, PreservesPlaneAt f y)
    (q : ∀ᶠ y in 𝓝 x, PreservesPlaneAt g y)
    (a : δ f x = δ g x) :
    Above U x f g := by
  let F := fun t y => blend t (f y) (g y)
  have c t : δ (fun y => blend t (f y) (g y)) x = δ g x :=
    ContinuousLinearMap.ext fun v => by
      erw [d_blend (smoothAt_const (B := R) t) h.smoothAt k.smoothAt
        (by rw [d_const]; rfl),a,blend_self]
  rw [show f = F 0 from funext fun _ => (blend_zero ..).symm,
    show g = F 1 from funext fun _ => (blend_one ..).symm]
  refine Above.along l isPreconnected_Icc ?_ ?_
    (fun _ _ => smooth_blend smoothAt_fst (h.smoothAt.comp smoothAt_snd) (k.smoothAt.comp smoothAt_snd))
    ?_ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  · exact fun t _ =>
      (smooth_blend (smoothAt_const (B := R) t) h.smoothAt k.smoothAt).localDiffeoAt (by rw [c]; exact k.bij)
  · intro t _
    have i : F t x = x := by unfold F; rw [e,e',blend_self]
    rw [i]; exact m
  · intro t _
    filter_upwards [continuous_snd.continuousAt.eventually
      ((h.smoothAt.near.and p).and (k.smoothAt.near.and q))]
      with y ⟨⟨h', p'⟩, ⟨k', q'⟩⟩ n ly
    exact preservesPlaneAt_blend (smoothAt_const _) h' k' n (by erw [d_const]; rfl) ly p' q'

lemma above (l : x.2 = 0) (m : U ∈ 𝓝 x)
    (h : Manifold.Orientation.PreservesOrientationAt spaceOrientation spaceOrientation f x)
    (e : f x = x) (p : ∀ᶠ y in 𝓝 x, PreservesPlaneAt f y) :
    Above U x id f := by
  obtain ⟨b, rfl⟩ : ∃ b, equator b = x := ⟨_, equator_eq l⟩
  have h' : LocalDiffeoAt ambientSpace ambientSpace f (equator b) := h.regular
  obtain ⟨r, s, a⟩ := (p.self_of_nhds l).up
  let P : Base →L[ℝ] Base := derivAt floorPlane floorPlane (proj f) b
  let L : Map := δ f (equator b)
  have eq : L = diag P r := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨c, t, rfl⟩ : ∃ (c : Base) (t : ℝ), equator c + t • vertical = v :=
      ⟨v.1, v.2, by ext <;> simp [equator, vertical]⟩
    have b₁ : L vertical = diag P r vertical := a.trans (diag_upward P r).symm
    have b₂ : L (equator c) = diag P r (equator c) :=
      (proj_d h'.smoothAt p c).trans (Prod.ext rfl (mul_zero _).symm)
    rw [map_add, map_add, b₂, map_smul, map_smul, b₁]
  have d : 0 < (diag P r).det := by
    have w := h'.smoothAt.positive_iff.mp h
    rw [e] at w
    rw [← eq]
    exact (OrientedIso.iff_pos ambientSpace.atlas.dim).mp w
  exact (linear_above l m P s d).trans
    (interpolate l m (linear_here _ d _) h' (linear_center ..) e
      (Eventually.of_forall (linear_preservesPlane l P s)) p
      ((linear_d ..).trans eq.symm))

end Equator
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere
