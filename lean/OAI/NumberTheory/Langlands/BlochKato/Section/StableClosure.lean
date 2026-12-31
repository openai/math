module

public import OAI.NumberTheory.Langlands.CAT0Projection
import Mathlib.Topology.Algebra.Ring.Real
public import OAI.NumberTheory.Langlands.BlochKato.Section.Stable

/-!
# Automatic closure inside a ray span
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open ArithmeticIntersections.Packet

variable {X : Type*} [MetricSpace X] [Zero X] [MulAction Sym X]
  {S A : Set X} {T : X → X → X}

theorem Tiles.mono (h : Tiles A T) (i : S ⊆ A) : Tiles S T :=
  ⟨fun hx => h.right (i hx),fun hx => h.left (i hx), by
    intro _ _ hs ht d _ _ _ _ a b c e
    exact h.dist_sq hs ht d (i a) (i b) (i c) (i e)⟩

namespace Stable

variable [CAT0 X] (h : Stable S T)

open _root_.Filter Topology
include h

theorem mem {x y} (hx : x ∈ S) (hy : y ∈ S) (d : Apart x y) : T x y ∈ S := by
  obtain ⟨s,t,hs,ht,i,j,d⟩ := d
  have a := h.toPortable.ray_away h.toRaySpan hs
  have iso := h.iso hs hx i
  let B := away S s ∩ (T x) ⁻¹' S
  suffices away S s ⊆ B from (this ⟨hy,hs.apart_set.mpr ⟨t,ht,j,d.symm⟩⟩).2
  refine a.spans B ?_ ?_ ?_
  · exact iso.cont.preimage_isClosed_of_isClosed a.closed h.closed
  · rintro p ⟨hp,kp⟩ q ⟨hq,kq⟩ r hr kr
    refine ⟨a.convex hp hq hr kr, ?_⟩
    rw [Set.mem_preimage, iso.affine a.convex hp hq hr kr]
    exact h.convex kp kq hr kr
  · rintro p ⟨hp,r⟩
    refine ⟨hp,?_⟩
    rw [Set.mem_preimage, ← h.closed.closure_eq, Metric.mem_closure_iff]
    intro ε he
    have l : Tendsto (fun b : ℝ => b * dist x 0) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (dist x 0)
    obtain ⟨b,⟨hb,kb⟩,e⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).and
      (l.eventually (gt_mem_nhds he))).exists
    obtain ⟨q,hq,rfl⟩ := r b hb kb
    refine ⟨_, h.convex hx hq.1 hb.le kb, ?_⟩
    rw [iso.affine a.convex a.zero hq hb.le kb, h.right hx]
    refine (dist_interp_interp_le _ _ _ _ hb.le kb).trans_lt ?_
    rw [dist_self, mul_zero, zero_add, h.step hx hq.1 (hq.2.of_support hs i).symm]
    exact e


variable {s : Set Wire}

omit [CAT0 X] in
theorem eq_zero {x} (hx : x ∈ S) (d : Apart x x) : x = 0 := by
  have a := (h.localizes hx).apart (y := (0 : X)) fun g _ => h.zero_sym g
  have b : Apart (0 : X) (0 : X) := apart_self.mpr fun g _ => h.zero_sym g
  have k := h.dist_eq hx h.zero h.zero hx ((a.prod d).symm.prod (b.prod a.symm).symm).symm
  rw [h.right hx,h.left hx,dist_self,dist_comm 0 x] at k
  exact dist_eq_zero.mp (by nlinarith)

variable [CompleteSpace X]

/-- Any invariant nonempty closed convex fresh part contains zero. -/
theorem fresh_zero (hs : Local s) (B : Set X) (i : B ⊆ away S s)
    (m : ∀ g : Sym, (∀ w ∈ s, g • w = w) → Set.MapsTo (g • ·) B B)
    (c : IsClosed B) (v : GeoConvex B) (n : B.Nonempty) : (0 : X) ∈ B := by
  have p := v.isGeoProj c.isComplete n (0 : X)
  have j : Supports s (geoProj B 0) := by
    intro g e
    refine p.fixed (g • ·) (m g e p.mem) ?_
    simpa only [h.zero_sym] using (h.dist_sym g 0 (geoProj B 0)).le
  exact (h.eq_zero (i p.mem).1 ((i p.mem).2.of_support hs j)) ▸ p.mem

theorem proj (x) : IsGeoProj S x (geoProj S x) :=
  h.convex.isGeoProj h.closed.isComplete ⟨_, h.zero⟩ x

theorem proj_supp {x} (j : Supports s x) : Supports s (geoProj S x) := by
  intro g e
  refine (h.proj x).fixed (g • ·) (h.mem_sym g (h.proj x).mem) ?_
  simpa only [j g e] using (h.dist_sym g x (geoProj S x)).le

open scoped Pointwise

omit [CompleteSpace X] [CAT0 X] in
theorem smul_away {g : Sym} (hg : ∀ w ∈ s, g • w = w) :
    Set.MapsTo (g • ·) (away S s) (away S s) := by
  intro x hx
  exact ⟨h.mem_sym g hx.1, by simpa only [supports_self s g hg] using hx.2.smul g⟩

/-- Orbit descent for an offset isometry. -/
theorem proj_le (hs : Local s)
    {f : X → X} (hf : IsoPart (away S s) f) (j : Supports s (f 0))
    (b : ℝ) (k : ∀ x ∈ away S s, dist x (f x) ≤ b)
    {x} (hx : x ∈ away S s) :
    dist (f 0) (geoProj S (f 0)) ≤ dist (f x) (geoProj S (f x)) := by
  let r := dist (f x) (geoProj S (f x))
  let B := away S s ∩ {z | dist (f z) (geoProj S (f z)) ≤ r}
  have a := h.toPortable.ray_away h.toRaySpan hs
  refine (h.fresh_zero hs B Set.inter_subset_left ?_ ?_ ?_ ⟨x,hx,le_refl r⟩).2
  · intro g hg z hz
    have eq : Set.EqOn (fun u => f (g • u)) (fun u => g • f u) (away S s) := by
      refine a.unique ?_ ?_ ?_ (b+b) ?_
      · intro u hu v hv
        rw [hf (h.smul_away hg hu) (h.smul_away hg hv), h.dist_sym]
      · intro u hu v hv
        rw [h.dist_sym, hf hu hv]
      · rw [h.zero_sym, j g hg]
      · intro u hu
        refine (dist_triangle _ (g • u) _).trans ?_
        rw [h.dist_sym, dist_comm (f _)]
        exact add_le_add (k _ (h.smul_away hg hu)) (k u hu)
    refine ⟨h.smul_away hg hz.1, ((h.proj _).min (h.mem_sym g (h.proj (f z)).mem)).trans ?_⟩
    rw [show f (g • z) = _ from eq hz.1, h.dist_sym]
    exact hz.2
  · have c := h.convex.lipschitz_geoProj h.closed.isComplete ⟨_,h.zero⟩
    exact a.closed.isClosed_le ((continuous_id.dist c.continuous).comp_continuousOn hf.cont) continuousOn_const
  · rintro u ⟨hu,du⟩ v ⟨hv,dv⟩ t ht kt
    refine ⟨a.convex hu hv ht kt, ((h.proj _).min (h.convex (h.proj (f u)).mem
      (h.proj (f v)).mem ht kt)).trans ?_⟩
    rw [hf.affine a.convex hu hv ht kt]
    exact (dist_interp_interp_le _ _ _ _ ht kt).trans
      ((add_le_add (mul_le_mul_of_nonneg_left du (sub_nonneg.mpr kt))
        (mul_le_mul_of_nonneg_left dv ht)).trans (le_of_eq (by ring)))

end Stable

namespace Tiles

variable (h : Tiles A T)
include h

theorem flip : Tiles A (fun x y => T y x) :=
  ⟨h.left, h.right, fun {_ _} hs ht d {_ _ _ _} hx hx' hy hy' i i' j j' =>
    (h.dist_sq ht hs d.symm hy hy' hx hx' j j' i i').trans (add_comm ..)⟩

theorem right_iso {x x' y} (hx : x ∈ A) (hx' : x' ∈ A) (hy : y ∈ A)
    (d : Apart x y) (d' : Apart x' y) :
    dist (T x y) (T x' y) = dist x x' := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, h.dist_eq hx hx' hy hy (by simp [d,d'])]
  simp

variable (p : Portable S) (r : RaySpan S) (i : S ⊆ A)
include p r i

theorem stable : Stable S T := ⟨h.mono i,p,r⟩

variable [CAT0 X] [CompleteSpace X]

/-- Projecting onto a smaller hull when the first factor is already there. -/
theorem proj_right {x y} (hx : x ∈ S) (hy : y ∈ A) (d : Apart x y) :
    geoProj S (T x y) = T x (geoProj S y) := by
  have k := h.stable p r i
  have a (u) (hu : u ∈ S) : Apart u (0 : X) := (p.localizes hu).apart fun g _ => p.zero_sym g
  have b (u v) (hu : u ∈ S) (hv : v ∈ A) (d : Apart u v) :
      dist u (T u v) ≤ dist 0 v := by
    simpa only [h.right (i hu)] using
      (h.flip.right_iso (i r.zero) hv (i hu) (a _ hu).symm d.symm).le
  obtain ⟨s,t,hs,ht,j,j',dd⟩ := id d
  have awayx := ht.apart_set.mpr ⟨s,hs,j,dd⟩
  have e := awayx.of_support ht (k.proj_supp j')
  symm
  refine (k.proj (T x y)).fixed (fun _ => T x (geoProj S y)) (k.mem hx (k.proj y).mem e) ?_
  rw [show dist (T x y) (T x (geoProj S y)) = _ from
    h.flip.right_iso hy (i (k.proj y).mem) (i hx) d.symm e.symm]
  have := k.proj_le ht (f := fun z => T z y)
    (fun _ hu _ hv => h.right_iso (i hu.1) (i hv.1) hy (hu.2.of_support ht j') (hv.2.of_support ht j'))
    (by rwa [h.left hy]) _ (fun u hu => b _ _ hu.1 hy (hu.2.of_support ht j')) ⟨hx,awayx⟩
  rwa [h.left hy] at this

theorem proj_left {x y} (hx : x ∈ A) (hy : y ∈ S) (d : Apart x y) :
    geoProj S (T x y) = T (geoProj S x) y :=
  h.flip.proj_right p r i hy hx d.symm

end Tiles

end OAI.NumberTheory.Langlands.BlochKato.Section
