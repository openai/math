import OAI.Geometry.ExoticSphere.PageFibration.AngularCoordinates
import OAI.Geometry.Manifold.StraighteningChords
import OAI.Geometry.Skein.FramedFamily.DiffeomorphismStability

/-!
Translations and isotopies of half-disks move marked arcs while controlling their endpoints.
-/

/-! Moving two points through loops, and removing half-disks. -/

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {r : ℝ}

namespace ArcHomotopy

abbrev smoothTime : ℝ → ℝ := Real.smoothTransition

lemma in_time (t) : smoothTime t ∈ seg :=
 ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma smoothAt_smoothTime (t) : SmoothAt R R smoothTime t :=
 (smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ =>
   (Real.smoothTransition.contDiff (n := ⊤)).contDiffAt)

lemma smoothTime_zero : smoothTime 0 = 0 := by simp [smoothTime]

lemma smoothTime_one : smoothTime 1 = 1 := by simp [smoothTime]

variable {K U : Set ℂ}

/-- Compact perturbations as loops. -/
lemma eventually_exists_compactIsotopy (f : (ℝ × ℝ) × ℂ → ℂ)
    (smooth : ∀ z, SmoothAt ((R.prod R).prod ComplexPlane) ComplexPlane f z)
    (start : ∀ a z, f ((a, 0), z) = z)
    {s : ℝ} (base : ∀ t z, f ((s, t), z) = z)
    (compact : IsCompact K)
    (fixed : ∀ p, ∀ z ∉ K, f (p, z) = z) :
    ∀ᶠ a in 𝓝 s, ∃ q : CompactIsotopy ComplexPlane, q.Within K ∧
      ∀ t z, atTime q t z = f ((a, smoothTime t), z) := by
 have e :
     ∀ᶠ a in 𝓝 s, ∀ t ∈ seg, ∃ g : Topology.Schoenflies.PlaneDiffeomorph, ∀ z, g z =
       f ((a, t), z) := by
   apply IsCompact.eventually_forall_of_forall_eventually isCompact_Icc
   intro t _
   rw [← nhdsWithin_univ]
   exact diffeoNearId_open (P := R.prod R) (A := ComplexPlane)
     (mem_univ (s, t)) (fun x => (smooth _).smoothGermWithin) (base t)
     compact (Eventually.of_forall fixed)

 filter_upwards [e] with a ga
 choose g eq using fun t => ga _ (in_time t)
 have ks (t : ℝ) : EqOn (g t) id Kᶜ := fun z k => (eq t z).trans (fixed _ _ k)
 have sm (z) : SmoothAt (R.prod ComplexPlane) ComplexPlane (fun p => g p.1 p.2) z :=
   ((((smoothAt_const a).pair (smoothAt_fst.postSmoothAt (smoothAt_smoothTime _))).pair smoothAt_snd
        |>.postSmoothAt (smooth _))).congr (Eventually.of_forall fun _ => (eq ..).symm)
 have st (z) : g 0 z = z := by rw [eq,smoothTime_zero,start]
 let q : CompactIsotopy ComplexPlane :=
                        { f := g, start := funext st,
                          smooth := fun z => (sm z).atPoint, support := ⟨_, compact, ks⟩ }
 exact ⟨q, ⟨K, Subset.rfl, compact, ks⟩, eq⟩

lemma exists_cutoff {n} (A : OpenManifold n) [T2Space A.X] [SecondCountableTopology A.X]
    {k s : Set A.X} (c : IsCompact k) (o : IsOpen s) (l : k ⊆ s) :
    ∃ j : Set A.X, IsCompact j ∧ j ⊆ s ∧
    ∃ f : A.X → ℝ, (∀ x, SmoothAt A R f x) ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x ∈ k, f x = 1) ∧ (∀ x ∉ j, f x = 0) := by
 have := locallyCompact A
 obtain ⟨j, cj, m, b⟩ := exists_compact_between c o l
 obtain ⟨f, s, h, z, p⟩ := bump A isOpen_interior.isClosed_compl c.isClosed
   (disjoint_compl_left_iff_subset.mpr m)
 exact ⟨j, cj, b, f, s, fun x => (h x).1,
   fun _ hx => (p.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds,
   fun _ hx => (z.filter_mono (nhds_le_nhdsSet (fun a => hx (interior_subset a)))).self_of_nhds⟩

lemma twin (o : IsOpen U) {x y : ℝ → ℂ} (cx : Continuous x) (cy : Continuous y)
    (sub : MapsTo x seg U) (apart : ∀ t ∈ seg, x t ≠ y t) :
    ∃ j : Set ℂ, IsCompact j ∧ j ⊆ U ∧
    ∃ f : ℝ × ℂ → ℝ, (∀ z, SmoothAt (R.prod ComplexPlane) R f z) ∧
      (∀ t ∈ seg, f (t, x t) = 1) ∧ (∀ t, f (t, y t) = 0) ∧
      ∀ z, z.2 ∉ j → f z = 0 := by

 let : T2Space (R.prod ComplexPlane).X := inferInstanceAs (T2Space (ℝ × ℂ))
 let : SecondCountableTopology (R.prod ComplexPlane).X :=
   inferInstanceAs (SecondCountableTopology (ℝ × ℂ))
 have ck : IsCompact ((fun t => (t, x t)) '' seg) :=
   isCompact_Icc.image (continuous_id.prodMk cx)
 obtain ⟨j, c, b, f, s, _, p, n⟩ := exists_cutoff (R.prod ComplexPlane) ck
   (show IsOpen {z : ℝ × ℂ | z.2 ∈ U ∧ z.2 ≠ y z.1} from
     (o.preimage continuous_snd).inter (isOpen_ne_fun continuous_snd (cy.comp continuous_fst)))
   (image_subset_iff.mpr fun _ h => ⟨sub h, apart _ h⟩)
 refine ⟨Prod.snd '' j, c.image continuous_snd, image_subset_iff.mpr fun _ h => (b h).1, f, s,
   fun _ h => p _ (mem_image_of_mem _ h),
   fun t => n _ (fun h => (b h).2 rfl),
   fun _ h => n _ (fun k => h (mem_image_of_mem _ k))⟩

variable {x y : ℝ × ℝ → ℂ}

def Cross (U : Set ℂ) (x y : ℝ × ℝ → ℂ) (s a : ℝ) : Prop :=
 ∃ q : CompactIsotopy ComplexPlane, q.Within U ∧ (∀ z, atTime q 1 z = z) ∧
    (∀ t, atTime q t (x (s, smoothTime t)) = x (a, smoothTime t)) ∧
    ∀ t, atTime q t (y (s, smoothTime t)) = y (a, smoothTime t)

lemma atTime_symm {p : CompactIsotopy ComplexPlane} {t : ℝ} {a b : ℂ}
    (h : atTime p t a = b) : atTime p.symm t b = a :=
 h ▸ (atTime p t).symm_apply_apply a

lemma atTime_trans {p q : CompactIsotopy ComplexPlane} {t : ℝ} {a b c : ℂ}
    (h : atTime p t a = b) (k : atTime q t b = c) : atTime (p.trans q) t a = c :=
 (congrArg (atTime q t) h).trans k

lemma Cross.symm {s a} : Cross U x y s a → Cross U x y a s
 | ⟨_,w,e,g,h⟩ =>
   ⟨_, w.symm, fun _ => atTime_symm (e _), fun _ => atTime_symm (g _), fun _ => atTime_symm (h _)⟩

lemma Cross.trans {s a b} : Cross U x y s a → Cross U x y a b → Cross U x y s b
 | ⟨_,w,e,g,h⟩,⟨_,v,d,i,j⟩ =>
   ⟨_, w.trans v, fun _ => atTime_trans (e _) (d _),
      fun _ => atTime_trans (g _) (i _), fun _ => atTime_trans (h _) (j _)⟩

structure PathFamily (U : Set ℂ) (x : ℝ × ℝ → ℂ) : Prop where
 smooth : ∀ z, SmoothAt (R.prod R) ComplexPlane x z
 sub : ∀ s ∈ seg, ∀ t ∈ seg, x (s, t) ∈ U
 left : ∀ a s, x (a, 0) = x (s, 0)
 right : ∀ a s, x (a, 1) = x (s, 1)

lemma PathFamily.continuous (h : PathFamily U x) (s : ℝ) : Continuous (fun t => x (s, t)) :=
 (continuous_iff_continuousAt.mpr fun z => (h.smooth z).continuous).comp
   (continuous_const.prodMk continuous_id)

lemma cross (o : IsOpen U) (hx : PathFamily U x) (hy : PathFamily U y)
    (apart : ∀ s ∈ seg, ∀ t ∈ seg, x (s, t) ≠ y (s, t)) :
    Cross U x y 0 1 := by
 let v := Cross U x y 0
 suffices step : ∀ s ∈ seg, ∀ᶠ a in 𝓝 s, Cross U x y s a by
   have local_v (s) (h : s ∈ seg) : ∀ᶠ a in 𝓝[seg] s, v a = v s :=
     (step s h |>.filter_mono nhdsWithin_le_nhds).mono fun _ c =>
       propext ⟨fun d => d.trans c.symm, fun d => d.trans c⟩
   exact cast (germ_const isPreconnected_Icc local_v seg_zero seg_one)
     ⟨_, CompactIsotopy.within_refl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

 intro s hs
 obtain ⟨j, c, b, f, sf, fx, fy, zf⟩ := twin o (hx.continuous s) (hy.continuous s)
   (fun _ => hx.sub _ hs _) (apart s hs)
 obtain ⟨k, d, l, g, sg, gy, gx, zg⟩ := twin o (hy.continuous s) (hx.continuous s)
   (fun _ => hy.sub _ hs _) (fun _ m => (apart s hs _ m).symm)

 let F (z : (ℝ × ℝ) × ℂ) :=
    z.2 + f (z.1.2, z.2) • (x z.1 - x (s, z.1.2)) + g (z.1.2, z.2) • (y z.1 - y (s, z.1.2))

 have smooth (z) : SmoothAt ((R.prod R).prod ComplexPlane) ComplexPlane F z := by
   have t : SmoothAt ((R.prod R).prod ComplexPlane) R (fun z => z.1.2) z :=
     smoothAt_fst.postSmoothAt smoothAt_snd
   have st := (smoothAt_const (B := R) s).pair t
   exact (smoothAt_snd.add (((t.pair smoothAt_snd).postSmoothAt (sf _)).smul
     ((smoothAt_fst.postSmoothAt (hx.smooth _)).sub (st.postSmoothAt (hx.smooth _))))).add
     (((t.pair smoothAt_snd).postSmoothAt (sg _)).smul
     ((smoothAt_fst.postSmoothAt (hy.smooth _)).sub (st.postSmoothAt (hy.smooth _))))

 have start (a z) : F ((a, 0), z) = z := by
   simp [F, hx.left a s, hy.left a s]
 have fixed (p) : ∀ z ∉ j ∪ k, F (p, z) = z := by
   intro z m; simp [F, zf (p.2, z) (fun h => m (.inl h)), zg (p.2, z) (fun h => m (.inr h))]
 filter_upwards [eventually_exists_compactIsotopy (s := s) F smooth start (by simp [F]) (c.union d) fixed] with a h
 obtain ⟨q, w, E⟩ := h
 refine ⟨q, w.mono (union_subset b l), ?_, ?_, ?_⟩
 · intro z; simp [E, F, hx.right a s, hy.right a s]
 · intro t; simp [E, F, gx, fx _ (in_time t)]
 · intro t; simp [E, F, fy, gy _ (in_time t)]

def closedHalfDisk (r : ℝ) : Set ℂ := {z | z ∈ closedDisk r ∧ 0 ≤ z.re}

lemma closedHalfDisk_compact (r) : IsCompact (closedHalfDisk r) :=
 (isCompact_closedBall ..).inter_right (isClosed_le continuous_const Complex.continuous_re)

lemma east_shift (o : IsOpen U) (sub : closedHalfDisk r ⊆ U) :
    ∃ δ > 0, ∃ p : CompactIsotopy ComplexPlane, p.Within U ∧
      ∀ z : ℂ, 0 ≤ z.re →
        z.re ≤ (atTime p 1 z).re ∧
        (atTime p 1 z ∈ closedDisk r → z ∈ closedDisk r ∧ z.re + δ ≤ (atTime p 1 z).re) := by
 let : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
 let : SecondCountableTopology ComplexPlane.X := inferInstanceAs (SecondCountableTopology ℂ)
 obtain ⟨j, c, b, f, sf, h, one, n⟩ := exists_cutoff ComplexPlane (closedHalfDisk_compact r) o sub
 let F (z : (ℝ × ℝ) × ℂ) :=
    z.2 + (z.1.1 * z.1.2 * f z.2) • (1 : ℂ)
 have smooth (z) : SmoothAt ((R.prod R).prod ComplexPlane) ComplexPlane F z :=
   smoothAt_snd.add ((((smoothAt_fst.postSmoothAt smoothAt_fst).mul
     (smoothAt_fst.postSmoothAt smoothAt_snd)).mul (smoothAt_snd.postSmoothAt (sf _))).smul (smoothAt_const (B := ComplexPlane) (1 : ℂ)))

 have fixed (p) : ∀ z ∉ j, F (p,z) = z := by intros z m; simp [F,n z m]

 obtain ⟨δ, d, p, w, E⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
     ((eventually_exists_compactIsotopy F smooth (by simp [F]) (by simp [F]) c fixed).filter_mono nhdsWithin_le_nhds)).exists
 change 0 < δ at d
 refine ⟨δ, d, p, w.mono b, fun z hz => ?_⟩
 have re : (atTime p 1 z).re = z.re + δ * f z := by rw [E,smoothTime_one]; simp [F]
 have im : (atTime p 1 z).im = z.im := by rw [E]; simp [F]
 have inc : z.re ≤ (atTime p 1 z).re := by rw [re]; exact le_add_of_nonneg_right (mul_nonneg d.le (h z))
 refine ⟨inc, fun m => ?_⟩
 have pad : z ∈ closedDisk r := by
   apply mem_closedDisk.mpr
   apply le_trans _ (mem_closedDisk.mp m)
   apply le_of_sq_le_sq _ (norm_nonneg _)
   simp only [Complex.sq_norm, Complex.normSq_apply, im]
   gcongr; exact hz.trans inc
 exact ⟨pad, by rw [re, one z ⟨pad, hz⟩, mul_one]⟩

lemma displace_halfDisk (o : IsOpen U) (sub : closedHalfDisk r ⊆ U) :
    ∃ p : CompactIsotopy ComplexPlane, p.Within U ∧
      ∀ z : ℂ, 0 ≤ z.re → atTime p 1 z ∉ closedDisk r := by
 obtain ⟨δ, d, q, w, step⟩ := east_shift o sub
 have rep (n : ℕ) : ∃ p : CompactIsotopy ComplexPlane, p.Within U ∧
      ∀ z : ℂ, 0 ≤ z.re →
        0 ≤ (atTime p 1 z).re ∧
        (atTime p 1 z ∈ closedDisk r → n * δ ≤ (atTime p 1 z).re) := by
   induction n with
   | zero => exact ⟨_, CompactIsotopy.within_refl,fun _ h => ⟨h,fun _ => by rw [Nat.cast_zero,zero_mul]; exact h⟩⟩
   | succ n ih =>
     obtain ⟨p, v, h⟩ := ih
     refine ⟨_, v.trans w, fun z hz => ?_⟩
     obtain ⟨l, g⟩ := h z hz
     obtain ⟨i, f⟩ := step _ l
     refine ⟨l.trans i, fun m => ?_⟩
     obtain ⟨m', s⟩ := f m
     exact le_trans (by rw [Nat.cast_succ, add_mul, one_mul]; gcongr; exact g m') s
 obtain ⟨n, hn⟩ := exists_nat_gt (r / δ)
 obtain ⟨p, v, h⟩ := rep n
 exact ⟨p, v, fun z hz m => ((div_lt_iff₀ d).mp hn).not_ge
   (le_trans ((h z hz).2 m) ((Complex.re_le_norm _).trans (mem_closedDisk.mp m)))⟩

end ArcHomotopy

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {r : ℝ}

namespace ArcHomotopy

lemma move_in_convex {U : Set ℂ} (o : IsOpen U) (c : Convex ℝ U)
    {x y} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ p : CompactIsotopy ComplexPlane, p.Within U ∧ atTime p 1 x = y := by
 let f (t : ℝ) (z : ℂ) := z + t • (y - x)
 have m (t) (h : t ∈ seg) : MapsTo (f t) {x} U := by
   rintro _ rfl
   have k := c hx hy (sub_nonneg.mpr h.2) h.1 (sub_add_cancel _ _)
   rw [sub_smul, one_smul, sub_add_eq_add_sub] at k
   unfold f
   rw [smul_sub, ← add_sub_assoc]
   exact k
 have sm (z) : SmoothAt (R.prod ComplexPlane) ComplexPlane (uncurry f) z :=
   smoothAt_snd.add (smoothAt_fst.smul (smoothAt_const (B := ComplexPlane) _))

 have here (t) (z) : Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane (f t) z := by
   apply ImmersionAt.localDiffeoAt _ rfl
   refine ImmersionAt.of_comp (C := ComplexPlane) (g := f (-t)) ?_
     (sm (t, z)).slice (sm (-t, _)).slice
   rw [show f (-t) ∘ f t = id by ext; simp [f]]
   exact localDiffeoAt_id.immersionAt
 let : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
 let : SecondCountableTopology ComplexPlane.X := inferInstanceAs (SecondCountableTopology ℂ)
 obtain ⟨p, w, E⟩ :=
   isotopicNear_path (A := ComplexPlane) (B := ComplexPlane) f isCompact_singleton o
   isPreconnected_Icc m (fun _ _ _ _ => sm _) (fun _ _ _ _ => here _ _)
   (fun _ _ => injOn_singleton _ _) seg_zero seg_one
 have k := (E.filter_mono (nhds_le_nhdsSet (mem_singleton x))).self_of_nhds
 change atTime p 1 (f 0 x) = f 1 x at k
 exact ⟨p, w, by simpa [f] using k⟩

def FixesPoles (p : CompactIsotopy ComplexPlane) (t : ℝ) : Prop :=
  atTime p t 1 = 1 ∧ atTime p t (-1) = -1

lemma fixesPoles_zero (p : CompactIsotopy ComplexPlane) : FixesPoles p 0 :=
 ⟨congrFun p.start _, congrFun p.start _⟩

variable {p q : CompactIsotopy ComplexPlane} {w : ℝ → CircleLift}

lemma FixesPoles.trans {t} (h : FixesPoles p t) (g : FixesPoles q t) : FixesPoles (p.trans q) t :=
 ⟨atTime_trans h.1 g.1, atTime_trans h.2 g.2⟩

lemma FixesPoles.symm {t} (h : FixesPoles p t) : FixesPoles p.symm t :=
 ⟨atTime_symm h.1, atTime_symm h.2⟩

lemma straighten_pin {s} (h : SeparatesPoles r s) :
    ∃ p w, RadialIsotopy r p w ∧ atTime p 1 '' s = verticalDiameter r ∧ FixesPoles p 1 := by
 obtain ⟨p, w, k, e, a, b⟩ := h.straighten_apart
 have one := one_east (show 1 < r by simpa using mem_openDisk.mp h.first.1)
 obtain ⟨q, g, gx⟩ := move_in_convex east_open east_convex a one
 obtain ⟨l, f, fy⟩ := move_in_convex west_open west_convex b (neg_east one)
 have u : (q.trans l).Within (openDisk r \ verticalDiameter r) :=
   (g.mono east_sub).trans (f.mono west_sub)
 refine ⟨_, _, k.trans (RadialIsotopy.of_within k.pos (u.mono sdiff_subset)), ?_, ?_⟩
 · rw [atTime_image, e]
   exact (image_congr (g := id) (fun _ z => u.fixed 1 (fun m => m.2 z))).trans (image_id _)
 exact ⟨atTime_trans rfl (atTime_trans gx (f.fixed 1 (disjoint_left.mp east_west one))),
   atTime_trans rfl (atTime_trans (g.fixed 1 (disjoint_left.mp east_west.symm b)) fy)⟩

lemma smoothAt_phase {x : ℝ → Circle} (sx : ∀ t, SmoothAt R Surface.smoothCircle x t)
    (e : x 0 = 1) :
    ∃ f : ℝ → ℝ, (∀ t, SmoothAt R R f t) ∧ f 0 = 0 ∧ ∀ t, spin (f t) = x t := by
 obtain ⟨g, c, eq⟩ := ExoticSphere.PageFibration.spin_lift
   (show Continuous x from continuous_iff_continuousAt.mpr fun t => (sx t).continuous)
 subst x; change spin (g 0) = 1 at e
 have sg (t) : SmoothAt R R g t := by
   obtain ⟨f, s, h, u⟩ := smoothAt_angle (sx t) (g t) rfl
   obtain ⟨V, v, i⟩ := (spin_here (g t)).immersionAt.local_inj
   refine s.congr ?_
   filter_upwards [s.continuous (h.symm ▸ v), c.continuousAt v, u] with z fz gz eq using i fz gz eq

 exact ⟨fun t => g t - g 0, fun t => (sg t).sub (smoothAt_const _), sub_self _,
   fun t => by rw [ExoticSphere.PageFibration.spin_sub,e,div_one]; rfl⟩

lemma smoothAt_atTime_fixedPoint (p : CompactIsotopy ComplexPlane) (z : ℂ) (t : ℝ) :
    SmoothAt R ComplexPlane (fun t => atTime p t z) t :=
 (smoothAt_id.pair (smoothAt_const (B := ComplexPlane) z)).postSmoothAt (p.smoothAt _)

lemma straighten_forward {s} (h : SeparatesPoles r s) :
    ∃ p w, RadialIsotopy r p w ∧ atTime p 1 '' s = verticalDiameter r ∧ FixesPoles p 1 ∧
      ∀ t, (atTime p t (-1)).re < (atTime p t 1).re := by
 obtain ⟨p, w, k, e, g⟩ := straighten_pin h
 let d (t : ℝ) := atTime p t 1 - atTime p t (-1)
 have ne (t) : d t ≠ 0 :=
   sub_ne_zero.mpr ((atTime p t).injective.ne (by norm_num))
 have sx (t) : SmoothAt R Surface.smoothCircle (fun t => polarAngle (d t)) t :=
   ((smoothAt_atTime_fixedPoint p 1 t).sub (smoothAt_atTime_fixedPoint p (-1) t)).postSmoothAt (smoothAt_polarAngle (ne t))
 have at_pin {t} (m : FixesPoles p t) : polarAngle (d t) = 1 := by
   rw [show d t = polarPoint 1 2 by unfold d; rw [m.1, m.2]; norm_num [polarPoint]]
   exact polarAngle_polarPoint _ (by norm_num)
 obtain ⟨f, sf, f0, F⟩ := smoothAt_phase sx (at_pin (fixesPoles_zero p))
 obtain ⟨q, l, R⟩ := radialIsotopy_rotate k.pos (a := fun t => -f t)
   (fun t => (sf t).neg) (by rw [f0, neg_zero])

 have same : EqOn (atTime q 1) id (closedDisk r) := by
   intro z hz; refine (R 1 z hz).trans ?_
   rw [spin_neg, F, at_pin g]; simp
 refine ⟨_,_,k.trans l, ?_,g.trans ⟨same (openDisk_closedDisk h.first.1), same (openDisk_closedDisk h.second.1)⟩, ?_⟩
 · rw [atTime_image, e, image_congr (same.mono verticalDiameter_sub), image_id]
 intro t
 have u {z} (m : z ∈ openDisk r) :
     atTime (p.trans q) t z = atTime p t z * ((polarAngle (d t))⁻¹ : Circle) := by
   refine (R _ _ (openDisk_closedDisk ((k.atTime_radialNearCircle t).openDisk_iff.mpr m))).trans ?_
   rw [spin_neg, F]
 apply sub_pos.mp
 rw [u h.first.1,u h.second.1,← Complex.sub_re,← sub_mul]
 change 0 < (d t * ((polarAngle (d t))⁻¹ : Circle)).re
 nth_rw 1 [← polarPoint_polarAngle (d t)]
 simpa [polarPoint, mul_assoc] using norm_pos_iff.mpr (ne t)

def retime (p : CompactIsotopy ComplexPlane) : CompactIsotopy ComplexPlane where
 f := p.f ∘ smoothTime
 start := by rw [comp_apply,smoothTime_zero]; exact p.start
 smooth := fun z =>
   ((((smoothAt_fst.postSmoothAt (smoothAt_smoothTime z.1)).pair smoothAt_snd).postSmoothAt (p.smoothAt _))).atPoint
 support := let ⟨_, c, h⟩ := p.support; ⟨_, c, fun _ => h _⟩

lemma radialIsotopy_retime (k : RadialIsotopy r p w) :
    RadialIsotopy r (retime p) (w ∘ smoothTime) :=
 ⟨⟨fun _ => (k.smoothFamilyAt _).pull (smoothAt_smoothTime
         _), by rw [comp_apply, smoothTime_zero, k.start]⟩,
   k.pos, k.collar.mono fun _ h t => h (smoothTime t)⟩

lemma straighten_anchor {s} (h : SeparatesPoles r s) :
    ∃ p w, RadialIsotopy r p w ∧ atTime p 1 '' s = verticalDiameter r ∧ ∀ t, FixesPoles p t := by
 obtain ⟨p, w, k, e, g, fwd⟩ := straighten_forward h
 let F (z : ℂ) (a : ℝ × ℝ) := (1-a.1) • atTime p a.2 z + a.1 • z
 have half {z} (m : z ∈ openDisk r) (pin : atTime p 1 z = z) :
     PathFamily (openDisk r) (F z) := by
   have same {t} (hz : atTime p t z = z) (a : ℝ) : F z (a, t) = z := by
     simp only [F, hz, ← add_smul, sub_add_cancel, one_smul]
   exact
     { smooth := fun _ =>
         (((smoothAt_const (B := R) (1 : ℝ)).sub smoothAt_fst).smul
           (smoothAt_snd.postSmoothAt (smoothAt_atTime_fixedPoint _ _ _))).add
           (smoothAt_fst.smul (smoothAt_const (B := ComplexPlane) z))

       sub := fun _ hs _ _ =>
         convex_ball _ _ ((k.atTime_radialNearCircle _).openDisk_iff.mpr m) m (sub_nonneg.mpr hs.2) hs.1
           (sub_add_cancel _ _)
       left := by intros; rw [same (congrFun p.start z),same (congrFun p.start z)]
       right := by intros; rw [same pin,same pin] }
 have apart : ∀ a ∈ seg, ∀ t ∈ seg, F 1 (a, t) ≠ F (-1) (a, t) := by
   intro a ha t _
   suffices (F (-1) (a,t)).re < (F 1 (a,t)).re by exact fun eq => this.ne' (congrArg _ eq)
   simp [F]
   rcases ha.2.lt_or_eq with l|rfl
   · nlinarith [ha.1, fwd t]
   · norm_num
 obtain ⟨q, sq, last, x, y⟩ := cross Metric.isOpen_ball
   (half h.first.1 g.1) (half h.second.1 g.2) apart
 refine ⟨_, _, (radialIsotopy_retime k).trans (RadialIsotopy.of_within k.pos sq), ?_,
     fun t => ⟨?_, ?_⟩⟩
 · rw [atTime_image, show atTime (retime p) 1 = atTime p 1 from congrArg (atTime p) smoothTime_one,
       e]
   exact (image_congr (g := id) (fun _ _ => last _)).trans (image_id _)
 · change atTime q t (atTime p _ 1) = _
   simpa [F] using x t
 · change atTime q t (atTime p _ (-1)) = _
   simpa [F] using y t

end ArcHomotopy

/-- Matching returns through a disk isotopy, exactly radial in the collar, fixing both
punctures. -/
theorem anchor {s t} (h : SeparatesPoles r s) (g : SeparatesPoles r t) :
    ∃ p w, RadialIsotopy r p w ∧ atTime p 1 '' s = t ∧
      ∀ a, atTime p a 1 = 1 ∧ atTime p a (-1) = -1 := by
 obtain ⟨p, w, k, e, pin⟩ := ArcHomotopy.straighten_anchor h
 obtain ⟨q, v, l, f, pin'⟩ := ArcHomotopy.straighten_anchor g
 refine ⟨_, _, k.trans l.symm, ?_, fun a => (pin a).trans (pin' a).symm⟩
 rw [atTime_image, e, ← f, ← image_comp]
 rw [show atTime q.symm 1 ∘ atTime q 1 = id from funext (atTime q 1).symm_apply_apply, image_id]

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {r : ℝ}

/-- A system of curves in the plane, to be cut at the circle. -/
structure MarkedCurve (r : ℝ) (s : Set ℂ) : Prop where
 pos : 0 < r
 compact : IsCompact (s ∩ closedDisk r)
 mid : ∀ z ∈ s, InteriorPoint ComplexPlane s z
 radial : ∀ᶠ t in 𝓝 r, ∀ x, polarPoint x t ∈ s ↔ polarPoint x r ∈ s

lemma mid_pre {k l} {A : OpenManifold k} {B : OpenManifold l} {f : A.X → B.X} {x s}
    (h : Skein.FramedFamily.LocalDiffeoAt A B f x) (m : InteriorPoint B s (f x)) :
    InteriorPoint A (f ⁻¹' s) x := by
 obtain ⟨g, t, e, i, w⟩ := m
 have k : Skein.FramedFamily.LocalDiffeoAt B A h.inv (g t) := e.symm ▸ h.localDiffeoAt_inv
 refine ⟨h.inv ∘ g, t, (congrArg h.inv e).trans h.left.self_of_nhds, k.immersionAt.comp i, ?_⟩
 have d : map f (𝓝[f ⁻¹' s] x) = 𝓝[s] (f x) := by
   rw [nhdsWithin, map_inf_principal_preimage, h.map]; rfl
 rw [← map_map, w, ← d, map_map, map_congr (h.left.filter_mono nhdsWithin_le_nhds), map_id]

lemma polarPoint_imm (x) (hr : 0 < r) : ImmersionAt R ComplexPlane (polarPoint x) r := by
 have f : SmoothAt R ComplexPlane (polarPoint x) r :=
   smoothAt_id.smul (smoothAt_const (B := ComplexPlane) (x : ℂ))
 refine ImmersionAt.of_comp ?_ f (smoothAt_norm (polarPoint_ne x hr))
 exact localDiffeoAt_id.immersionAt.congr ((eventually_gt_nhds hr).mono
   fun _ h => (polarPoint_norm x h.le).symm)

variable {s : Set ℂ}

namespace MarkedCurve
variable (h : MarkedCurve r s)
include h
lemma liftAngle {x} (m : polarPoint x r ∈ s) :
    map (polarPoint x) (𝓝 r) = 𝓝[s] (polarPoint x r) :=
 LocallyEmbedded.full (.inl (h.mid _ m)) (polarPoint_imm x h.pos)
   (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
     (polarPoint_imm x h.pos).smoothAt.continuous (h.radial.mono fun _ g => (g x).mpr m))

lemma tip {x} (m : polarPoint x r ∈ s) :
    Endpoint ComplexPlane (s ∩ closedDisk r) (polarPoint x r) := by
 apply endpoint' (polarPoint_imm x h.pos)
 have e : 𝓝[≤] r = 𝓝[(polarPoint x) ⁻¹' closedDisk r] r := by
   apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
   filter_upwards [eventually_gt_nhds h.pos] with t ht
   exact propext (show t ≤ r ↔ polarPoint x t ∈
       closedDisk r by rw [mem_closedDisk, polarPoint_norm x ht.le])
 rw [e, nhdsWithin, map_inf_principal_preimage, h.liftAngle m, nhdsWithin, inf_assoc,
   inf_principal]; rfl

lemma radialCurve : RadialCurve r (s ∩ closedDisk r) := by
 have mid {z} (g : z ∈ s ∩ closedDisk r) (p : z ∈ openDisk r) :
     InteriorPoint ComplexPlane (s ∩ closedDisk r) z :=
   (h.mid _ g.1).congr (eventually_of_mem ((show IsOpen (openDisk r) from Metric.isOpen_ball).mem_nhds p)
      fun _ q => propext (and_iff_left (openDisk_closedDisk q)).symm)
 have tip {z} (g : z ∈ s ∩ closedDisk r) (p : z ∉ openDisk r) :
     Endpoint ComplexPlane (s ∩ closedDisk r) z := by
   obtain ⟨x, rfl⟩ := of_mem_boundaryCircle (mem_boundaryCircle.mpr
     (le_antisymm (mem_closedDisk.mp g.2) (le_of_not_gt (mt mem_openDisk.mpr p))))
   exact h.tip g.1

 have ends : endpoints ComplexPlane (s ∩ closedDisk r) = (s ∩ closedDisk r) \ openDisk r :=
   Set.ext fun z =>
   ⟨fun (a : Endpoint _ _ _) => ⟨a.mem, fun p => a.not_interiorPoint (mid a.mem p)⟩, fun d => tip d.1 d.2⟩
 refine ⟨⟨⟨h.compact, fun z m => ?_⟩, ends⟩, h.pos, inter_subset_right, ?_⟩
 · by_cases p : z ∈ openDisk r
   · exact Or.inl (mid m p)
   · exact Or.inr (tip m p)
 rw [eventually_nhdsWithin_iff]
 filter_upwards [h.radial, eventually_gt_nhds h.pos] with t g pos m x
 exact and_congr (g x)
   (iff_of_true (mem_closedDisk.mpr ((polarPoint_norm x pos.le).le.trans m))
     (boundaryCircle_closedDisk (polarPoint_boundaryCircle x h.pos)))

lemma image {a w} (k : RadialNearCircle r a w) : MarkedCurve r (a '' s) := by
 have ia : Injective a := a.injective
 have i : a '' s = a.symm ⁻¹' s := by
   ext
   refine ⟨?_, fun g => ⟨_, g, a.apply_symm_apply _⟩⟩
   rintro ⟨_, g, rfl⟩; rw [mem_preimage, a.symm_apply_apply]; exact g
 refine ⟨h.pos, ?_, ?_, ?_⟩
 · rw [← k.image_closedDisk, ← image_inter ia]
   exact h.compact.image a.continuous
 · rw [i]
   exact fun z g => mid_pre (A := ComplexPlane) (B := ComplexPlane) (f := a.symm) (x := z)
     (localDiffeoAt_diffeo (A := ComplexPlane) (B := ComplexPlane) a.symm z) (h.mid (a.symm z) g)
 rw [i]
 filter_upwards [h.radial, k.symm.collar] with t rad eq x
 rw [mem_preimage, mem_preimage, eq, k.symm.val]
 exact rad _

lemma verticalDiameter_germ (sub : verticalDiameter r ⊆ s) {z} (m : z ∈ verticalDiameter r) :
    ∀ᶠ y in 𝓝 z, y ∈ s → y.re = 0 := by
 rcases m.1.lt_or_eq with l|e
 · have k := verticalDiameter_diskArc h.pos
   have c := h.radialCurve
   have eq := c.toProperCurve.eq_component k.toProperCurve k.connected.isPreconnected m
     (subset_inter sub verticalDiameter_sub)
   have g : (s ∩ closedDisk r : Set ℂ) =ᶠ[𝓝 z] verticalDiameter r := by
     rw [eq]
     exact c.toCompactCurve.component_germ ⟨sub m, verticalDiameter_sub m⟩
   filter_upwards [g, Metric.isOpen_ball.mem_nhds (mem_openDisk.mpr l)] with y e p sy
   have e : y ∈ s ∩ closedDisk r ↔ y ∈ verticalDiameter r := iff_of_eq e
   exact (e.mp ⟨sy, openDisk_closedDisk p⟩).2

 obtain ⟨x, rfl⟩ := of_mem_boundaryCircle (mem_boundaryCircle.mpr e)
 have v := (polarPoint_verticalDiameter x h.pos le_rfl).mp m
 suffices ∀ᶠ y in 𝓝[s] (polarPoint x r), y.re = 0 by exact eventually_nhdsWithin_iff.mp this
 rw [← h.liftAngle (sub m)]
 exact eventually_map.mpr (Eventually.of_forall fun t => by simp [polarPoint, v])

open ArcHomotopy

lemma purge_verticalDiameter (sub : verticalDiameter r ⊆ s) {U}
    (o : IsOpen U) (poc : closedHalfDisk r ⊆ U) :
    ∃ V, verticalDiameter r ⊆ V ∧ V ⊆ U ∧
      ∃ p : CompactIsotopy ComplexPlane, p.Within V ∧
        ∀ z ∈ V ∩ s, atTime p 1 z ∉ closedDisk r := by
 let V := U ∩ interior {z | z ∈ s → 0 ≤ z.re}
 have m : closedHalfDisk r ⊆ V := by
   intro z hz
   refine ⟨poc hz, mem_interior_iff_mem_nhds.mpr ?_⟩
   change ∀ᶠ y in 𝓝 z, y ∈ s → 0 ≤ y.re
   rcases hz.2.lt_or_eq with l|e
   · exact (Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds l)).mono
        fun _ h _ => h.le
   exact (h.verticalDiameter_germ sub ⟨mem_closedDisk.mp hz.1, e.symm⟩).mono fun _ g w => (g w).ge
 obtain ⟨p, w, g⟩ := displace_halfDisk (o.inter isOpen_interior) m
 exact ⟨V, fun _ a => m ⟨verticalDiameter_sub a, a.2.ge⟩, inter_subset_left, p, w,
    fun _ z => g _ (interior_subset z.1.2 z.2)⟩

lemma peel {c} (ch : DiskArc r c) (sub : c ⊆ s)
    {x y} (mx : x ∈ openDisk r \ c) (my : y ∈ openDisk r \ c)
    (bad : ¬ DiskArc.Separates r c x y)
    {U} (o : IsOpen U)
    (cover : ∀ z ∈ closedDisk r, z ≠ x → z ≠ y → z ∈ U) :
    ∃ V, c ⊆ V ∧ V ⊆ U ∧
      ∃ p : CompactIsotopy ComplexPlane, p.Within V ∧
        ∀ z ∈ V ∩ s, atTime p 1 z ∉ closedDisk r := by
 obtain ⟨p, w, k, e, wx⟩ := ch.straighten_west mx
 let a := atTime p 1
 have v : RadialNearCircle r a (w 1) := k.atTime_radialNearCircle 1
 have wy : a y ∈ west r := (side_cases (v.away e my)).resolve_left
   fun g => bad ((sep_image_iff v e).mp (east_sep h.pos g wx).symm)

 have poc : closedHalfDisk r ⊆ a.symm ⁻¹' U := by
   intro z hz
   have n {t} (l : a t ∈ west r) : a.symm z ≠ t := by
     rintro rfl; rw [a.apply_symm_apply] at l; exact hz.2.not_gt l.2
   exact cover _ (v.symm.closedDisk_iff.mpr hz.1) (n wx) (n wy)

 obtain ⟨V, b, d, q, f, g⟩ := (h.image v).purge_verticalDiameter
    (e ▸ image_mono sub) (o.preimage a.symm.continuous) poc

 let : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
 obtain ⟨l, A, F⟩ := f.through (B := ComplexPlane) (i := a.symm) isOpen_univ (subset_univ _)
    (fun z _ => localDiffeoAt_diffeo (A := ComplexPlane) (B := ComplexPlane) a.symm z) a.symm.injective.injOn
 refine ⟨a.symm '' V, fun z m => ⟨a z, b (e.subset (mem_image_of_mem _ m)),
   a.symm_apply_apply z⟩, image_subset_iff.mpr d, l, A, ?_⟩
 rintro _ ⟨⟨z, m, rfl⟩, s⟩
 have E : atTime l 1 (a.symm z) = a.symm (atTime q 1 z) := F _ _ trivial
 rw [E, v.symm.closedDisk_iff]
 exact g z ⟨m, _, s, a.apply_symm_apply z⟩

end MarkedCurve

end

end OAI.Geometry.Manifold.PlanarIsotopy
