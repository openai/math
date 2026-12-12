import OAI.Geometry.Skein.SignedDisk.Generators.Braids

/-!
Straightening the conormal fields along a regular slice permits cutting a tangle into elementary
pieces.
-/

/-! Adjust the conormal frames near a clear seam. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

variable {r : Boundary}

namespace PlanarShear

def shear₁ (a : ℝ) : FrameEnd :=
  ContinuousLinearMap.id ℝ TransversePlane +
    a • ContinuousLinearMap.prod (.snd ℝ ℝ ℝ) 0

def shear₂ (a : ℝ) : FrameEnd :=
  ContinuousLinearMap.id ℝ TransversePlane +
    a • ContinuousLinearMap.prod 0 (.fst ℝ ℝ ℝ)

def shear (z : Space) : FrameEnd :=
  shear₂ z.2.2 ∘L shear₁ z.2.1 ∘L shear₂ z.1

lemma shear_cd : ContDiff ℝ ∞ shear := by
  unfold shear shear₂ shear₁
  exact (contDiff_const.add (contDiff_snd.snd.smul contDiff_const)).clm_comp
    ((contDiff_const.add (contDiff_snd.fst.smul contDiff_const)).clm_comp
      (contDiff_const.add (contDiff_fst.smul contDiff_const)))

lemma shear_zero : shear 0 = ContinuousLinearMap.id ℝ TransversePlane := by
  simp [shear, shear₂, shear₁]

lemma shear_det (z) : (shear z).det = 1 := by
  rw [ContinuousLinearMap.det, det_plane]
  simp [shear, shear₂, shear₁, det]
  ring

lemma raise {u : TransversePlane} (n : u ≠ 0) : ∃ z, shear z u = (1, 0) := by
  obtain ⟨a, t⟩ : ∃ a, u.2 + a * u.1 ≠ 0 := by
    by_cases e : u.2 = 0
    · exact ⟨1, by rw [e, zero_add, one_mul]; exact fun h => n (Prod.ext h e)⟩

    exact ⟨0, by simpa⟩
  exact ⟨(a, (1-u.1)/(u.2 + a*u.1), -(u.2+a*u.1)), by
    ext <;> simp [shear, shear₂, shear₁]
    · linear_combination div_mul_cancel₀ (1-u.1) t
    · linear_combination (-(a * u.1) + -u.2) * (div_mul_cancel₀ (1-u.1) t)⟩

lemma interpolate {I : Type} [Fintype I] {p : I → TransversePlane} (h : Injective p)
    (z : I → Space) :
    ∃ f : TransversePlane → Space, ContDiff ℝ ∞ f ∧ ∀ i, f (p i) = z i := by
  have a (i : I) : (p '' ({i}ᶜ))ᶜ ∈ 𝓝 (p i) :=
    (toFinite _ |>.image p).isClosed.isOpen_compl.mem_nhds (by
      rintro ⟨j, ne, e⟩; exact ne (h e))
  choose f t _ d _ w using fun i => exists_contDiff_tsupport_subset (n:=⊤) (a i)
  refine ⟨fun v => ∑ i, f i v • z i, ContDiff.sum (fun i _ => (d i).smul contDiff_const), ?_⟩
  intro i
  dsimp only
  rw [Fintype.sum_eq_single i, w, one_smul]
  intro j e
  have u : f j (p i) = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun m => t j m ⟨i, e.symm, rfl⟩)).self_of_nhds
  rw [u, zero_smul]

end PlanarShear

lemma vx_det (s : ConormalField Space) (x v) :
    vx (s (x, v)) = (restrict s x v).det :=
  (det_plane (restrict s x v).toLinearMap).symm

lemma clear_transfer {s t : ConormalField Space} {x y}
    (hits : ∀ v, (y, v) ∈ MovieMap.support t ↔ (x, v) ∈ MovieMap.support s)
    (det : ∀ v, (restrict t y v).det = (restrict s x v).det)

    (h : RegularFiber (curveData s).curve x) : RegularFiber (curveData t).curve y := by
  obtain ⟨A, p, k⟩ := h
  refine ⟨A, p, ?_, k.strictMono_y, ?_⟩
  · rw [← k.range_eq_fiber]
    ext v; exact hits v
  · intro i
    change signOption (vx (t _)) = _
    rw [vx_det, det, ← vx_det]
    exact k.directions i

lemma clear_sharp {X : Tangle A B} {x}
    (h : RegularFiber X.leaf.curve x) : X.leaf.GenericAt x :=
  FramedCurve.generic_of_regular _ _ (regularFiber_params h).1 (regularFiber_params h).2

lemma exists_boundary_of_regularFiber (X : MovieMap.BasedTangle p q) {x} (h : RegularFiber X.leaf.curve x)
    (blue : ∀ v, (x, v) ∈ MovieMap.support X.field → MovieMap.Blackboard (restrict X.field x v)) :
    ∃ r : Boundary, r.ends.field = restrict X.field x := by
  have k := crosses_clear h
  obtain ⟨A, t, e, g, d⟩ := h
  have hits (v) : v ∈ MovieMap.support (restrict X.field x) ↔ (x, v) ∈ MovieMap.support X.field :=
    ⟨follow_support rfl, fun m => surj_ne (k _ m)⟩
  refine ⟨⟨A, ⟨_, t, ?_, g, ?_⟩,
    fun v m => blue v ((hits v).mp m),
    fun _ m => X.inDisk ((hits _).mp m)⟩, rfl⟩
  · rw [← e]; ext v; exact hits v
  · intro i
    specialize d i
    change signOption (vx (X.field _)) = _ at d
    change if _ then 0 < (restrict X.field x (t i)).det else (restrict X.field x (t i)).det < 0
    rw [← vx_det]

    unfold signOption at d
    split at d
    · contradiction
    rw [← Option.some.inj d]
    split <;> simp_all only [decide_eq_true_eq] ; order

open PlanarShear

private lemma seam_value (X : MovieMap.BasedTangle p q) {x} (h : RegularFiber X.leaf.curve x) :
    ∃ f : TransversePlane → Space, ContDiff ℝ ∞ f ∧
      ∀ v, (x, v) ∈ MovieMap.support X.field →
      shear (f v) (restrict X.field x v (0, 1)) = (1, 0) := by
  have c := crosses_clear h
  obtain ⟨A, t, e, g, _⟩ := h
  have k (i) : (x, t i) ∈ MovieMap.support X.field :=
    show t i ∈ X.leaf.curve.fiber x by rw [e]; exact mem_range_self _
  choose z r using fun i => raise (u := restrict X.field x (t i) (0, 1))
    ((map_ne_zero_iff _ (frameEnd_inj.mp (frameEnd_surj.mpr (c _ (k i))))).mpr
      (fun e => one_ne_zero (congrArg Prod.snd e)))
  obtain ⟨f, d, p⟩ := interpolate (p := t)
    (fun _ _ e => g.injective (congrArg Prod.fst e)) z
  refine ⟨f, d, ?_⟩
  intro v m
  obtain ⟨i, rfl⟩ : v ∈ range t := e ▸ m
  rw [p, r]

lemma planarShear (X : MovieMap.BasedTangle p q) (k : X.Sharp) {x} (l : |x| < 1) (n : x ∉ X.criticalLevels) :
    ∃ (Y : MovieMap.BasedTangle p q) (r : Boundary), Isotopic X Y ∧ Y.Sharp ∧ Y.criticalLevels =
      X.criticalLevels ∧
      r.ends.field = restrict Y.field x := by
  obtain ⟨d, l, b⟩ := exists_between l

  have nb : (Ioo (-d) d ∩ X.criticalLevelsᶜ) ∈ 𝓝 x :=
    (isOpen_Ioo.inter k.finite.isClosed.isOpen_compl).mem_nhds ⟨abs_lt.mp l, n⟩
  obtain ⟨f, fd, ft⟩ := seam_value X (x := x) (by_contra fun m => n (X.event.mpr m))
  obtain ⟨g, gs, _, gd, _, gx⟩ := exists_contDiff_tsupport_subset (n:=⊤) nb
  let L (j : ℝ) (z : Space) := shear ((j * g z.1) • f z.2)
  have cd : ContDiff ℝ ∞ (uncurry L) :=
    shear_cd.comp ((contDiff_fst.mul (gd.comp contDiff_snd.fst)).smul
      (fd.comp contDiff_snd.snd))
  let s (j : ℝ) : ConormalField Space := fun z => L j z ∘L X.field z
  have det (j z) : (L j z).det ≠ 0 := by unfold L; rw [shear_det]; exact one_ne_zero
  have off {a} (e : g a = 0) (j v) : s j (a, v) = X.field (a, v) := by
    simp [s, L, e, shear_zero]
  have reg : RegularFamily s := fun j z =>
    local_post (X.regularFamily j z) (Eventually.of_forall fun _ => cd.contDiffAt)
      (det j z) (Eventually.of_forall fun _ => rfl)
  have ends (w) : ∀ᶠ t in endFilter w, ∀ j, IsProductAt (s j) t (taper p q w) := by
    have zero : ∀ᶠ t in endFilter w, g t = 0 := by
      refine eventually_orderedSlices.mpr ⟨d, b, fun t h =>
        (notMem_tsupport_iff_eventuallyEq.mp (fun m => ?_)).self_of_nhds⟩

      obtain ⟨⟨m, n⟩, _⟩ := gs m
      cases w <;> simp [endpt] at h <;> linarith
    filter_upwards [zero, taper_rod X w] with t e u j v
    exact (off e ..).trans (u v)
  obtain ⟨Y, curve, eq⟩ := fold_rod reg (fun j z m => X.inDisk
    (show z ∈ MovieMap.support X.field from (comp_mark (det j z) _).mp m)) ends
  have y0 : Y 0 = X := by
    apply BasedTangle.ext; rw [eq]; funext z; simp [s, L, shear_zero]
  have hits (a v) : (a, v) ∈ MovieMap.support (Y 1).field ↔ (a, v) ∈ MovieMap.support X.field := by
    rw [eq]; exact comp_mark (det 1 (a, v)) _
  have sect (a v) : restrict (Y 1).field a v =
      L 1 (a,v) ∘L restrict X.field a v := by rw [eq]; rfl
  have clear {a} (n : a ∉ X.criticalLevels) : RegularFiber (Y 1).leaf.curve a := by
    refine clear_transfer (hits a) ?_ (by_contra fun m => n (X.event.mpr m))
    intro v
    rw [sect]
    exact (LinearMap.det_comp (L 1 (a, v)).toLinearMap
      (restrict X.field a v).toLinearMap).trans
        ((congrArg₂ (· * ·) (shear_det _) rfl).trans (one_mul _))
  obtain ⟨r, e⟩ := exists_boundary_of_regularFiber (Y 1) (clear n) (by
    intro v m
    rw [sect]
    unfold MovieMap.Blackboard L
    simp [gx, ft v ((hits _ _).mp m)])
  have region {a} (m : a ∈ X.criticalLevels) : Region .one .one X.field (Y 1).field a := by

    rw [eq]
    exact region_identityMap ((notMem_tsupport_iff_eventuallyEq.mp
      (fun a => (gs a).2 m)).mono (fun _ e => off e 1))
  refine ⟨Y 1, r, y0 ▸ Isotopic.curve curve 0 1, ?_, ?_, e⟩
  · intro a
    by_cases m : a ∈ X.criticalLevels
    · exact (region m).sharp (k _)
    · exact clear_sharp (clear m)
  · ext a
    rw [Tangle.event]
    by_cases m : a ∈ X.criticalLevels
    · have iff := (region m).clear_iff
      rw [Scale.one_at] at iff
      exact (not_congr iff).trans (X.event.symm)
    · exact iff_of_false (not_not.mpr (clear m)) m

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

variable {r : Boundary}

private lemma mix_inside {l u x y : ℝ} (p : x ∈ Ioo l u) (q : y ∈ Ioo l u) (t) :
    mix x y t ∈ Ioo l u :=
  ⟨(lt_min p.1 q.1).trans_le (mix_min ..),
    lt_of_le_of_lt ((mix_mono (le_max_left _ y) (le_max_right x _) t).trans_eq
      (mix_self ..)) (max_lt p.2 q.2)⟩

lemma pause (X : MovieMap.BasedTangle p q) (k : X.Sharp) {a} (m : |a| < 1) (n : a ∉ X.criticalLevels) :
    ∃ Y : MovieMap.BasedTangle p q, Isotopic X Y ∧ Y.Sharp ∧ Y.criticalLevels = X.criticalLevels ∧
    ∀ᶠ t in 𝓝 a, IsProductAt Y.field t (restrict X.field a) := by
  obtain ⟨d, m, b⟩ := exists_between m
  obtain ⟨l, u, j, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds (abs_lt.mp m))
      (k.finite.isClosed.isOpen_compl.mem_nhds n))
  have clear {x} (h : x ∈ Ioo l u) : RegularFiber X.leaf.curve x :=
    by_contra fun t => (sub h).2 (X.event.mpr t)
  obtain ⟨f, s, _, g, _, fa⟩ := exists_contDiff_tsupport_subset (n:=⊤) (isOpen_Ioo.mem_nhds j)
  let F (i x) := mix x (mix x a (3*f x - 1)) i
  have cd : ContDiff ℝ ∞ (uncurry F) :=
    smooth_mix contDiff_snd (smooth_mix contDiff_snd contDiff_const
      ((contDiff_const.mul (g.comp contDiff_snd)).sub contDiff_const)) contDiff_fst

  have inside {x} (h : x ∈ Ioo l u) (i) : F i x ∈ Ioo l u :=
    mix_inside h (mix_inside h j _) _
  have off {x} (h : x ∉ Ioo l u) (i) : F i =ᶠ[𝓝 x] id := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@s x) h)] with y e
    change f y = 0 at e
    simp [F, e, mix_left, mix_self]
  have cross (i x) (e : deriv (F i) x = 0) : TransverseSlice X.field (F i x) := by
    by_cases h : x ∈ Ioo l u
    · exact crosses_clear (clear (inside h i))
    · rw [(off h i).deriv_eq, deriv_id] at e; exact (one_ne_zero e).elim
  have ends (w) : ∀ᶠ t in endFilter w, ∀ i,
      IsProductAt (reparametrize X.field (F i)) t (taper p q w) := by
    have z : ∀ᶠ t in endFilter w, t ∉ Ioo l u :=
      eventually_orderedSlices.mpr ⟨d, b, fun t h m => by
        obtain ⟨l, r⟩ := (sub m).1
        cases w <;> simp [endpt] at h <;> linarith⟩
    filter_upwards [z, taper_rod X w] with t h r i
    exact reparametrize_holds (by rw [(off h i).self_of_nhds]; exact r)
  obtain ⟨Y, curve, eq⟩ := reparametrize_curve X cd cross ends
  have y0 : Y (-1) = X := by
    apply BasedTangle.ext
    rw [eq, show F (-1) = id from funext fun _ => mix_left .., reparametrize_id]

  have zone (x) : Region .one .one X.field (Y 1).field x ∨
      (RegularFiber X.leaf.curve x ∧ RegularFiber (Y 1).leaf.curve x) := by
    by_cases h : x ∈ Ioo l u
    · refine .inr ⟨clear h, clear_transfer ?_ ?_ (clear (inside h 1))⟩
      · rw [eq]
        exact fun _ => mark_reparametrize X.regularFamily (cross 1 x)
      rw [eq, reparametrize_restrict]
      intro; rfl
    left
    rw [eq]
    apply region_identityMap
    filter_upwards [eventually_eventually_nhds.mpr (off h 1)] with t e v
    rw [reparametrize_congr e, reparametrize_id]
  refine ⟨Y 1, y0 ▸ Isotopic.curve curve (-1) 1, ?_, ?_, ?_⟩
  · intro x
    exact (zone x).elim (fun r => r.sharp (k _)) (fun c => clear_sharp c.2)
  · ext x
    rw [Tangle.event, Tangle.event]
    refine not_congr ?_
    rcases zone x with r | c
    · simpa only [Scale.one_at] using r.clear_iff
    exact iff_of_true c.2 c.1
  · have z : ∀ᶠ t in 𝓝 a, F 1 t = a := by
      filter_upwards [g.continuous.continuousAt.eventually
        (lt_mem_nhds (show 1/2 < f a by rw [fa]; norm_num))] with t h
      have w : weight (3*f t - 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      unfold F; rw [mix_right]; simp [mix, w]
    rw [eq]
    filter_upwards [eventually_eventually_nhds.mpr z] with t e v
    rw [reparametrize_congr (show F 1 =ᶠ[𝓝 t] fun _ => a from e)]

    apply ContinuousLinearMap.ext
    intro w
    rw [reparametrize_apply, deriv_const, zero_mul]
    rfl

private def HasEndCollars (p q : Boundary) (s : ConormalField Space) :=
  (∀ᶠ x in 𝓝 (-1), IsProductAt s x p.ends.field) ∧
  (∀ᶠ x in 𝓝 1, IsProductAt s x q.ends.field)

private lemma trim_hasEndCollars {s : ConormalField Space} (h : HasEndCollars p q s)
    (k : RegularField s) (g : MapsTo Prod.snd (MovieMap.support s) openDisk) :
    ∃ Y : MovieMap.BasedTangle p q, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ v, Y.field (x, v) = s (x, v) := by
  obtain ⟨l, r⟩ := h
  obtain ⟨a, b, ⟨a₁, b₁⟩, e⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (gt_mem_nhds (show (-1 : ℝ) < 1 by norm_num)) l)
  obtain ⟨c, d, ⟨c₁, d₁⟩, f⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (lt_mem_nhds (show (-1 : ℝ) < 1 by norm_num)) r)
  let u (z : Space) := if z.1 < -1 then p.strand.field z
    else if 1 < z.1 then q.strand.field z else s z
  have uL {x} (m : x < b) : IsProductAt u x p.ends.field := by
    intro v; unfold u; dsimp only; split
    · rfl
    · rename_i n
      obtain ⟨i, j⟩ := e ⟨a₁.trans_le (not_lt.mp n), m⟩
      rw [ite_eq_right (not_lt_of_ge (show x ≤ 1 from le_of_lt i))]

      exact j v
  have uR {x} (m : c < x) : IsProductAt u x q.ends.field := by
    intro v; unfold u; dsimp only
    by_cases n : 1 < x
    · rw [ite_eq_right (by linarith), ite_eq_left n]; rfl
    obtain ⟨i, j⟩ := f ⟨m, (not_lt.mp n).trans_lt d₁⟩
    rw [ite_eq_right (not_lt_of_ge (show -1 ≤ x from le_of_lt i)), ite_eq_right n]
    exact j v
  have mid (x) (m : x ∈ Icc (-1 : ℝ) 1) (v) : u (x, v) = s (x, v) := by
    unfold u; dsimp only; rw [ite_eq_right m.1.not_gt, ite_eq_right m.2.not_gt]
  obtain ⟨Y, _, eq⟩ := fold_rod (p := p) (q := q) (s := fun _ : ℝ => u)
    (by
      intro i z
      rcases le_or_gt z.1 (-1) with m|m
      · apply RegularAt.congr (p.strand.regularFamily i z)
        filter_upwards [continuousAt_snd.fst.eventually (gt_mem_nhds (m.trans_lt b₁))]
          with w n using (uL n _).symm
      rcases le_or_gt 1 z.1 with n|n
      · apply RegularAt.congr (q.strand.regularFamily i z)
        filter_upwards [continuousAt_snd.fst.eventually (lt_mem_nhds (c₁.trans_le n))]
          with w t using (uR t _).symm
      apply RegularAt.congr (k i z)
      filter_upwards [continuousAt_snd.fst.eventually (Icc_mem_nhds m n)]
        with w t using (mid _ t _).symm)
    (by
      intro _ z m
      change u z ≠ 0 at m; unfold u at m

      split_ifs at m
      · exact p.strand.inDisk (show z ∈ _ from m)
      · exact q.strand.inDisk (show z ∈ _ from m)
      exact g (show z ∈ _ from m))
    (by
      rintro (_|_)
      · exact eventually_orderedSlices.mpr ⟨-b,by linarith,fun x n _ => uL
          (by simp [endpt] at n; linarith)⟩
      · exact eventually_orderedSlices.mpr ⟨c,c₁,fun x n _ => uR (by simpa [endpt] using n)⟩)
  exact ⟨Y 0, by rw [eq]; exact mid⟩

lemma piece_in_slot {p' q' : Boundary} (X : MovieMap.BasedTangle p q)
    (k : X.Sharp) (a : Subinterval)
    (l : ∀ᶠ x in 𝓝 a.lo, IsProductAt X.field x p'.ends.field)
    (r : ∀ᶠ x in 𝓝 a.hi, IsProductAt X.field x q'.ends.field) :
    ∃ Y : MovieMap.BasedTangle p' q', Y.Sharp ∧
      ∀ x ∈ Icc a.lo a.hi, ∀ v, a.send Y.field (x, v) = X.field (x, v) := by
  have cd : ContDiff ℝ ∞ a.atX := by unfold Scale.atX; fun_prop
  have deriv (x) : deriv a.atX x = a.radius := by
    rw [(a.has x).hasDerivAt.deriv, Scale.D_apply, mul_one]
  obtain ⟨Y, e⟩ := trim_hasEndCollars (p := p') (q := q') (s := reparametrize X.field a.atX)
    ⟨(cd.continuous.continuousAt.eventually l).mono (fun _ => reparametrize_holds),
      (cd.continuous.continuousAt.eventually r).mono (fun _ => reparametrize_holds)⟩
    (reparametrize_reg X.regularFamily (cd.comp contDiff_snd) (by
      intro i x n; exact (a.pos.ne' ((deriv _).symm.trans n)).elim))
    (fun z m => show (a.atX z.1, z.2).2 ∈ openDisk from X.inDisk (show (a.atX z.1, z.2) ∈ MovieMap.support X.field from follow_support rfl m))
  refine ⟨Y, ?_, ?_⟩
  · intro x
    by_cases t : x ∈ Ioo (-1) 1
    · have h : Region a.toScale .one X.field Y.field x := by
        filter_upwards [Icc_mem_nhds t.1 t.2] with z h v
        rw [e z h, PlanarRescaling.one_at]

        apply ContinuousLinearMap.ext; intro w
        rw [reparametrize_apply, deriv]
        simp [diag_eq, PlanarRescaling.one, Scale.one]
      exact h.sharp (k _)
    · exact clear_sharp (Y.clear_off t)
  · intro x m v
    have n : a.read x ∈ Icc (-1) 1 := by
      constructor <;> apply a.mono.le_iff_le.mp <;> rw [Scale.at_read]
      · exact m.1
      · exact m.2
    apply ContinuousLinearMap.ext; intro w
    rw [Scale.send_apply, e _ n, reparametrize_apply, deriv, Scale.at_read]
    dsimp only
    rw [mul_inv_cancel_left₀ a.pos.ne']

private lemma extendsCollars (X : MovieMap.BasedTangle p q) :
    (∀ᶠ x in 𝓝 (-1), IsProductAt X.field x p.ends.field) ∧
    (∀ᶠ x in 𝓝 1, IsProductAt X.field x q.ends.field) := by
  have j (b) : ∀ᶠ x in 𝓝 (endpt b), IsProductAt X.field x (taper p q b) := by
    obtain ⟨d, l, r⟩ := eventually_orderedSlices.mp (taper_rod X b)
    have m : d < endpt b * endpt b := by cases b <;> simpa [endpt]
    exact ((continuousAt_const.mul continuousAt_id).eventually (lt_mem_nhds m)).mono r
  exact ⟨j false, j true⟩

lemma rod_core (X Y : MovieMap.BasedTangle p q) (k :
    ∀ x ∈ Icc (-1:ℝ) 1, ∀ v, X.field (x,v) = Y.field (x,v)) : X = Y := by
  apply BasedTangle.ext; funext z
  obtain ⟨x, v⟩ := z

  have wing (b) (h : 1 ≤ endpt b * x) :=
    (on_ray (taper_rod X b) x h v).trans (on_ray (taper_rod Y b) x h v).symm
  rcases le_total x (-1) with l|l
  · exact wing false (by change 1 ≤ -1*x; linarith)
  rcases le_total 1 x with r|r
  · exact wing true (by change 1 ≤ 1*x; linarith)
  exact k x ⟨l, r⟩ v

private lemma tray_at {x : ℝ} (m : x ∈ Ioo (-1) 1) :
    ∃ a : AdjacentIntervals, a.left.lo = -1 ∧ a.left.hi = x ∧ a.right.lo = x ∧ a.right.hi = 1 :=
  ⟨⟨.span _ _ le_rfl m.1 m.2.le,
      .span _ _ m.1.le m.2 le_rfl, ((Scale.hi_span (p := m.1)).trans (Scale.lo_span (p := m.2)).symm).le⟩,
    Scale.lo_span (p := m.1), Scale.hi_span (p := m.1), Scale.lo_span (p := m.2), Scale.hi_span (p := m.2)⟩

lemma split_recess (X : MovieMap.BasedTangle p q) (k : X.Sharp) {x} (m : x ∈ Ioo (-1) 1)
    (h : ∀ᶠ t in 𝓝 x, IsProductAt X.field t r.ends.field) :
    ∃ (Y : MovieMap.BasedTangle p r) (Z : MovieMap.BasedTangle r q) (a : AdjacentIntervals),
      Y.Sharp ∧ Z.Sharp ∧ a.left.hi = x ∧ a.right.lo = x ∧ Y.stack Z a = X := by
  obtain ⟨a, l, c, d, n⟩ := tray_at m
  obtain ⟨Y, u, e⟩ := piece_in_slot X k a.left (l.symm ▸ (extendsCollars X).1) (c.symm ▸ h)

  obtain ⟨Z, v, f⟩ := piece_in_slot X k a.right (d.symm ▸ h) (n.symm ▸ (extendsCollars X).2)
  refine ⟨Y, Z, a, u, v, c, d, rod_core _ _ ?_⟩
  intro t m w
  change a.join Y.field Z.field (t, w) = _
  have mate := tangle_mate _ _ (Y.meets Z)
  rcases le_total t x with s|s
  · rw [mate.left (s.trans_eq d.symm), e t ⟨l.le.trans m.1, s.trans_eq c.symm⟩]
  rw [mate.right (c.le.trans s), f t ⟨d.le.trans s, m.2.trans_eq n.symm⟩]

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

variable {r : Boundary}

lemma sharpen_rod (X : MovieMap.BasedTangle p q) :
    ∃ Y : MovieMap.BasedTangle p q, Y.Sharp ∧ Isotopic X Y := by
  obtain ⟨Z, k, m, h, w⟩ := X.sharpen_within (openDisk_open.preimage continuous_snd) X.inDisk
  let Y (t) : MovieMap.BasedTangle p q :=
    ⟨m.step t, (h t).1.trans X.lhs, (h t).2.trans X.rhs, w t⟩
  have curve : BasedTangle.curve Y := m.steps
  have y : Y (-1) = X := BasedTangle.ext (congrArg Tangle.field m.start)
  exact ⟨Y 1, (show (m.step 1).Sharp from m.finish.symm ▸ k), y ▸ Isotopic.curve curve (-1) 1⟩

def stepCount : {A B : OrientedBoundary} → Word A B → ℕ
  | _,_, .nil _ => 0
  | _,_, .cons _ w => stepCount w + 1

lemma stepCount_cat (x : Word A B) (y : Word B C) :
    stepCount (x.cat y) = stepCount x + stepCount y := by
  induction x with
  | nil => simp [Word.cat,stepCount]
  | cons _ _ ih => rw [Word.cat,stepCount,stepCount,ih y]; omega

lemma stepCount_scan {x : Word A B} {X : FramedCurve} {l r g w}
    (p : ReadsStates X.curve g l r x w) :
    (eventSet X l r).ncard = stepCount x := by
  induction p with
  | box a =>
    cases a with
    | regularStrip f => rw [eventSet_wire f, ncard_empty]; rfl
    | box f => rw [eventSet_center f,ncard_singleton]; rfl

  | chain p q i j =>
    rw [eventSet_join p.ends.1 q.ends.1,
      ncard_union_eq _ (eventSet_finite p) (eventSet_finite q), i, j, stepCount_cat]
    exact disjoint_left.mpr fun _ m n => (event_before p m).not_ge n.1.1

lemma stepCount_named {x : Word A B} {X : Tangle A B} (h : ReadsWord X x) :
    X.criticalLevels.ncard = stepCount x := stepCount_scan h.reads

lemma induction_on_steps_split (X : MovieMap.BasedTangle p q) (k : X.Sharp)
    (n : 1 < X.criticalLevels.ncard) :
    ∃ (r : Boundary) (Y : MovieMap.BasedTangle p r) (Z : MovieMap.BasedTangle r q),
      Isotopic X (Y.stack Z .mid) ∧
      Y.Sharp ∧ Z.Sharp ∧
      Y.criticalLevels.ncard < X.criticalLevels.ncard ∧ Z.criticalLevels.ncard <
        X.criticalLevels.ncard := by
  obtain ⟨l, u, lm, um, h⟩ : ∃ l u, l ∈ X.criticalLevels ∧ u ∈ X.criticalLevels ∧ l < u := by
    obtain ⟨l, u, p, q, d⟩ := (one_lt_ncard_iff k.finite).mp n
    exact d.lt_or_gt.elim (fun h => ⟨_, _, p, q, h⟩) (fun h => ⟨_, _, q, p, h⟩)
  obtain ⟨x, ⟨s, t⟩, off⟩ := (Ioo_infinite h).exists_notMem_finite k.finite
  have a : x ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(Tangle.edge lm).1.trans s, t.trans (Tangle.edge um).2⟩
  obtain ⟨X', r, m, k', e, y⟩ := planarShear X k (abs_lt.mpr a) off
  obtain ⟨X'', m', k'', e', g⟩ := pause X' k' (abs_lt.mpr a) (by rwa [e])

  rw [← y] at g
  obtain ⟨Y, Z, b, w, j, c, d, f⟩ := split_recess X'' k'' a g
  have eq :
      X.criticalLevels = (Y.toTangle.fit b.left).criticalLevels ∪
        (Z.toTangle.fit b.right).criticalLevels := by
    rw [← e, ← e', ← f]
    exact Tangle.criticalLevels_stack (Y.meets Z) b
  refine ⟨r, Y, Z, m.trans (m'.trans (f ▸ Isotopic.adjacentIntervals Y Z b .mid)), w, j, ?_, ?_⟩
  · rw [← ncard_image_of_injective Y.criticalLevels b.left.mono.injective,
        ← Tangle.criticalLevels_fit]
    exact ncard_lt_ncard
      ⟨by rw [eq]; exact subset_union_left,
        fun k => (Tangle.width_fit (k um)).2.not_ge (c.le.trans t.le)⟩ k.finite
  · rw [← ncard_image_of_injective Z.criticalLevels b.right.mono.injective,
        ← Tangle.criticalLevels_fit]
    exact ncard_lt_ncard
      ⟨by rw [eq]; exact subset_union_right,
        fun k => (Tangle.width_fit (k lm)).1.not_ge (s.le.trans_eq d.symm)⟩ k.finite

lemma induction_on_steps (P : ∀ {p q}, MovieMap.BasedTangle p q → Prop)
    (link : ∀ {p q} (X Y : MovieMap.BasedTangle p q), Isotopic X Y → P Y → P X)
    (stack : ∀ {p q r} (X : MovieMap.BasedTangle p q) (Y : MovieMap.BasedTangle q r),
      P X → P Y → P (X.stack Y .mid))
    (atom : ∀ {p q} (X : MovieMap.BasedTangle p q) (x : Word p.boundary q.boundary),
      ReadsWord X.toTangle x → stepCount x ≤ 1 → P X)
    (X : MovieMap.BasedTangle p q) : P X := by
  suffices sharp : ∀ (n : ℕ) {p q} (X : MovieMap.BasedTangle p q), X.Sharp →
      X.criticalLevels.ncard ≤ n → P X by

    obtain ⟨Y, k, m⟩ := sharpen_rod X
    exact link X Y m (sharp _ Y k le_rfl)
  intro n
  induction n using Nat.strong_induction_on with | h n ih =>
  intro p q X k b
  by_cases w : X.criticalLevels.ncard ≤ 1
  · obtain ⟨x, t⟩ := k.readsWord
    exact atom X x t (by rwa [← stepCount_named t])
  obtain ⟨r, Y, Z, m, j, t, y, z⟩ := induction_on_steps_split X k (not_le.mp w)
  exact link X _ m (stack Y Z
    (ih _ (y.trans_le b) Y j le_rfl) (ih _ (z.trans_le b) Z t le_rfl))

lemma small_word {x : Word A B} (l : stepCount x ≤ 1) :
    BraidWord x ∨ ∃ s, x = singletonWord s ∧ NoncrossingStep s := by
  cases x with
  | nil => exact Or.inl trivial
  | cons s y =>
    cases y with
    | cons => rw [stepCount,stepCount] at l; omega
    | nil =>
      exact if h : NoncrossingStep s then .inr ⟨s, rfl, h⟩ else .inl ⟨h, trivial⟩

lemma small_turn {s : Step A B} (h : NoncrossingStep s) :
    ∃ y : BoundaryWeb A B, CircleFree y ∧
      Nonempty (HomologyIso (structureData.cube (singletonWord s)) (webObject .formal y)) := by
  cases s with
  | cross => exact h.elim
  | cup i x y e =>
    let p := turnLayouts.cup i x y e
    exact ⟨p.web, p.hasSmoothingType.thin, ⟨p.layout.iso⟩⟩
  | cap i x y e =>
    let p := turnLayouts.cap i x y e
    exact ⟨p.web, p.hasSmoothingType.thin, ⟨p.layout.iso⟩⟩

end

end OAI.Geometry.Skein.SignedDisk.Generators
