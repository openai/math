import OAI.Geometry.Manifold.LocalDiffeomorphism

/-!
An attaching chart identifies a solid torus in the boundary of a handle. Radial motions change
selected radii inside this chart while preserving the inward region.
-/

namespace OAI.Geometry.DiskEmbedding.HandleStages

open Function Set Metric Filter _root_.Topology TopologicalSpace Manifold.LocalDiffeomorphism

noncomputable section

abbrev Ambient := ℂ × ℂ

abbrev complexDisk (r : ℝ) := closedBall (0 : ℂ) r

abbrev complexSphere (r : ℝ) := sphere (0 : ℂ) r

abbrev openDisk (r : ℝ) := ball (0 : ℂ) r

def unitSphere := complexSphere 1

abbrev UnitCircle := ↥unitSphere

abbrev circleVal (θ : UnitCircle) := θ.val

@[simp] theorem norm_circleVal (θ : UnitCircle) : ‖circleVal θ‖ = 1 :=
  mem_sphere_zero_iff_norm.mp θ.prop

instance : CompactSpace UnitCircle := isCompact_iff_compactSpace.mp (isCompact_sphere ..)

abbrev attachingRegion (r : ℝ := 1) : Set Ambient := unitSphere ×ˢ complexDisk r

abbrev openAttachingRegion : Set Ambient := unitSphere ×ˢ openDisk 1

abbrev inwardSide : Set Ambient := openDisk 1 ×ˢ univ

abbrev attachingPoint (x : UnitCircle) (v : ℂ) : Ambient := (circleVal x, v)

abbrev polarPoint (x y : UnitCircle) (r : ℝ) := attachingPoint x (r • circleVal y)

lemma compact_attachingRegion (r : ℝ) : IsCompact (attachingRegion r) :=
  (isCompact_sphere ..).prod (isCompact_closedBall ..)

@[simp] theorem mem_inwardSide (x : Ambient) : x ∈ inwardSide ↔ ‖x.1‖ < 1 :=
  (and_iff_left (mem_univ x.2)).trans mem_ball_zero_iff

lemma openAttachingRegion_subset : openAttachingRegion ⊆ attachingRegion 1 :=
  prod_mono Subset.rfl ball_subset_closedBall

@[simp] lemma norm_smul_circleVal (r : ℝ) (x : UnitCircle) : ‖r • circleVal x‖ = |r| := by rw [norm_smul, Real.norm_eq_abs, norm_circleVal,mul_one]

@[ext] structure AttachingChart where
 f : Ambient→Ambient
 regularEmbeddingOn : RegularEmbeddingOn f (attachingRegion 1)

namespace AttachingChart

instance : CoeFun AttachingChart (fun _ => Ambient→Ambient) := ⟨f⟩

variable {p q : AttachingChart} {U : Set Ambient} (P : AmbientDiffeo Ambient)

def postcomp (p : AttachingChart) : AttachingChart :=
  ⟨P ∘ p, p.regularEmbeddingOn.comp (P.regularEmbeddingOn univ) (fun _ _ => mem_univ _)⟩

def scale (p : AttachingChart) (r : ℝ) (h : 0 < r) (l : r ≤ 1) : AttachingChart where
 f x := p (x.1, r • x.2)
 regularEmbeddingOn := by
   let a : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 r h.ne')
   have A : ∀x, a x = r • x := fun _ => rfl
   change RegularEmbeddingOn ((p : Ambient→Ambient) ∘ fun x : Ambient => (x.1, r • x.2)) _
   simp_rw [← A]; refine RegularEmbeddingOn.comp ((RegularEmbeddingOn.id (K := unitSphere)).prodMap (RegularEmbeddingOn.of_equiv (K := complexDisk 1) a)) p.regularEmbeddingOn ?_
   intro x e; refine ⟨e.1, ?_⟩; change a x.2 ∈ _; rw [A]; apply mem_closedBall_zero_iff.mpr
   rw [norm_smul_of_nonneg h.le]; exact (mul_le_mul l (mem_closedBall_zero_iff.mp e.2) (by positivity) (by norm_num)).trans_eq (one_mul _)

structure FacesInward (p : AttachingChart) (U : Set Ambient) : Prop where
 isOpen : IsOpen U
 locally_inward (x : Ambient) (h : x ∈ openAttachingRegion) : ∀ᶠ y in 𝓝 x, p y ∈ U ↔ y ∈ inwardSide

lemma FacesInward.attaching_notMem (k : FacesInward p U) (x : Ambient)
    (h : x ∈ openAttachingRegion) :
    p x ∉ U := by
 rw [show p x ∈ U ↔ x ∈ inwardSide from mem_of_mem_nhds (x := x) (k.locally_inward x h)]; have f : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp h.1; simp [f]

lemma FacesInward.image (k : FacesInward p U) : FacesInward (p.postcomp P) (P '' U) :=
  ⟨P.toHomeo.isOpenMap _ k.isOpen, fun x h => (k.locally_inward x h).mono
      (fun _ d => P.toHomeo.injective.mem_set_image.trans d)⟩

end AttachingChart

end

end OAI.Geometry.DiskEmbedding.HandleStages

namespace OAI.Geometry.DiskEmbedding.HandleStages

open Set Function Metric _root_.Topology TopologicalSpace Manifold.LocalDiffeomorphism Filter
open scoped NNReal ContDiff

noncomputable section

/-- An ambient diffeomorphism acting radially in an attaching chart. -/
structure RadialMotion (p : AttachingChart) (U : Set Ambient) where
 motion : AmbientDiffeo Ambient
 preserves_region (x : Ambient) : motion x ∈ U ↔ x ∈ U
 radiusChange : ℝ ≃o ℝ
 fixes_zero : radiusChange 0 = 0
 fixes_one : radiusChange 1 = 1
 polar_eq (x y : UnitCircle) (r) (v : r ∈ Icc 0 1) : motion (p (polarPoint x y r)) = p (polarPoint x y (radiusChange r))

namespace RadialMotion
variable {p : AttachingChart} {U : Set Ambient} (a b : RadialMotion p U)

def idMotion : RadialMotion p U :=
  ⟨AmbientDiffeo.refl, fun _ => Iff.rfl, .refl _, rfl, rfl, fun _ _ _ _ => rfl⟩

lemma mem_Icc_iff (r : ℝ) : a.radiusChange r ∈ Icc 0 1 ↔ r ∈ Icc 0 1 := by
 constructor
 all_goals intro h
 · exact ⟨a.radiusChange.le_iff_le.mp (a.fixes_zero.symm ▸ h.1), a.radiusChange.le_iff_le.mp
       (a.fixes_one.symm ▸ h.2)⟩
 exact ⟨a.fixes_zero ▸ a.radiusChange.monotone h.1, a.fixes_one ▸ a.radiusChange.monotone h.2⟩

def trans : RadialMotion p U where
 motion := a.motion.trans b.motion
 preserves_region x := (b.preserves_region _).trans (a.preserves_region _)
 radiusChange := a.radiusChange.trans b.radiusChange
 fixes_zero:=by rw [OrderIso.trans_apply,a.fixes_zero,b.fixes_zero]
 fixes_one:=by rw [OrderIso.trans_apply,a.fixes_one,b.fixes_one]
 polar_eq x y r v:=by change b.motion (a.motion _)=_; rw [a.polar_eq x y r v, b.polar_eq x y _ ((a.mem_Icc_iff _).2 v)]; rfl

def symm : RadialMotion p U where
 motion := a.motion.symm
 preserves_region x:=by have H:= a.preserves_region (a.motion.symm x); rw [show a.motion (a.motion.symm x)=x from a.motion.toHomeo.apply_symm_apply _] at H; exact H.symm
 radiusChange := a.radiusChange.symm
 fixes_zero := a.radiusChange.symm_apply_eq.mpr a.fixes_zero.symm
 fixes_one := a.radiusChange.symm_apply_eq.mpr a.fixes_one.symm
 polar_eq x y r v := by
   apply a.motion.toHomeo.symm_apply_eq.mpr; rw [show a.motion.toHomeo _ = _ from a.polar_eq x y (a.radiusChange.symm r) ((a.mem_Icc_iff _).1 ?_), a.radiusChange.apply_symm_apply]; rwa [a.radiusChange.apply_symm_apply]

private def squaredRadii (x : Ambient) : ℝ × ℝ := (‖x.1‖^2, ‖x.2‖^2)

private theorem smooth_squaredRadii : ContDiff ℝ ∞ squaredRadii :=
  ((contDiff_norm_sq ℂ).comp contDiff_fst).prodMk
  ((contDiff_norm_sq ℂ).comp contDiff_snd)

private theorem compact_preimage_closedBall (r : ℝ × ℝ) (ε : ℝ) :
    IsCompact (squaredRadii ⁻¹' closedBall r ε) := by
 have B (x : Ambient) (k : x ∈ squaredRadii ⁻¹' closedBall r ε) :
     ∀ y ∈ ({x.1, x.2} : Set ℂ), ‖y‖^2 ≤ ‖r‖+ε := by
   intro y h
   have i : ‖squaredRadii x‖ ≤ ‖r‖ + ε := by have k : dist (squaredRadii x) r ≤ ε := k; linarith [abs_norm_sub_norm_le (squaredRadii x) r, dist_eq_norm (squaredRadii x) r,le_abs_self (‖squaredRadii x‖-‖r‖)]
   rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at i
   exact (max_le_iff.mp i) |> fun p => h.elim (fun h => h.symm ▸ le_trans (le_abs_self _) p.1)
     (fun h => (mem_singleton_iff.mp h).symm ▸ le_trans (le_abs_self _) p.2)
 refine (isCompact_closedBall (0:Ambient) (‖r‖ + |ε| + 2)).of_isClosed_subset (isClosed_closedBall.preimage smooth_squaredRadii.continuous) (fun y p=> mem_closedBall_zero_iff.mpr ?_)
 rw [Prod.norm_def]; exact max_le (by nlinarith [B y p _ (show y.1 ∈ ({_, _} : Set _) from Or.inl rfl), norm_nonneg r, le_abs_self ε])
    (by nlinarith [B y p _ (show y.2 ∈ ({_, _} : Set _) from Or.inr rfl), norm_nonneg r, le_abs_self ε])

private theorem eventually_tube_subset (y : ℝ × ℝ) {v : Set Ambient} (h : IsOpen v)
    (c : squaredRadii ⁻¹' {y} ⊆ v) :
    ∀ᶠ ε : ℝ in 𝓝 0, squaredRadii ⁻¹' closedBall y ε ⊆ v := by
 let K := squaredRadii ⁻¹' closedBall y 1
 have i :=
   ((compact_preimage_closedBall y 1).inter_right h.isClosed_compl).image
     smooth_squaredRadii.continuous
 obtain ⟨r, w, m⟩ := Metric.mem_nhds_iff.mp (i.isClosed.compl_mem_nhds (x := y) (by rintro ⟨t, p, rfl⟩; exact p.2 (c (show t ∈ squaredRadii ⁻¹' {_} from rfl))))
 filter_upwards [(gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)), gt_mem_nhds w] with ε v εr x t
 by_contra a; exact m (closedBall_subset_ball εr t) (mem_image_of_mem _ (show x ∈ K\_ from ⟨preimage_mono (closedBall_subset_closedBall v.le) t, a⟩))

private def attachingRadii (r : ℝ) : ℝ × ℝ := (1, r^2)

lemma squaredRadii_polarPoint (x y) (r) : squaredRadii (polarPoint x y r) = attachingRadii r := by
  simp [squaredRadii, attachingRadii]

def CanMoveRadius (p : AttachingChart) (U : Set Ambient) (lo r s : ℝ) : Prop :=
  ∃ a : RadialMotion p U,
   a.radiusChange r = s ∧ ∀ i ∈ Icc 0 lo, a.radiusChange i = i

theorem eventually_movable {p U} (h : AttachingChart.FacesInward p U) {s r : ℝ} (l : 0 ≤ s)
    (p0 : s < r) (j : r < 1) :
    ∀ᶠ e in 𝓝 r, CanMoveRadius p U s r e := by

 classical
 obtain ⟨e, x0, f, g, c⟩ :=
   p.regularEmbeddingOn.exists_openPartialHomeomorph_nhds (compact_attachingRegion _)
 let w : Set Ambient := {y| p y∈U ↔ y∈ inwardSide}
 let y := (attachingRadii r); have t := l.trans_lt p0; have R : squaredRadii ⁻¹' {y} ⊆ interior w ∩ e.source := fun z d => by
   have a : squaredRadii z = y := d
   replace a : ‖z.1‖=1 ∧ ‖z.2‖=r := ⟨by have b : ‖z.1‖^2=1:=congrArg Prod.fst a; nlinarith [norm_nonneg z.1],
     by have b : ‖z.2‖^2 = r^2 := congrArg Prod.snd a; nlinarith [norm_nonneg z.2]⟩
   have k : z ∈ openAttachingRegion :=
     ⟨mem_sphere_zero_iff_norm.mpr a.1, mem_ball_zero_iff.mpr (a.2.trans_lt j)⟩
   exact ⟨mem_interior_iff_mem_nhds.mpr (h.locally_inward z k), x0 (openAttachingRegion_subset k)⟩
 obtain ⟨ε, v, d, a, b⟩ : ∃ ε : ℝ, 0 < ε ∧ squaredRadii ⁻¹' closedBall y ε ⊆ interior w ∩ e.source ∧
     ε < 1 - r^2 ∧ ε < r^2-s^2 := by
   refine ((show ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a from self_mem_nhdsWithin).and (nhdsWithin_le_nhds
     (Eventually.and (eventually_tube_subset y (isOpen_interior.inter e.open_source) R) (Eventually.and (gt_mem_nhds ?_) (gt_mem_nhds ?_))))).exists
   · nlinarith
   nlinarith
 let A : ContDiffBump y := ⟨ε/2, ε, half_pos v, half_lt_self v⟩
 let V (x : Ambient) : Ambient := (0, A (squaredRadii x) • x.2)
 have V' : ContDiff ℝ ∞ V :=
   contDiff_const.prodMk ((A.contDiff.comp smooth_squaredRadii).smul contDiff_snd)
 have B : tsupport V ⊆ squaredRadii ⁻¹' closedBall y ε := closure_minimal (fun z p => by
   by_contra u; apply p; unfold V; rw [A.zero_of_le_dist (le_of_not_gt (fun q => u (show squaredRadii z ∈ closedBall y ε from mem_closedBall.mpr (le_of_lt q))))]; simp) (isClosed_closedBall.preimage smooth_squaredRadii.continuous)
 have H := AmbientDiffeo.small_displacement V' (show HasCompactSupport V from
   (compact_preimage_closedBall y ε).of_isClosed_subset (isClosed_tsupport _) B) (B.trans d)
 have L (x : UnitCircle) (a b : ℝ) (p : a • circleVal x = b • circleVal x) : a = b := by
   by_contra v; exact (smul_ne_zero (sub_ne_zero.mpr v) (norm_ne_zero_iff.mp ((norm_circleVal x).symm ▸ one_ne_zero))) (by rw [sub_smul, p, sub_self])

 filter_upwards [(show ContinuousAt (fun u : ℝ => (u-r)/r) r from by fun_prop).eventually (by
     change ∀ᶠ i in 𝓝 ((r-r)/r), _; simpa using H)] with u U'
 obtain ⟨m, h', p'⟩ := U'
 let z := (u-r)/r; let F (i : ℝ) : ℝ := i + z*(A (attachingRadii i)*i)
 have move x y i : m (polarPoint x y i) = polarPoint x y (F i) := by
   rw [show m (polarPoint x y i) = polarPoint x y i+z • V _ from p' _ _]; dsimp only [V]; rw [squaredRadii_polarPoint]; simp [polarPoint, attachingPoint, F, add_smul, mul_smul]
 have same {i : ℝ} (q : i^2 ≤ s^2 ∨ 1 ≤ i^2) : F i = i := by
   have d : A (attachingRadii i) = 0 := A.zero_of_le_dist (by
     have G : |r^2-i^2| ≤ dist (attachingRadii r) (attachingRadii i) := le_max_right (dist (1:ℝ) 1) (dist (r^2) (i^2))
     change ε ≤ _; rw [dist_comm]; apply le_trans ?_ G
     rcases q with w|w; · linarith [le_abs_self (r^2-i^2)]
     linarith [neg_le_abs (r^2-i^2)] )
   unfold F; simp [d]
 have J := same (i := 1) (Or.inr (by norm_num)); have X := same (i := 0) (Or.inl (by nlinarith))
 let S : UnitCircle := ⟨1, by simp [unitSphere, complexSphere]⟩
 have anchor e t (u : polarPoint S S e = polarPoint S S t) :=
   L _ _ _ (show e • circleVal S = t • circleVal S from congrArg Prod.snd u)
 have a : Continuous F := by unfold F attachingRadii; have u:= A.continuous; fun_prop
 let Rθ := StrictMono.orderIsoOfSurjective F ((a.strictMono_of_inj
    (fun b c h => anchor b c (m.toHomeo.injective (by
      rw [move,move,h])))).resolve_right (fun d=> by
        have g := d zero_lt_one; rw [X, J] at g; linarith)) (a.surjective (tendsto_id.congr'
        ((eventually_ge_atTop (1:ℝ)).mono (fun _ w=> (same (Or.inr (by nlinarith))).symm))) (tendsto_id.congr'
        ((eventually_le_atBot (-1:ℝ)).mono (fun _ w=> (same (Or.inr (by nlinarith))).symm))))
 obtain ⟨Xw, g, H⟩ := AmbientDiffeo.transport_support (p := e) (by rw [c]; exact f) (h'.mono inter_subset_right)
 have q v (d : v∈e.source) : Xw (p v) = p (m v) := by rw [← c]; exact H _ d
 let C : RadialMotion p U := {
  motion := Xw, radiusChange := Rθ, fixes_zero := X, fixes_one := J
  preserves_region u := by
    by_cases E : u ∈ e.target
    · let v := e.symm u; have U := e.map_target E
      rw [← e.right_inv E, H _ (e.map_target E)]
      change e (m v) ∈ _ ↔ e v ∈ _; rw [c]
      by_cases Vb : v ∈ interior w ∩ e.source
      · rw [(show p (m v) ∈ _ ↔ m v ∈ inwardSide from (show m v ∈ w from interior_subset
                (((h'.mem_iff _).mpr Vb).1))),
            (show p v ∈ _ ↔ v ∈ inwardSide from (show v ∈ w from interior_subset Vb.1))]
        rw [show m v = _ from p' v.1 v.2]; simp [V]
      rw [h'.fixes_compl _ Vb]
    rw [g.fixes_compl _ E]
  polar_eq x y v w:= by rw [q _ (x0 (show polarPoint x y v∈attachingRegion 1 from ?_)),move]; rfl; simpa [polarPoint,abs_of_nonneg w.1] using w.2
 }
 refine ⟨C, (show F r = u from ?_), fun i d => same (i := i) (Or.inl ?_)⟩
 · have E : A (attachingRadii r) = 1 := A.one_of_mem_closedBall (mem_closedBall_self (by change 0 ≤ ε/2; positivity))
   unfold F z; rw [E]; field_simp; ring
 obtain ⟨x, y⟩ := d; nlinarith

end RadialMotion
end

end OAI.Geometry.DiskEmbedding.HandleStages

namespace OAI.Geometry.DiskEmbedding.HandleStages.RadialMotion

open Set Function Metric _root_.Topology TopologicalSpace Manifold.LocalDiffeomorphism Filter
open scoped NNReal ContDiff

noncomputable section
variable {p : AttachingChart} {U : Set Ambient} {l x y z : ℝ}

lemma CanMoveRadius.trans (a : CanMoveRadius p U l x y) (b : CanMoveRadius p U l y z) :
    CanMoveRadius p U l x z := by
 obtain ⟨s, u, h⟩ := a; obtain ⟨t, v, w⟩ := b
 exact ⟨s.trans t, (show t.radiusChange (s.radiusChange x) = z by rw [u, v]),
     fun x a => (show t.radiusChange (s.radiusChange x) = x by rw [h x a, w x a])⟩

lemma CanMoveRadius.symm (a : CanMoveRadius p U l x y) : CanMoveRadius p U l y x := by
 obtain ⟨s, u, h⟩ := a; exact ⟨s.symm, s.radiusChange.symm_apply_eq.mpr u.symm, fun x a => s.radiusChange.symm_apply_eq.mpr (h x a).symm⟩

lemma CanMoveRadius.refl : CanMoveRadius p U l x x := ⟨idMotion, rfl, fun _ _ => rfl⟩

theorem canMoveRadius (h : p.FacesInward U) (v : 0 ≤ l) (a : x ∈ Ioo l 1) (b : y ∈ Ioo l 1) :
    CanMoveRadius p U l x y := by
 by_contra not
 let P := Ioo l 1 ∩ {y| CanMoveRadius p U l x y}; let Q:= Ioo l 1 ∩ Pᶜ
 have C : IsOpen P := isOpen_iff_mem_nhds.mpr (fun x d => inter_mem (isOpen_Ioo.mem_nhds d.1)
   ((eventually_movable h v d.1.1 d.1.2).mono fun _ c => CanMoveRadius.trans d.2 c))
 have W : IsOpen Q := isOpen_iff_mem_nhds.mpr (by
   intro z d; filter_upwards [isOpen_Ioo.mem_nhds (show z ∈ Ioo l 1 from d.1), (eventually_movable h v d.1.1 d.1.2)] with y c g
   exact ⟨c, fun p => d.2 (show z ∈ P from ⟨d.1, CanMoveRadius.trans p.2 g.symm⟩)⟩)
 obtain ⟨k, -, u, v⟩ := isPreconnected_Ioo (a := l) (b := 1) P Q C W (fun z d => by
   by_cases w : z ∈ P; exact Or.inl w; exact Or.inr ⟨d, w⟩) ⟨x, a, a, CanMoveRadius.refl⟩ ⟨y, b, b, fun x => not x.2⟩
 exact v.2 u

variable (h : p.FacesInward U)

lemma mem_Ioo_iff (a : RadialMotion p U) (x : ℝ) :
    a.radiusChange x ∈ Ioo 0 1 ↔ x ∈ Ioo 0 1 := ⟨fun v =>
 ⟨a.radiusChange.lt_iff_lt.mp (a.fixes_zero.symm ▸ v.1), a.radiusChange.lt_iff_lt.mp
     (a.fixes_one.symm ▸ v.2)⟩, fun v =>
 ⟨a.fixes_zero ▸ a.radiusChange.strictMono v.1, a.fixes_one ▸ a.radiusChange.strictMono v.2⟩⟩

include h
theorem match_pair (x y v z : ℝ) (l : 0 < x) (m : x < y) (u : y < 1) (r : 0 < v) (s : v < z)
    (w : z < 1) :
    ∃ a : RadialMotion p U, a.radiusChange x = v ∧ a.radiusChange y = z := by
 obtain ⟨g, b, -⟩ :=
   canMoveRadius h (le_refl 0) (show x ∈ Ioo 0 1 from ⟨l, lt_trans m u⟩) (show v ∈
       Ioo 0 1 from ⟨r, s.trans w⟩)
 obtain ⟨e, i, a⟩ :=
   canMoveRadius h r.le (show g.radiusChange y ∈ Ioo v 1 from ⟨b ▸ g.radiusChange.strictMono m,
         g.fixes_one ▸ g.radiusChange.strictMono u⟩)
    (show z ∈ Ioo v 1 from ⟨s, w⟩)
 exact ⟨g.trans e, b.symm ▸ a (g.radiusChange x) (b.symm ▸ right_mem_Icc.mpr r.le), i⟩

theorem match_four {x y z l m n a b : ℝ} (i : 0 < x) (j : x < y) (k : y < z) (e : z < l) (f : l < 1)
   (u : 0 < m) (v : m < n) (w : n < a) (p' : a < b) (q : b < 1) : ∃ g : RadialMotion p U,
     g.radiusChange x = m ∧ g.radiusChange y = n ∧ g.radiusChange z = a ∧ g.radiusChange l = b := by
 obtain ⟨g, B, C⟩ := match_pair h x y m n i j (k.trans (e.trans f)) u v (w.trans (p'.trans q))
 obtain ⟨r, c, H⟩ := canMoveRadius h (u.le.trans v.le) (show g.radiusChange z ∈ Ioo n 1 from
    ⟨C ▸ g.radiusChange.strictMono k, g.fixes_one ▸ g.radiusChange.strictMono (e.trans f)⟩) (show a ∈ Ioo n 1 from ⟨w, p'.trans q⟩)
 let s := g.trans r; change s.radiusChange z = a at c
 have d : s.radiusChange y=n := by change r.radiusChange (g.radiusChange y)=_; rw [C]; exact H _ ⟨u.le.trans v.le,le_rfl⟩
 have R : s.radiusChange x=m := by change r.radiusChange (g.radiusChange x)=_; rw [B]; exact H _ ⟨u.le,v.le⟩
 obtain ⟨t, z', L⟩ :=
   canMoveRadius h (u.le.trans (v.trans w).le) (show s.radiusChange l ∈ Ioo a 1 from
    ⟨c ▸ s.radiusChange.strictMono e, s.fixes_one ▸ s.radiusChange.strictMono f⟩) (show b ∈ Ioo a 1 from ⟨p', q⟩)
 exact ⟨s.trans t, (show t.radiusChange (s.radiusChange x) = m by rw [R]; exact L _ ⟨u.le, (v.trans w).le⟩),
    (show t.radiusChange (s.radiusChange y) = n by rw [d]; exact L _ ⟨(u.trans v).le, w.le⟩),
    (show t.radiusChange (s.radiusChange z)=a by rw [c]; exact L _ ⟨(u.trans (v.trans w)).le,le_rfl⟩), z'⟩

end

end OAI.Geometry.DiskEmbedding.HandleStages.RadialMotion
