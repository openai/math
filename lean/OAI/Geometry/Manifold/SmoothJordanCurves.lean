import OAI.Topology.Schoenflies.CircleExtension

/-!
Smooth Jordan curves separate the plane into inner and outer regions preserved by plane
diffeomorphisms.
-/

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Topology.Schoenflies Metric
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

def SmoothJordanCurve : Set ℂ → Prop := CircleExtension.IsSmoothJordanLoop

def closedRegion : Set ℂ → Set ℂ := CircleExtension.enclosedDisk

def innerRegion (s : Set ℂ) := closedRegion s \ s

def outerRegion (s : Set ℂ) := (closedRegion s)ᶜ

variable {s t : Set ℂ}

def StraightensCurve (a : PlaneDiffeomorph) (s : Set ℂ) := a '' s = CircleExtension.unitCircle

variable {a : PlaneDiffeomorph}

lemma SmoothJordanCurve.straightensCurve (h : SmoothJordanCurve s) : ∃ a, StraightensCurve a s :=
  CircleExtension.IsSmoothJordanLoop.exists_straightening h

lemma StraightensCurve.curve (h : StraightensCurve a s) : s = a ⁻¹' sphere 0 1 := by
 change a '' s = sphere 0 1 at h
 rw [← h]
 exact (preimage_image_eq _ a.injective).symm

lemma StraightensCurve.closedRegion_eq (h : StraightensCurve a s) :
    closedRegion s = a ⁻¹' closedBall 0 1 := by
 ext
 rw [mem_preimage, mem_closedBall_zero_iff]
 exact CircleExtension.mem_enclosedDisk_iff _ h _

lemma StraightensCurve.innerRegion_eq (h : StraightensCurve a s) :
    innerRegion s = a ⁻¹' ball 0 1 := by
 ext
 rw [innerRegion, h.closedRegion_eq, h.curve, Set.mem_sdiff, mem_preimage, mem_closedBall_zero_iff,
  mem_preimage, mem_sphere_zero_iff_norm, mem_preimage, mem_ball_zero_iff, lt_iff_le_and_ne]

lemma StraightensCurve.outerRegion_eq (h : StraightensCurve a s) :
    outerRegion s = a ⁻¹' (norm ⁻¹' Ioi 1) := by
 ext
 rw [outerRegion, h.closedRegion_eq, mem_compl_iff, mem_preimage, mem_closedBall_zero_iff,
  mem_preimage, mem_preimage, mem_Ioi, not_le]

private lemma rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num

lemma connected_norm {u : Set ℝ} (h : IsConnected u) (pos : u ⊆ Ioi 0) :
    IsConnected ((norm : ℂ → ℝ) ⁻¹' u) := by
 have eq : (fun p : ℝ × ℂ => p.1 • p.2) '' (u ×ˢ sphere 0 1) = norm ⁻¹' u := by
   apply Subset.antisymm
   · rintro _ ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩
     change ‖r • x‖ ∈ u
     rw [norm_smul, Real.norm_of_nonneg (show 0 < r from pos hr).le,
       mem_sphere_zero_iff_norm.mp hx, mul_one]; exact hr
   · intro x hx
     have p : 0 < ‖x‖ := pos hx
     refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, smul_inv_smul₀ p.ne' x⟩
     rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr p).le,
         inv_mul_cancel₀ p.ne']
 rw [← eq]
 exact (h.prod (isConnected_sphere rank _ zero_le_one)).image _ (by fun_prop)

private lemma liftConnected (a : PlaneDiffeomorph) {s} (h : IsConnected s) :
    IsConnected (a ⁻¹' s) :=
  h.preimage_of_isOpenMap a.injective a.toHomeomorph.isOpenMap
    (a.surjective.range_eq ▸ subset_univ _)

namespace SmoothJordanCurve

variable (h : SmoothJordanCurve s)
include h

lemma compact : IsCompact s := by
 obtain ⟨a, u⟩ := h.straightensCurve
 rw [u.curve]
 exact a.toHomeomorph.isCompact_preimage.mpr (isCompact_sphere _ _)

lemma compact_closedRegion : IsCompact (closedRegion s) := by
 obtain ⟨a, u⟩ := h.straightensCurve
 rw [u.closedRegion_eq]
 exact a.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

lemma open_outerRegion : IsOpen (outerRegion s) := h.compact_closedRegion.isClosed.isOpen_compl

lemma connected : IsConnected s := by
 obtain ⟨a, u⟩ := h.straightensCurve
 rw [u.curve]
 exact liftConnected a (isConnected_sphere rank _ zero_le_one)

lemma connected_innerRegion : IsConnected (innerRegion s) := by
 obtain ⟨a, u⟩ := h.straightensCurve
 rw [u.innerRegion_eq]
 exact liftConnected a (isConnected_ball zero_lt_one)

lemma connected_outerRegion : IsConnected (outerRegion s) := by
 obtain ⟨a, u⟩ := h.straightensCurve
 rw [u.outerRegion_eq]
 exact liftConnected a (connected_norm isConnected_Ioi (Ioi_subset_Ioi zero_le_one))

lemma closure_innerRegion : closure (innerRegion s) = closedRegion s := by
 obtain ⟨a, u⟩ := h.straightensCurve
 rw [u.innerRegion_eq, u.closedRegion_eq, ← closure_ball (0 : ℂ) one_ne_zero]
 exact (a.toHomeomorph.preimage_closure _).symm

lemma connected_closedRegion : IsConnected (closedRegion s) :=
 h.closure_innerRegion ▸ h.connected_innerRegion.closure

lemma interior_closedRegion : interior (closedRegion s) = innerRegion s := by
 obtain ⟨a, u⟩ := h.straightensCurve
 rw [u.innerRegion_eq, u.closedRegion_eq, ← interior_closedBall (0 : ℂ) one_ne_zero]
 exact (a.toHomeomorph.preimage_interior _).symm

lemma open_innerRegion : IsOpen (innerRegion s) := h.interior_closedRegion ▸ isOpen_interior

lemma closure_outerRegion : closure (outerRegion s) = (innerRegion s)ᶜ := by
 rw [outerRegion, closure_compl, h.interior_closedRegion]

lemma subset_closedRegion : s ⊆ closedRegion s := by
 obtain ⟨a, u⟩ := h.straightensCurve
 rw [u.closedRegion_eq, u.curve]
 exact preimage_mono sphere_subset_closedBall

lemma subset_closure_outerRegion : s ⊆ closure (outerRegion s) := by
 rw [h.closure_outerRegion]
 exact fun _ hx u => u.2 hx

lemma avoids : outerRegion s ⊆ sᶜ := compl_subset_compl.mpr h.subset_closedRegion

lemma innerRegion_or_outerRegion (ct : IsPreconnected t) (sep : t ⊆ sᶜ) :
    t ⊆ innerRegion s ∨ t ⊆ outerRegion s :=
 ct.subset_or_subset h.open_innerRegion h.open_outerRegion
   (disjoint_left.mpr fun _ hx d => d hx.1)
   (fun _ hx => by
      rcases em (_ ∈ closedRegion s) with v|v
      · exact Or.inl ⟨v, sep hx⟩
      · exact Or.inr v)

lemma in_outerRegion (ct : IsPreconnected t) (sep : t ⊆ sᶜ)
    (meet : (t ∩ outerRegion s).Nonempty) : t ⊆ outerRegion s :=
 (h.innerRegion_or_outerRegion ct sep).resolve_left fun k =>
   let ⟨_, x, d⟩ := meet
   d (k x).1

lemma in_innerRegion (ct : IsPreconnected t) (sep : t ⊆ sᶜ)
    (meet : (t ∩ innerRegion s).Nonempty) : t ⊆ innerRegion s :=
 (h.innerRegion_or_outerRegion ct sep).resolve_right fun k =>
   let ⟨_, x, y⟩ := meet
   k x y.1

lemma large_in_outerRegion (ct : IsPreconnected t) (sep : t ⊆ sᶜ)
    (large : t ∈ Filter.cocompact ℂ) : t ⊆ outerRegion s :=
 h.in_outerRegion ct sep (nonempty_of_mem
     (inter_mem large h.compact_closedRegion.compl_mem_cocompact))

lemma closedRegion_le_of_nested (g : SmoothJordanCurve t) (l : s ⊆ closedRegion t) :
    closedRegion s ⊆ closedRegion t :=
 compl_subset_compl.mp (h.large_in_outerRegion g.connected_outerRegion.isPreconnected
    (compl_subset_compl.mpr l) g.compact_closedRegion.compl_mem_cocompact)

lemma innerRegion_le_of_nested (g : SmoothJordanCurve t) (l : s ⊆ closedRegion t) :
    innerRegion s ⊆ innerRegion t := by
 rw [← h.interior_closedRegion, ← g.interior_closedRegion]
 exact interior_mono (h.closedRegion_le_of_nested g l)

lemma closedRegion_le_innerRegion (g : SmoothJordanCurve t) (l : s ⊆ innerRegion t) :
    closedRegion s ⊆ innerRegion t := by
 intro x hx
 by_cases q : x ∈ s
 · exact l q
 exact h.innerRegion_le_of_nested g (fun _ v => (l v).1) ⟨hx, q⟩

lemma closedRegion_le_outerRegion (g : SmoothJordanCurve t) (l : s ⊆ outerRegion t)
    (r : t ⊆ outerRegion s) :
    closedRegion s ⊆ outerRegion t := by
 obtain ⟨_, x⟩ := h.connected.nonempty
 exact g.in_outerRegion h.connected_closedRegion.isPreconnected (fun _ a b => r b a)
    ⟨_, h.subset_closedRegion x, l x⟩

lemma disjoint_cases (g : SmoothJordanCurve t) (d : Disjoint s t) :
    closedRegion s ⊆ innerRegion t ∨ closedRegion t ⊆ innerRegion s ∨ Disjoint (closedRegion s)
      (closedRegion t) := by
 rcases g.innerRegion_or_outerRegion h.connected.isPreconnected (disjoint_left.mp d) with l|l
 · exact Or.inl (h.closedRegion_le_innerRegion g l)
 rcases h.innerRegion_or_outerRegion g.connected.isPreconnected (disjoint_left.mp d.symm) with r|r
 · exact Or.inr (Or.inl (g.closedRegion_le_innerRegion h r))
 exact Or.inr (Or.inr (disjoint_left.mpr (h.closedRegion_le_outerRegion g l r)))

lemma band {u} (m : u ∈ 𝓝ˢ s) :
    ∃ v, IsOpen v ∧ s ⊆ v ∧ v ⊆ u ∧ IsConnected (v ∩ innerRegion s) ∧
      IsConnected (v ∩ outerRegion s) := by
 obtain ⟨a, g⟩ := h.straightensCurve
 let f := (norm : ℂ → ℝ) ∘ a
 have p : IsProperMap f :=
   (isProperMap_iff_tendsto_cocompact.mpr ⟨continuous_norm,
     tendsto_norm_cocompact_atTop.mono_right atTop_le_cocompact⟩).comp
      a.toHomeomorph.isProperMap
 have fiber : s = f ⁻¹' {1} := by
   rw [g.curve]
   ext; exact mem_sphere_zero_iff_norm
 rw [fiber] at m
 obtain ⟨w, n, l⟩ := p.isClosedMap.comap_nhdsSet_le m
 rw [nhdsSet_singleton] at n
 obtain ⟨⟨c, d⟩, ⟨c1, d1⟩, k⟩ :=
   (nhds_basis_Ioo (1 : ℝ)).mem_iff.mp (inter_mem n (Ioi_mem_nhds zero_lt_one))
 change Ioo c d ⊆ w ∩ Ioi 0 at k
 refine ⟨f ⁻¹' Ioo c d, isOpen_Ioo.preimage p.continuous, ?_, ?_, ?_, ?_⟩
 · rw [fiber]; exact preimage_mono (singleton_subset_iff.mpr ⟨c1, d1⟩)
 · exact fun _ hx => l (k hx).1
 · rw [show innerRegion s = f ⁻¹' Iio 1 by rw [g.innerRegion_eq]; ext; exact mem_ball_zero_iff,
       ← preimage_inter, Ioo_inter_Iio, min_eq_right d1.le]
   exact liftConnected a (connected_norm (isConnected_Ioo c1)
     (fun _ hx => (k ⟨hx.1, hx.2.trans d1⟩).2))
 · rw [show outerRegion s = f ⁻¹' Ioi 1 from g.outerRegion_eq,
       ← preimage_inter, Ioo_inter_Ioi, max_eq_right c1.le]
   exact liftConnected a (connected_norm (isConnected_Ioo d1)
     (fun _ hx => zero_lt_one.trans hx.1))

lemma chart (f : SmoothCurves.PlaneChart) (sub : s ⊆ f.source) : SmoothJordanCurve (f '' s) := by
 obtain ⟨x, c, d, p, rfl⟩ := h
 have k := SmoothCurves.regular_comp f (show SmoothCurves.IsRegularJordanCurve x from ⟨c, d, p⟩)
              (fun i => sub (mem_range_self i))
 exact ⟨_, k.toIsJordanCurve, k.smooth, k.deriv_ne_zero, range_comp _ _⟩

lemma diffeo (a : PlaneDiffeomorph) : SmoothJordanCurve (a '' s) :=
 h.chart a.toPartialDiffeomorph (subset_univ _)

lemma extend (f : SmoothCurves.PlaneChart) (sub : s ⊆ f.source)
    (side : ∀ᶠ x in 𝓝ˢ s, x ∈ closedRegion s → f x ∈ closedRegion (f '' s)) :
    ∃ a : PlaneDiffeomorph, (a : ℂ → ℂ) =ᶠ[𝓝ˢ s] f :=
 CircleExtension.exists_diffeomorph_near_loop h (h.chart f sub) f sub rfl side

/-- To determine the side it is enough to check at *one* point, and just that some exterior
points approach it with exterior images. -/
lemma extend_of_exterior (f : SmoothCurves.PlaneChart) (sub : s ⊆ f.source)
    (witness : ∃ᶠ x in 𝓝ˢ s, x ∈ outerRegion s ∧ f x ∈ outerRegion (f '' s)) :
    ∃ a : PlaneDiffeomorph, (a : ℂ → ℂ) =ᶠ[𝓝ˢ s] f := by
 have k := h.chart f sub
 have hs : f.source ∈ 𝓝ˢ s := f.open_source.mem_nhdsSet.mpr sub
 have ht : f.target ∈ 𝓝ˢ (f '' s) :=
   f.open_target.mem_nhdsSet.mpr (image_subset_iff.mpr fun _ x => f.mem_target (sub x))
 obtain ⟨v, o, l, t, -, con⟩ := k.band ht
 have m : f ⁻¹' v ∈ 𝓝ˢ s :=
    mem_nhdsSet_iff_forall.mpr fun x hx =>
      f.toOpenPartialHomeomorph.continuousAt (sub hx)
        (o.mem_nhds (l (mem_image_of_mem f hx)))
 have b : f.symm '' (v ∩ outerRegion (f '' s)) ⊆ outerRegion s := by
   apply h.in_outerRegion
   · exact con.isPreconnected.image _
       (f.symm.toOpenPartialHomeomorph.continuousOn.mono (inter_subset_left.trans t))
   · rintro _ ⟨x, ⟨hx, d⟩, rfl⟩ a
     exact k.avoids d ⟨_, a, f.apply_symm_apply (t hx)⟩
   · obtain ⟨x, ⟨d, g⟩, y, z⟩ := (witness.and_eventually
       (eventually_of_mem (inter_mem m hs) (fun _ p => p))).exists
     exact ⟨x, ⟨_, ⟨y, g⟩, f.symm_apply_apply z⟩, d⟩
 apply h.extend f sub
 filter_upwards [hs, m] with x hx fv i
 by_contra d
 exact b ⟨_, ⟨fv, d⟩, f.symm_apply_apply hx⟩ i

end SmoothJordanCurve

lemma diffeo_closedRegion (a : PlaneDiffeomorph) (s : Set ℂ) :
    a '' closedRegion s = closedRegion (a '' s) := by
 refine Subset.antisymm (CircleExtension.mapsTo_enclosedDisk a rfl).image_subset ?_
 have e : a.symm '' (a '' s) = s := by
    rw [← image_comp, show a.symm ∘ a = id from funext a.symm_apply_apply, image_id]
 exact fun _ hx => ⟨_, CircleExtension.mapsTo_enclosedDisk a.symm e hx, a.apply_symm_apply _⟩

lemma diffeo_innerRegion (a : PlaneDiffeomorph) (s : Set ℂ) :
    a '' innerRegion s = innerRegion (a '' s) := by
 unfold innerRegion
 rw [image_sdiff (show Injective (a : ℂ → ℂ) from a.injective), diffeo_closedRegion]

lemma diffeo_outerRegion (a : PlaneDiffeomorph) (s : Set ℂ) :
    a '' outerRegion s = outerRegion (a '' s) := by
 unfold outerRegion
 rw [image_compl_eq (show Bijective (a : ℂ → ℂ) from a.bijective), diffeo_closedRegion]

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Topology.Schoenflies Metric
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

local notation "IC" => 𝓡 1

theorem smoothJordanCurve_of_ring (f : Circle → ℂ)
    (sm : ContMDiff IC 𝓘(ℝ, ℂ) ∞ f)
    (imm : ∀ x, Injective (mfderiv IC 𝓘(ℝ, ℂ) f x))
    (inj : Injective f) : SmoothJordanCurve (range f) := by
 let g (x : ℝ) := Circle.exp (x * (2 * Real.pi))
 have pos : 0 < (2 * Real.pi) := by positivity
 let a : ℝ ≃ₘ[ℝ] ℝ :=
    { toFun := fun x => x * (2 * Real.pi)
      invFun := fun x => x / (2 * Real.pi)
      left_inv := fun _ => mul_div_cancel_right₀ _ pos.ne'
      right_inv := fun _ => div_mul_cancel₀ _ pos.ne'
      contMDiff_toFun := (contDiff_id.mul contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.div_const _).contMDiff }
 have loc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) IC ∞ g :=
   fun x => (a.isLocalDiffeomorph x).comp _ _ ((show IsLocalDiffeomorph 𝓘(ℝ, ℝ) IC ∞ Circle.exp from
     Surface.isLocalDiffeomorph_circle_exp) _)
 have onto : Surjective g := Circle.exp_surjective.comp a.surjective
 have s := (sm.comp loc.contMDiff).contDiff
 refine ⟨f ∘ g, ⟨?_, s.continuous, ?_⟩, s, ?_, by rw [range_comp, onto.range_eq, image_univ]⟩
 · intro x; simp only [g, comp_apply, add_mul, one_mul, Circle.exp_add_two_pi]
 · intro x y h k e
   have h' := mul_lt_mul_of_pos_right h pos
   have k' := mul_lt_mul_of_pos_right k pos
   exact h'.ne (Circle.exp_injOn_Ico (by linarith) ⟨le_rfl, h'.trans k'⟩
     ⟨h'.le, k'⟩ (inj e))
 · intro x e
   have m : Injective (fderiv ℝ (f ∘ g) x) := by
     rw [← mfderiv_eq_fderiv,
      mfderiv_comp x (sm.mdifferentiable (by simp) _)
        (loc.contMDiff.mdifferentiable (by simp) x)]
     exact (imm _).comp ((loc x).mfderivToContinuousLinearEquiv (by simp)).injective
   exact one_ne_zero (m (e.trans (map_zero _).symm))

private local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

lemma unit_smoothJordanCurve : SmoothJordanCurve (sphere 0 1) := by
 rw [← (show range (Subtype.val : Circle → ℂ) = sphere 0 1 from Subtype.range_val)]
 exact smoothJordanCurve_of_ring _ contMDiff_coe_sphere injective_mvfderiv_subtypeVal_sphere
    Subtype.val_injective

lemma SmoothJordanCurve.ring {s} (h : SmoothJordanCurve s) :
    ∃ f : Circle → ℂ, ContMDiff IC 𝓘(ℝ, ℂ) ∞ f ∧
      (∀ x, Injective (mfderiv IC 𝓘(ℝ, ℂ) f x)) ∧ Injective f ∧ range f = s := by
 obtain ⟨a, u⟩ := h.straightensCurve
 refine ⟨a.symm ∘ Subtype.val, a.symm.contMDiff.comp contMDiff_coe_sphere,
   fun x => ?_, a.symm.injective.comp Subtype.val_injective, ?_⟩
 · erw [mfderiv_comp x (a.symm.contMDiff.mdifferentiable (by simp) _)
       ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) x)]
   exact ((a.symm.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv
      (by simp)).injective.comp (injective_mvfderiv_subtypeVal_sphere x)
 · ext
   rw [u.curve]
   constructor
   · rintro ⟨x, rfl⟩
     rw [mem_preimage, comp_apply, a.apply_symm_apply]
     exact x.property
   · exact fun y => ⟨⟨_, y⟩, a.symm_apply_apply _⟩

def normalizeCircle (c : ℂ) {r : ℝ} (p : 0 < r) : PlaneDiffeomorph where
  toFun x := r⁻¹ • (x-c)
  invFun y := r • y + c
  left_inv x := by dsimp only; rw [smul_inv_smul₀ p.ne', sub_add_cancel]
  right_inv y := by dsimp only; rw [add_sub_cancel_right, inv_smul_smul₀ p.ne']
  contMDiff_toFun := (show ContDiff ℝ ∞ (fun x => r⁻¹ • (x-c)) by fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ (fun y => r • y + c) by fun_prop).contMDiff

variable (c : ℂ) {r : ℝ}

lemma normalizeCircle_norm (p : 0 < r) (x) : ‖normalizeCircle c p x‖ = r⁻¹ * dist x c := by
 change ‖r⁻¹ • (x-c)‖ = _
 rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr p).le, dist_eq_norm]

lemma normalizeCircle_straightensCurve (p : 0 < r) :
    StraightensCurve (normalizeCircle c p) (sphere c r) := by
 have eq : sphere c r = normalizeCircle c p ⁻¹' sphere 0 1 := by
   ext
   rw [mem_preimage, mem_sphere_zero_iff_norm, normalizeCircle_norm, inv_mul_eq_one₀ p.ne',
       mem_sphere]
   exact eq_comm
 unfold StraightensCurve
 rw [eq]
 exact image_preimage_eq _ (normalizeCircle c p).surjective

lemma sphere_smoothJordanCurve (p : 0 < r) : SmoothJordanCurve (sphere c r) := by
 let a := normalizeCircle c p
 rw [(normalizeCircle_straightensCurve c p).curve]
 rw [show normalizeCircle c p ⁻¹' sphere 0 1 = a.symm '' sphere 0 1 from
    (a.toEquiv.image_symm_eq_preimage _).symm]
 exact unit_smoothJordanCurve.diffeo a.symm

lemma sphere_closedRegion (p : 0 < r) : closedRegion (sphere c r) = closedBall c r := by
 ext
 rw [(normalizeCircle_straightensCurve c p).closedRegion_eq, mem_preimage, mem_closedBall_zero_iff,
     normalizeCircle_norm, inv_mul_le_one₀ p, mem_closedBall]

lemma sphere_innerRegion (p : 0 < r) : innerRegion (sphere c r) = ball c r := by
 rw [← (sphere_smoothJordanCurve c p).interior_closedRegion, sphere_closedRegion c p,
     interior_closedBall _ p.ne']

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Topology.Schoenflies Metric
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

private lemma globalize {f : ℂ → ℂ} (loc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f)
    (fixed : f =ᶠ[Filter.cocompact ℂ] id) : ∃ a : PlaneDiffeomorph, (a : ℂ → ℂ) = f := by
 have l := loc.isLocalHomeomorph
 have op := l.isOpenMap
 have p : IsProperMap f := isProperMap_iff_tendsto_cocompact.mpr
    ⟨l.continuous, tendsto_id.congr' fixed.symm⟩
 have cl := p.isClosedMap
 have onto : Surjective f := range_eq_univ.mp (IsClopen.eq_univ
   ⟨cl.isClosed_range, op.isOpen_range⟩ (range_nonempty _))
 let bad := {y | ∃ x z, x ≠ z ∧ f x = y ∧ f z = y}
 have ob : IsOpen bad := by
   apply isOpen_iff_mem_nhds.mpr
   rintro y ⟨x, z, n, e, g⟩
   obtain ⟨u, v, ou, ov, xu, zv, d⟩ := t2_separation n
   filter_upwards [(op u ou).mem_nhds ⟨_, xu, e⟩, (op v ov).mem_nhds ⟨_, zv, g⟩]
   rintro _ ⟨_, a, rfl⟩ ⟨_, b, h⟩
   exact ⟨_, _, fun eq => disjoint_left.mp d (eq ▸ a) b, rfl, h⟩
 have oc : IsOpen badᶜ := by
   apply isOpen_iff_mem_nhds.mpr
   intro y hy
   obtain ⟨x, rfl⟩ := onto y
   obtain ⟨u, o, m, inj⟩ := l.isLocallyInjective x
   have n : f x ∈ (f '' uᶜ)ᶜ := by
     rintro ⟨z, hz, e⟩
     exact hy ⟨x, z, fun h => hz (h ▸ m), rfl, e⟩
   filter_upwards [(cl _ o.isClosed_compl).isOpen_compl.mem_nhds n]
   rintro _ h ⟨_, _, k, rfl, g⟩
   exact k (inj (by by_contra a; exact h ⟨_, a, rfl⟩) (by by_contra a; exact h ⟨_, a, g⟩) g.symm)
 obtain ⟨K, c, t⟩ := mem_cocompact.mp fixed
 obtain ⟨y, h⟩ := Filter.nonempty_of_mem (c.image l.continuous).compl_mem_cocompact
 have unique {x} (e : f x = y) : y = x := e.symm.trans (t (show x ∈ Kᶜ from fun m => h ⟨_, m, e⟩))
 have ygood : y ∈ badᶜ := by
    rintro ⟨_, _, n, g, j⟩; exact n ((unique g).symm.trans (unique j))
 have all : badᶜ = univ := IsClopen.eq_univ ⟨ob.isClosed_compl, oc⟩ ⟨y, ygood⟩
 exact ⟨loc.diffeomorphOfBijective ⟨fun x z e => Classical.byContradiction fun n =>
     (show f x ∈ badᶜ from all ▸ mem_univ _) ⟨x, z, n, rfl, e.symm⟩, onto⟩, rfl⟩

/-- A connected exterior with finitely many disjoint smooth circles as frontier. -/
structure CocompactRegion where
  region : Set ℂ
  isOpen : IsOpen region
  cocompact : region ∈ Filter.cocompact ℂ
  connected : IsPreconnected region
  rings : Set (Set ℂ)
  finite : rings.Finite
  smoothJordanCurve : ∀ {s}, s ∈ rings → SmoothJordanCurve s
  disjoint : rings.PairwiseDisjoint id
  unitCircle : frontier region = ⋃₀ rings

namespace CocompactRegion
variable (A : CocompactRegion) {s t : Set ℂ}

lemma closure_of_ring (hs : s ∈ A.rings) : s ⊆ closure A.region := by
 intro x hx
 exact (show x ∈ frontier A.region from A.unitCircle ▸ mem_sUnion_of_mem hx hs).1

lemma avoids (hs : s ∈ A.rings) : A.region ⊆ sᶜ := by
 intro x hx b
 have : x ∈ frontier A.region := A.unitCircle ▸ mem_sUnion_of_mem b hs
 exact this.2 (by rwa [A.isOpen.interior_eq])

lemma in_outerRegion (hs : s ∈ A.rings) : A.region ⊆ outerRegion s :=
 (A.smoothJordanCurve hs).large_in_outerRegion A.connected (A.avoids hs) A.cocompact

lemma remote (hs : s ∈ A.rings) (ht : t ∈ A.rings) (n : s ≠ t) : s ⊆ outerRegion t := by
 intro x hx i
 have j := closure_mono (A.in_outerRegion ht) (A.closure_of_ring hs hx)
 rw [(A.smoothJordanCurve ht).closure_outerRegion] at j
 exact j ⟨i, disjoint_left.mp (A.disjoint hs ht n) hx⟩

lemma closedRegions (hs : s ∈ A.rings) (ht : t ∈ A.rings) (n : s ≠ t) :
    Disjoint (closedRegion s) (closedRegion t) :=
 disjoint_left.mpr ((A.smoothJordanCurve hs).closedRegion_le_outerRegion (A.smoothJordanCurve ht)
    (A.remote hs ht n) (A.remote ht hs n.symm))

lemma near (hs : s ∈ A.rings) : A.region ∪ closedRegion s ∈ 𝓝ˢ s := by
 have g := A.smoothJordanCurve hs
 let oth := ⋃ t ∈ A.rings \ {s}, t
 have c : IsClosed oth := A.finite.sdiff.isClosed_biUnion
   (fun _ h => (A.smoothJordanCurve h.1).compact.isClosed)
 have l : s ⊆ othᶜ := fun _ x m =>
   let ⟨_, h, y⟩ := mem_iUnion₂.mp m
   disjoint_left.mp (A.disjoint h.1 hs h.2) y x
 obtain ⟨v, o, b, r, -, con⟩ := g.band (c.isOpen_compl.mem_nhdsSet.mpr l)
 have sub : v ∩ outerRegion s ⊆ A.region ∪ (closure A.region)ᶜ := by
   rintro x ⟨xv, d⟩
   by_cases p : x ∈ A.region
   · exact Or.inl p
   right; intro q
   have : x ∈ frontier A.region := ⟨q, fun j => p (interior_subset j)⟩
   rw [A.unitCircle] at this
   obtain ⟨t, ht, y⟩ := this
   exact r xv (mem_iUnion₂.mpr ⟨_, ⟨ht, fun (e : t = s) => g.avoids d (e ▸ y)⟩, y⟩)
 rcases con.isPreconnected.subset_or_subset A.isOpen isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun _ x n => n (subset_closure x)) sub with yes|no
 · exact mem_nhdsSet_iff_exists.mpr ⟨v, o, b, fun _ hx =>
     (em (_ ∈ closedRegion s)).elim Or.inr (fun d => Or.inl (yes ⟨hx, d⟩))⟩
 obtain ⟨x, hx⟩ := g.connected.nonempty
 obtain ⟨_, y, z⟩ := mem_closure_iff.mp (A.closure_of_ring hs hx) v o (b hx)
 exact (no ⟨y, A.in_outerRegion hs z⟩ (subset_closure z)).elim

lemma full (x : ℂ) : x ∈ A.region ∨ ∃ s ∈ A.rings, x ∈ closedRegion s := by
 let b := ⋃ s ∈ A.rings, closedRegion s
 have o : IsOpen (A.region ∪ b) := by
   apply isOpen_iff_mem_nhds.mpr
   rintro y (p|p)
   · exact mem_of_superset (A.isOpen.mem_nhds p) subset_union_left
   obtain ⟨s, hs, i⟩ := mem_iUnion₂.mp p
   have m : closedRegion s ⊆ b := subset_biUnion_of_mem hs
   by_cases h : y ∈ s
   · exact mem_of_superset (mem_nhdsSet_iff_forall.mp (A.near hs) _ h)
        (union_subset_union_right _ m)
   exact mem_of_superset ((A.smoothJordanCurve hs).open_innerRegion.mem_nhds ⟨i, h⟩)
      (fun _ k => Or.inr (m k.1))

 have cb : IsClosed b := A.finite.isClosed_biUnion
    (fun _ h => (A.smoothJordanCurve h).compact_closedRegion.isClosed)
 have c : IsClosed (A.region ∪ b) := by
   apply isClosed_of_closure_subset
   rw [closure_union, cb.closure_eq, closure_eq_self_union_frontier, A.unitCircle]
   rintro _ ((p|⟨s,h,q⟩)|p)
   · exact Or.inl p
   · exact Or.inr (mem_iUnion₂.mpr ⟨_, h, (A.smoothJordanCurve h).subset_closedRegion q⟩)
   · exact Or.inr p
 have all := IsClopen.eq_univ ⟨c, o⟩ ((Filter.nonempty_of_mem A.cocompact).mono subset_union_left)
 exact (show x ∈ A.region ∪ b from all ▸ mem_univ _).imp_right (fun h => let ⟨s, l, p⟩ := mem_iUnion₂.mp h; ⟨s, l, p⟩)

private theorem hole (f : SmoothCurves.PlaneChart) (src : closure A.region ⊆ f.source)
    (fixed : (f : ℂ → ℂ) =ᶠ[Filter.cocompact ℂ] id)
    (hs : s ∈ A.rings) :
    ∃ a : PlaneDiffeomorph, (a : ℂ → ℂ) =ᶠ[𝓝ˢ s] f := by
 have sub := (A.closure_of_ring hs).trans src
 have wet := subset_closure.trans src
 have d : f '' A.region ⊆ outerRegion (f '' s) := by
   apply ((A.smoothJordanCurve hs).chart f sub).large_in_outerRegion
   · exact A.connected.image _ (f.toOpenPartialHomeomorph.continuousOn.mono wet)
   · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
     exact A.avoids hs hx ((f.toPartialEquiv.injOn (sub hy) (wet hx) e) ▸ hy)
   · filter_upwards [A.cocompact, fixed] with _ hx eq using ⟨_, hx, eq⟩
 obtain ⟨x, hx⟩ := (A.smoothJordanCurve hs).connected.nonempty
 apply (A.smoothJordanCurve hs).extend_of_exterior f sub
 exact ((mem_closure_iff_frequently.mp (A.closure_of_ring hs hx)).filter_mono
     (nhds_le_nhdsSet hx)).mono
    (fun _ hy => ⟨A.in_outerRegion hs hy, d (mem_image_of_mem f hy)⟩)

theorem fill (f : SmoothCurves.PlaneChart) (src : closure A.region ⊆ f.source)
    (fixed : (f : ℂ → ℂ) =ᶠ[Filter.cocompact ℂ] id) :
    ∃ a : PlaneDiffeomorph, EqOn (a : ℂ → ℂ) f A.region := by
 classical
 choose diff agrees using fun s : A.rings => A.hole f src fixed s.property
 let land (x : ℂ) := ∃ s : A.rings, x ∈ closedRegion s
 let g (x : ℂ) := if h : land x then diff (Classical.choose h) x else f x
 have wet : EqOn g f A.region := by
   intro x hx
   unfold g
   rw [dite_eq_right (show ¬ land x from fun ⟨s, i⟩ => A.in_outerRegion s.property hx i)]
 have dry (s : A.rings) : EqOn g (diff s) (closedRegion s) := by
   intro x hx
   have h : land x := ⟨s, hx⟩
   unfold g
   rw [dite_eq_left h]
   have : s = Classical.choose h := Subtype.ext
     (Classical.byContradiction fun n => disjoint_left.mp
      (A.closedRegions s.property (Classical.choose h).property n) hx (Classical.choose_spec h))
   rw [this]
 have loc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g := by
   intro x
   rcases A.full x with w|⟨s,hs,i⟩
   · exact IsLocalDiffeomorphAt.congr (f.isLocalDiffeomorphAt _ _ _ (src (subset_closure w)))
       (eventually_of_mem (A.isOpen.mem_nhds w) (fun _ y => wet y))
   apply IsLocalDiffeomorphAt.congr ((diff ⟨s, hs⟩).isLocalDiffeomorph x)
   by_cases h : x ∈ s
   · filter_upwards [mem_nhdsSet_iff_forall.mp (A.near hs) x h,
        mem_nhdsSet_iff_forall.mp (agrees ⟨s, hs⟩) x h] with y hy e
     rcases hy with w|j
     · exact (wet w).trans e.symm
     · exact dry _ j
   filter_upwards [(A.smoothJordanCurve hs).open_innerRegion.mem_nhds ⟨i, h⟩] with _ y using dry _
     y.1
 have e : g =ᶠ[Filter.cocompact ℂ] id := by
   filter_upwards [A.cocompact, fixed] with _ h y using (wet h).trans y
 obtain ⟨a, E⟩ := globalize loc e
 exact ⟨a, by rw [E]; exact wet⟩

end CocompactRegion

lemma cocompactRegion_of_smoothJordanCurves {R : Set (Set ℂ)} (fin : R.Finite)
    (hoop : ∀ {s}, s ∈ R → SmoothJordanCurve s) (disj : R.PairwiseDisjoint id)
    {K : Set ℂ} (large : K ∈ Filter.cocompact ℂ) (con : IsPreconnected K)
    (avoid : K ⊆ (⋃₀ R)ᶜ) :
    ∃ A : CocompactRegion, K ⊆ A.region ∧ A.region ⊆ (⋃₀ R)ᶜ := by
 let u := (⋃₀ R)ᶜ
 have o : IsOpen u := by
    unfold u
    rw [sUnion_eq_biUnion]
    exact (fin.isClosed_biUnion (fun _ h => (hoop h).compact.isClosed)).isOpen_compl
 obtain ⟨x, hx⟩ := Filter.nonempty_of_mem large
 let e := connectedComponentIn u x
 have sub : K ⊆ e := con.subset_connectedComponentIn hx avoid
 have L := mem_of_superset large sub
 have c : IsPreconnected e := isPreconnected_connectedComponentIn
 have eu : e ⊆ u := connectedComponentIn_subset _ _
 have op : IsOpen e := o.connectedComponentIn
 let b := {s ∈ R | (s ∩ closure e).Nonempty}
 have mono : b ⊆ R := fun _ h => h.1
 have rim : frontier e = ⋃₀ b := by
   rw [op.frontier_eq]
   apply Subset.antisymm
   · rintro y ⟨cl, n⟩
     have : y ∈ ⋃₀ R := by
       by_contra p
       exact n ((c.subset_closure (subset_inter subset_closure eu)
          inter_subset_left).subset_connectedComponentIn
          ⟨subset_closure (sub hx), avoid hx⟩ inter_subset_right ⟨cl, p⟩)
     obtain ⟨s, h, q⟩ := this
     exact ⟨s, ⟨h, ⟨_, q, cl⟩⟩, q⟩
   rintro y ⟨s, ⟨hs, ⟨z, zs, zc⟩⟩, ys⟩
   have g := hoop hs
   have n : e ⊆ sᶜ := fun _ a b => eu a ⟨_, hs, b⟩
   refine ⟨?_, fun w => n w ys⟩
   let oth := ⋃ t ∈ R \ {s}, t
   have cl : IsClosed oth := fin.sdiff.isClosed_biUnion
      (fun _ h => (hoop h.1).compact.isClosed)
   have l : s ⊆ othᶜ := fun _ x m =>
     let ⟨_, h, y⟩ := mem_iUnion₂.mp m
     disjoint_left.mp (disj h.1 hs h.2) y x
   obtain ⟨v, ov, sv, r, -, cv⟩ := g.band (cl.isOpen_compl.mem_nhdsSet.mpr l)
   obtain ⟨w, wv, we⟩ := mem_closure_iff.mp zc v ov (sv zs)
   have sub : v ∩ outerRegion s ⊆ u := by
     rintro _ ⟨a, d⟩ ⟨t, h, p⟩
     exact r a (mem_iUnion₂.mpr ⟨_, ⟨h, fun (e : t = s) => g.avoids d (e ▸ p)⟩, p⟩)
   have inSea : v ∩ outerRegion s ⊆ e := by
     unfold e
     rw [connectedComponentIn_eq we]
     exact cv.isPreconnected.subset_connectedComponentIn
       ⟨wv, g.large_in_outerRegion c n L we⟩ sub
   exact closure_mono inSea
     (ov.inter_closure ⟨sv ys, g.subset_closure_outerRegion ys⟩)
 exact ⟨⟨e, op, L, c, b, fin.subset mono, (fun h => hoop h.1),
   fun _ h _ j => disj h.1 j.1, rim⟩, sub, eu⟩

end

end OAI.Geometry.Manifold.PlanarIsotopy
