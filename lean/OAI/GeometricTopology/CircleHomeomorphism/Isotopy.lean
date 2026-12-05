module

public import OAI.GeometricTopology.PeriodicCurve.Parametrization

/-! Paths of circle homeomorphisms obtained by interpolation of angle lifts. -/

namespace OAI

@[expose] public section

/-! Paths of homeomorphisms in CircleHomeomorphism. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology

open scoped CircleHomeomorphism
local notation "J" => Icc (0:ℝ) 1
local notation "K" => Ioo (0:ℝ) 1

open DifferentialTopology TorusEmbedding TorusCompression

namespace CircleHomeomorphism

variable {f g r h : CircleHomeomorphism}

lemma joined_trans (p : Joined f g) (q : Joined r h) : Joined (f.trans r) (g.trans h) := by
 let a := p.somePath
 let b := q.somePath
 refine ⟨{
     toFun := fun t => (a t).trans (b t)
     continuous_toFun := continuous_trans.comp (a.continuous.prodMk b.continuous)
     source' := by simp
     target' := by simp }⟩

lemma joined_symm (p : Joined f g) : Joined f.symm g.symm :=
    ⟨p.somePath.map CircleHomeomorphism.continuous_symm⟩

def complexCircleEquiv : SquareBoundary ≃ₜ DifferentialTopology.unitCircle:=circleEquiv
def rotation (k : ℝ) : CircleHomeomorphism := complexCircleEquiv.trans
     ((Homeomorph.mulLeft (circleParam k)).trans complexCircleEquiv.symm)
lemma cont_rot : Continuous rotation := by
 apply continuous_of_uncurry
 exact complexCircleEquiv.symm.continuous.comp ((continuous_fourierCharacter.comp continuous_fst).mul (complexCircleEquiv.continuous.comp continuous_snd))

lemma rotation_zero : rotation 0 = Homeomorph.refl SquareBoundary := by
 ext x : 1
 change complexCircleEquiv.symm ((circleParam 0) * complexCircleEquiv x) = x
 simp

lemma joined_to_fixing_basepoint (base : SquareBoundary) (f : CircleHomeomorphism) : ∃ g :
    CircleHomeomorphism, Joined f g ∧ g base = base := by
 obtain ⟨k, h⟩ := circleParam_surj (complexCircleEquiv base*(complexCircleEquiv (f base))⁻¹)
 refine ⟨f.trans (rotation k),?_,?_⟩
 · have u : Joined (rotation 0) (rotation k) := ⟨(PathConnectedSpace.somePath 0 k).map cont_rot⟩
   rw [rotation_zero] at u
   exact joined_trans (Joined.refl f) u
 change complexCircleEquiv.symm (circleParam k * complexCircleEquiv (f base)) = base
 simp [h]

def shiftedParam (k t : ℝ) := circleAt (k+t)
lemma periodicCurve_shiftedParam (k) : PeriodicCurve (shiftedParam k) :=
    (increasingLift_add k).periodicCurve_squareBoundary

variable {k : ℝ} {v w : ℝ → ℝ}

-- Lift on K
structure AngleLift (k : ℝ) (f : CircleHomeomorphism) (v : ℝ → ℝ) : Prop where
  base : f (shiftedParam k 0) = shiftedParam k 0
  maps : MapsTo v K K
  rule (x : ℝ) : x ∈ K → f (shiftedParam k x) = shiftedParam k (v x)

lemma injOn_shiftedParam (k) : InjOn (shiftedParam k) K := by
 intro s i t l h
 have a := ((periodicCurve_shiftedParam k).eq_iff (Ioo_subset_Icc_self i) (Ioo_subset_Icc_self l)).mp h
 exact a.resolve_right (by rw[mem_Ioo] at i; grind)

lemma complexCircleEquiv_shiftedParam (x) : complexCircleEquiv (shiftedParam k x) = circleParam
    (k+x) := by
 rw [shiftedParam, circleAt_eq_fourierCharacter]
 exact complexCircleEquiv.apply_symm_apply _

lemma shiftedParam_ne_basepoint {t} (i : t ∈ K) : complexCircleEquiv
    (shiftedParam k t) ≠ circleParam k := by
 rw[complexCircleEquiv_shiftedParam, circleParam_add]
 have a : t ≠ 0 := i.1.ne'
 intro h
 have r : (k+t) = k := (circleParam_eq_of_close (abs_lt.mpr (by rw[mem_Ioo] at i; constructor<;>linarith))).mp
     (circleParam_add k t|>.trans h)
 grind

lemma exists_angleLift {f : CircleHomeomorphism} (b : f (shiftedParam k 0) = shiftedParam k 0) :
   ∃ v, AngleLift k f v ∧ ContinuousOn v K := by
 have n {t} (i : t ∈ K) : complexCircleEquiv (f (shiftedParam k t)) ≠ circleParam k := by
   intro q
   have u := f.injective (show f (shiftedParam k t) = f (shiftedParam k 0) from complexCircleEquiv.injective (by rw[b, q, complexCircleEquiv_shiftedParam, add_zero]))
   exact shiftedParam_ne_basepoint i (by rw [u, complexCircleEquiv_shiftedParam, add_zero])
 let v := fun t => argumentLift k (complexCircleEquiv (f (shiftedParam k t)))-k
 refine ⟨v, ⟨b,?_,?_⟩,?_⟩
 · intro t i
   have u := argumentLift_gt (n i)
   exact ⟨sub_pos.mpr u.1, by unfold v; linarith [u.2]⟩
 · intro t _
   exact complexCircleEquiv.injective (by rw[complexCircleEquiv_shiftedParam]; simp only [v, add_sub_cancel, circleParam_argumentLift])
 intro t i

 have a : ContinuousAt (shiftedParam k) t :=
   (periodicCurve_shiftedParam k).cont.continuousAt (mem_interior_iff_mem_nhds.mp (by rw [interior_Icc]; exact i))
 have c := (smoothAt_argumentLift (n i)).continuousAt.comp_of_eq
   (complexCircleEquiv.continuous.continuousAt.comp_of_eq (f.continuous.continuousAt.comp a) (y := f (shiftedParam k t)) rfl)
   rfl
 exact (c.sub (continuousAt_const (y := k))).continuousWithinAt

lemma AngleLift.inj (p : AngleLift k f v) : InjOn v K := by
 intro t i s j u
 exact injOn_shiftedParam k i j (f.injective (by rw [p.rule t i, p.rule s j, u]))

lemma AngleLift.onto (p : AngleLift k f v) : SurjOn v K K := by
 intro y h
 obtain ⟨w, q,-⟩ := exists_angleLift (f := f.symm)
    ((congrArg f.symm p.base.symm).trans (f.symm_apply_apply _))
 refine ⟨w y, q.maps h, injOn_shiftedParam k (p.maps (q.maps h)) h ?_⟩
 rw [← p.rule _ (q.maps h),← q.rule y h, f.apply_symm_apply]

-- extend mono preserving endpoints
theorem extend_increasing_lift (p : AngleLift k f v) (a : StrictMonoOn v K) :
    ∃ q : ℝ → ℝ, IncreasingLift q ∧ q 0 = 0 ∧ ∀ t ∈ J, f (shiftedParam k t) = shiftedParam k (q t) := by
 let l := fun x : ℝ => if x ∈ K then v x else x
 have e {x} (h : x ∈ K) : l x = v x := ite_eq_left h
 have z : l 0 = 0 := ite_eq_right (by simp)
 have u : l 1 = 1 := ite_eq_right (by simp)
 have n {x} (j : x ∈ J) : x ∈ K ∨ x = 0 ∨ x = 1 := by rw[mem_Icc] at j; rw[mem_Ioo]; grind
 have i : StrictMonoOn l J := by
    intro t m s b g
    rcases n m with h|rfl|rfl <;>rcases n b with k|rfl|rfl
    · rw [e h, e k]; exact a h k g
    · exact (not_lt_of_ge m.1 g).elim
    · rw[e h, u]; exact (p.maps h).2
    · rw[z, e k]; exact (p.maps k).1
    · exact (lt_irrefl _ g).elim
    · rwa[z, u]
    all_goals exact (b.2.not_gt g).elim
 have h : MapsTo l J J := by
   intro t j
   rcases n j with d|rfl|rfl
   · rw[e d]; exact Ioo_subset_Icc_self (p.maps d)
   · rwa [z]
   rwa[u]
 let a := fun x : J => (⟨l x.val, h x.prop⟩ :↥(J))
 have surj : Surjective a := by
    rintro ⟨x, t⟩
    rcases n t with y|rfl|rfl
    · obtain ⟨y, r, d⟩ := p.onto y
      exact ⟨⟨y, Ioo_subset_Icc_self r⟩, Subtype.ext ((e r).trans d)⟩
    · exact ⟨⟨0, t⟩, Subtype.ext z⟩
    exact ⟨⟨1, t⟩, Subtype.ext u⟩

 refine ⟨l, ⟨continuousOn_iff_continuous_domRestrict.mpr ?_, i, by rw[u, z, zero_add]⟩, z,?_⟩
 · exact continuous_subtype_val.comp
    (StrictMono.orderIsoOfSurjective a (fun x y o => i x.prop y.prop o) surj).continuous
 intro t j
 rcases n j with l|rfl|rfl
 · rw[e l, p.rule _ l]
 · rw[z, p.base]
 rw[u,← (periodicCurve_shiftedParam k).endpoints_eq, p.base]

/-- convex combination -/
def interpolate (ℓ : unitInterval) (s t : ℝ) := (1-ℓ.val)*s+ℓ.val*t

@[simp] lemma interpolate_none (x y) : interpolate 0 x y = x := by simp [interpolate]
@[simp] lemma interpolate_all (x y) : interpolate 1 x y = y := by simp [interpolate]
@[simp] lemma interpolate_diag (ℓ x) : interpolate ℓ x x = x := by unfold interpolate; ring

@[fun_prop] lemma continuous_interpolate : Continuous fun p : (↥unitInterval×ℝ)×ℝ => interpolate p.1.1 p.1.2 p.2 := by unfold interpolate; fun_prop

lemma interpolate_soft {ℓ : unitInterval} (p : 0<ℓ.val) {x x' y y': ℝ} (a : x ≤ x') (b : y<y') :
    interpolate ℓ x y < interpolate ℓ x' y' :=
 add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ℓ.prop.2))
   (mul_lt_mul_of_pos_left b p)
lemma interpolate_strong (ℓ : unitInterval) {x x' y y': ℝ} (a : x<x') (b : y<y') :
    interpolate ℓ x y < interpolate ℓ x' y' := by
 rcases ℓ.prop.1.eq_or_lt with h|h
 · obtain rfl : ℓ = 0 := Subtype.ext h.symm
   simpa
 exact interpolate_soft h a.le b

lemma joined_refl_of_increasing_lift (p : AngleLift k f v) (a : StrictMonoOn v K) :
   Joined f (Homeomorph.refl SquareBoundary) := by
 obtain ⟨l, r, t, u⟩ := extend_increasing_lift p a
 have i : l 1 = 1 := r.add_one.trans (by rw[t, zero_add])
 have x (d : unitInterval) : IncreasingLift fun s => k+interpolate d (l s) s :=
   ⟨by have q := r.cont; unfold interpolate; fun_prop, fun _ h _ g m => by

     exact add_lt_add_right (interpolate_strong d (r.mono h g m) m) k, by rw[t, i]; simp⟩
 let g (d : unitInterval) : CircleHomeomorphism := (periodicCurve_shiftedParam k).homeomorphOfParametrizations (x d).periodicCurve_squareBoundary
 refine ⟨{
   toFun := g
   continuous_toFun := continuous_of_uncurry ((periodicCurve_shiftedParam k).push_family (m := fun d t => circleAt (k+interpolate d (l t) t))
       (fun d => (x d).periodicCurve_squareBoundary.endpoints_eq) ?_)
   source' :=?_
   target' :=?_
 }⟩
 · have q : ContinuousOn (fun p : unitInterval×ℝ => l p.2) (univ ×ˢ J) :=
        r.cont.comp continuous_snd.continuousOn (fun _ m => m.2)
   exact continuous_circleAt.comp_continuousOn (continuousOn_const.add (continuous_interpolate.comp_continuousOn
       ((continuous_fst.continuousOn.prodMk q).prodMk continuous_snd.continuousOn)))
 · ext y : 1
   obtain ⟨b, j, rfl⟩ := (periodicCurve_shiftedParam k).surj y
   unfold g
   rw [PeriodicCurve.homeomorph_apply _ (x _|>.periodicCurve_squareBoundary) j, interpolate_none, u b j]
   rfl
 · ext y : 1
   obtain ⟨b, j, rfl⟩ := (periodicCurve_shiftedParam k).surj y
   unfold g
   rw[PeriodicCurve.homeomorph_apply _ (x _|>.periodicCurve_squareBoundary) j, interpolate_all]; rfl

structure Reflection (r : CircleHomeomorphism) : Prop where
 fixed : ∃ x, r x = x
 flips : ∃ x, r x ≠ x
 invol : Involutive r

lemma not_strictMonoOn (p : Reflection f) (g : AngleLift k f v) :
     ¬StrictMonoOn v K := by
 intro m
 obtain ⟨x, h⟩ := p.flips
 obtain ⟨t, i, rfl⟩ := (periodicCurve_shiftedParam k).surj x
 have j : t ∈ K := by
   refine ⟨i.1.lt_of_ne (by rintro rfl; exact h g.base), i.2.lt_of_ne (by rintro rfl; rw [← (periodicCurve_shiftedParam k).endpoints_eq] at h; exact h g.base)⟩
 have a : v (v t) = t := injOn_shiftedParam k (g.maps (g.maps j)) j
   (by rw[←g.rule _ (g.maps j),←g.rule _ j, p.invol])
 rcases lt_trichotomy (v t) t with b|b|b
 · have z := m (g.maps j) j b; rw[a] at z; exact z.not_ge b.le
 · exact h (by rw[g.rule _ j, b])
 have z := m j (g.maps j) b
 rw[a] at z
 exact z.not_ge b.le

theorem joined_refl_or_reflection (p : Reflection r) (f : CircleHomeomorphism) :
   Joined f (Homeomorph.refl SquareBoundary) ∨ Joined (r.trans f) (Homeomorph.refl SquareBoundary) := by
 obtain ⟨y, h⟩ := p.fixed
 obtain ⟨k,-, j⟩ := exists_parameter y
 have a : r (shiftedParam k 0) = shiftedParam k 0 := by rw[shiftedParam, add_zero, j, h]
 obtain ⟨b, c, t⟩ := joined_to_fixing_basepoint (shiftedParam k 0) f
 obtain ⟨v, d, v'⟩ := exists_angleLift t
 rcases ContinuousOn.strictMonoOn_of_injOn_Ioo zero_lt_one v' d.inj with ℓ|ℓ
 · exact Or.inl (c.trans (joined_refl_of_increasing_lift d ℓ))
 obtain ⟨w, e, w'⟩ := exists_angleLift a
 have u := (ContinuousOn.strictMonoOn_of_injOn_Ioo zero_lt_one w' e.inj).resolve_left (not_strictMonoOn p e)
 have q : AngleLift k (r.trans b) (v ∘ w) :=
   ⟨by simp [e.base, d.base], fun _ i => d.maps (e.maps i), fun x i =>
      (congrArg b (e.rule x i)).trans (d.rule _ (e.maps i))⟩
 exact Or.inr ((joined_trans (Joined.refl _) c).trans (joined_refl_of_increasing_lift q
      (fun _ i _ j l => ℓ (e.maps j) (e.maps i) (u i j l))))

/-- Isotopy up to a single choice of axis flip -/
theorem either_joined (p : Reflection r) (f g : CircleHomeomorphism) :
   Joined f g ∨ Joined (r.trans f) g := by
 have e (b : CircleHomeomorphism) : Joined (b.trans g.symm) (Homeomorph.refl SquareBoundary) → Joined b g := by
    intro u
    have k : (b.trans g.symm).trans g = b := by ext : 1; simp
    rw [←k]; exact joined_trans u (Joined.refl g)
 exact (joined_refl_or_reflection p (f.trans g.symm)).imp (e f) (e (r.trans f))

end CircleHomeomorphism

end GeometricTopology

end

end

end OAI
