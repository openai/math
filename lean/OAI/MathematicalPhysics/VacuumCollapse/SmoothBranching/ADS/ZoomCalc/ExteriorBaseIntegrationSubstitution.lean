module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# One-dimensional integral substitution in K

For interval substitution we don't require monotonicity of
the change of variable. The volume substitution corollary is
for the increasing case.

Based on FTC: both liftability and the K derivative are used.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

variable [Zoom]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B]

/-- Chain rule with scalar intermediate variable. No arc or
liftability assumptions. -/
theorem HasDifZ.comp_k [PriceGroup B] [PriceSMul K B] [PriceFinite B]
    {X : Type} [Add X] [SMul K X] {g : X → K} {f : K → B}
    {x v : X} {c : K} {d : B}
    (hf : HasDifZ f (g x) 1 d) (hg : HasDifZ g x v c) :
    HasDifZ (fun y => f (g y)) x v (c • d) := by
  have lim := hg.limZ_value.sub (.const (g x))
  rw [sub_self] at lim
  have h := hg.limZ.smul (hf.limZ_slopeZ.comp lim.tendsto)
  refine hasDifZ_iff_limZ.mpr (h.congr (.of_forall fun t => ?_))
  beta_reduce
  rw [smul_assoc]
  by_cases e : g (x + t • v) = g x
  · rw [e, sub_self, sub_self, zero_smul]
  · have hne := sub_ne_zero.mpr e
    rw [slopeZ_of_ne _ _ _ hne, smul_inv_smul₀ hne,
      smul_eq_mul, mul_one, add_sub_cancel]

variable [Arcs B] [Cart B] {S : Type}
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable [IntegrationTheory]

theorem boxZ_subst {a b : K} {f : K → B} {g g' : K → K}
    (hf : Lifts f) (hg : LiftsOn g (Set.uIcc a b))
    (hg' : LiftsOn g' (Set.uIcc a b))
    (h : ∀ x ∈ Set.uIoo a b, HasDifZ g x 1 (g' x)) :
    ∫ᶻ x in a..b, g' x • f (g x) = integralZ (boxZ (g a) (g b)) f := by
  let F := fun x => integralZ (boxZ (g a) x) f
  have hl : LiftsOn (fun x => F (g x)) (Set.uIcc a b) :=
    liftsOn_boxZ (f := fun _ => f) (.const _) hg
      (hf.comp (LiftsOn.id.snd) (Set.mapsTo_univ ..))
  have hd (y) : HasDifZ F y 1 (f y) :=
    hasDifZ_primitive hf (Set.subset_univ _) .univ
  rw [integralZ_eq_sub hl (hg'.smul (hf.comp hg (Set.mapsTo_univ ..)))
    (fun x hx => (hd _).comp_k (h x hx))]
  exact sub_eq_of_eq_add' (boxZ_add_k (hf.mono (Set.subset_univ _))).symm

theorem volumeZ_subst {f : K → B} {g g' : K → K}
    (hf : IntegrableZ f volumeZ)
    (hm : StrictMono g) (hs : Function.Surjective g)
    (hg : Lifts g) (hg' : Lifts g')
    (h : ∀ x, HasDifZ g x 1 (g' x)) :
    ∫ᶻ x, g' x • f (g x) = integralZ volumeZ f := by
  obtain ⟨hl,p,hp⟩ := integrableZ_volumeZ.mp hf
  obtain ⟨a,ha⟩ := hs (-mon (p-1))
  obtain ⟨b,hb⟩ := hs (mon (p-1))
  have hab : g a ≤ g b := by
    rw [ha, hb]; exact neg_le_self (mon_pos _).le
  have hab' := hm.le_iff_le.mp hab
  have left : Lifts (fun x => g' x • f (g x)) :=
    hg'.smul (hl.comp hg (Set.mapsTo_univ ..))
  have bound (x) (hx : f x ≠ 0) : g a ≤ x ∧ x ≤ g b := by
    rw [ha,hb]
    exact abs_le.mp (((hp x hx).high (sub_lt_self p one_pos)).abs_lt_mon.le)
  rw [volumeZ_eq_boxZ left (a := a) (b := b) (fun _ => hab'),
      volumeZ_eq_boxZ hl (a := g a) (b := g b) (fun _ => hab)]
  · exact boxZ_subst hl (hg.mono (Set.subset_univ _)) (hg'.mono (Set.subset_univ _))
      (fun x _ => h x)
  · rwa [boxZ_set_k, Set.uIcc_of_le hab]
  · rw [boxZ_set_k, Set.uIcc_of_le hab']
    intro x hx
    exact ⟨hm.le_iff_le.mp (bound _ (right_ne_zero_of_smul hx)).1,
      hm.le_iff_le.mp (bound _ (right_ne_zero_of_smul hx)).2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
