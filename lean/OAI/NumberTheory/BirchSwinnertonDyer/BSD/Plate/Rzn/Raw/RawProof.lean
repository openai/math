module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHBridge.MHBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlgForm

/-!
# Well-definedness of realization operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ
open scoped Topology

namespace Rzn

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W]

variable (X : Rzn V) (Y : Rzn W)

namespace Raw

private theorem cont_sum {ι : Type} (s : Finset ι) {f : ι → GalAbs ℚ → ℚ_[2]}
    (h : ∀ i ∈ s, ContinuousAt (f i) 1) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ## Unit and twist -/

private theorem form_one : IsAlgForm (1 : Submodule alg ℂ) where
  span := by
    apply top_unique
    intro x _
    rw [← mul_one x]
    exact Submodule.smul_mem _ x (Submodule.subset_span (Submodule.mem_one.mpr ⟨1,map_one _⟩))
  descends σ := by
    refine ⟨{ σ.ring with map_smul' := fun a x => map_mul σ.ring a x }, ?_⟩
    intro x hx
    obtain ⟨x,rfl⟩ := Submodule.mem_one.mp hx
    exact σ.commutes x

theorem good_unit : unit.Good where
  finite := by infer_instance
  form := form_one.comap_equiv _
  good := MHBridge.tate _
  one := rfl
  mul := by simp [unit]
  cont _ _ := continuousAt_const

theorem good_twist (m : ℤ) : (twist X m).Good where
  finite := X.finite
  form := by
    let e := LinearEquiv.smulOfNeZero ℂ (ℂ ⊗[ℚ] V) _ (zpow_ne_zero m tpi_ne_zero)
    exact X.form.comap_equiv e
  good := MHBridge.twist X.good m
  one := by simp [twist,X.one]
  mul := by
    filter_upwards [X.mul] with _ h
    simp [twist,h,mul_zpow,mul_smul]; exact smul_comm ..
  cont x e := by
    simp only [twist, LinearMap.smul_apply, map_smul]
    exact (continuous_cycl₂.continuousAt.zpow₀ m (Or.inl (cycl₂_ne_zero _))).smul (X.cont x e)

/-! ## Subquotients -/

theorem pull_gal (f : W →ₗ[ℚ] V) (hf : Injective f)
    {l} (h : X.Stable f.range l) :
    ∀ᶠ g in l, ∀ x,
      f.baseChange ℚ_[2] ((pull X f).ρ g x) = X.ρ g (f.baseChange ℚ_[2] x) := by
  filter_upwards [h.gal] with g hg x
  rw [BC.bc_range] at hg
  obtain ⟨y,hy⟩ := hg (LinearMap.mem_range_self _ x)
  change f.baseChange ℚ_[2] ((f.baseChange ℚ_[2]).leftInverse
    (X.ρ g (f.baseChange ℚ_[2] x))) = _
  rw [←hy, LinearMap.leftInverse_apply_of_inj]
  exact LinearMap.ker_eq_bot.mpr ((BC.injective_bc _).mpr hf)

theorem good_pull (f : W →ₗ[ℚ] V) (hf : Injective f) (h : X.Stable f.range) :
    (pull X f).Good where
  finite := by
    have := X.finite
    exact Module.Finite.of_injective f hf
  form := X.form.comap _ ((BC.injective_bc _).mpr hf) (by rw [←BC.bc_range]; exact h.d)
  good := MHBridge.comap X.good _ ((BC.injective_bc _).mpr hf)
    (by rw [←BC.bc_range]; exact h.mh)
  one := by
    apply LinearMap.ext
    intro x
    apply (BC.injective_bc ℚ_[2]).mpr hf
    rw [(pull_gal X f hf h).self_of_nhds, X.one]
    rfl
  mul := by
    filter_upwards [X.mul, continuousAt_snd.eventually (pull_gal X f hf h)] with z h k
    apply LinearMap.ext
    intro x
    change (f.baseChange ℚ_[2]).leftInverse (X.ρ (z.1*z.2) (f.baseChange ℚ_[2] x)) =
      (f.baseChange ℚ_[2]).leftInverse
        (X.ρ z.1 (f.baseChange ℚ_[2] ((pull X f).ρ z.2 x)))
    rw [k,h]; rfl
  cont x e := X.cont (f.baseChange ℚ_[2] x) (e ∘ₗ (f.baseChange ℚ_[2]).leftInverse)

theorem push_gal (f : V →ₗ[ℚ] W) (hf : Surjective f)
    {l} (h : X.Stable f.ker l) :
    ∀ᶠ g in l, ∀ x,
      f.baseChange ℚ_[2] (X.ρ g x) = (push X f).ρ g (f.baseChange ℚ_[2] x) := by
  filter_upwards [h.gal] with g hg x
  rw [BC.bc_ker] at hg
  let F := f.baseChange ℚ_[2]
  have hs : RightInverse (sectionOf F) F := by
    obtain ⟨s,hs⟩ := F.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr ((BC.surjective_bc _).mpr hf))
    unfold sectionOf
    exact Classical.epsilon_spec
      (by exact ⟨s,DFunLike.congr_fun hs⟩ : ∃ s : _ →ₗ[_] _, RightInverse s F)
  change F (X.ρ g x) = F (X.ρ g (sectionOf F (F x)))
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← LinearMap.mem_ker]
  apply hg
  rw [LinearMap.mem_ker]
  change F (x - sectionOf F (F x)) = 0
  rw [map_sub, hs, sub_self]

theorem good_push (f : V →ₗ[ℚ] W) (hf : Surjective f) (h : X.Stable f.ker) :
    (push X f).Good where
  finite := by
    have := X.finite
    exact Module.Finite.of_surjective f hf
  form := X.form.map _ ((BC.surjective_bc _).mpr hf) (by rw [←BC.bc_ker]; exact h.d)
  good := MHBridge.map X.good _ ((BC.surjective_bc _).mpr hf)
    (by rw [←BC.bc_ker]; exact h.mh)
  one := by
    apply LinearMap.ext
    rintro y
    obtain ⟨x,rfl⟩ := (BC.surjective_bc ℚ_[2]).mpr hf y
    rw [← (push_gal X f hf h).self_of_nhds, X.one]
    rfl
  mul := by
    filter_upwards [X.mul, continuousAt_fst.eventually (push_gal X f hf h)] with z h k
    apply LinearMap.ext
    intro x
    change f.baseChange ℚ_[2] (X.ρ (z.1 * z.2) (sectionOf _ x)) =
      (push X f).ρ z.1 (f.baseChange ℚ_[2] (X.ρ z.2 (sectionOf _ x)))
    rw [← k,h]; rfl
  cont x e := X.cont (sectionOf (f.baseChange ℚ_[2]) x) (e ∘ₗ f.baseChange ℚ_[2])

/-! ## Transport -/

theorem good_via {C P : Type} [AddCommGroup C] [Module ℂ C] [AddCommGroup P] [Module ℚ_[2] P]
    (e : ℂ ⊗[ℚ] V ≃ₗ[ℂ] C)
    (j : ℚ_[2] ⊗[ℚ] V ≃ₗ[ℚ_[2]] P)
    (D : Submodule alg C)
    (H : Hodge C)
    (ρ : GalAbs ℚ → Module.End ℚ_[2] P)
    (finite : Module.Finite ℚ V)
    (form : IsAlgForm D)
    (good : H.Good)
    (one : ρ 1 = 1)
    (mul : ∀ᶠ z : GalAbs ℚ × GalAbs ℚ in 𝓝 (1,1), ρ (z.1 * z.2) = ρ z.1 * ρ z.2)
    (cont : ∀ x, ∀ f : Module.Dual ℚ_[2] P, ContinuousAt (fun g => f (ρ g x)) 1) :
    (via e j D H ρ).Good where
  finite := finite
  form := form.comap_equiv e
  good := MHBridge.comap good _ e.injective (by
    rw [LinearMap.range_eq_top.mpr e.surjective]
    constructor <;> intros <;> trivial)
  one := by ext; simp [via,LinearEquiv.conj_apply,one]
  mul := by
    filter_upwards [mul] with z hz
    ext
    simp [via, LinearEquiv.conj_apply, hz]
  cont x f := cont (j x) (f ∘ₗ j.symm.toLinearMap)

/-! ## Sums and tensor -/

private theorem form_prod : IsAlgForm (X.D.prod Y.D) where
  span := by
    apply top_unique
    rintro ⟨x,y⟩ -
    rw [show (x,y) = (x,0)+(0,y) by simp]
    apply Submodule.add_mem
    · induction x using X.form.induction with
      | d _ hx => exact Submodule.subset_span ⟨hx,Y.D.zero_mem⟩
      | add _ _ hx hy => simpa using Submodule.add_mem _ hx hy
      | smul a _ hx => simpa using Submodule.smul_mem _ a hx
    · induction y using Y.form.induction with
      | d _ hy => exact Submodule.subset_span ⟨X.D.zero_mem,hy⟩
      | add _ _ hx hy => simpa using Submodule.add_mem _ hx hy
      | smul a _ hx => simpa using Submodule.smul_mem _ a hx
  descends σ := by
    refine ⟨{ toFun := fun x => (X.form.act σ x.1, Y.form.act σ x.2)
              map_add' := by simp
              map_smul' := by simp [map_smulₛₗ] }, ?_⟩
    intro x hx
    exact Prod.ext (X.form.act_of_mem σ hx.1) (Y.form.act_of_mem σ hx.2)

theorem good_prod : (prod X Y).Good := by
  apply good_via
  · have := X.finite; have := Y.finite; infer_instance
  · exact form_prod ..
  · exact MHBridge.prod X.good Y.good
  · ext <;> simp [X.one,Y.one]
  · filter_upwards [X.mul,Y.mul] with _ h k
    ext <;> simp [h,k]
  · intro x f
    have h := (X.cont x.1 (f ∘ₗ LinearMap.inl ..)).add (Y.cont x.2 (f ∘ₗ LinearMap.inr ..))
    convert h using 1
    ext
    simp [←map_add]

variable {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] [Finite ι] (A : ∀ i, Rzn (M i))

private theorem form_pi :
    IsAlgForm (Submodule.pi Set.univ fun i => (A i).D) where
  span := by
    classical
    let _ := Fintype.ofFinite ι
    apply top_unique
    intro x _
    rw [← Finset.univ_sum_single x]
    apply Submodule.sum_mem
    intro i _
    induction x i using (A i).form.induction with
    | d y hy =>
        apply Submodule.subset_span
        intro j _
        obtain rfl | h := eq_or_ne j i
        · simpa
        · simp [Pi.single_eq_of_ne h]
    | add _ _ hx hy =>
        rw [Pi.single_add]
        exact Submodule.add_mem _ hx hy
    | smul a _ hx =>
        rw [Pi.single_smul]
        exact Submodule.smul_mem _ a hx
  descends σ := by
    refine ⟨{ toFun := fun x i => (A i).form.act σ (x i)
              map_add' := by intros; ext; simp
              map_smul' := by intros; ext; simp [map_smulₛₗ] }, ?_⟩
    exact fun x hx => funext fun i => (A i).form.act_of_mem σ (hx i trivial)

theorem good_pi : (pi A).Good := by
  apply good_via
  · have := fun i => (A i).finite; infer_instance
  · exact form_pi A
  · exact MHBridge.pi fun i => (A i).good
  · ext; simp [one]
  · filter_upwards [eventually_all.mpr fun i => (A i).mul] with _ h
    ext; simp [h]
  · intro x f
    classical
    let _ := Fintype.ofFinite ι
    have h := fun i => (A i).cont (x i) (f ∘ₗ LinearMap.single ℚ_[2] (fun i => ℚ_[2] ⊗[ℚ] M i) i)
    have hc := cont_sum Finset.univ fun i _ => h i
    simp only [LinearMap.comp_apply, LinearMap.single_apply, ←map_sum] at hc
    convert hc with g
    exact (Finset.univ_sum_single (fun i => (A i).ρ g (x i))).symm

private theorem form_tensor : IsAlgForm (tensorD X.D Y.D) where
  span := by
    apply top_unique
    rintro z -
    induction z with
    | add _ _ hx hy => exact Submodule.add_mem _ hx hy
    | tmul x y =>
      induction x using X.form.induction with
      | add _ _ hx hy => rw [add_tmul]; exact Submodule.add_mem _ hx hy
      | smul a _ hx => rw [←smul_tmul']; exact Submodule.smul_mem _ _ hx
      | d x hx =>
        induction y using Y.form.induction with
        | add _ _ hx hy => rw [tmul_add]; exact Submodule.add_mem _ hx hy
        | smul a _ hy => rw [tmul_smul]; exact Submodule.smul_mem _ _ hy
        | d y hy =>
          apply Submodule.subset_span
          exact Submodule.subset_span ⟨x,hx,y,hy,rfl⟩
  descends σ := by
    refine ⟨map (X.form.act σ) (Y.form.act σ), ?_⟩
    intro z hz
    induction hz using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add,hx,hy]
    | smul _ _ _ hx => rw [alg_smul,hx]
    | mem _ hz =>
      obtain ⟨x,hx,y,hy,rfl⟩ := hz
      rw [map_tmul,X.form.act_of_mem σ hx,Y.form.act_of_mem σ hy]

theorem good_tensor : (tensor X Y).Good := by
  have := X.finite
  have := Y.finite
  apply good_via
  · infer_instance
  · exact form_tensor ..
  · exact MHBridge.tensor X.good Y.good
  · ext; simp [X.one,Y.one]
  · filter_upwards [X.mul,Y.mul] with _ h k
    ext; simp [h,k]
  · intro z e
    induction z with
    | add _ _ hx hy => simp only [map_add]; exact hx.add hy
    | tmul x y =>
      let b := Module.finBasis ℚ_[2] (ℚ_[2] ⊗[ℚ] V)
      have h : ContinuousAt (fun g => ∑ i,
          b.repr (X.ρ g x) i • e (b i ⊗ₜ Y.ρ g y)) 1 := by
        apply cont_sum
        intro i _
        exact (X.cont x (b.coord i)).smul (Y.cont y (e ∘ₗ TensorProduct.mk _ _ _ (b i)))
      simp only [←map_smul, ←map_sum, smul_tmul', ←sum_tmul, b.sum_repr] at h
      simp only [map_tmul]
      exact h

end Raw
end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
