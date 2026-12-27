module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.RSCore
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Topology.IsLocalHomeomorph

/-! # Surface API and constructions -/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

section
variable [Surface X] [Surface Y] [Surface Z]
  {f : X → Y} {g : Y → Z} {x : X}

lemma ÉtOn.isLocalHomeomorphOn {s : Set X} (h : ÉtOn f s) : IsLocalHomeomorphOn f s := by
  intro x hx
  obtain ⟨p,hx,rfl⟩ := h x hx
  exact ⟨p.toOpen,hx,rfl⟩

lemma ÉtAt.holAt_comp_iff (hf : ÉtAt f x) :
    HolAt (g ∘ f) x ↔ HolAt g (f x) := by
  obtain ⟨p,hx,rfl⟩ := hf
  exact holAt_comp_patch_iff p hx

lemma ÉtAt.comp_holAt_iff (hg : ÉtAt g (f x)) (hc : ContinuousAt f x) :
    HolAt (g ∘ f) x ↔ HolAt f x := by
  obtain ⟨p,hx,rfl⟩ := hg
  exact holAt_patch_comp_iff p (hc.eventually (p.source_mem_nhds hx))

lemma ÉtAt.étAt_comp_iff (hf : ÉtAt f x) : ÉtAt (g ∘ f) x ↔ ÉtAt g (f x) := by
  refine ⟨fun h ↦ ?_, (·.comp hf)⟩
  obtain ⟨p,hx,rfl⟩ := hf
  refine (h.comp_of_eq (p.symm.étAt (p.map_source hx)) (p.left_inv hx)).congr ?_

  exact (p.right_eventually (p.map_source hx)).mono fun _ he ↦ congrArg g he

lemma ÉtAt.comp_étAt_iff (hg : ÉtAt g (f x)) (hc : ContinuousAt f x) :
    ÉtAt (g ∘ f) x ↔ ÉtAt f x := by
  refine ⟨fun h ↦ ?_, hg.comp⟩
  obtain ⟨p,hx,rfl⟩ := hg
  refine ((p.symm.étAt (p.map_source hx)).comp (f:=p ∘ f) h).congr ?_
  exact (hc.eventually (p.source_mem_nhds hx)).mono fun _ hz ↦ p.left_inv hz

lemma HolAt.étAt {g : Y → X} (hf : HolAt f x) (hg : HolAt g (f x))
    (h : g ∘ f =ᶠ[𝓝 x] id) (h' : f ∘ g =ᶠ[𝓝 (f x)] id) : ÉtAt f x := by
  obtain ⟨u, hu, hu', hx⟩ := mem_nhds_iff.mp (hf.eventually.and h)
  obtain ⟨v, hv, hv', hy⟩ := mem_nhds_iff.mp (hg.eventually.and h')
  have hfu : HolOn f u := fun _ hz ↦ (hu hz).1
  have hgv : HolOn g v := fun _ hz ↦ (hv hz).1
  let p := Patch.mkMaps f g (u ∩ f ⁻¹' v) (v ∩ g ⁻¹' u)
    (hfu.continuousOn.isOpen_inter_preimage hu' hv')
    (hgv.continuousOn.isOpen_inter_preimage hv' hu')
    (hfu.mono inter_subset_left) (hgv.mono inter_subset_left)
    (fun z hz ↦ ⟨hz.2, by
      show g (f z) ∈ u
      rw [show g (f z) = z from (hu hz.1).2]; exact hz.1⟩)

    (fun z hz ↦ ⟨hz.2, by
      show f (g z) ∈ v
      rw [show f (g z) = z from (hv hz.1).2]; exact hz.1⟩)
    ⟨fun _ hz ↦ (hu hz.1).2, fun _ hz ↦ (hv hz.1).2⟩
  exact p.étAt ⟨hx,hy⟩
end

lemma étAt_complex {f : ℂ → ℂ} {z : ℂ} :
    ÉtAt f z ↔ AnalyticAt ℂ f z ∧ deriv f z ≠ 0 := by
  constructor
  · rintro ⟨p,hz,rfl⟩
    have hf := holAt_complex.mp (p.holAt hz)
    have hg := holAt_complex.mp (p.symm.holAt (p.map_source hz))
    have he := deriv_comp z hg.differentiableAt hf.differentiableAt
    refine ⟨hf, fun hz' ↦ ?_⟩
    rw [(p.left_eventually hz).deriv_eq, deriv_id, hz', mul_zero] at he
    exact one_ne_zero he
  · rintro ⟨hf,hne⟩
    exact (holAt_complex.mpr hf).étAt (holAt_complex.mpr (hf.analyticAt_localInverse hne))
      (hf.hasStrictDerivAt.eventually_left_inverse hne)
      (hf.hasStrictDerivAt.eventually_right_inverse hne)

section
variable [Surface X] {f g : X → ℂ} {x : X}

lemma HolAt.neg (hf : HolAt f x) :
    HolAt (-f) x := by
  obtain ⟨c,hx⟩ := exists_chart x
  rw [holAt_chart_symm c hx] at hf ⊢
  exact hf.neg

lemma HolAt.fun_neg (hf : HolAt f x) :
    HolAt (fun t ↦ -f t) x := hf.neg

lemma HolAt.add (hf : HolAt f x) (hg : HolAt g x) :
    HolAt (f + g) x := by
  obtain ⟨c,hx⟩ := exists_chart x
  rw [holAt_chart_symm c hx] at hf hg ⊢
  exact hf.add hg

lemma HolAt.fun_add (hf : HolAt f x) (hg : HolAt g x) :
    HolAt (fun t ↦ f t + g t) x := hf.add hg

lemma HolAt.sub (hf : HolAt f x) (hg : HolAt g x) :
    HolAt (f - g) x := by
  obtain ⟨c,hx⟩ := exists_chart x
  rw [holAt_chart_symm c hx] at hf hg ⊢
  exact hf.sub hg

lemma HolAt.fun_sub (hf : HolAt f x) (hg : HolAt g x) :
    HolAt (fun t ↦ f t - g t) x := hf.sub hg

lemma HolAt.mul (hf : HolAt f x) (hg : HolAt g x) :
    HolAt (f * g) x := by
  obtain ⟨c,hx⟩ := exists_chart x
  rw [holAt_chart_symm c hx] at hf hg ⊢
  exact hf.mul hg

lemma HolAt.fun_mul (hf : HolAt f x) (hg : HolAt g x) :
    HolAt (fun t ↦ f t * g t) x := hf.mul hg

lemma HolAt.pow (hf : HolAt f x) (n : ℕ) :
    HolAt (f ^ n) x := by
  obtain ⟨c,hx⟩ := exists_chart x
  rw [holAt_chart_symm c hx] at hf ⊢
  exact hf.pow n

lemma HolAt.fun_pow (hf : HolAt f x) (n : ℕ) :
    HolAt (fun t ↦ f t ^ n) x := hf.pow n

lemma HolAt.inv (hf : HolAt f x) (h : f x ≠ 0) :
    HolAt (f⁻¹) x := by
  obtain ⟨c,hx⟩ := exists_chart x
  rw [holAt_chart_symm c hx] at hf ⊢
  exact hf.inv (by simpa [Function.comp_apply, c.right_inv hx] using h)

lemma HolAt.fun_inv (hf : HolAt f x) (h : f x ≠ 0) :
    HolAt (fun t ↦ (f t)⁻¹) x := hf.inv h

lemma HolAt.div (hf : HolAt f x) (hg : HolAt g x) (h : g x ≠ 0) :
    HolAt (f / g) x := by
  obtain ⟨c,hx⟩ := exists_chart x
  rw [holAt_chart_symm c hx] at hf hg ⊢
  exact hf.div hg (by simpa [Function.comp_apply, c.right_inv hx] using h)

lemma HolAt.fun_div (hf : HolAt f x) (hg : HolAt g x) (h : g x ≠ 0) :
    HolAt (fun t ↦ f t / g t) x := hf.div hg h

lemma holAt_sum {ι : Type*} {g : ι → X → ℂ} {s : Finset ι} (h : ∀ i ∈ s, HolAt (g i) x) :
    HolAt (fun t ↦ ∑ i ∈ s, g i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (by simp)).fun_add (ih fun j hj ↦ h j (by simp [hj]))
end

def Patch.affine (b a : ℂ) (ha : a ≠ 0) : Patch ℂ ℂ :=
  Patch.mkMaps (fun z ↦ b + a * z) (fun z ↦ (z - b) / a) univ univ isOpen_univ isOpen_univ
    (fun _ _ ↦ holAt_const.fun_add (holAt_const.fun_mul holAt_id))
    (fun _ _ ↦ (holAt_id.fun_sub holAt_const).fun_div holAt_const ha)
    (mapsTo_univ ..) (mapsTo_univ ..)
    ⟨fun _ _ ↦ by field_simp; ring, fun _ _ ↦ by field_simp; ring⟩

namespace Patch
variable (b a : ℂ) (ha : a ≠ 0)
@[simp] lemma affine_apply (z : ℂ) : affine b a ha z = b + a * z := rfl
@[simp] lemma affine_symm_apply (z : ℂ) : (affine b a ha).symm z = (z - b) / a := rfl
@[simp] lemma affine_source : (affine b a ha).source = univ := rfl
@[simp] lemma affine_target : (affine b a ha).target = univ := rfl
end Patch

lemma exists_chart_zero [Surface X] (x : X) : ∃ c : Chart X, 0 ∈ c.source ∧ c 0 = x := by
  obtain ⟨p,hx⟩ := exists_chart x
  exact ⟨(Patch.affine (p.symm x) 1 one_ne_zero).trans p, by simp [hx], by simp [hx]⟩

lemma exists_chart_ball [Surface X] (x : X) (R : ℝ) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ c : Chart X, closedBall 0 R ⊆ c.source ∧ c 0 = x ∧ c '' closedBall 0 R ⊆ s := by
  obtain ⟨c,hz,rfl⟩ := exists_chart_zero x
  obtain ⟨δ,hδ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.source_mem_nhds hz) ((c.continuousAt hz) hs))
  let r := δ / (|R|+1)
  have hr : 0 < r := by unfold r; positivity
  let d := Patch.affine 0 (r : ℂ) (by exact_mod_cast hr.ne')
  have hd : MapsTo d (closedBall 0 R) (closedBall 0 δ) := by
    intro z hz
    have hz' := mem_closedBall_zero_iff.mp hz
    simp only [mem_closedBall_zero_iff,d,Patch.affine_apply,zero_add,norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    calc r * ‖z‖ ≤ r * (|R|+1) := by gcongr; linarith [le_abs_self R]
         _ = δ := div_mul_cancel₀ _ (by positivity)
  exact ⟨d.trans c, fun _ hz ↦ ⟨trivial,(h (hd hz)).1⟩, by simp [d],
    image_subset_iff.mpr fun _ hz ↦ (h (hd hz)).2⟩

namespace Surface
variable [Surface Y] {f : X → Y}

@[instance_reducible] def pull (hf : IsLocalHomeomorph f) : Surface X where
  atlas := {p | ÉtOn (f ∘ p) p.source}
  cover x := by
    obtain ⟨e, hx, rfl⟩ := hf x
    obtain ⟨c, hc⟩ := exists_chart (e x)
    refine ⟨c.toOpen.trans e.symm, ?_, hx, hc⟩
    intro z hz
    refine (c.étAt hz.1).congr ?_
    filter_upwards [(c.continuousAt hz.1).eventually (e.open_target.mem_nhds hz.2)] with w hw
      using (e.right_inv hw).symm
  compat := by
    intro c hc d hd z hz ht
    have hb : ContinuousAt (d.symm ∘ c) z :=
      (d.continuousAt_symm ht).comp (c.continuousAt hz)
    refine holAt_complex.mp (((hd _ (d.map_target ht)).comp_holAt_iff (f:=d.symm ∘ c) hb).mp
      ((hc _ hz).holAt.congr ?_))
    filter_upwards [(c.continuousAt hz).eventually (d.open_target.mem_nhds ht)] with w hw
      using congrArg f (d.right_inv hw).symm

lemma ét_pull (hf : IsLocalHomeomorph f) (x : X) :
    letI := pull hf; ÉtAt f x := by
  let := pull hf
  obtain ⟨c,hc,hx⟩ := Surface.cover x
  rw [← c.right_inv hx]
  exact (((Surface.patch hc).étAt (c.map_target hx)).étAt_comp_iff).mp (hc _ (c.map_target hx))
end Surface


theorem Surface.locallyCompact (X : Type) [TopologicalSpace X] [Surface X] :
    LocallyCompactSpace X := by
  constructor
  intro x s hs
  obtain ⟨c,hz,rfl⟩ := exists_chart_zero x
  obtain ⟨u, hu, h, hu'⟩ := LocallyCompactSpace.local_compact_nhds (0 : ℂ)
    (c.source ∩ c ⁻¹' s) (inter_mem (c.source_mem_nhds hz) ((c.continuousAt hz) hs))
  exact ⟨_, c.image_mem_nhds hz hu, image_subset_iff.mpr (h.trans inter_subset_right),
    hu'.image_of_continuousOn (c.continuousOn.mono (h.trans inter_subset_left))⟩


namespace Surface
variable [Surface X] {f : X → Y}

/-- Descent along a quotient local homeomorphism whose fibers are identified holomorphically. -/
structure Descends (f : X → Y) : Prop where
  loc : IsLocalHomeomorph f
  surj : Function.Surjective f
  fiber : ∀ {x x'}, f x = f x' → ∃ g : X → X,
    HolAt g x ∧ g x = x' ∧ f ∘ g =ᶠ[𝓝 x] f

namespace Descends
variable (hf : Descends f)

include hf in
lemma hol_lift {a b : ℂ → X} {z : ℂ} (ha : HolAt a z) (hb : ContinuousAt b z)
    (he : f ∘ a =ᶠ[𝓝 z] f ∘ b) : HolAt b z := by
  obtain ⟨g,hg,hz,h⟩ := hf.fiber he.eq_of_nhds
  obtain ⟨e,hb',rfl⟩ := hf.loc (b z)
  refine (hg.comp ha).congr ?_
  have hmem : g (a z) ∈ e.source := hz.symm ▸ hb'
  filter_upwards [hb.eventually (e.open_source.mem_nhds hb'),
    (hg.comp ha).continuousAt.eventually (e.open_source.mem_nhds hmem),
    ha.continuousAt.eventually h, he] with w h₁ h₂ h₃ h₄ using
      e.injOn h₂ h₁ (h₃.trans h₄)

include hf in
@[instance_reducible] def push : Surface Y where
  atlas := {p | ∀ z ∈ p.source, ∃ a : ℂ → X, ÉtAt a z ∧ f ∘ a =ᶠ[𝓝 z] p}
  cover y := by
    obtain ⟨x,rfl⟩ := hf.surj y
    obtain ⟨e,hx,rfl⟩ := hf.loc x
    obtain ⟨c,hc⟩ := exists_chart x
    refine ⟨c.toOpen.trans e, fun z hz ↦ ⟨c,c.étAt hz.1,.rfl⟩, e.map_source hx, ?_⟩
    show e.symm (e x) ∈ c.target
    rwa [e.left_inv hx]
  compat := by
    intro c hc d hd z hz ht
    obtain ⟨a,ha,ha'⟩ := hc z hz
    obtain ⟨b,hb,hb'⟩ := hd _ (d.map_target ht)
    have h : ContinuousAt (d.symm ∘ c) z :=
      (d.continuousAt_symm ht).comp (c.continuousAt hz)
    rw [← holAt_complex, ← hb.comp_holAt_iff (f:=d.symm ∘ c) h]
    refine hf.hol_lift ha.holAt (hb.continuousAt.comp (f:=d.symm ∘ c) h) (ha'.trans ?_)
    filter_upwards [(c.continuousAt hz).eventually (d.open_target.mem_nhds ht),
      h.eventually hb'] with w hw he using ((d.right_inv hw).symm.trans he.symm)

lemma ét_push (x : X) : letI := hf.push; ÉtAt f x := by
  obtain ⟨e,hx,rfl⟩ := hf.loc x
  let := hf.push
  obtain ⟨c,hz,rfl⟩ := exists_chart_zero x
  have hc : c.toOpen.trans e ∈ Surface.atlas := fun w hw ↦ ⟨c,c.étAt hw.1,.rfl⟩
  exact (c.étAt hz).étAt_comp_iff.mp ((Surface.patch hc).étAt ⟨hz,hx⟩)

end Descends
end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
