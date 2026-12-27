module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ArtinSpace

/-!
# Moving punctures
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function _root_.Topology Topology Set Filter

namespace BSD.Plate

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
  {p : X → B}

lemma IsBundle.localSections (hp : IsBundle p) (b : B) :
    ∃ (s : Set B) (hb : b ∈ s), IsOpen s ∧
      ∃ w : ∀ c : s, (p ⁻¹' {b}) ≃ (p ⁻¹' {c.1}),
      (∀ x, w ⟨b,hb⟩ x = x) ∧
      ∀ x, Continuous (fun c => (w c x).1) := by
  obtain ⟨s,hb,hs,e,h,he⟩ := hp.exists_trivialization b
  have hx (c : s) (x) : p (e.symm (c,x)) = c := by rw [← h,e.apply_symm_apply]
  let w (c : s) (x) : p ⁻¹' {c.1} := ⟨_,hx c x⟩
  have hw (c : s) : Bijective (w c) := by
    constructor
    · intro x y eq
      have eq' := congrArg Subtype.val eq
      have : e.symm (c,x) = e.symm (c,y) := Subtype.ext eq'
      exact (Prod.mk.inj (e.symm.injective this)).2
    · rintro ⟨x,hx⟩
      change p x = c at hx
      let z : p ⁻¹' s := ⟨x,show p x ∈ s from hx.symm ▸ c.2⟩
      have eq := e.symm_apply_apply z
      have hz : (e z).1 = c := Subtype.ext ((h z).trans hx)
      have ez : e z = (c, (e z).2) := Prod.ext hz rfl
      rw [ez] at eq
      have := congrArg Subtype.val eq
      exact ⟨_,Subtype.ext this⟩
  refine ⟨s,hb,hs,fun c => .ofBijective _ (hw c), fun x => ?_, fun x =>
    continuous_subtype_val.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have := he _ (hx ⟨b,hb⟩ x)
  rw [e.apply_symm_apply] at this
  exact Subtype.ext this.symm

namespace Retro.Moving

variable {I : Type} [Finite I]

private lemma interpolate (x y : I → B → ℝ) (hx : ∀ i, Continuous (x i))
    (hy : ∀ i, Continuous (y i)) (hinj : ∀ b, Injective (fun i => x i b)) :
    ∃ f : B × ℝ → ℝ, Continuous f ∧ ∀ i b, f (b,x i b) = y i b := by
  classical
  let := Fintype.ofFinite I
  refine ⟨fun p => ∑ i, y i p.1 * ∏ j ∈ Finset.univ.erase i,
    (p.2 - x j p.1) / (x i p.1 - x j p.1), ?_, fun i b => ?_⟩
  · refine continuous_finsetSum _ (fun i _ => .mul ((hy i).comp continuous_fst)
      (continuous_finsetProd _ fun j hj => ?_))
    exact Continuous.div (by fun_prop) (by fun_prop)
      (fun p => sub_ne_zero.mpr ((hinj p.1).ne (Ne.symm (Finset.mem_erase.mp hj).1)))
  · dsimp only
    rw [Finset.sum_eq_single i]
    · rw [Finset.prod_eq_one,mul_one]
      exact fun j hj => div_self (sub_ne_zero.mpr ((hinj b).ne (Ne.symm (Finset.mem_erase.mp hj).1)))
    · intro j _ h
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ i⟩),
        mul_zero]
      simp
    · simp

private lemma shear (z : I → B → ℝ × ℝ) (hz : ∀ i, Continuous (z i))
    (hinj : ∀ b, Injective (fun i => (z i b).1))
    (a : I → ℝ) :
    ∃ e : B × (ℝ × ℝ) ≃ₜ B × (ℝ × ℝ),
      (∀ p, (e p).1 = p.1) ∧ ∀ i b, e (b,z i b) = (b, a i, (z i b).1) := by
  obtain ⟨f,hf,h⟩ := interpolate _ (fun i b => a i - (z i b).2)
    (fun i => (hz i).fst) (fun i => continuous_const.sub (hz i).snd) hinj
  refine ⟨{ toFun := fun p => (p.1, p.2.2 + f (p.1,p.2.1), p.2.1)
            invFun := fun p => (p.1, p.2.2, p.2.1 - f (p.1,p.2.2))
            left_inv := fun _ => Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right ..))
            right_inv := fun _ => Prod.ext rfl (Prod.ext (sub_add_cancel ..) rfl) },
          fun _ => rfl, fun i b => Prod.ext rfl (Prod.ext ?_ rfl)⟩
  change (z i b).2 + f (b,(z i b).1) = _
  rw [h,add_sub_cancel]

private lemma straighten (z : I → B → ℂ) (hz : ∀ i, Continuous (z i))
    (j : ℂ ≃ₜ ℝ × ℝ) (hinj : ∀ b, Injective (fun i => (j (z i b)).1))
    (b₀ : B) :
    ∃ (e : B × ℂ ≃ₜ B × (ℝ × ℝ)) (w : I → ℝ × ℝ),
      (∀ p, (e p).1 = p.1) ∧ ∀ i b, e (b,z i b) = (b,w i) := by
  let a i := (j (z i b₀)).1
  obtain ⟨e,he,h⟩ := shear _ (fun i => j.continuous.comp (hz i)) hinj a
  obtain ⟨e',he',h'⟩ := shear (fun i b => (a i,(j (z i b)).1))
    (fun i => continuous_const.prodMk (j.continuous.comp (hz i)).fst) (fun _ => hinj b₀) a
  refine ⟨((Homeomorph.refl _).prodCongr j).trans (e.trans e'), fun i => (a i,a i),
    fun p => (he' _).trans (he _), fun i b => ?_⟩
  exact (congrArg e' (h i b)).trans (h' i b)

-- Same plane-coordinate trick as the punctured-plane construction in `Plane.lean`.
private lemma chart (z : I → ℂ) (hz : Injective z) :
    ∃ j : ℂ ≃ₜ ℝ × ℝ, Injective (fun i => (j (z i)).1) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  let x i := (e (z i)).1
  let y i := (e (z i)).2
  obtain ⟨m,hm⟩ := (Set.finite_range (fun p : I × I =>
    (x p.2 - x p.1) / (y p.1 - y p.2))).exists_notMem
  let s : ℝ × ℝ ≃ₜ ℝ × ℝ := {
    toFun := fun p => (p.1 + m*p.2, p.2)
    invFun := fun p => (p.1 - m*p.2, p.2)
    left_inv := fun _ => Prod.ext (add_sub_cancel_right ..) rfl
    right_inv := fun _ => Prod.ext (sub_add_cancel ..) rfl }
  refine ⟨e.trans s, fun i k h => ?_⟩
  change x i + m * y i = x k + m * y k at h
  by_cases hy : y i = y k
  · rw [hy] at h; exact hz (e.injective (Prod.ext (add_right_cancel h) hy))
  · have hh : (x k - x i) / (y i - y k) = m := by
      rw [div_eq_iff (sub_ne_zero.mpr hy)]; linarith
    exact (hm ⟨(i,k),hh⟩).elim

private lemma eventually_separated (z : I → B → ℝ) (hz : ∀ i, Continuous (z i)) (b : B)
    (h : Injective (fun i => z i b)) :
    ∀ᶠ c in 𝓝 b, Injective (fun i => z i c) := by
  have (i j : I) : ∀ᶠ c in 𝓝 b, z i c = z j c → i = j := by
    by_cases e : i = j
    · exact Eventually.of_forall (fun _ _ => e)
    filter_upwards [(isOpen_ne_fun (hz i) (hz j)).mem_nhds (h.ne e)]
      with c hc eq using (hc eq).elim
  exact (eventually_all.mpr (fun i => eventually_all.mpr (this i))).mono (fun _ he _ _ => he _ _)

/-- Complement of the moving punctures. -/
def domain (p : X → B) (z : X → ℂ) : Set (B × ℂ) :=
  {q | ¬ ∃ x, p x = q.1 ∧ z x = q.2}

def proj (p : X → B) (z : X → ℂ) : domain p z → B := fun q => q.1.1

variable {z : X → ℂ}

omit [TopologicalSpace X] in
private lemma local_product (s : Set B)
    (e : s × ℂ ≃ₜ s × (ℝ × ℝ)) (t : Set (ℝ × ℝ))
    (he : ∀ q, (e q).1 = q.1)
    (ht : ∀ b : s, ∀ u, (e (b,u)).2 ∈ t ↔ (b.1,u) ∈ domain p z) :
    IsProduct (s.restrictPreimage (proj p z)) := by
  let D := (proj p z) ⁻¹' s
  let i (x : D) := ((⟨x.1.1.1,x.2⟩ : s), x.1.1.2)
  have hi : IsEmbedding i := .of_comp
    (continuous_subtype_val.subtype_val.fst.subtype_mk _ |>.prodMk
      continuous_subtype_val.subtype_val.snd)
    (continuous_fst.subtype_val.prodMk continuous_snd)
    (IsEmbedding.subtypeVal.comp .subtypeVal)
  have h := e.isEmbedding.comp hi
  have r : range (e ∘ i) = univ ×ˢ t := by
    apply Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨trivial,(ht (i x).1 _).mpr x.1.2⟩
    · intro y hy
      obtain ⟨⟨b,u⟩,rfl⟩ := e.surjective y
      exact ⟨⟨⟨_,(ht b u).mp hy.2⟩,b.2⟩,rfl⟩
  exact ⟨t,_, h.toHomeomorph.trans ((.setCongr r : _ ≃ₜ _).trans
    ((Homeomorph.Set.prod _ _).trans ((Homeomorph.Set.univ _).prodCongr (.refl _)))),
    fun x => he (i x)⟩

lemma bundle (hp : IsFiniteCover p) (hz : Continuous z)
    (hinj : ∀ x y, p x = p y → z x = z y → x = y) : IsBundle (proj p z) := by
  refine ⟨continuous_subtype_val.fst, fun b => ?_⟩
  have := (hp.finite b).to_subtype
  obtain ⟨s,hb,hs,w,-,hw⟩ := hp.isBundle.localSections b
  let v i (c : s) := z (w c i)
  have hv (i) : Continuous (v i) := hz.comp (hw i)
  let a : s := ⟨b,hb⟩
  have hh : Injective (fun i => v i a) := fun i k h =>
    (w a).injective (Subtype.ext (hinj _ _ (Eq.trans (w a i).2 (Eq.symm (w a k).2)) h))
  obtain ⟨j,hj⟩ := chart _ hh
  have ev := eventually_separated _ (fun i => (j.continuous.comp (hv i)).fst) a hj
  rw [nhds_subtype_eq_comap,Filter.Eventually,mem_comap] at ev
  obtain ⟨t,ht,h⟩ := ev
  have hr := inter_mem (hs.mem_nhds hb) ht
  let k : ↥(s ∩ t) → s := Set.inclusion inter_subset_left
  obtain ⟨e,u,he,hu⟩ := straighten (fun i => v i ∘ k)
    (fun i => (hv i).comp (continuous_inclusion _)) j
    (fun c => @h (k c) c.2.2) ⟨b,mem_of_mem_nhds hr⟩
  refine ⟨_,hr,local_product _ e (range u)ᶜ he (fun c y => not_congr ⟨?_,?_⟩)⟩
  · rintro ⟨i,hi⟩
    have eq : v i (k c) = y :=
      (Prod.mk.inj (e.injective ((hu i c).trans
        (Prod.ext (he (c,y)).symm hi)))).2
    exact ⟨_,(w (k c) i).2,eq⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := (w (k c)).surjective ⟨x,hx⟩
    have eq : v i (k c) = z x := congrArg z (congrArg Subtype.val hi)
    rw [← eq]
    exact ⟨i, congrArg Prod.snd (hu i c).symm⟩

lemma fibers (hp : IsFiniteCover p) (z : X → ℂ) (b : B) :
    PlaneLike (proj p z ⁻¹' {b}) := by
  let D := proj p z ⁻¹' {b}
  let f (x : D) := x.1.1.2
  have eq : (Prod.mk b) ∘ f = Subtype.val ∘ Subtype.val :=
    funext fun x => Prod.ext (Eq.symm x.2) rfl
  have hf : IsEmbedding f := .of_comp continuous_subtype_val.subtype_val.snd
    (continuous_const.prodMk continuous_id) (eq.symm ▸ IsEmbedding.subtypeVal.comp .subtypeVal)
  apply PlaneLike.of_isEmbedding hf
  refine ((hp.finite b).image z).subset fun y hy => ?_
  by_contra hn
  exact hy ⟨⟨⟨(b,y),hn⟩,rfl⟩,rfl⟩

lemma artin (hb : ArtinSpace B)
    (hp : IsFiniteCover p) (hz : Continuous z)
    (hinj : ∀ x y, p x = p y → z x = z y → x = y) :
    ArtinSpace (domain p z) :=
  .plane _ (bundle hp hz hinj) (fibers hp z) hb

end Retro.Moving
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
