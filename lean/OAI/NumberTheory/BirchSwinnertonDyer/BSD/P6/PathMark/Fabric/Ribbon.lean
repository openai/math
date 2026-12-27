module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Polish
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Pull

/-!
# Polishing and bundles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X : QP ℚ} {F G H : Fabric X} {x : X.space.All}
variable {ι : Type} [Fintype ι] {s : ι → F.Raw}
variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem Reads.combo {t : F.Raw → W} (h : F.Reads x t)
    (hs : ∀ i, F.Valid (s i) x)
    {v : F.Raw} {a : ι → X.space.All → ℂ} (ha : ∀ i, AlgAt (a i) x)
    (e : ∀ᶠ y in 𝓝 x, ∑ i, a i y • s i y = v y) :
    t v = ∑ i, a i x • t (s i) := by
  have hv i (_ : i ∈ Finset.univ) := F.smul (ha i) (hs i)
  rw [← h.cong (F.sum hv) (by simpa using e), h.sum hv]
  exact Finset.sum_congr rfl fun i _ ↦ h.smul (ha i) (hs i)

theorem GeneratesAt.shine_span (h : F.GeneratesAt s x) :
    Submodule.span ℂ (Set.range fun i ↦ F.shine (s i) x) = ⊤ := by
  apply Fabric.shine_span
  intro v hv
  obtain ⟨a,ha,e⟩ := h.spans hv
  have he : F.shine v x = ∑ i, a i x • F.shine (s i) x :=
    (F.prism x).reads.combo h.valid ha e
  rw [he]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

theorem FrameAt.unique (h : F.FrameAt s x) {a b : ι → X.space.All → ℂ}
    (ha : ∀ i, AlgAt (a i) x) (hb : ∀ i, AlgAt (b i) x)
    (e : ∀ᶠ y in 𝓝 x, ∑ i, a i y • s i y = ∑ i, b i y • s i y) :
    ∀ i, ∀ᶠ y in 𝓝 x, a i y = b i y := by
  simpa only [Pi.sub_apply,sub_eq_zero] using h.independent (a-b)
    (fun i ↦ (ha i).sub (hb i)) (by
      simpa only [Pi.sub_apply,sub_smul,Finset.sum_sub_distrib,sub_eq_zero])

theorem FrameAt.dual [DecidableEq ι] (h : F.FrameAt s x) (i : ι) :
    ∃ f : F.polish.fiber x →ₗ[ℂ] ℂ, ∀ j,
      f (F.shine (s j) x) = if i = j then 1 else 0 := by
  classical
  choose a ha e using fun (v : F.Raw) (hv : F.Valid v x) ↦ h.spans hv
  let t (v : F.Raw) := if hv : F.Valid v x then a v hv i x else 0
  have te {v} (hv : F.Valid v x) (b : ι → X.space.All → ℂ) (hb : ∀ j, AlgAt (b j) x)
      (he : ∀ᶠ y in 𝓝 x, ∑ j, b j y • s j y = v y) : t v = b i x :=
    (_root_.dite_eq_left hv).trans (h.unique (ha v hv) hb
      (((e v hv).and he).mono fun _ k ↦ k.1.trans k.2.symm) i).self_of_nhds
  have rt : F.Reads x t := by
    constructor
    · intro v w hv r
      exact (_root_.dite_eq_left hv).trans (te (F.cong hv r) _ (ha v hv)
        (((e v hv).and r).mono fun _ k ↦ k.1.trans k.2)).symm
    · intro v w hv hw
      rw [show t v = _ from _root_.dite_eq_left hv, show t w = _ from _root_.dite_eq_left hw]
      refine te (F.add hv hw) (a v hv + a w hw) (fun j ↦ (ha v hv j).add (ha w hw j)) ?_
      filter_upwards [e v hv,e w hw] with y h k
      simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib,h,k]
    · intro r v hr hv
      rw [show t v = _ from _root_.dite_eq_left hv]
      refine te (F.smul hr hv) (fun j ↦ r * a v hv j) (fun j ↦ hr.mul (ha v hv j)) ?_
      filter_upwards [e v hv] with y h
      simp only [Pi.mul_apply,mul_smul,←Finset.smul_sum,h,Pi.smul_apply']
  refine ⟨specialize rt, fun j ↦ ?_⟩
  let b (k : ι) : X.space.All → ℂ := if k = j then 1 else 0
  have hb k : AlgAt (b k) x := by unfold b; split; exact .one; exact .zero
  rw [specialize_shine rt (h.valid j),te (h.valid j) b hb]
  · simp [b,ite_apply]
  · exact .of_forall fun _ ↦ by simp [b,ite_apply,ite_smul]

theorem GeneratesAt.polish (h : F.GeneratesAt s x) :
    F.polish.GeneratesAt (fun i ↦ F.shine (s i)) x :=
  .reflect F.clean_glean.1 (fun i ↦ F.valid_shine (h.valid i))
    (h.congr fun i ↦ (F.event (h.valid i)).mono fun _ k ↦ (F.glean_shine k).symm)

theorem FrameAt.polish (h : F.FrameAt s x) :
    F.polish.RibbonAt (fun i ↦ F.shine (s i)) x := by
  classical
  refine ⟨h.toGeneratesAt.polish,Fintype.linearIndependent_iff.mpr ?_,
    h.toGeneratesAt.shine_span⟩
  intro a ha i
  obtain ⟨f,hf⟩ := h.dual i
  simpa [hf] using congrArg f ha

theorem Pack.ribbon (h : F.Pack) : F.polish.Ribbon := by
  intro x
  obtain ⟨_,_,s,hs⟩ := h x
  exact ⟨_,_,_,hs.mono fun _ k ↦ k.polish⟩

theorem RibbonAt.bijective {t : ι → G.Raw} (hs : F.RibbonAt s x)
    (ht : G.RibbonAt t x) (f : F.fiber x →ₗ[ℂ] G.fiber x)
    (h : ∀ i, f (s i x) = t i x) : Function.Bijective f := by
  let e := hs.basis.equiv ht.basis (Equiv.refl _)
  have he : f = e.toLinearMap := hs.basis.ext fun i ↦ by
    change _ = (hs.basis.equiv _ _) (hs.basis i)
    rw [Module.Basis.equiv_apply]
    simpa using h i
  rw [he]
  exact e.bijective

theorem Ribbon.glean (r : F.Ribbon) (x) : Function.Bijective (F.glean.atPt x) := by
  obtain ⟨_,_,s,hs⟩ := r x
  have h := RibbonAt.frame hs
  exact h.polish.bijective hs.self_of_nhds _ (fun i ↦ F.glean_shine (h.valid i))

theorem FrameAt.ribbon (h : F.FrameAt s x) (r : F.Ribbon) :
    F.RibbonAt s x := by
  let e := LinearEquiv.ofBijective _ (r.glean x)
  refine ribbonBasis h.toGeneratesAt (h.polish.basis.map e) (fun i ↦ ?_)
  rw [Module.Basis.map_apply, RibbonAt.basis_apply]
  exact F.glean_shine (h.valid i)

variable {f : F ⟶ G}

theorem Clean.bijective (k : Clean f) (h : F.Ribbon) (l : G.Ribbon) (x) :
    Function.Bijective (f.atPt x) := by
  obtain ⟨_,_,s,hs⟩ := h x
  exact hs.self_of_nhds.bijective (((RibbonAt.frame hs).map k).ribbon l) _ (fun _ ↦ rfl)

theorem Thick.iso (h : Thick f) (k : ∀ x, Function.Bijective (f.atPt x)) : IsIso f := by
  let e x := LinearEquiv.ofBijective _ (k x)
  let g : G ⟶ F := ⟨fun x ↦ (e x).symm.toLinearMap, by
    intro w x hw
    obtain ⟨v,hv,r⟩ := h hw
    refine F.cong hv ?_
    filter_upwards [r] with y hy
    rw [←hy]
    exact ((e y).symm_apply_apply _).symm⟩
  exact ⟨g,hom_ext (fun x _ ↦ (e x).symm_apply_apply _),
    hom_ext (fun x _ ↦ (e x).apply_symm_apply _)⟩

theorem Clean.iso (k : Clean f) (h : F.Ribbon) (l : G.Ribbon) : IsIso f :=
  k.2.iso (k.bijective h l)

theorem Ribbon.glean_iso (h : F.Ribbon) : IsIso F.glean :=
  F.clean_glean.2.iso h.glean

theorem Ribbon.span (h : F.Ribbon) (M : Submodule ℂ (F.fiber x))
    (k : ∀ v, F.Valid v x → v x ∈ M) : M = ⊤ := by
  obtain ⟨_,_,s,hs⟩ := h x
  refine eq_top_iff.mpr ?_
  rw [← hs.self_of_nhds.span]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact k _ (hs.self_of_nhds.valid i))

theorem Ribbon.ext (h : F.Ribbon) {f g : F ⟶ G}
    (k : ∀ x v, F.Valid v x → f.act v x = g.act v x) : f = g := by
  refine hom_ext fun x v ↦ ?_
  change v ∈ LinearMap.eqLocus (f.atPt x) (g.atPt x)
  rw [h.span (LinearMap.eqLocus (f.atPt x) (g.atPt x)) (fun _ hv ↦ k _ _ hv)]
  exact Submodule.mem_top

theorem Ribbon.cancel (h : F.Ribbon) {f g : F ⟶ G} {t : G ⟶ H}
    (k : Thin t) (e : f ≫ t = g ≫ t) : f = g :=
  h.ext fun _ v hv ↦
    (k.ext t (f.valid hv) (g.valid hv) (.of_forall fun y ↦ by
      rw [←comp_act,e,comp_act])).self_of_nhds

theorem Ribbon.null (h : F.Ribbon) : F.Null ↔ ∀ x, Subsingleton (F.fiber x) := by
  constructor
  · intro k x
    have e : (⊥ : Submodule ℂ (F.fiber x)) = ⊤ :=
      h.span _ (fun _ hv ↦ by rw [k hv]; exact Submodule.zero_mem _)
    exact ⟨fun v w ↦ sub_eq_zero.mp (show v-w ∈ (⊥ : Submodule ℂ (F.fiber x)) by rw [e]; trivial)⟩
  · exact fun k x _ _ ↦ (k x).elim _ _

/-- Lift map from a true bundle to specialization fibers. -/
def rise (h : F.Ribbon) (f : F ⟶ G) : F ⟶ G.polish :=
  have := h.glean_iso
  inv F.glean ≫ f.polish

@[reassoc] theorem rise_glean (h : F.Ribbon) (f : F ⟶ G) :
    rise h f ≫ G.glean = f := by
  have := h.glean_iso
  rw [rise,Category.assoc,polish_glean,IsIso.inv_hom_id_assoc]

theorem rise_iso (h : F.Ribbon) (k : Clean f) : IsIso (rise h f) := by
  have := h.glean_iso
  have := k.polish.iso h.pack.ribbon ((k.pack.mp h.pack).ribbon)
  unfold rise
  infer_instance

universe u v
variable {C : Type u} [Category.{v} C] {S T : C ⥤ Fabric X}

def rising (h : ∀ A, (S.obj A).Ribbon) (η : S ⟶ T) : S ⟶ T ⋙ polishing X where
  app A := rise (h A) (η.app A)
  naturality A B k := by
    apply (h A).cancel (T.obj B).clean_glean.1
    change (S.map k ≫ rise _ _) ≫ _ = (rise _ _ ≫ (T.map k).polish) ≫ _
    rw [Category.assoc,Category.assoc,rise_glean,η.naturality,polish_glean,rise_glean_assoc]

def risingIso (h : ∀ A, (S.obj A).Ribbon) (η : S ⟶ T)
    (k : ∀ A, Clean (η.app A)) : S ≅ T ⋙ polishing X :=
  have : ∀ A, IsIso ((rising h η).app A) := fun A ↦ rise_iso (h A) (k A)
  have := NatIso.isIso_of_isIso_app (rising h η)
  asIso (rising h η)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
