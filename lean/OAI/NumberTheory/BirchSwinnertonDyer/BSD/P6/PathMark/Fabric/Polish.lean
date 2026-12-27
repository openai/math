module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Exact

/-!
# Polishing

Universal fibers via specialization of the valid germ module.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X : QP ℚ} {F G H : Fabric X} {x : X.space.All}
variable {W : Type} [AddCommGroup W] [Module ℂ W]

/-- Specialization-linear rule (only behavior on valid fields matters). -/
structure Reads (F : Fabric X) (x : X.space.All) (t : F.Raw → W) : Prop where
  cong {v w} : F.Valid v x → (∀ᶠ y in 𝓝 x, v y = w y) → t v = t w
  add {v w} : F.Valid v x → F.Valid w x → t (v+w) = t v + t w
  smul {a v} : AlgAt a x → F.Valid v x → t (a • v) = a x • t v

/-- Universal target of such specializations. -/
structure Prism (F : Fabric X) (x : X.space.All) where
  V : Type
  [addV : AddCommGroup V]
  [modV : Module ℂ V]
  send : F.Raw → V
  reads : F.Reads x send
  span (M : Submodule ℂ V) : (∀ v, F.Valid v x → send v ∈ M) → M = ⊤
  lift {U : Type} [AddCommGroup U] [Module ℂ U] {t : F.Raw → U} :
    F.Reads x t → ∃ f : V →ₗ[ℂ] U, ∀ v, F.Valid v x → f (send v) = t v

attribute [instance] Prism.addV Prism.modV

theorem prism_nonempty (F : Fabric X) (x : X.space.All) : Nonempty (Prism F x) := by
  classical
  let I := {v : F.Raw // F.Valid v x}
  let M : Submodule ℂ (I →₀ ℂ) := {
    carrier := {z | ∀ (U : Type) [AddCommGroup U] [Module ℂ U] (t : F.Raw → U),
      F.Reads x t → Finsupp.linearCombination ℂ (fun v : I ↦ t v) z = 0}
    zero_mem' := fun _ _ _ _ _ ↦ map_zero _
    add_mem' := fun h k U _ _ t ht ↦ by rw [map_add,h U t ht,k U t ht,add_zero]
    smul_mem' := fun _ _ h U _ _ t ht ↦ by rw [map_smul,h U t ht,smul_zero]
  }
  let send : F.Raw → (I →₀ ℂ) ⧸ M :=
    fun v ↦ if hv : F.Valid v x then M.mkQ (Finsupp.single ⟨v,hv⟩ 1) else 0
  have eqn {v} (hv : F.Valid v x) : send v = M.mkQ (Finsupp.single ⟨v,hv⟩ 1) := _root_.dite_eq_left hv
  refine ⟨⟨_,send,⟨?_,?_,?_⟩,?_,?_⟩⟩
  · intro v w hv e
    rw [eqn hv,eqn (F.cong hv e)]
    apply (Submodule.Quotient.eq M).mpr
    intro U _ _ t ht
    simp only [map_sub,Finsupp.linearCombination_single,one_smul,ht.cong hv e,sub_self]
  · intro v w hv hw
    rw [eqn (F.add hv hw),eqn hv,eqn hw,←map_add]
    apply (Submodule.Quotient.eq M).mpr
    intro U _ _ t ht
    simp only [map_sub,map_add,Finsupp.linearCombination_single,one_smul,ht.add hv hw,sub_self]
  · intro a v ha hv
    rw [eqn (F.smul ha hv),eqn hv,←map_smul]
    apply (Submodule.Quotient.eq M).mpr
    intro U _ _ t ht
    simp only [map_sub,map_smul,Finsupp.linearCombination_single,one_smul,ht.smul ha hv,sub_self]
  · intro N h
    apply eq_top_iff.mpr
    intro z hz
    clear hz
    obtain ⟨z,rfl⟩ := M.mkQ_surjective z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add _ _ i j => rw [map_add]; exact N.add_mem i j
    | single v a =>
      have := N.smul_mem a (h v v.property)
      rw [eqn v.property, ←map_smul,Finsupp.smul_single,smul_eq_mul,mul_one] at this
      exact this
  · intro U _ _ t ht
    refine ⟨M.liftQ (Finsupp.linearCombination ℂ (fun v : I ↦ t v)) (fun _ h ↦ h U t ht), ?_⟩
    intro v hv
    rw [eqn hv]
    exact (Finsupp.linearCombination_single ..).trans (one_smul ..)

def prism (F : Fabric X) (x : X.space.All) : Prism F x := (prism_nonempty F x).some

theorem Reads.zero {t : F.Raw → W} (h : F.Reads x t) : t 0 = 0 :=
  by simpa using h.add (F.zero _) (F.zero _)

theorem Reads.sum {t : F.Raw → W} (h : F.Reads x t)
    {ι : Type*} {s : Finset ι} {v : ι → F.Raw} (hv : ∀ i ∈ s, F.Valid (v i) x) :
    t (∑ i ∈ s, v i) = ∑ i ∈ s, t (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hv
    rw [Finset.sum_insert hi,Finset.sum_insert hi,h.add hv.1 (F.sum hv.2),ih hv.2]

theorem Reads.comp {t : G.Raw → W} (h : G.Reads x t) (f : F ⟶ G) :
    F.Reads x (fun v ↦ t (f.act v)) where
  cong hv e := h.cong (f.valid hv) (e.mono fun _ k ↦ f.act_congr k)
  add hv hw := by rw [map_add]; exact h.add (f.valid hv) (f.valid hw)
  smul ha hv := by rw [map_smul]; exact h.smul ha (f.valid hv)

/-- True specialization fibers; validity locally the image
of validity for the original fabric. -/
@[instance_reducible] def polish (F : Fabric X) : Fabric X where
  fiber x := (F.prism x).V
  Valid w x := ∃ v, F.Valid v x ∧ ∀ᶠ y in 𝓝 x, (F.prism y).send v = w y
  event := by
    rintro w x ⟨v,hv,e⟩
    exact ((F.event hv).and e.eventually_nhds).mono fun _ k ↦ ⟨v,k⟩
  cong := by
    rintro _ _ _ ⟨v,hv,e⟩ r
    exact ⟨v,hv,(e.and r).mono fun _ k ↦ k.1.trans k.2⟩
  zero _ := ⟨0,F.zero _,.of_forall fun y ↦ (F.prism y).reads.zero⟩
  add := by
    rintro _ _ _ ⟨v,hv,e⟩ ⟨w,hw,r⟩
    refine ⟨_,F.add hv hw,?_⟩
    filter_upwards [F.event hv,F.event hw,e,r] with y h k e r
    rw [(F.prism y).reads.add h k,e,r]; rfl
  smul := by
    rintro _ _ _ ha ⟨v,hv,e⟩
    refine ⟨_,F.smul ha hv,?_⟩
    filter_upwards [ha.eventually,F.event hv,e] with y h k e
    rw [(F.prism y).reads.smul h k,e]; rfl

def shine (F : Fabric X) (v : F.Raw) : F.polish.Raw :=
  fun x ↦ (F.prism x).send v

theorem valid_shine (F : Fabric X) {v} (hv : F.Valid v x) :
    F.polish.Valid (F.shine v) x :=
  ⟨v,hv,.of_forall fun _ ↦ rfl⟩

def specialize {t : F.Raw → W} (h : F.Reads x t) : F.polish.fiber x →ₗ[ℂ] W :=
  ((F.prism x).lift h).choose

theorem specialize_shine {t : F.Raw → W} (h : F.Reads x t) {v} (hv : F.Valid v x) :
    specialize h (F.shine v x) = t v :=
  ((F.prism x).lift h).choose_spec v hv

theorem shine_span (M : Submodule ℂ (F.polish.fiber x))
    (h : ∀ v, F.Valid v x → F.shine v x ∈ M) : M = ⊤ :=
  (F.prism x).span M h

theorem shine_ext {f g : F.polish.fiber x →ₗ[ℂ] W}
    (h : ∀ v, F.Valid v x → f (F.shine v x) = g (F.shine v x)) : f = g := by
  have := shine_span (LinearMap.eqLocus f g) h
  ext z
  exact show z ∈ LinearMap.eqLocus f g from this.symm ▸ Submodule.mem_top

theorem reads_value (F : Fabric X) (x) : F.Reads x (fun v ↦ v x) where
  cong _ e := e.self_of_nhds
  add _ _ := rfl
  smul _ _ := rfl

/-- Evaluation from true fibers. -/
def glean (F : Fabric X) : F.polish ⟶ F where
  atPt x := specialize (F.reads_value x)
  valid' := by
    rintro _ _ ⟨v,hv,e⟩
    refine F.cong hv ?_
    filter_upwards [F.event hv,e] with y hy he
    rw [←he]
    exact (specialize_shine (F.reads_value y) hy).symm

theorem glean_shine (F : Fabric X) {v} (hv : F.Valid v x) :
    F.glean.atPt x (F.shine v x) = v x :=
  specialize_shine (F.reads_value x) hv

theorem shine_glean (F : Fabric X) {w} (hw : F.polish.Valid w x) :
    F.shine (F.glean.act w) x = w x := by
  obtain ⟨v,hv,e⟩ := hw
  refine Eq.trans ?_ e.self_of_nhds
  symm
  apply (F.prism x).reads.cong hv
  filter_upwards [F.event hv,e] with y hy he
  rw [act_apply,←he]
  exact (F.glean_shine hy).symm

theorem clean_glean (F : Fabric X) : Clean F.glean := by
  constructor
  · intro x w hw e
    filter_upwards [F.polish.event hw,e.eventually_nhds] with y hy he
    rw [←F.shine_glean hy]
    exact ((F.prism y).reads.cong (w := 0) (F.glean.valid hy) he).trans (F.prism y).reads.zero
  · intro x v hv
    exact ⟨_,F.valid_shine hv,(F.event hv).mono fun _ k ↦ F.glean_shine k⟩

def Hom.polish (f : F ⟶ G) : F.polish ⟶ G.polish where
  atPt x := specialize ((G.prism x).reads.comp f)
  valid' := by
    rintro _ _ ⟨v,hv,e⟩
    refine ⟨_,f.valid hv,?_⟩
    filter_upwards [F.event hv,e] with y hy he
    rw [←he]
    exact (specialize_shine ((G.prism y).reads.comp f) hy).symm

theorem polish_shine (f : F ⟶ G) {v} (hv : F.Valid v x) :
    f.polish.atPt x (F.shine v x) = G.shine (f.act v) x :=
  specialize_shine ((G.prism x).reads.comp f) hv

theorem polished_ext {f g : F.polish ⟶ G}
    (h : ∀ x v, F.Valid v x → f.atPt x (F.shine v x) = g.atPt x (F.shine v x)) :
    f = g :=
  Hom.ext (funext fun x ↦ shine_ext (h x))

theorem polish_glean (f : F ⟶ G) :
    f.polish ≫ G.glean = F.glean ≫ f := by
  refine polished_ext fun x v hv ↦ ?_
  rw [comp_atPt,comp_atPt,LinearMap.comp_apply,LinearMap.comp_apply,
    polish_shine f hv,G.glean_shine (f.valid hv),F.glean_shine hv]
  rfl

def polishing (X : QP ℚ) : Fabric X ⥤ Fabric X where
  obj F := F.polish
  map f := f.polish
  map_id _ := polished_ext fun _ _ hv ↦ polish_shine (𝟙 _) hv
  map_comp f g := polished_ext fun _ _ hv ↦ by
    rw [polish_shine _ hv,comp_atPt,LinearMap.comp_apply,
      polish_shine _ hv,polish_shine _ (f.valid hv)]
    rfl

def gleaming (X : QP ℚ) : polishing X ⟶ 𝟭 (Fabric X) where
  app := glean
  naturality _ _ f := polish_glean f

theorem Null.polish (h : F.Null) : F.polish.Null := F.clean_glean.null.mpr h

theorem Short.polish {f : F ⟶ G} {g : G ⟶ H} (s : Short f g) :
    Short f.polish g.polish :=
  (clean_short F.clean_glean G.clean_glean H.clean_glean
    (polish_glean f) (polish_glean g)).mpr s

theorem Clean.polish {f : F ⟶ G} (h : Clean f) : Clean f.polish := by
  have k : Clean (f.polish ≫ G.glean) := by
    rw [polish_glean]; exact F.clean_glean.comp h
  exact ⟨k.1.of_comp,k.2.of_thin G.clean_glean.1⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
