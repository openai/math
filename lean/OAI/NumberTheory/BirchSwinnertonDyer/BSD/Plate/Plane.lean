module
public import OAI.NumberTheory.BirchSwinnertonDyer.TransportCore
public import Mathlib.Analysis.Complex.Basic

/-!
A bow cover of a finitely punctured plane. Shear to make the horizontal
direction generic. Remove downward rays for the first open and upward
for the second; the intersection is strips.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.Topology Topology Function TopologicalSpace
namespace BSD.Plate
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphic to the plane minus a finite set. -/
@[expose] public def PlaneLike (X : Type) [TopologicalSpace X] : Prop :=
  ∃ s : Set ℂ, s.Finite ∧ Nonempty (X ≃ₜ ↥(sᶜ))

/-- Two open cover with split intersection. -/
public structure Bow (b : X) where
  U : Set X
  V : Set X
  openU : IsOpen U
  openV : IsOpen V
  contractibleU : ContractibleSpace U
  contractibleV : ContractibleSpace V
  cover : U ∪ V = univ
  mem : b ∈ U ∩ V
  Part : Type
  finite : Finite Part
  W : Part → Set X
  openW (i) : IsOpen (W i)
  contractibleW (i) : ContractibleSpace (W i)
  disjoint : Pairwise (Disjoint on W)
  iUnion : (⋃ i, W i) = U ∩ V

attribute [instance] Bow.finite Bow.contractibleU Bow.contractibleV Bow.contractibleW

public theorem Bow.pathConnectedSpace {b : X} (B : Bow b) : PathConnectedSpace X := by
  rw [pathConnectedSpace_iff_univ, ← B.cover]
  exact .union (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance) ⟨b,B.mem⟩

namespace PlaneLike

private abbrev E := ℝ × ℝ

private theorem shear {s : Set E} (h : s.Finite) :
    ∃ e : E ≃ₜ E, InjOn (Prod.fst ∘ e) s := by
  let slope (w : E × E) := (w.1.1 - w.2.1) / (w.2.2 - w.1.2)
  obtain ⟨m,hm⟩ := ((h.prod h).image slope).exists_notMem
  let e : E ≃ₜ E :=
    { toFun z := (z.1 + z.2*m,z.2)
      invFun z := (z.1 - z.2*m,z.2)
      left_inv z := Prod.ext (add_sub_cancel_right ..) rfl
      right_inv z := Prod.ext (sub_add_cancel ..) rfl }
  refine ⟨e, fun x hx y hy p ↦ ?_⟩
  change x.1 + x.2*m = y.1 + y.2*m at p
  by_cases g : y.2 = x.2
  · rw [g] at p
    exact Prod.ext (add_right_cancel p) g.symm
  · exact (hm ⟨(x,y),⟨hx,hy⟩,(div_eq_iff (sub_ne_zero.mpr g)).mpr (by dsimp; linarith)⟩).elim

private theorem standard (h : PlaneLike X) (b : X) :
    ∃ f : X → E, IsEmbedding f ∧ (range f)ᶜ.Finite ∧
      InjOn Prod.fst (insert (f b) (range f)ᶜ) := by
  obtain ⟨s,hs,⟨e⟩⟩ := h
  let i := Complex.equivRealProdCLM.toHomeomorph
  let g := i ∘ Subtype.val ∘ e
  have hg : IsEmbedding g := i.isEmbedding.comp (.comp .subtypeVal e.isEmbedding)
  have ht : (range g)ᶜ.Finite := by
    rw [range_comp, range_comp, e.surjective.range_eq, image_univ, Subtype.range_val,
      image_compl_eq i.bijective, compl_compl]
    exact hs.image _
  obtain ⟨j,hj⟩ := shear (ht.insert (g b))
  refine ⟨j ∘ g, j.isEmbedding.comp hg, ?_⟩
  rw [range_comp, ← image_compl_eq j.bijective, comp_apply, ← image_insert_eq]
  refine ⟨ht.image _, ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ w
  exact congrArg j (hj hx hy w)

private def slit (s : Set E) (g : ℝ → Set ℝ) : Set E :=
  {x | ∀ y ∈ s, x.1 = y.1 → x.2 ∈ g y.2}

open ContinuousMap unitInterval in
private theorem slit_ok {s : Set E} (hs : s.Finite)
    {g : ℝ → Set ℝ} (o : ∀ y, IsOpen (g y)) (c : ∀ y, Convex ℝ (g y))
    {m : ℝ} (hm : ∀ y ∈ s, m ∈ g y.2) :
    IsOpen (slit s g) ∧ ContractibleSpace (slit s g) := by
  constructor
  · have : slit s g = ⋂ y ∈ s, Prod.fst ⁻¹' {y.1}ᶜ ∪ Prod.snd ⁻¹' g y.2 := by
      ext
      simp [slit, or_iff_not_imp_left]
    rw [this]
    exact hs.isOpen_biInter fun _ _ ↦
      (isClosed_singleton.isOpen_compl.preimage continuous_fst).union
        ((o _).preimage continuous_snd)
  · let S := slit s g
    let H : C(I × S,S) := ⟨fun p ↦ ⟨(p.2.val.1,(1-(p.1:ℝ))*m + (p.1:ℝ)*p.2.val.2),
      fun y hy e ↦ c _ (hm _ hy) (p.2.prop y hy e) (sub_nonneg.mpr p.1.prop.2)
        p.1.prop.1 (sub_add_cancel ..)⟩, by fun_prop⟩
    exact HomotopyEquiv.contractibleSpace (Y := ℝ)
      { toFun := ⟨_,continuous_subtype_val.fst⟩
        invFun := ⟨fun x ↦ ⟨(x,m), fun _ hy _ ↦ hm _ hy⟩, by fun_prop⟩
        left_inv := ⟨⟨H,fun _ ↦ by ext <;> simp [H], fun _ ↦ by ext <;> simp [H]⟩⟩
        right_inv := .refl _ }

private theorem strips {s : Set E} (hs : s.Finite) :
    ∃ (J : Type) (_ : Finite J) (W : J → Set E),
      (∀ i, IsOpen (W i)) ∧ (∀ i, ContractibleSpace (W i)) ∧
      Pairwise (Disjoint on W) ∧ (⋃ i, W i) = slit s Ioi ∩ slit s Iio := by
  have : Finite s := hs.to_subtype
  let d (p : s) (b : Bool) : Set ℝ :=
    match b with
    | true => Iio p.val.1
    | false => Ioi p.val.1
  let W (i : s → Bool) : Set E := Prod.fst ⁻¹' (⋂ p, d p (i p))
  let J := {i // (W i).Nonempty}
  have hw x i : x ∈ W i ↔ (∀ y ∈ s, x.1 ≠ y.1) ∧ i = fun p ↦ decide (x.1 < p.val.1) := by
    have a (p : s) (b) : x.1 ∈ d p b ↔
        x.1 ≠ p.val.1 ∧ b = decide (x.1 < p.val.1) := by cases b <;> simp [d]  <;> grind
    simp [W,a,funext_iff,forall_and]
  refine ⟨J,inferInstance,fun i ↦ W i,?_,?_,?_,?_⟩
  · intro i
    exact (isOpen_iInter_of_finite (fun p ↦ show IsOpen (d p (i.val p)) from
      by cases i.val p; exact isOpen_Ioi; exact isOpen_Iio)).preimage continuous_fst
  · intro i
    exact ((convex_iInter (fun p ↦ show Convex ℝ (d p (i.val p)) from
      by cases i.val p; exact convex_Ioi _; exact convex_Iio _)).linear_preimage
        (LinearMap.fst ℝ ℝ ℝ)).contractibleSpace i.prop
  · exact fun _ _ n ↦ disjoint_left.mpr fun _ h g ↦ n (Subtype.ext
      (((hw _ _).mp h).2.trans ((hw _ _).mp g).2.symm))
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,h⟩
      have n := ((hw _ _).mp h).1
      exact ⟨fun y a e ↦ (n y a e).elim,fun y a e ↦ (n y a e).elim⟩
    · rintro ⟨h,g⟩
      have m := (hw x _).mpr ⟨fun y a e ↦ lt_asymm (show y.2 < x.2 from h y a e) (g y a e), rfl⟩
      exact ⟨⟨_,x,m⟩,m⟩

public theorem exists_bow (h : PlaneLike X) (b : X) : Nonempty (Bow b) := by
  obtain ⟨f,hf,hs,inj⟩ := h.standard b
  let s := (range f)ᶜ
  let u := slit s Ioi
  let v := slit s Iio
  obtain ⟨upp,hupp⟩ := (hs.image Prod.snd).bddAbove
  obtain ⟨hi,hhi⟩ := exists_gt upp
  obtain ⟨low,hlow⟩ := (hs.image Prod.snd).bddBelow
  obtain ⟨lo,hlo⟩ := exists_lt low
  obtain ⟨ou,cu⟩ : IsOpen u ∧ ContractibleSpace u :=
    slit_ok hs (fun _ ↦ isOpen_Ioi) convex_Ioi (fun _ h ↦ (hupp ⟨_,h,rfl⟩).trans_lt hhi)
  obtain ⟨ov,cv⟩ : IsOpen v ∧ ContractibleSpace v :=
    slit_ok hs (fun _ ↦ isOpen_Iio) convex_Iio (fun _ h ↦ hlo.trans_le (hlow ⟨_,h,rfl⟩))
  have su : u ⊆ range f := fun x h ↦ by_contra fun hx ↦ lt_irrefl x.2 (h x hx rfl)
  have sv : v ⊆ range f := fun x h ↦ by_contra fun hx ↦ lt_irrefl x.2 (h x hx rfl)
  obtain ⟨J,_,W,o,c,d,r⟩ := strips hs
  have sw (i) : W i ⊆ range f :=
    (subset_iUnion W i).trans (r.subset.trans (inter_subset_left.trans su))
  refine ⟨⟨_,_,ou.preimage hf.continuous,ov.preimage hf.continuous,
    (hf.homeomorphOfSubsetRange su).contractibleSpace,
    (hf.homeomorphOfSubsetRange sv).contractibleSpace,
    ?_,?_,J,inferInstance,fun i ↦ f ⁻¹' W i,
    fun i ↦ (o i).preimage hf.continuous,
    fun i ↦ (hf.homeomorphOfSubsetRange (sw i)).contractibleSpace_iff.mpr (c i),
    fun _ _ n ↦ (d n).preimage _,by rw [← preimage_iUnion,r]; rfl⟩⟩
  · refine eq_univ_of_forall fun x ↦ or_iff_not_imp_left.mpr fun h ↦ ?_
    change ¬ ∀ y ∈ s, (f x).1 = y.1 → y.2 < (f x).2 at h
    push Not at h
    obtain ⟨y,hy,e,l⟩ := h
    intro z hz e'
    obtain rfl := inj (.inr hy) (.inr hz) (e.symm.trans e')
    exact l.lt_of_ne fun g ↦ hy ⟨x,Prod.ext e g⟩
  · have n y (hy : y ∈ s) : (f b).1 ≠ y.1 :=
      fun e ↦ hy ⟨b,inj (.inl rfl) (.inr hy) e⟩
    exact ⟨fun y hy e ↦ (n y hy e).elim,fun y hy e ↦ (n y hy e).elim⟩

public theorem nonempty (h : PlaneLike X) : Nonempty X :=
  let ⟨_,hs,⟨e⟩⟩ := h
  let ⟨x,hx⟩ := hs.exists_notMem
  ⟨e.symm ⟨x,hx⟩⟩

public theorem pathConnectedSpace (h : PlaneLike X) : PathConnectedSpace X :=
  let ⟨b⟩ := h.nonempty
  let ⟨B⟩ := h.exists_bow b
  B.pathConnectedSpace

public theorem metrizableSpace (h : PlaneLike X) : MetrizableSpace X :=
  let ⟨_,_,⟨e⟩⟩ := h
  e.isEmbedding.metrizableSpace

public theorem secondCountableTopology (h : PlaneLike X) : SecondCountableTopology X :=
  let ⟨_,_,⟨e⟩⟩ := h
  e.secondCountableTopology

public theorem openLC (h : PlaneLike X) : OpenLC X :=
  let ⟨_,hs,⟨e⟩⟩ := h
  have := hs.isClosed.isOpen_compl.openLC
  e.openLC

public theorem of_isEmbedding {f : X → ℂ} (hf : IsEmbedding f) (hs : (range f)ᶜ.Finite) :
    PlaneLike X :=
  ⟨_, hs, ⟨hf.toHomeomorph.trans (.setCongr (compl_compl _).symm)⟩⟩

public theorem complex : PlaneLike ℂ :=
  of_isEmbedding .id (by simp)

public theorem exists_embedding (h : PlaneLike X) :
    ∃ f : X → ℂ, IsEmbedding f ∧ (range f)ᶜ.Finite := by
  obtain ⟨_,hs,⟨e⟩⟩ := h
  refine ⟨_,IsEmbedding.subtypeVal.comp e.isEmbedding,?_⟩
  rwa [range_comp,e.surjective.range_eq,image_univ,Subtype.range_val, compl_compl]

public theorem of_embedding (h : PlaneLike Y) {f : X → Y}
    (hf : IsEmbedding f) (hc : (range f)ᶜ.Finite) : PlaneLike X := by
  obtain ⟨g,hg,hgc⟩ := h.exists_embedding
  apply of_isEmbedding (hg.comp hf)
  rw [range_comp]
  refine (hgc.union (hc.image g)).subset (fun z hz ↦ ?_)
  by_cases r : z ∈ range g
  · obtain ⟨y,rfl⟩ := r
    exact .inr ⟨y,fun m ↦ hz ⟨y,m,rfl⟩,rfl⟩
  · exact .inl r

public theorem of_homeomorph (h : PlaneLike Y) (e : X ≃ₜ Y) : PlaneLike X :=
  h.of_embedding e.isEmbedding (by rw [e.surjective.range_eq]; simp)

public theorem cofinite (h : PlaneLike X) {s : Set X} (hs : sᶜ.Finite) : PlaneLike s :=
  h.of_embedding .subtypeVal (by rwa [Subtype.range_val])

end PlaneLike

namespace Bow
variable {b : X} (B : Bow b)

public theorem exists_mem {x : X} (hx : x ∈ B.U ∩ B.V) : ∃ i, x ∈ B.W i :=
  mem_iUnion.mp (B.iUnion.symm ▸ hx)

@[expose] public def core : B.Part := (B.exists_mem B.mem).choose

public theorem mem_core : b ∈ B.W B.core := (B.exists_mem B.mem).choose_spec

public abbrev Edge := {i : B.Part // i ≠ B.core}

public theorem eq_of_mem {x : X} {i j} (hi : x ∈ B.W i) (hj : x ∈ B.W j) : i = j :=
  by_contra fun n ↦ disjoint_left.mp (B.disjoint n) hi hj

public theorem subset (i) : B.W i ⊆ B.U ∩ B.V :=
  (subset_iUnion B.W i).trans B.iUnion.subset

end Bow

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
