module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Relative.Atlas.Relative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology

/-!
# Ehresmann for analytic families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

open Common Plate
open scoped Common.Analytic

set_option autoImplicit false
open AlgebraicGeometry Filter _root_.Topology Topology

variable {R : Type} [CommRing R] {I : Type}
  {B : Type} [TopologicalSpace B] {σ : Param R B}

namespace Plate

lemma TopPB.isSeparatedMap_snd {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] {a : W → Y} {b : W → B} {p : Y → Z} {f : B → Z}
    (h : TopPB a b p f) (hp : IsSeparatedMap p) :
    IsSeparatedMap b := by
  refine isSeparatedMap_iff_nhds.mpr fun x y e ne => ?_
  obtain ⟨s,hs,t,ht,hd⟩ := isSeparatedMap_iff_nhds.mp hp (a x) (a y)
    (by rw [h.w, h.w, e]) (fun h' => ne (h.ext h' e))
  exact ⟨_,h.continuous_fst.continuousAt hs, _,h.continuous_fst.continuousAt ht, hd.preimage _⟩

end Plate

lemma Common.Sch.isSeparatedMap_projTotal (X : Sch R) [IsSeparated X.scheme.hom]
    (σ : Param R B) : IsSeparatedMap (X.projTotal σ) := by
  have := X.t2Space_total (.universal R)
  exact (X.topPB_mapTotal (τ := .universal R) σ (.id _) (fun _ => rfl)
    σ.continuous_val continuous_id).isSeparatedMap_snd (T2Space.isSeparatedMap _)

namespace Plate.Relative.Chart

variable {X : Sch R} {M : I → Set (X.total σ)} {c d : Chart (X.projTotal σ) M}

def FiberChart (c : Chart (X.projTotal σ) M) [NormedSpace ℂ c.E] : Prop :=
  ∀ (b : B) (x : X.pt (σ b)), X.incl σ b x ∈ c.e.source →
    ∃ e : OpenPartialHomeomorph (X.pt (σ b)) c.E, x ∈ e.source ∧
      c.v ∘ X.incl σ b = e ∧ Sch.IsAnalyticChart e

lemma analytic_change [NormedSpace ℂ c.E] [NormedSpace ℂ d.E]
    (hc : c.FiberChart) (hd : d.FiberChart)
    (t : X.total σ) (hx : t ∈ c.e.source) (hy : t ∈ d.e.source) :
    AnalyticAt ℂ (fun v => c.change d (t.1,v)) (c.v t) := by
  obtain ⟨b,x⟩ := t
  obtain ⟨e,he,heq,he'⟩ := hc b x hx
  obtain ⟨f,hf,hfq,hf'⟩ := hd b x hy
  change AnalyticAt ℂ (fun v => c.change d (b,v)) ((c.v ∘ X.incl σ b) x)
  rw [heq]
  refine (hf'.analytic (by rw [e.left_inv he]; exact hf)
    (he'.symm_analyticPtAt (e.map_source he))).congr ?_
  have tc : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [ContinuousAt, e.left_inv he] using (e.symm.continuousAt (e.map_source he))
  filter_upwards [e.open_target.mem_nhds (e.map_source he),
    tc.eventually ((X.isEmbedding_incl σ b).continuous.continuousAt.eventually
      (c.e.open_source.mem_nhds hx))] with v hv h
  rw [← hfq, Function.comp_apply]
  have eq : c.v (X.incl σ b (e.symm v)) = v :=
    (congrFun heq _).trans (e.right_inv hv)
  exact (c.change_v d h rfl).symm.trans (by rw [eq]; rfl)

def Good (c : Chart (X.projTotal σ) M) : Prop :=
  ∃ _ : NormedSpace ℂ c.E, c.FiberChart

lemma vert_change (hc : c.Good) (hd : d.Good)
    (t : X.total σ) (hx : t ∈ c.e.source) (hy : t ∈ d.e.source) :
    Vert (c.change d) (c.e t) := by
  obtain ⟨_,hc⟩ := hc
  obtain ⟨_,hd⟩ := hd
  apply Vert.of_hol
  rw [← c.e.map_nhds_eq hx, eventually_map]
  filter_upwards [c.e.open_source.mem_nhds hx, d.e.open_source.mem_nhds hy] with y hx hy
  constructor
  · have : c.e.symm (c.e y) ∈ d.e.source := by rw [c.e.left_inv hx]; exact hy
    exact ((d.e.continuousAt this).comp (c.e.symm.continuousAt (c.e.map_source hx))).snd
  · rw [c.app hx rfl]
    exact (analytic_change hc hd y hx hy).differentiableAt

end Plate.Relative.Chart

namespace Plate.Cut

variable {X : Sch R} {C : I → Cut X}

abbrev marks (C : I → Cut X) (σ : Param R B) (i : I) : Set (X.total σ) :=
  {t | (C i).Zero t.2}

private def axes {n : ℕ} (s : Set I) (i : I) : Set (s ⊕ Fin n → ℂ) :=
  {v | ∃ hi : i ∈ s, v (.inl ⟨i,hi⟩) = 0}

private lemma flat_axes {n : ℕ} (s : Set I) [Fintype s] (i : I) :
    Relative.Flat (axes (n := n) s i) where
  closed := by
    by_cases hi : i ∈ s
    · simp only [axes, hi, exists_true_left]
      exact isClosed_eq (continuous_apply _) continuous_const
    · simp [axes,hi]
  affine := by
    rintro x y z ⟨hi,hx⟩ ⟨_,hy⟩ ⟨_,hz⟩ a
    exact ⟨hi,by simp [hx,hy,hz]⟩

lemma exists_good [Smooth X.scheme.hom] [Finite I]
    (x : X.total σ) (hc : CrossAt C x.2) :
    ∃ c : Relative.Chart (X.projTotal σ) (marks C σ),
      c.Good ∧ x ∈ c.e.source ∧ c.Centered x := by
  obtain ⟨a,hx⟩ := hc.exists_etale_chart
  have := a.etale
  let s := through C x.2
  let := Fintype.ofFinite ↥(through C x.2)
  obtain ⟨e,h,eq,he⟩ := a.A.exists_total_homeo a.t (x := x) hx
  let c : Relative.Chart (X.projTotal σ) (marks C σ) := {
    E := s ⊕ Fin a.n → ℂ
    e := e
    proj := by intro y _; rw [eq]; rfl
    mark := axes s
    flat := flat_axes s
    marked := by
      intro y hy i
      rw [eq]
      have h := (C i).zero_coord (a.frame i) (he _ hy)
      exact ⟨fun hi => ⟨a.mem (he _ hy) i hi, h.mp hi⟩, fun ⟨_,hi⟩ => h.mpr hi⟩
  }
  refine ⟨c, ⟨inferInstanceAs (NormedSpace ℂ (s ⊕ Fin a.n → ℂ)), ?_⟩, h, ?_⟩
  · intro b y hy
    obtain ⟨e',he',eq',-,hec⟩ := a.A.exists_chart a.t
      (show a.A.contains y from he _ hy)
    refine ⟨e',he', funext fun z => ?_, hec⟩
    exact (congrArg Prod.snd (congrFun eq _)).trans (congrFun eq' z).symm
  · rintro i ⟨_,hi,-⟩; exact hi

variable [Smooth X.scheme.hom] [IsProper X.scheme.hom] [Finite I]

/-- Trivialization preserving a finite family of cuts with normal crossings
along the central fiber. -/
lemma trivialize (C : I → Cut X) (σ : Param R B) (b : B)
    (h : ∀ x : X.pt (σ b), CrossAt C x) :
    ∃ (s : Set B) (_ : IsOpen s) (hb : b ∈ s)
        (e : s × X.pt (σ b) ≃ₜ ↥(X.projTotal σ ⁻¹' s)),
      (∀ z, (e z).val.1 = z.1.val) ∧ (∀ x, (e (⟨b,hb⟩,x)).val = X.incl σ b x) ∧
        ∀ z i, (C i).Zero (e z).val.2 ↔ (C i).Zero z.2 := by
  let a : Relative.Atlas (X.projTotal σ) (marks C σ) b := {
    charts := {c | c.Good}
    cover x := exists_good x.val (by
      rcases x with ⟨⟨b,x⟩,hx⟩
      rw [← show _ = _ from Set.mem_singleton_iff.mp hx] at h
      exact h x)
    vert := by
      intro c d hc hd x h h'
      rw [← c.app h x.property]
      exact Relative.Chart.vert_change hc hd x.val h h'
  }
  obtain ⟨s,ho,hb,e,hp,he,hm⟩ := a.trivialize (X.isProperMap_projTotal σ)
    (X.isSeparatedMap_projTotal σ)
  exact ⟨s,ho,hb,((Homeomorph.refl _).prodCongr (X.inclHomeo σ b)).trans e,
    fun _ => hp _, fun _ => he _, fun _ => hm _⟩

end Plate.Cut


namespace Common.Sch

variable {X Y : Sch R}

private lemma prod_of_triv (X : Sch R) (b : B) {s : Set B}
    (e : s × X.pt (σ b) ≃ₜ ↥(X.projTotal σ ⁻¹' s))
    (h : ∀ z, (e z).val.1 = z.1.val) :
    IsProduct (s.restrictPreimage (X.projTotal σ)) := by
  refine ⟨_,inferInstance,e.symm,fun z => Subtype.ext ?_⟩
  rw [← h, e.apply_symm_apply]
  rfl

section

variable {U V W : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]

private lemma equiv_of_same_range {i : U → W} {j : V → W}
    (hi : IsEmbedding i) (hj : IsEmbedding j) (h : Set.range i = Set.range j) :
    ∃ e : U ≃ₜ V, ∀ u, j (e u) = i u := by
  have : ∀ u, i u ∈ Set.range j := fun u => by rw [← h]; exact ⟨_,rfl⟩
  choose f hf using this
  have hjf : j ∘ f = i := funext hf
  have he : IsEmbedding f := hj.of_comp_iff.mp (hjf.symm ▸ hi)
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨u,hu⟩ : j v ∈ Set.range i := by rw [h]; exact ⟨_,rfl⟩
    exact ⟨u, hj.injective ((hf u).trans hu)⟩
  exact ⟨he.toHomeomorphOfSurjective hs, hf⟩

end

lemma NatHom.trivialize_of_range (j : Y ⟶ X) [IsImmersion j.scheme.left]
    {s : Set B} {b : B} (hb : b ∈ s)
    (e : s × X.pt (σ b) ≃ₜ ↥(X.projTotal σ ⁻¹' s))
    (hp : ∀ z, (e z).val.1 = z.1.val)
    (he : ∀ x, (e (⟨b,hb⟩,x)).val = X.incl σ b x)
    (h : ∀ z, (e z).val.2 ∈ Set.range (j.app _) ↔ z.2 ∈ Set.range (j.app _)) :
    ∃ g : s × Y.pt (σ b) ≃ₜ ↥(Y.projTotal σ ⁻¹' s),
      (∀ z, (g z).val.1 = z.1.val) ∧ (∀ y, (g (⟨b,hb⟩,y)).val = Y.incl σ b y) ∧
      ∀ z, j.total σ (g z).val = (e (z.1, j.app _ z.2)).val := by
  have hj := (j.isEmbedding_total σ).comp
    (IsEmbedding.subtypeVal (p := Y.projTotal σ ⁻¹' s))
  have hi := IsEmbedding.subtypeVal.comp (e.isEmbedding.comp
    (IsEmbedding.id.prodMap (j.isEmbedding_app (σ b))))
  obtain ⟨g,hg⟩ := equiv_of_same_range hi hj (by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨c,y⟩,rfl⟩
      obtain ⟨y',hy⟩ := (h (c,j.app _ y)).mpr ⟨y,rfl⟩
      exact ⟨⟨⟨_,y'⟩,(e _).property⟩, Sigma.ext rfl (heq_of_eq hy)⟩
    · rintro _ ⟨v,rfl⟩
      obtain ⟨⟨c,x⟩,hx⟩ := e.surjective ⟨j.total σ v.val,v.property⟩
      obtain ⟨y,rfl⟩ : x ∈ Set.range (j.app _) := (h _).mp
        (by rw [hx]; exact ⟨v.val.2,rfl⟩)
      exact ⟨(c,y),congrArg Subtype.val hx⟩)
  refine ⟨g, fun z => ?_, fun y => ?_, hg⟩
  · exact (congrArg (X.projTotal σ) (hg z)).trans (hp _)
  · exact (j.isEmbedding_total σ).injective ((hg _).trans (he _))

variable [Smooth X.scheme.hom] [IsProper X.scheme.hom]

lemma isBundle_projTotal (X : Sch R) [Smooth X.scheme.hom] [IsProper X.scheme.hom]
    (σ : Param R B) : IsBundle (X.projTotal σ) where
  continuous := X.continuous_projTotal σ
  locally b := by
    obtain ⟨s,ho,hb,e,hp,-⟩ := Cut.trivialize (Cut.none X) σ b ((Cross.empty _).atPt)
    exact ⟨s,ho.mem_nhds hb,prod_of_triv X b e hp⟩

lemma NatHom.isBundle_of_cuts (j : Y ⟶ X) [IsImmersion j.scheme.left]
    [Finite I] (C : I → Cut X) (σ : Param R B) (P : (I → Prop) → Prop)
    (h : ∀ b (x : X.pt (σ b)), CrossAt C x)
    (hj : ∀ b (x : X.pt (σ b)), x ∈ Set.range (j.app _) ↔ P (fun i => (C i).Zero x)) :
    IsBundle (Y.projTotal σ) where
  continuous := Y.continuous_projTotal σ
  locally b := by
    obtain ⟨s,ho,hb,e,hp,he,hm⟩ := Cut.trivialize C σ b (h b)
    obtain ⟨g,hg,-⟩ := j.trivialize_of_range hb e hp he (by
      intro z; rw [hj,hj,funext (fun i => propext (hm z i))])
    exact ⟨s,ho.mem_nhds hb,prod_of_triv Y b g hg⟩

end Common.Sch

namespace Plate

variable {X Y : QP R}

lemma QP.Proj.fibered (h : X.Proj) (σ : Param R B) : X.Fibered σ :=
  X.space.isBundle_projTotal σ

lemma QP.Proj.woven (h : X.Proj) : X.Woven :=
  fun _ _ _ _ _ => h.fibered _

namespace Boundary.Complement

variable {D : Boundary X} {j : Y ⟶ X}

lemma fibered (h : D.Complement j) (hp : X.Proj) (σ : Param R B) : Y.Fibered σ := by
  have := h.isOpen
  exact j.hom.isBundle_of_cuts D.cut σ (fun p => ∀ i, ¬p i)
    (fun _ => D.cross.atPt) (fun _ x => (h.range x).trans
      (forall_congr' (fun i => (D.cut i).field x)))

lemma woven (h : D.Complement j) (hp : X.Proj) : Y.Woven :=
  fun _ _ _ _ _ => h.fibered hp _

end Boundary.Complement

namespace SNC

variable (K : SNC R)

lemma fibered (σ : Param R B) : K.U.Fibered σ :=
  K.good.fibered K.proj σ

lemma woven : K.U.Woven :=
  K.good.woven K.proj

end SNC

end Plate
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
