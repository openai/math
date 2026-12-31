module

public import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Test
public import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Fresh
public import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Held
public import OAI.NumberTheory.Langlands.AG.QC.QCLocus
public import OAI.NumberTheory.Langlands.AG.Mesh.MD.MDExact

/-!
# Clad modules: extension and transport
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Dormant.Sleep

open Space Mesh

variable {k : Type} [Field k]
variable {X Y : Room k} {A B : CommAlgCat.{0} k}

variable {L M N : EQC Y.gd}

lemma clad_bundle (b : M.val.IsBundle) (w : Held M Y.cap) : Clad Y M :=
  ⟨⟨b.isFP,w⟩,fun _ x _ => (PerfLength.zero_iff.mpr (b x)).step,
    _,Y.empty,fun _ x _ => b x⟩

lemma clad_line (h : Set.univ ⊆ Y.cap) (L : ELine Y.gd) :
    Clad Y L.sheaf :=
  clad_bundle L.isLine.isBundle (held_iff.mpr (fun _ _ => h trivial))

lemma clad_van (m : Van M) : Clad Y M :=
  clad_bundle (fun _ x => by have := m x; constructor <;> infer_instance) (fun _ _ x _ _ => m x)

lemma clad_iso (e : M ≅ N) (m : Clad Y M) : Clad Y N := by
  let e' : M.md ≅ N.md :=
    { hom := e.hom.md,inv := e.inv.md,
      hom_inv_id := congrArg EQC.Hom.md e.hom_inv_id,
      inv_hom_id := congrArg EQC.Hom.md e.inv_hom_id }
  let i {A} (x : Y.space A) : M.val.obj x ≃ₗ[A] N.val.obj x := MD.isoApp e' x
  obtain ⟨s,hs,h⟩ := m.clear
  refine ⟨⟨?_,?_⟩,fun _ x a => (m.len x a).congr (i x),s,hs,
    fun _ x a => (h x a).equiv (i x)⟩
  · intro A x
    have := m.fp x
    exact Module.FinitePresentation.of_equiv (i x)
  · intro A fld x p c
    have := m.held fld x p c
    exact (i x).symm.injective.subsingleton

variable {f : L ⟶ M} {g : M ⟶ N}

lemma seq (e : Short f g) (x : Y.space A) (a : Flat (ofPoint x)) :
    ShortSeq (f.hom.appL x) (g.hom.appL x) :=
  ⟨e.inj x a,e.exact x,e.onto x⟩

section Fresh
variable [ChartedAPI k]
lemma fresh (u : Arrow X Y) (m : Clad Y M)
    {x : X.space B} (hx : Moon x)
    {y : Y.space A} (a : Flat (ofPoint y))
    (φ : A ⟶ B) (p : Y.space.map φ y = u.f.app x) :
    Fresh (ring φ) (M.val.obj y) := by
  obtain ⟨s,hs,h⟩ := m.clear
  apply fresh_of_dense (Y.hazy hs).isOpen_compl h (m.len y a) φ hx.reduced
  convert hx.dense (X.thin (u.haze hs)) using 1
  ext
  simp only [Set.mem_preimage,p,Set.mem_compl_iff,ptMap_point]
end Fresh

variable [AtlasInput k] [ChartedAPI k] [ChartedExtra k]

lemma can (X : Room k) : X.gd.CanNet :=
  let ⟨_,_,h⟩ := moon X.floor.chart
  ⟨⟨_,_,h.flat,h.surj⟩,X.floor.flat⟩

lemma clad_extension (e : Short f g) (l : Clad Y L) (n : Clad Y N) :
    Clad Y M := by
  have d {A} (x : Y.space A) (a : Flat (ofPoint x)) :=
    ((seq e x a).perf_one (n.len x a)).mpr (l.len x a)
  obtain ⟨_,x,hx⟩ := moon Y.floor.chart
  obtain ⟨s,hs,h⟩ := l.clear
  obtain ⟨t,ht,i⟩ := n.clear
  have haz := Y.union hs ht
  refine ⟨⟨fp_test _ hx.surj (d x hx.flat).finitePresentation,?_⟩,fun _ => d,
    _,haz,clear_test _ Y.floor.chart (Y.hazy haz) ?_⟩
  · intro A fld y p c
    have l' := l.held fld y p c
    have n' := n.held fld y p c
    refine (show Function.Surjective (f.hom.app y) from fun v =>
      (e.exact y v).mp (n'.allEq ..)).subsingleton
  · intro A y a b
    rw [← PerfLength.zero_iff,PerfLength.iff_of_exact (seq e y a)
      (i y (fun p h => b p (.inr h))),PerfLength.zero_iff]
    exact h y (fun p h => b p (.inl h))

lemma coat_kernel (e : Short f g) (m : Coat Y M) (n : Clad Y N) : Coat Y L := by
  obtain ⟨_,x,hx⟩ := moon Y.floor.chart
  have fp := fp_test _ hx.surj ((seq e x hx.flat).fp_left (m.fp x) (n.len x hx.flat))
  refine ⟨fp,held (can _) fp.isFinite ?_⟩
  intro A _ y c
  have : Subsingleton (M.val.obj y.val) := netSupp m.held m.fp.isFinite y c
  exact (e.inj y.val y.2).subsingleton

lemma clad_kernel (e : Short f g) (m : Clad Y M) (n : Clad Y N) : Clad Y L := by
  obtain ⟨s,hs,h⟩ := m.clear
  obtain ⟨t,ht,i⟩ := n.clear
  have haz := Y.union hs ht
  refine ⟨coat_kernel e m.toCoat n,
    fun _ y a => ((seq e y a).perf_one (n.len y a)).mp (m.len y a),
    _,haz,clear_test _ Y.floor.chart (Y.hazy haz) ?_⟩
  intro A y a b
  rw [← PerfLength.zero_iff,← PerfLength.iff_of_exact (seq e y a)
    (i y (fun p h => b p (.inr h))),PerfLength.zero_iff]
  exact h y (fun p h => b p (.inl h))

lemma clad_pull (u : Arrow X Y) (m : Clad Y M) : Clad X (u.pull.obj M) := by
  obtain ⟨s,hs,h⟩ := m.clear
  refine ⟨m.toCoat.pull u,?_,_,u.haze hs,fun _ x b =>
    h (u.f.app x) (fun p hp => b p (by simpa [ptMap_point]))⟩
  obtain ⟨_,y,hy⟩ := moon Y.floor.chart
  obtain ⟨_,x,hx,φ,p⟩ := moon_over X.floor.chart Y.floor.chart u.f hy
  intro A z a
  exact len_test (u.pull.obj M).val hx
    ((fresh u m hx hy.flat φ p).one (m.len y hy.flat) (M.val.isBC φ p)) a

lemma short_pull (u : Arrow X Y) (e : Short f g) (n : Clad Y N) :
    Short (u.pull.map f) (u.pull.map g) := by
  obtain ⟨_,y,hy⟩ := moon Y.floor.chart
  obtain ⟨_,x,hx,φ,p⟩ := moon_over X.floor.chart Y.floor.chart u.f hy
  refine ⟨e.toLast.pull u.gd,fun _ _ a => inj_test hx ?_ a⟩
  exact (fresh u n hx hy.flat φ p).injective (i' := f.hom.appL _)
    (seq e y hy.flat) (L.val.isBC φ p) (M.val.isBC φ p) (f.hom.naturality φ p)

end OAI.NumberTheory.Langlands.AG.Dormant.Sleep
