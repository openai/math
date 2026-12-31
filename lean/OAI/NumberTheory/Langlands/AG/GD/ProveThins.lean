module

import OAI.NumberTheory.Langlands.AG.GD.Floor.PixelFloor
public import OAI.NumberTheory.Langlands.AG.GD.ThinsAPI
public import OAI.NumberTheory.Langlands.AG.GD.FloorAPI
public import OAI.NumberTheory.Langlands.AG.ThinTrim
import OAI.NumberTheory.Langlands.AG.QC.Free
import OAI.NumberTheory.Langlands.AG.QC.QCLocus

/-! # Extension of generators to thinned cut -/

public section
namespace OAI.NumberTheory.Langlands.AG.GD

open Space _root_.CategoryTheory QC

variable {k : Type} [Field k] {X Y : Space k} {G : GD X}

lemma spans_of_pt_surj {M : EQC G} (hm : M.val.IsFinite) (a : Y ⟶ X)
    (ha : Function.Surjective (ptMap a))
    {n : ℕ} (s : Fin n → (EQC.unit G ⟶ M))
    (hs : ∀ {A} (y : Y A), Submodule.span A
      (Set.range (fun i => (s i).hom.app (a.app y) (1 : A))) = ⊤) :
    M.Spans n := by
  let f := freeLift fun i => Sec.ofHom (s i).hom
  have h {A} (x : X A) : Function.Surjective (f.app x) ↔
      Submodule.span A (Set.range (fun i => (s i).hom.app x (1 : A))) = ⊤ := by
    change Function.Surjective (f.appL x) ↔ _
    rw [← LinearMap.range_eq_top,freeLift_appL,Module.Basis.constr_range]
    rfl
  have ya := (hm.surjective_pull_iff f a).mp fun _ y => (h (a.app y)).mpr (hs y)
  have xa := (hm.surjective_pull_iff f (𝟙 X)).mpr fun p => by
    rw [ptMap_id]; obtain ⟨y,rfl⟩ := ha p; exact ya y
  exact ⟨s, fun _ x => (h x).mp (xa x)⟩

variable [AffineLimitLaw] [ChartedAPI k]

lemma spans_of_trim (h : G.Floor) (D : Tiny.Trim X) (d : D.Fixed G)
    (q : ∀ n, Function.Surjective (ptMap (D.proj n)))
    {M : EQC G} (hm : M.val.IsFinite) {n}
    (t : ((EQC.pull (G.restrictMap D.edge.ι)).obj M).Spans n) :
    ∃ i, ((EQC.pull (G.restrictMap (D.cut i).ι)).obj M).Spans n := by
  obtain ⟨s,hs⟩ := t
  choose f u e using fun i => D.lift_equivariant (M := EQC.unit G) (N := M)
    h.chart h.arr d (Line.one X).isLine.isBundle (s i)
  let m := Finset.univ.sup f
  let b := G.restrictMap (D.cut m).ι
  let a i := b.lift (D.face (show f i ≤ m from Finset.le_sup (Finset.mem_univ i)))
    (f := (D.cut (f i)).ι) rfl
  refine ⟨m, spans_of_pt_surj (hm.pull _) _ (q m)
    (fun i => (EQC.pull (a i)).map (u i)) fun {A} y => ?_⟩
  refine Eq.trans ?_ (hs y)
  refine congrArg (Submodule.span A) (congrArg Set.range (funext fun i => ?_))
  exact congrArg (fun v => v.app y (1 : A)) (e i)

lemma provedThinsAPI [FloorAPI k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] :
    ThinsAPI k where
  thins {X G} h _ hc hs := by
    have := h.chart.isPerfect p
    have := h.arr.isPerfect p
    obtain ⟨I,g,v,rfl⟩ := h.trim hc hs
    intro M hm n t
    have j (i) : G.KeepsIdeal (I.thin p i) := by
      unfold KeepsIdeal
      rw [QIdeal.pull_thin,QIdeal.pull_thin,g]
    let D := I.trim p h.chart
    have d : D.Fixed G := by
      intro i A a x
      exact ((j i).val a).symm.trans x
    have q (i) : Function.Surjective (ptMap (D.proj i)) := by
      have e : Set.range (ptMap D.edge.ι) = Set.range (ptMap (D.cut i).ι) :=
        (range_red _).trans ((I.thin p i).defines_zeros.pt_range.trans
          (I.vanishing_thin p i)).symm
      intro y
      obtain ⟨x,u⟩ := e.symm.subset ⟨y,rfl⟩
      exact ⟨x, injective_ptMap (D.cut i).ι ((ptMap_comp ..).symm.trans u)⟩
    obtain ⟨i,w⟩ := spans_of_trim h D d q hm t
    exact ⟨_,j i,v.thin p i,I.vanishing_thin p i,w⟩

end OAI.NumberTheory.Langlands.AG.GD
