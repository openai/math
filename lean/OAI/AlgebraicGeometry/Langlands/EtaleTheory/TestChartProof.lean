module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TestSketch
import OAI.NumberTheory.Langlands.AG.Split
import OAI.NumberTheory.Langlands.AG.DenseGraph
import OAI.NumberTheory.Langlands.AG.OpenPartition.Partition
import OAI.NumberTheory.Langlands.AG.ImClosed
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Completing the test chart -/

open CategoryTheory

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands.AG Space

namespace TestSketch

variable {K : Type} [Field K] {X P : Space ℤ} {s : X ⟶ spec K} {r : P ⟶ spec K} {v : spec K ⟶ P}

lemma square (T : TestSketch s r v) :
    IsPullback (pb.snd T.a T.node) (pb.fst T.a T.node ≫ T.i) v T.f :=
  by simpa only [T.through] using ((pb.isPullback T.a T.node).paste_horiz T.sq).flip

lemma fiber_sq (T : TestSketch s r v) (b : spec K ⟶ T.U) :
    IsPullback (𝟙 _) (b ≫ T.i) (b ≫ T.i ≫ T.p) T.p := by
  have sq : IsPullback b (𝟙 _) (𝟙 _) b := .of_vert_isIso ⟨rfl⟩
  exact (sq.paste_horiz T.iso_x).flip

lemma complete [IsAlgClosed K] (hs : Proper s) (hr : Proper r)
    (hv : v ≫ r = 𝟙 _) (T : TestSketch s r v) : Nonempty (TestChart s r v) := by
  let g := pb.fst T.a T.node ≫ T.i
  have sq : IsPullback (pb.snd _ _) g v T.f := T.square
  have cv : ClosedImm v :=
    .of_comp (by rw [hv]; exact .of_isIso _) hr.separated
  have := (cv.base sq).mono
  obtain ⟨n,l,h,el⟩ := split_unramified (T.etale.pb_snd T.node).formallyUnramified
    (T.finite.pb_snd T.node).proper.finiteType
  let b j := l j ≫ pb.fst _ _
  let x j := b j ≫ T.i ≫ T.p
  have ef j : b j ≫ T.i ≫ T.f = v := by
    change l j ≫ g ≫ T.f = _
    rw [← sq.w, ← Category.assoc, el, Category.id_comp]
  have ex j : x j ≫ s = 𝟙 _ := by
    rw [← hv, ← ef j]
    simp only [x, Category.assoc, T.over]
  have cx j : ClosedImm (x j) :=
    .of_comp (by rw [ex]; exact .of_isIso _) hs.separated
  have sqx j : IsPullback (𝟙 _) (l j ≫ g) (x j) T.p := T.fiber_sq (b j)
  refine ⟨⟨T.Y,T.p,T.f,T.over,T.proper,T.reduced,T.irreducible,T.dim_eq,T.dominant,T.W,T.j,
    T.open_j, ?_, T.U,T.i,T.a,T.sq,T.finite,T.etale,T.surj,T.open_x,T.iso_x,n,x,ex,?_,
    (fun j => ⟨_,rfl,ef j⟩), ?_⟩⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨_,by rw [← ptMap_comp, T.through]⟩
  · intro i j hij
    have := T.open_x.mono
    have e : l i = l j := pb.hom_ext ((cancel_mono _).mp hij) ((el i).trans (el j).symm)
    exact h.uniq (congrArg (fun a => ptMap a ((ptSpec _).symm ⊥)) e)
  · rw [cv.pull_imIdeal sq, h.product_imIdeal (fun j => (cx j).base (sqx j))]
    exact Finset.prod_congr rfl fun j _ => ((cx j).pull_imIdeal (sqx j)).symm

end TestSketch

public theorem testChartProof [ProperFiniteAPI ℤ] [Grass.API] : TestChartAPI where
  projective hp hr hi _ hd _ _ hc _ hv := by
    obtain ⟨h,⟨T⟩⟩ := testSketch hp hr hi hd hc hv
    exact T.complete hp h hv
  refine hs hr hi _ hf _ ho hne _ sq :=
    refine_dense (Field.toIsField _) hs hr hi hf ho hne sq

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
