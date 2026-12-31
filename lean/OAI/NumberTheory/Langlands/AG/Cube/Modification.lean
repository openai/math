module

public import OAI.NumberTheory.Langlands.AG.ChowLemma
public import OAI.NumberTheory.Langlands.AG.LineFacts
public import OAI.NumberTheory.Langlands.AG.Immersion

import OAI.NumberTheory.Langlands.AG.DenseProbe
import OAI.NumberTheory.Langlands.AG.Cube.AffineEmbed
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.ChartFin
import OAI.NumberTheory.Langlands.AG.Reduced

import OAI.NumberTheory.Langlands.AG.Spectral

/-!
# A cubical form of Chow's lemma

Take finitely many nonempty affine charts, each immersed into a cube. On their dense common
part take all these maps at once, into a bigger cube. Close up the graph. There's no change over
this dense open; moreover on each of the charts one can read off the X-address from the cube
projection (see DenseProbe), giving immersion into the cube over the original base.

Here the base is affine, X integral, finite type and separated over the base.
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Cube

open Space

variable {k : Type} [CommRing k] [LynFacts]
variable {X Y B : Space k}

public lemma proper (n : ℕ) (X : Space k) : Proper (π n X) := by
  induction n with
  | zero => exact CompStable.id _
  | succ n ih => exact (Lyn.facts _).proper.comp ih

omit [LynFacts] in
lemma combine {ι : Type} [Finite ι] {d : ι → ℕ} {h : X ⟶ B}
    (e : ∀ i, X ⟶ Cube (d i) B) (w : ∀ i, e i ≫ π _ B = h) :
    ∃ (n : ℕ) (y : X ⟶ Cube n B), y ≫ π n B = h ∧
      ∀ i, ∃ r, y ≫ r = e i ∧ r ≫ π _ B = π n B := by
  obtain ⟨n,⟨s⟩⟩ := Finite.exists_equiv_fin (Σ i, Fin (d i))
  let u (p : Σ i, Fin (d i)) := e p.1 ≫ side B p.2
  refine ⟨n,join h (u ∘ s.symm),join_π ..,fun i =>
    ⟨join (π n B) (fun j => side B (s ⟨i,j⟩)), ?_, join_π ..⟩⟩
  refine hom_ext ?_ (fun j => ?_)
  · rw [Category.assoc, join_π, join_π, w]
  · rw [Category.assoc, join_side, join_side, Function.comp_apply, Equiv.symm_apply_apply]

variable {x : X ⟶ B}

def Probe {W : Space k} (x : X ⟶ B) (j : W ⟶ X) {n : ℕ} (y : W ⟶ Cube n B) (z : X.Pt) :=
  ∃ (U : Space k) (u : U ⟶ X), OpenImm u ∧ z ∈ Set.range (ptMap u) ∧
    ∃ (m : ℕ) (v : U ⟶ Cube m B) (r : Cube n B ⟶ Cube m B) (c : W ⟶ U), Immersion v ∧
      u ≫ x = v ≫ π _ _ ∧ r ≫ π _ _ = π _ _ ∧
      j = c ≫ u ∧ y ≫ r = c ≫ v

lemma probes [IsScheme X] [IrreducibleSpace X.Pt] (hB : IsAffine B) (ht : FiniteType x) :
    ∃ (W : Space k) (j : W ⟶ X), OpenImm j ∧ DenseRange (ptMap j) ∧
      ∃ (n : ℕ) (y : W ⟶ Cube n B), y ≫ π n B = j ≫ x ∧ ∀ z, Probe x j y z := by
  have := (ht.quasiCompact.isQuasiCompact hB.isQuasiCompact).compact
  have := pt_quasiSober X
  obtain ⟨m,c,hc⟩ := Chart.fin_cover X
  let ι := {i : Fin m // (c i).range.Nonempty}
  let d (i : ι) := c i
  let u (i : ι) := (d i).ι
  let S := ⋂ i, (d i).range
  have ho : IsOpen S := isOpen_iInter_of_finite fun i => (d i).isOpen_range
  have hd : Dense S := ho.dense ⟨genericPoint _, Set.mem_iInter.mpr fun i =>
    ((genericPoint_spec _).mem_open_set_iff (d i).isOpen_range).mpr
      (by rw [Set.univ_inter]; exact i.property)⟩
  let j := (X.onSet S).ι
  refine ⟨_, j, openImm_onSet ho, ?_, ?_⟩
  · unfold DenseRange j; rwa [range_ptMap_onSet]
  have hu (i : ι) : OpenImm (u i) := (d i).openImm
  have sub (i : ι) : Set.range (ptMap j) ⊆ Set.range (ptMap (u i)) :=
    (range_ptMap_onSet _).le.trans
      ((Set.iInter_subset _ i).trans (d i).range_ptMap.ge)
  choose g eg using fun i => (hu i).exists_lift _ (sub i)
  have ft (i : ι) : FiniteType (u i ≫ x) :=
    ⟨((hu i).locally _).comp ht.locallyFiniteType,
      (quasiCompact_affine _ hB).mpr (IsAffine.spec _).isQuasiCompact⟩
  choose n v hv ev using fun i => embed hB (.spec _) (ft i)
  obtain ⟨N,y,ey,hy⟩ := combine (h := j ≫ x) (fun i => g i ≫ v i)
    (fun i => by rw [Category.assoc, ev, ← Category.assoc, eg])
  refine ⟨_,y,ey,fun z => ?_⟩
  obtain ⟨t,ht⟩ := hc z
  let i : ι := ⟨t,⟨_,ht⟩⟩
  obtain ⟨r,er,hr⟩ := hy i
  exact ⟨_,_,hu i,(d i).range_ptMap.ge ht,_,_,r,g i,hv i,(ev i).symm,hr,(eg i).symm,er⟩

public lemma modification (hB : IsAffine B) (hr : Reduced X) (hi : IrreducibleSpace X.Pt)
    (ht : FiniteType x) (hs : Separated x) :
    ∃ (Y : Space k) (a : Y ⟶ X),
      Reduced Y ∧ IrreducibleSpace Y.Pt ∧ Proper a ∧ Function.Surjective (ptMap a) ∧
      (∃ (U : Space k) (j : U ⟶ X) (i : U ⟶ Y),
        OpenImm j ∧ DenseRange (ptMap j) ∧ IsPullback i (𝟙 U) a j) ∧
      Cubical a ∧
      ∃ (n : ℕ) (f : Y ⟶ Cube n B), Immersion f ∧ f ≫ π n B = a ≫ x := by
  have := hB.scheme
  have := ht.representable.scheme
  obtain ⟨W,j,hj,hd,n,y,ey,h⟩ := probes hB ht
  have := (proper n B).finiteType.representable.scheme
  have hp := (proper n B).pb_fst x
  have := hp.finiteType.representable.scheme
  obtain ⟨Y,i,l,el,hdi,hY,hl⟩ := exists_dense_image (hj.reduced hr) (pb.lift _ _ ey.symm)
  let a := l ≫ pb.fst x (π n B)
  let f := l ≫ pb.snd x (π n B)
  have e : a ≫ x = f ≫ π n B := by simp only [a, f, Category.assoc, pb.condition]
  have he : Immersion (pb.lift _ _ e) := by
    have eql : pb.lift _ _ e = l := pb.hom_ext rfl rfl
    exact eql.symm ▸ hl.immersion
  have ha : Proper a := hl.finiteMap.proper.comp hp
  have ej : i ≫ a = j := by simp only [a, ← Category.assoc, el]; rfl
  have ef : i ≫ f = y := by simp only [f, ← Category.assoc, el]; rfl
  have := ha.finiteType.representable.scheme
  refine ⟨Y,a,hY,?_,ha,?_,⟨_,_,_,hj,hd,isPullback_dense_id hdi hY ha.separated hj ej⟩, ?_,
    n, f, ?_, e.symm⟩
  · have := hd.nonempty
    have := hj.pt.irreducibleSpace
    exact irreducible_denseRange hdi
  · have da : DenseRange (ptMap a) := hd.mono (by
      rintro _ ⟨z,rfl⟩
      exact ⟨ptMap i z, by rw [← ptMap_comp, ej]⟩)
    exact fun z => ha.universallyClosed.isClosed_range.closure_subset (da z)
  · let t := IsPullback.isoIsPullback _ _ (pb.isPullback ..) (pullback n x).flip
    exact ⟨n,l ≫ t.hom,hl.comp (.of_isIso _),by simp [t,a]⟩
  · refine .of_open_at (relZariski _) fun z => ?_
    obtain ⟨_,_,hu,hz,m,_,_,_,hv,w,wr,e₁,e₂⟩ := h (ptMap a z)
    exact immersion_near_graph hdi hY hs (proper m B).separated hu hv e he w wr
      (ej.trans e₁) (by rw [← Category.assoc, ef, e₂]) _ hz

end OAI.NumberTheory.Langlands.AG.Cube
