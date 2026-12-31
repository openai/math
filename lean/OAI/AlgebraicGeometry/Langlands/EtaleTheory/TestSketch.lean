module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TestChart
public import OAI.NumberTheory.Langlands.AG.MorphismsAPI
public import OAI.NumberTheory.Langlands.AG.Grass.API

import OAI.NumberTheory.Langlands.AG.Translate
import OAI.NumberTheory.Langlands.AG.AffinePart
import OAI.NumberTheory.Langlands.AG.DenseGraph
import OAI.NumberTheory.Langlands.AG.Preirreducible
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.QC.FreeRank

/-! # Building a test chart, up to the ideal calculation -/

open CategoryTheory

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

open AG Space

variable {K : Type} [Field K] {X P : Space ℤ}

public structure TestSketch (s : X ⟶ spec K) (r : P ⟶ spec K) (v : spec K ⟶ P) where
  Y : Space ℤ
  p : Y ⟶ X
  f : Y ⟶ P
  over : p ≫ s = f ≫ r
  proper : Proper (p ≫ s)
  reduced : Reduced Y
  irreducible : IrreducibleSpace Y.Pt
  dim_eq : dim Y = dim X
  dominant : DenseRange (ptMap f)
  W : Space ℤ
  j : W ⟶ P
  open_j : OpenImm j
  node : spec K ⟶ W
  through : node ≫ j = v
  U : Space ℤ
  i : U ⟶ Y
  a : U ⟶ W
  sq : IsPullback i a f j
  finite : FiniteMap a
  etale : Etale a
  surj : Function.Surjective (ptMap a)
  open_x : OpenImm (i ≫ p)
  iso_x : IsPullback i (𝟙 _) p (i ≫ p)

lemma sketch {s : X ⟶ spec K} {r : P ⟶ spec K} {v : spec K ⟶ P}
    (hp : Proper s) (hr : Reduced X) (hi : IrreducibleSpace X.Pt)
    (hP : Proper r) [IrreducibleSpace P.Pt] {U W : Space ℤ}
    {u : U ⟶ X} {j : W ⟶ P} (hu : OpenImm u) (hj : OpenImm j)
    (hn : Nonempty W.Pt) {a : U ⟶ W} (ha : FiniteMap a)
    (he : Etale a) (hs : Function.Surjective (ptMap a))
    (w : u ≫ s = (a ≫ j) ≫ r) {z} (hz : z ≫ j = v) :
    Nonempty (TestSketch s r v) := by
  obtain ⟨Y,i,p,f,hY,hiy,hf,h,dy,hd,sq,ev⟩ :=
    dense_graph (Field.toIsField K) hp hr hi hP.finiteType hP.separated hu hs.nonempty w
  have hsq := (hu.base sq.flip).immersion.isPullback_dense hd hY hf.separated hj ha.proper ev
  have ep : i ≫ p = u := sq.w
  have d : DenseRange (ptMap f) :=
    (hj.isOpen.dense (Set.range_nonempty _)).mono (by
      rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := hs x
      exact ⟨_,hsq.pt_comm y⟩)
  subst u
  exact ⟨⟨_,_,_,h,h.symm ▸ hf.comp hP,hY,hiy,dy,d,_,_,hj,_,hz,_,_,_,hsq,ha,he,hs,hu,sq⟩⟩

public lemma testSketch [ProperFiniteAPI ℤ] [Grass.API] [IsAlgClosed K]
    {s : X ⟶ spec K} (hp : Proper s) (hr : Reduced X) (hi : IrreducibleSpace X.Pt)
    {d : ℕ} (hd : dim X = d) {ι : Type} [Finite ι] (hc : Nat.card ι = d + 1)
    {v : spec K ⟶ ProjSpace (spec K) ι} (hv : v ≫ ProjSpace.π _ _ = 𝟙 _) :
    Proper (ProjSpace.π (spec K) ι) ∧ Nonempty (TestSketch s (ProjSpace.π _ _) v) := by
  obtain ⟨_,_,_,_,_,hu,hc',hn,ha,he,hs,w⟩ := affine_part hp hr hi hd
  obtain ⟨j,hj,ej,z,hz⟩ := ProjSpace.translate hc hc' hn hv
  have hP : Proper (ProjSpace.π (spec K) ι) :=
    Grass.proper_π (M := QC.free _ ι) (fun _ x => ((QC.free_hasRank _ _).isBundle x).finite) 1
  have : Nonempty ι := Nat.card_pos_iff.mp (by rw [hc]; omega) |>.1
  have := ProjSpace.irreducible (spec K) ι
  exact ⟨hP, sketch hp hr hi hP hu hj hn ha he hs (by rw [Category.assoc, ej, w]) hz⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
