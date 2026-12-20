module
public import OAI.NumberTheory.BSD.C12.Amp.Diagonal
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
import OAI.NumberTheory.BSD.C12.Amp.Site
import OAI.NumberTheory.BSD.AG.FMat.Vec
import OAI.NumberTheory.BSD.AG.Stage.SubCoord
import OAI.NumberTheory.BSD.AG.Widths.Row
import OAI.NumberTheory.BSD.AG.Widths.Sq

/-!
# Diagonal partnering at external products

Suppose H is an exact external-product realization with semistable,
positive-rank base. Suppose the first factor is on divided axes.
For each such axis suppose a witness good row on the second factor,
such that their difference-square has zero degree increment in H.
Then the first factor is semistable at **every** width.
-/

public section
namespace OAI.NumberTheory.BSD.BLex.IsBox₂

open AG Curve stage AC
open RankCircuits.EC (Geo)

private theorem exists_subst {s : Scope} {v : Axis → MarkRow}
    (hv : ∀ i ∈ s, GoodRow i.color (v i)) :
    ∃ W : Width, GoodSubst W ∧ ∀ i ∈ s, W.rf i = v i := by
  let W := ∑ i ∈ s, FMat.rowAt i (v i)
  have he : ∀ i ∈ s, W.rf i = v i := by
    intro i hi
    dsimp only [W]; rw [FMat.rf_sum, Finset.sum_eq_single_of_mem i hi, FMat.rf_rowAt]
    exact fun _ _ h => FMat.rf_rowAt_of_ne (Ne.symm h) _
  refine ⟨W, .of_rows (fun i => ?_), he⟩
  by_cases hi : i ∈ s
  · rw [he i hi]; exact hv i hi
  · have h0 : W.rf i = 0 := by
      dsimp only [W]; rw [FMat.rf_sum]
      exact Finset.sum_eq_zero fun j hj => FMat.rf_rowAt_of_ne (by rintro rfl; contradiction) _
    rw [h0]
    exact .zero

variable {E : Geo} {s r t : Scope} {A : AC} [A.Tensor]
variable {F : BLex (widthChart E s) A} {G : BLex (widthChart E r) A}
  {H : BLex (widthChart E t) A}

private theorem exists_split (x : IsBox₂ F G H)
    (f : AG.Hom (stage E Kalg true r) (stage E Kalg true s))
    (W : Width) :
    let L := tagLine E s W
    let p := resize E Kalg true t s
    let q := resize E Kalg true t r
    ∃ C, Nonempty (H.sec (L.pull p - L.pull (f.comp q)) ≅ᵦ F.eval W ⊗ᵦ C) := by
  intro L p q
  let M := -(L.pull f)
  let U := L.pull p - L.pull (f.comp q)
  have hU : U = L.pull p + M.pull q := by unfold U M; rw [Line.neg_pull, sub_eq_add_neg]; rfl
  exact ⟨G.sec M, ⟨x.via (.ofTag W) (.ofVB M.vb) (.ofVB U.vb)
    (Line.partsFrame₂ _ _ hU).iso⟩⟩

variable [SetupAPI] [CubeAPI] [GradeAPI]

omit [CubeAPI] [SetupAPI] [A.Tensor] in
private theorem exists_null
    (hs : s ⊆ t) (hr : r ⊆ t) (hd : AllDiv s)
    (hw : ∀ i ∈ s, ∃ v, GoodRowIn r i.color v ∧
      (H.eval (FMat.outer (i.row - v))).mass = H.base.mass)
    (h : Line.IsDegree H.delta) :
    let p := resize E Kalg true t s
    let q := resize E Kalg true t r
    let b := stage.base E Kalg true s
    ∃ f : AG.Hom (stage E Kalg true r) (stage E Kalg true s),
      b.comp p = b.comp (f.comp q) ∧
      ∀ i ∈ s, H.delta ((θ (i.color.geo E)).pull
        ((coord E Kalg true s i).comp p - (coord E Kalg true s i).comp (f.comp q))) = 0 := by
  intro p q b
  choose! v hv hmv using hw
  obtain ⟨N,hN,e⟩ := exists_subst fun i hi => (hv i hi).1
  let f := stage.sub E Kalg.I true r true s N
  refine ⟨f,rfl,?_⟩
  intro i hi
  have hi' := hd hi
  have hv' := hv i hi
  have hrw := (GoodRowIn.axis (hs hi) rfl hi').sub (hv'.mono hr)
  have ep : (coord E Kalg true s i).comp p - (coord E Kalg true s i).comp (f.comp q) =
      row E Kalg.I true t i.color (i.row - v i) := by
    rw [← AG.Hom.comp_assoc, coord_comp_sub hN.toAGSubst hi, e i hi,
      row_comp_resize hv'.2, coord_comp_resize hi,
      row_sub (i.goodRow hi').toAGRow hv'.1.toAGRow, row_axis]
  rw [ep]
  have hh := rel_line_outer E Kalg.I t hrw.1.toAGRow (.inl Kalg.I_sq)
    hrw.1.toRealRow.pureRow
  rw [← h.iso hh.iso]
  exact sub_eq_zero.mpr (((H.evalIso hrw.outer).mass_eq).symm.trans (hmv i hi))

private theorem residual_of_null
    (hx : H.Exact) (hX : (widthChart E t).X.HasLines)
    (hd : AllDiv s) (hpos : 0 < H.base.rank) (hzero : H.base.residual = 0)
    (W : Width)
    {p q : AG.Hom (stage E Kalg true t) (stage E Kalg true s)}
    (h : (stage.base E Kalg true s).comp p = (stage.base E Kalg true s).comp q ∧
      ∀ i ∈ s, H.delta ((θ (i.color.geo E)).pull
        ((coord E Kalg true s i).comp p - (coord E Kalg true s i).comp q)) = 0)
    (he : ∃ C, Nonempty (H.sec ((tagLine E s W).pull p - (tagLine E s W).pull q) ≅ᵦ
      F.eval W ⊗ᵦ C)) :
    (F.eval W).residual = 0 := by
  obtain ⟨C,⟨e⟩⟩ := he
  refine hx.diagonal_partner (u := Kalg.I) (W := roundWidth s W) hX hd h.1 h.2 hzero e ?_
  have hz : 0 < (F.eval W).rank * C.rank := by
    rw [← Bundle.rank_tens, ← e.rank_eq, hx.rank_sec hX]
    exact hpos
  exact pos_of_mul_pos_right hz (F.eval W).rank_nonneg

/-- Zero residual at every tag by partnering each axis against a spectator row. -/
theorem residual_of_partner (x : IsBox₂ F G H) (hx : H.Exact)
    (hpos : 0 < H.base.rank) (hzero : H.base.residual = 0)
    (hs : s ⊆ t) (hr : r ⊆ t) (hd : AllDiv s)
    (hw : ∀ i ∈ s, ∃ v, GoodRowIn r i.color v ∧
      (H.eval (FMat.outer (i.row - v))).mass = H.base.mass)
    (W : Width) :
    (F.eval W).residual = 0 := by
  have hX : (widthChart E t).X.HasLines := Line.Setup.Good.hasLines (setup_good E Kalg true t)
  exact Exists.elim (exists_null hs hr hd hw (hx.isDegree hX))
    (fun f hf => residual_of_null hx hX hd hpos hzero W hf (exists_split x f W))

end OAI.NumberTheory.BSD.BLex.IsBox₂
