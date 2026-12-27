module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.ArchDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochSemi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Swing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AbsoluteIce
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Common _root_.CategoryTheory CategoryTheory Log Lambda
open GS Module Proj.Hom
variable {C : Context} (P : Pool C)

section
variable {X Y Z : GS ℚ} [X.IsSplitSemiAV] [Y.IsSplitSemiAV] [Z.IsSplitSemiAV]

local notation "Ω" => AlgebraicClosure ℚ

/-- Action over ℚ. -/
def lieMap : (X ⟶ Y) →+ ((P.J X.primary).rational ⟶ (P.J Y.primary).rational) :=
  AddMonoidHom.mk' (fun f => P.lieArrow (f.baseChange Ω)) (fun f g =>
    map_add (P.lieArrow) (f.baseChange Ω) (g.baseChange Ω))

lemma lieMap_arrow (f : X ⟶ Y) :
    P.lieMap f = P.lieArrow (f.baseChange Ω) := rfl

lemma lieMap_j (f : X ⟶ Y) :
    P.lieMap f = (P.mapJ (⟨f.cof⟩ : X.primary ⟶ Y.primary)).rational := by
  rw [lieMap_arrow,lieArrow_apply,NatHom.baseChange_geoCof]; rfl

lemma lieMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.lieMap (f ≫ g) = P.lieMap f ≫ P.lieMap g :=
  P.lieArrow_comp (f.baseChange Ω) (g.baseChange Ω)

lemma lieMap_id : P.lieMap (𝟙 X) = 𝟙 _ :=
  P.lieArrow_id

lemma archLie_map (f : X ⟶ Y) (x) :
    (P.archLie X.emptyMotive).col x ≫ (P.lieMap f).toReal =
      (P.archLie Y.emptyMotive).col (f.lie x) := by
  rw [lieMap_j]
  exact P.archLie_col_map f (OneMotive.isMap_empty _ _ _ _) x

lemma finLie_map (p) (f : X ⟶ Y) (x) :
    (P.finLie X.emptyMotive p).col x ≫ (P.lieMap f).toFinite p =
      (P.finLie Y.emptyMotive p).col (f.lie x) := by
  refine (P.finLie Y.emptyMotive p).row_ext (fun u => ?_)
  rw [Category.assoc,Columns.col_row,lieMap_arrow,lieArrow_apply]
  refine (P.finLie_geo p (f.baseChange Ω) x u).trans ?_
  rw [NatHom.baseChange_lie,f.lieOver_lieExtend,Y.lieDualOver_lieExtend,
    Algebra.algebraMap_eq_smul_one,alphaHom_smul,alphaHom_one,toFinite_rat,toFinite_id]

private lemma stamp_ses (i : X ⟶ Y) (q : Y ⟶ Z)
    (e : Y.Lie ≃ₗ[ℚ] X.Lie × Z.Lie)
    (hi : ∀ x, i.lie x = e.symm (x,0))
    (hq : ∀ z, q.lie (e.symm (0,z)) = z)
    (s : Wide.Splits (P.lieMap i) (P.lieMap q)) :
    P.stamp Y = P.stamp X + P.stamp Z := by
  let a := finBasis ℚ X.Lie
  let c := finBasis ℚ Z.Lie
  let b := (a.prod c).map e.symm
  rw [← lieFrame_key P Y b, ← lieFrame_key P X a, ← lieFrame_key P Z c]
  apply Frame.key_ses _ _ _ _ _ s (.refl _)
  · intro j
    rw [lieFrame_arch_col,lieFrame_arch_col,archLie_map,hi]
    simp [b]
  · intro j
    rw [lieFrame_arch_col,lieFrame_arch_col,archLie_map]
    simp [b,hq]
  · intro p j
    rw [lieFrame_fin_col,lieFrame_fin_col,finLie_map,hi]
    simp [b]
  · intro p j
    rw [lieFrame_fin_col,lieFrame_fin_col,finLie_map]
    simp [b,hq]

end

theorem stamp_exact {X Y Z : GS ℚ} [X.IsSplitTorus] [Y.IsSplitSemiAV] [Z.IsSplitSemiAV]
    {i : X ⟶ Y} {q : Y ⟶ Z} (h : SmoothExact i q) :
    P.stamp Y = P.stamp X + P.stamp Z := by
  obtain ⟨t,ht⟩ := q.lie.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h.surjective_lie)
  obtain ⟨e,hi,hq⟩ := h.exact_lie.splitSurjectiveEquiv h.injective_lie ⟨t,ht⟩
  apply P.stamp_ses i q e (fun x => DFunLike.congr_fun hi x)
  · intro z
    rw [hq,LinearMap.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply]
    rfl
  · rw [lieMap_j,lieMap_j]
    obtain ⟨s⟩ := P.splitsJ (⟨i.cof⟩ : X.primary ⟶ Y.primary) (⟨q.cof⟩ : Y.primary ⟶ Z.primary)
      (Ambient.designated_of_exact h)
    exact ⟨s.map (Raw.baseChange C.R.W.aAQ)⟩

theorem stamp_prod (X Y : GS ℚ) [X.IsSplitSemiAV] [Y.IsSplitSemiAV] :
    P.stamp (X.prod Y) = P.stamp X + P.stamp Y := by
  refine P.stamp_ses (prodInl X Y) (prodSnd X Y) (lieProd X Y)
    (fun _ => rfl) (fun _ => rfl) ?_
  exact ⟨{
    r := P.lieMap (prodFst X Y)
    s := P.lieMap (prodInr X Y)
    zero := by rw [← lieMap_comp]; exact map_zero _
    i_r := by rw [← lieMap_comp]; exact P.lieMap_id
    s_p := by rw [← lieMap_comp]; exact P.lieMap_id
    total := by rw [← lieMap_comp, ← lieMap_comp, ← map_add, prod_total, lieMap_id]
  }⟩

theorem stamp_trivial : P.stamp (GS.trivial ℚ) = 0 :=
  (add_eq_right.mp (P.stamp_exact (SmoothExact.right (GS.trivial ℚ))).symm)

theorem stamp_iso {X Y : GS ℚ} [X.IsSplitSemiAV] [Y.IsSplitSemiAV] (e : X ≅ Y) :
    P.stamp X = P.stamp Y :=
  P.stamp_rational (NatHom.IsIsogeny.of_isIso e.hom)

theorem stamp_pi {ι : Type} [fi : Fintype ι] (Y : ι → GS ℚ) [∀ i, (Y i).IsSplitSemiAV] :
    P.stamp (GS.pi Y) = ∑ i, P.stamp (Y i) := by
  revert ι
  apply Fintype.induction_empty_option
  · intro ι κ _ e ih Y _
    let := Fintype.ofEquiv κ e.symm
    rw [P.stamp_iso (piReindex Y e),ih]
    exact e.sum_comp (fun i => P.stamp (Y i))
  · intro Y _
    rw [P.stamp_iso (piEmpty Y),stamp_trivial,Fintype.sum_empty]
  · intro ι _ ih Y _
    rw [P.stamp_iso (piOption Y),stamp_prod,ih,Fintype.sum_option]

theorem stamp_splitTorus (ι : Type) [Fintype ι] :
    P.stamp (splitTorus ℚ ι) = Fintype.card ι • P.stamp (Gm ℚ) := by
  change P.stamp (GS.pi (fun _ : ι => Gm ℚ)) = _
  rw [stamp_pi, Finset.sum_const,Finset.card_univ]

theorem stamp_decomp (Y : GS ℚ) [hY : Y.IsSplitSemiAV] :
    ∃ (A : AV ℚ) (r : ℕ), P.stamp Y = P.stamp A.toGS + r • P.stamp (Gm ℚ) := by
  obtain ⟨T,A,i,p,hT,h⟩ := hY.exists_split_extension
  obtain ⟨r,⟨e⟩⟩ := hT.split
  exact ⟨A,r,by rw [P.stamp_exact h, P.stamp_iso e,stamp_splitTorus,Fintype.card_fin,add_comm]⟩

theorem stamp_bloch (A : AV ℚ) [A.BlochSetup] :
    P.stamp A.G = P.stamp A.toGS + A.rank • P.stamp (Gm ℚ) := by
  rw [P.stamp_exact (A.bloch_smoothExact A.classG),stamp_splitTorus,Fintype.card_fin,add_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
