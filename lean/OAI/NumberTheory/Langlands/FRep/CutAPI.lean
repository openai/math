module

public import OAI.NumberTheory.Langlands.FRep.WeightsBasic
public import OAI.NumberTheory.Langlands.FRep.Cut
public import OAI.NumberTheory.Langlands.FRep.SubquotAPI

/-!
# Weight cuts and filtrations

Basic algebra of cuts at a fixed comparison. Consequences include
uniqueness, strictness, pure graded pieces, and the characterization as
the unique finite filtration with graded weights given by the index.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

open Filter Function

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X Y Z : FRep (QpBar p) (AbsGal F)}
  {ι : QpBar p ≃+* ℂ} {j : ℤ} {A A' : X.Subrep} {B : Y.Subrep}

lemma IsWeightCut.mem (ha : X.IsWeightCut ι j A)
    (hY : Y.WeightsIn ι (Set.Iic j)) (f : Y.Hom X) (x : Y) :
    f x ∈ A := by
  apply (X.mkQ_eq_zero ..).mp
  let h : Y.Hom (X.quot A) := (X.mkQ A).comp f
  change h x = 0
  rw [hY.hom_eq_zero ha.high (Set.disjoint_left.mpr fun _ h => not_lt.mpr (Set.mem_Iic.mp h)) h]
  rfl

lemma IsWeightCut.le_of_low (ha : X.IsWeightCut ι j A)
    (h : (X.sub A').WeightsIn ι (Set.Iic j)) : A' ≤ A :=
  fun x hx => ha.mem h (X.subtype A') ⟨x,hx⟩

lemma IsWeightCut.fil_eq (ha : X.IsWeightCut ι j A) :
    X.weightFil ι j = A :=
  le_antisymm (sSup_le fun _ h => ha.le_of_low h) (le_sSup ha.low)

lemma IsWeightCut.unique (ha : X.IsWeightCut ι j A) (ha' : X.IsWeightCut ι j A') :
    A = A' :=
  ha.fil_eq.symm.trans ha'.fil_eq

lemma WeightsIn.cut_top (h : X.WeightsIn ι (Set.Iic j)) :
    X.IsWeightCut ι j ⊤ :=
  ⟨h.sub _, weightsIn_of_dim_eq_zero (by simp)⟩

lemma WeightsIn.cut_bot (h : X.WeightsIn ι (Set.Ioi j)) :
    X.IsWeightCut ι j ⊥ :=
  ⟨weightsIn_of_dim_eq_zero (by simp), h.quot _⟩

lemma IsWeightCut.map (ha : X.IsWeightCut ι j A)
    (f : X.Hom Y) (hf : Surjective f) : Y.IsWeightCut ι j (A.map f) := by
  constructor
  · exact ha.low.of_isSubquotient (Hom.isSubquotient _ (f.mapSub_surjective rfl))
  · exact ha.high.of_isSubquotient (Hom.isSubquotient _
      (f.mapQ_surjective (A.le_comap_map f) hf))

lemma IsWeightCut.comap (hb : Y.IsWeightCut ι j B)
    (f : X.Hom Y) (hf : Injective f) : X.IsWeightCut ι j (B.comap f) :=
  ⟨hb.low.of_embeds ⟨_, f.mapSub_injective le_rfl hf⟩,
   hb.high.of_embeds ⟨_, f.mapQ_injective rfl⟩⟩

/-- Strictness. -/
lemma IsWeightCut.strict (ha : X.IsWeightCut ι j A) (hb : Y.IsWeightCut ι j B)
    (f : X.Hom Y) : A.map f = f.range ⊓ B := by
  let i := Y.subtype f.range
  have eq := (ha.map _ f.rangeRestrict_surjective).unique (hb.comap i (Y.subtype_injective _))
  change A.map (i.comp f.rangeRestrict) = _
  rw [Subrepresentation.map_comp, eq, Subrepresentation.map_comap_eq, Y.range_subtype]

lemma IsWeightCut.gr (ha : X.IsWeightCut ι j A) (ha' : X.IsWeightCut ι (j-1) A') :
    (X.subquot A A').HasWeight ι j := by
  apply WeightsIn.hasWeight
  have l := ha.low.of_isSubquotient
    (Hom.isSubquotient _ (X.mkSubquot_surjective A A'))
  have h := ha'.high.of_embeds (X.embeds_subquot_quot A A')
  apply (l.inter h).mono
  simp only [Set.subset_def, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_singleton_iff]
  omega

namespace HasWeightFiltration

lemma gr (hx : X.HasWeightFiltration ι) (j) :
    (X.weightGr ι j).HasWeight ι j :=
  (hx.cut j).gr (hx.cut _)

lemma strict (hx : X.HasWeightFiltration ι) (hy : Y.HasWeightFiltration ι)
    (f : X.Hom Y) (j) : (X.weightFil ι j).map f = f.range ⊓ Y.weightFil ι j :=
  (hx.cut j).strict (hy.cut j) f

lemma fil_map (hx : X.HasWeightFiltration ι)
    (f : X.Hom Y) (hf : Surjective f) (j) :
    (X.weightFil ι j).map f = Y.weightFil ι j :=
  ((hx.cut j).map f hf).fil_eq.symm

lemma fil_comap (hy : Y.HasWeightFiltration ι)
    (f : X.Hom Y) (hf : Injective f) (j) :
    (Y.weightFil ι j).comap f = X.weightFil ι j :=
  ((hy.cut j).comap f hf).fil_eq.symm

lemma exact {i : X.Hom Y} {q : Y.Hom Z} (hy : Y.HasWeightFiltration ι)
    (h : ShortExact i q) (j : ℤ) :
    ShortExact
      (i.mapSubquot (X.weightFil ι j) (X.weightFil ι (j-1))
        (Y.weightFil ι j) (Y.weightFil ι (j-1))
        (hy.fil_comap i h.injective j).ge (hy.fil_comap i h.injective _).ge)
      (q.mapSubquot _ _ (Z.weightFil ι j) (Z.weightFil ι (j-1))
        (Subrepresentation.map_le_iff_le_comap.mp (hy.fil_map q h.surjective j).le)
        (Subrepresentation.map_le_iff_le_comap.mp (hy.fil_map q h.surjective _).le)) :=
  h.subquot (hy.fil_comap i h.injective _) (hy.fil_map q h.surjective _)
    (Y.weightFil_mono ι (by omega)) (hy.fil_comap i h.injective _) (hy.fil_map q h.surjective _)

end HasWeightFiltration

/-- Graded characterization: any finite increasing filtration whose graded
pieces have the prescribed weights yields the same cuts. -/
lemma isWeightCut_of_graded (f : ℤ → X.Subrep) (mono : Monotone f)
    (lo : ∀ᶠ j in atBot, f j = ⊥) (hi : ∀ᶠ j in atTop, f j = ⊤)
    (gr : ∀ j, (X.subquot (f j) (f (j-1))).HasWeight ι j)
    (j : ℤ) : X.IsWeightCut ι j (f j) := by
  constructor
  · obtain ⟨a,ha,le⟩ := (lo.and (eventually_le_atBot j)).exists
    induction j, le using Int.leInduction with
    | base => rw [ha]; exact weightsIn_of_dim_eq_zero (by simp)
    | succ j _ ih =>
      apply (X.ses_subquot (mono (show j ≤ j+1 by omega))).weightsIn_iff.mpr
      refine ⟨ih.mono (Set.Iic_subset_Iic.mpr (by omega)), ?_⟩
      simpa using (gr (j+1)).weightsIn (Set.mem_Iic.mpr le_rfl)
  · obtain ⟨a,ha,le⟩ := (hi.and (eventually_ge_atTop j)).exists
    induction j, le using Int.leInductionDown with
    | base => rw [ha]; exact weightsIn_of_dim_eq_zero (by simp)
    | pred j _ ih =>
      exact (X.ses_subquot_quot (mono (show j-1 ≤ j by omega))).weightsIn_iff.mpr
        ⟨(gr j).weightsIn (Set.mem_Ioi.mpr (by omega)),
          ih.mono (Set.Ioi_subset_Ioi (by omega))⟩

end OAI.NumberTheory.Langlands.FRep
