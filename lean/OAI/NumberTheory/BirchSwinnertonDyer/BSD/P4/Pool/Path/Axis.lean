module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.PathCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.BetaCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MarkChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Real
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PathBand.Coarse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Replete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Shows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Choir
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Score
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Hook

/-!
# Left tests on fresh axes

Input to each slice on the double bead: the restriction of the unit.
The t-coefficient of the periods applied to this input reaches a
copy of the unit in H, yielding generation by left multipliers.
Varying the axis (and its auxiliary support for the unit retraction)
buys the commutations for determinant elimination.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Path

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Hodge Log _root_.CategoryTheory CategoryTheory P5.Lie

variable {C : Context} (B : Bead C) (P R : Pool C)
    (Y : GS ℚ) [Y.IsSplitSemiAV] (p : Nat.Primes)
    {ι : Type} (b : Module.Basis ι ℚ Y.Lie)


/-- Tangent coordinate as a de Rham row. -/
def dual (i : ι) : Module.Dual ℚ_[p] (Y.primary.dR p) :=
  ((Y.emptyMotive.tangentBasis p b).coord i).comp (Y.primary.tan p)

def col (i : ι) (j : Y.primary.obj.ι) :=
  Y.primary.betaCoeff p 2 (dual Y p b i) j

def qf (i : ι) (j : Y.primary.obj.ι) :=
  (B.jet p 2 (col Y p b i j)).coeHom

def qr (i : ι) :=
  (B.asc Y.primary 2).real ≫ B.period Y.emptyMotive (b.coord i) 2

abbrev bead (R : Pool C) := C.wide.on C R.head

abbrev ret := B.projH ≫ B.incH

abbrev Runs [Fintype ι] (s : Set ℝ) :=
  ((bead R).path Y.primary p 2).Slices Y.emptyMotive.labelRules
    (paint C s) (paint C R.supp) (P.J Y.primary).rational.proj (P.cp Y p b) (P.cr Y b)
    (fun i j => (qf (bead R) Y p b i j).matrix)
    (fun i => (qr (bead R) Y b i).matrix)
    (ret (bead R)).rational.matrix

/-- The second-layer parameter. -/
def t : GJet p 2 :=
  ContinuousMap.const _ (algebraMap _ _ (BDRPlus.t p))

def step := (B.jet p 2 (t p)).coeHom


variable [DecidableEq ι]

private theorem span_t (k : ι) :
    ∃ c : Y.primary.obj.ι → GJet p 2,
      ∀ i, ∑ j, col Y p b i j * c j = if i = k then t p else 0 := by
  obtain ⟨d,hd⟩ := Y.primary.tan_surjective p (Y.emptyMotive.tangentBasis p b k)
  obtain ⟨c,h⟩ := Y.primary.betaCoeff_span_t p 2 (Y.cof_weights p) d
  refine ⟨c,fun i => ?_⟩
  unfold col
  erw [h, dual, LinearMap.comp_apply, hd]
  by_cases he : i = k
  · subst k; simp [t]
  · simp [he]
    exact zero_smul ℚ_[p] (t p)

private theorem span_left (k : ι) :
    ∃ c : Y.primary.obj.ι → ((B.S 2).finite p ⟶ (B.S 2).finite p),
      (∀ j, (c j).over ((C.R.paletteFPlus p).live B.support)) ∧
      ∀ i, ∑ j, qf B Y p b i j ≫ c j = if k = i then step B p else 0 := by
  obtain ⟨c,h⟩ := span_t Y p b k
  refine ⟨fun j => (B.jet p 2 (c j)).coeHom, (fun _ => B.jet_over p 2 _),fun i => ?_⟩
  have hh : ∑ j, c j * col Y p b i j = if i = k then t p else 0 :=
    (Finset.sum_congr rfl (fun _ _ => mul_comm ..)).trans (h i)
  have e := congrArg (B.jet p 2) hh
  simp only [map_sum,map_mul,apply_ite,map_zero] at e
  simp only [eq_comm (a := k)]
  split
  · rename_i hi; rw [ite_eq_left hi] at e; exact e
  · rename_i hi; rw [ite_eq_right hi] at e; exact e


private theorem entries {X Y : Raw C.R.A} {f : X ⟶ Y}
    (hf : f.over (C.R.palette.live R.supp)) :
    Entries (paint C R.supp : Set _) f.rational.matrix :=
  fun i j => C.R.aAQ_mem_aqSupport.mpr (hf i j)

private abbrev U (C : Context) := Raw.unit C.R.A

@[reassoc] private theorem retract {X Y : Raw C.R.A} (F : Raw C.R.A ⥤ Raw (C.R.F p))
    {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 _) : F.map f ≫ F.map g = 𝟙 _ := by
  rw [← F.map_comp,h,F.map_id]

private theorem finite_over {X Y : Raw C.R.A} {f : X ⟶ Y}
    (hf : f.over (C.R.palette.live R.supp)) :
    ((Bead.rho C p).map f).over ((C.R.paletteFPlus p).live R.supp) :=
  fun i j => af_dye p R.supp (entries R hf i j)

private theorem tap_left :
    ∃ g : ((bead R).S 2).finite p ⟶ (Bead.rho C p).obj (U C),
      g.over ((C.R.paletteFPlus p).live R.supp) ∧
      (Bead.rho C p).map ((bead R).restriction 2) ≫ step (bead R) p ≫ g = 𝟙 _ := by
  let B := bead R
  let F := Bead.rho C p
  obtain ⟨r,h,hr⟩ := retract_head C.wide R C.lt_wide_charge
  obtain ⟨e,over,he⟩ := B.exists_layer_over p
  have e' : e.inv.over ((C.R.paletteFPlus p).live R.supp) :=
    fun i j => (C.R.paletteFPlus p).live.mono R.head_subset (over i j)
  have proj : B.projH.over (C.R.palette.live R.supp) :=
    fun i j => C.R.palette.live.mono R.head_subset (B.projH_over i j)
  refine ⟨F.map B.projH ≫ e.inv ≫ F.map r,
    (finite_over R p proj).comp (e'.comp (finite_over R p hr)),?_⟩
  change step B p = F.map _ ≫ e.hom ≫ F.map _ at he
  rw [he]
  simp only [Category.assoc]
  rw [retract_assoc p F B.layers.ir,Iso.hom_inv_id_assoc,
    ← Category.assoc,← F.map_comp,B.restriction_short,retract p F h]

private theorem diagonal :
    Proj.Hom.matrix (𝟙 ((Bead.rho C p).obj (U C))) = 1 := by
  change _ = (1 : Matrix Unit Unit _)
  ext ⟨⟩ ⟨⟩
  exact (cp_unit_diag p).trans (Matrix.one_apply_eq _).symm


variable [Fintype ι]

private theorem left {s : Set ℝ} (h : Runs P R Y p b s) :
    (C.R.lie p).LeftAxis (P.J Y.primary).rational.proj
      (P.cp Y p b) (P.cr Y b) (paint C s) (paint C R.supp) (dye C p R.supp) := by
  let f := (bead R).restriction 2
  have hf : f.over (C.R.palette.live R.supp) :=
    fun i j => C.R.palette.live.mono R.head_subset ((bead R).restriction_over 2 i j)
  obtain ⟨g,over,hg⟩ := tap_left R p
  choose c oc hc using span_left (bead R) Y p b
  have over' k j : (c k j).over ((C.R.paletteFPlus p).live R.supp) :=
    fun i i' => (C.R.paletteFPlus p).live.mono R.head_subset (oc k j i i')
  refine h.leftAxis (entries R hf) ⟨fun k j => (c k j ≫ g).matrix,
    (fun k j => (over' k j).comp over), fun k i => ?_⟩
  change ∑ j, (((Bead.rho C p).map f ≫ qf (bead R) Y p b i j) ≫ c k j ≫ g).matrix = _
  simp_rw [Category.assoc ((Bead.rho C p).map f),
    ← Category.assoc _ (c k _), ← Raw.matrix_sum, ← Preadditive.comp_sum,
    ← Preadditive.sum_comp,hc]
  split
  · rw [hg,diagonal]
  · rw [Limits.zero_comp,Limits.comp_zero]
    rfl


theorem concert
    (hr : ∀ R : Pool C, Disjoint P.supp R.supp →
      ∀ s, P.supp ⊆ s → R.supp ⊆ s → Runs P R Y p b s) :
    P.Choir p (P.J Y.primary).rational.proj (P.cp Y p b) (P.cr Y b) := by
  refine choir_of_score _ _ _ _ _ (fun R hd => ?_)
  obtain ⟨j,hj⟩ := Countable.exists_injective_nat ι
  refine Ops.score_of_axes ?_ ?_
    (C.R.paletteAQ.live.mono Set.subset_union_right)
    (fun i => paint C (R.sub (j i)).supp)
    (fun i => dye C p (R.sub (j i)).supp)
    (fun _ => C.R.paletteAQ.live.mono (R.sub_supp _))
    (fun _ => (C.R.paletteFPlus p).live.mono (R.sub_supp _))
    (fun _ _ => af_dye p _)
    (fun _ _ ne => (C.R.paletteFPlus p).live.commute (R.sub_disjoint (hj.ne ne)))
    (fun _ => stable_dye p _)
    (fun i => left _ _ _ _ _ (hr _ (hd.mono_right (R.sub_supp _)) _
      Set.subset_union_left ((R.sub_supp _).trans Set.subset_union_right)))
  · intro r hr i k
    rw [cp_apply]
    exact (C.R.paletteFPlus p).live.commute hd _ ((P.jetJ_over _ _).row _ _ _) _
      (af_dye p _ hr)
  · intro r hr i k
    exact (C.R.paletteFPlus p).live.commute hd _
      (af_dye p _ (C.R.aAQ_mem_aqSupport.mpr (P.overJ ..))) _ (af_dye p _ hr)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Path
