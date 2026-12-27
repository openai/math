module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Geometric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieExact

/-!
# Lie coordinates over number field
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient

open _root_.CategoryTheory CategoryTheory P4 Pool Log Module

variable {K : Type} [Field K] [NumberField K]
  {G H : GS K} (a : Ambient ℚ G) (b : Ambient ℚ H)
  {C : Context} (P : Pool C) (j : K →ₐ[ℚ] AlgebraicClosure ℚ)


section
variable (V : GS ℚ) [V.IsSplitSemiAV]

def sky : Inlet (color P j) (V.LieOver K) (P.J V.primary).rational :=
  let c := Module.finBasis ℚ V.Lie
  Inlet.basis (V.lieBasisOver K c) (color P j) (fun i => (P.lie V.emptyMotive).col (c i))

lemma sky_extend (x : V.Lie) :
    (sky P j V).col (V.lieExtend K x) = (P.lie V.emptyMotive).col x := by
  simp only [sky, Inlet.basis_col,V.lieBasisOver_repr,color_rat,
    Linear.smul_comp,Category.id_comp]
  exact (P.lie V.emptyMotive).sum_col _ x


lemma sky_full : (sky P j V).Full := by
  let c := Module.finBasis ℚ V.Lie
  let f := P.lie V.emptyMotive
  have h (n) : (sky P j V).col (V.lieBasisOver K c n) = (color P j).scalar 1 ≫ f.col (c n) := by
    rw [V.lieBasisOver_apply,sky_extend,color_one,Category.id_comp]
  constructor
  · refine Inlet.free_frame _ _ _ (fun n => f.row (c.coord n)) (fun _ => h) ?_ ?_
    · intro m n; rw [f.col_row]; by_cases m=n <;> simp [*]
    · intro _ _ ne; exact (ne rfl).elim
  · exact Inlet.spans_frame _ _ _ _ (fun _ => h) (f.total c)
      (by rw [Fintype.sum_unique,color_one])

lemma sky_row (x u) :
    (sky P j V).col x ≫ (P.lie V.emptyMotive).row u =
      (color P j).scalar (V.lieDualOver K u x) := by
  induction x using lie_induction with
  | extend x =>
    rw [sky_extend,Columns.col_row,V.lieDualOver_lieExtend,color_rat]
  | smul r x ih =>
    rw [← Inlet.smul,map_smul,smul_eq_mul,Category.assoc,ih,Timbre.mul]
  | add x y hx hy => rw [map_add,Preadditive.add_comp,hx,hy,map_add,map_add]


variable {V} {W : GS ℚ} [W.IsSplitSemiAV]

lemma sky_geo (f : V.HomOver W K) (x) :
    (sky P j V).col x ≫ (geoJ P j f).rational =
      (sky P j W).col (f.lie x) := by
  induction x using lie_induction with
  | add x y hx hy => rw [map_add,Preadditive.add_comp,hx,hy,map_add,map_add]
  | smul r x ih =>
    rw [← Inlet.smul,map_smul f.lie,Category.assoc,ih,Inlet.smul]
  | extend x =>
    apply (P.lie W.emptyMotive).row_ext
    intro u
    rw [sky_row,sky_extend,Category.assoc]
    refine (P.lie_geo_empty (f.mapOver j) x u).trans ?_
    rw [← V.lieMapOver_lieExtend j, f.mapOver_lie,W.lieDualOver_lieMapOver]
    rfl
end

lemma lie_inj : Function.Injective a.u.lie := GS.injective_lie _ a.injective

lemma lie_exact : Function.Exact a.u.lie a.q.lie := GS.exact_lie _ _ a.exact

abbrev jk := (a.jKer P j).map (Raw.baseChange C.R.W.aAQ)

def window : Inlet (color P j) G.Lie (a.quotient P j).rational :=
  (a.jk P j).inlet (sky P j a.Y) a.u.lie

@[reassoc]
lemma window_i (x) :
    (a.window P j).col x ≫ (a.jKer P j).i.rational =
      (sky P j a.Y).col (a.u.lie x) :=
  (a.jk P j).inlet_i (sky_geo P j a.q) a.lie_exact.apply_apply_eq_zero x


theorem window_full : (a.window P j).Full := by
  have y := sky_full P j a.Y
  have h := (a.jk P j).coordinates (F := fun _ => a.window P j)
    y.free y.spans (sky_full P j a.A.toGS).free
    (fun _ => a.u.lie) (fun _ => a.q.lie)
    (fun _ => a.window_i P j) (fun _ => sky_geo P j a.q)
    (fun _ => a.lie_inj) (fun _ => a.lie_exact)
  exact ⟨h.1,h.2⟩

variable (f : G ⟶ H) (g : a.Y.HomOver b.Y K)
  (h : a.u ≫ g = f ≫ b.u)

lemma rat_comp {X Y Z : Raw C.R.A} (i : X ⟶ Y) (k : Y ⟶ Z) :
    (i ≫ k).rational = i.rational ≫ k.rational := Functor.map_comp ..

include h in
@[reassoc]
theorem window_naturality (x) :
    (a.window P j).col x ≫ (a.resJ b P j g).rational =
      (b.window P j).col (f.lie x) := by
  unfold resJ SplitK.restrict
  rw [rat_comp,rat_comp,window_i_assoc,← Category.assoc,
      sky_geo,← LinearMap.comp_apply,← comp_lie,h]
  rfl

/-! ## Rows -/

def skyRow (V : GS ℚ) [V.IsSplitSemiAV] (u) := (sky_full P j V).row u

def pane (u) := (a.window_full P j).row u

@[reassoc]
lemma col_pane (x u) :
    (a.window P j).col x ≫ a.pane P j u = (color P j).scalar (u x) :=
  (a.window_full P j).col_row ..

lemma pane_eq {u : Dual K G.Lie} {v : Dual K (a.Y.LieOver K)}
    (e : ∀ x, v (a.u.lie x) = u x) :
    a.pane P j u = (a.jKer P j).i.rational ≫ skyRow P j a.Y v := by
  refine (a.window_full P j).ext fun x => ?_

  rw [col_pane,window_i_assoc,skyRow,Inlet.Full.col_row,e]

/-- Window row explicitly in terms of a row on the rational variety.
Any covector is a linear combination of these tests. -/
lemma pane_rat (v : Dual ℚ a.Y.Lie) :
    a.pane P j ((a.Y.lieDualOver K v).comp a.u.lie) =
      (a.jKer P j).i.rational ≫ (P.lie a.Y.emptyMotive).row v := by
  refine (a.window_full P j).ext fun x => ?_
  rw [col_pane,window_i_assoc,sky_row]
  rfl

lemma extend_row (u : Dual K G.Lie) :
    ∃ v : Dual K (a.Y.LieOver K), ∀ x, v (a.u.lie x) = u x := by
  obtain ⟨t,ht⟩ := a.u.lie.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr a.lie_inj)
  exact ⟨u.comp t,fun x => congrArg u (DFunLike.congr_fun ht x)⟩


lemma skyRow_formula (V : GS ℚ) [V.IsSplitSemiAV] {ι : Type} [Fintype ι]
    (c : Basis ι ℚ V.Lie) (v : Dual K (V.LieOver K)) :
    skyRow P j V v = ∑ i, (P.lie V.emptyMotive).row (c.coord i) ≫
      (color P j).scalar (v (V.lieExtend K (c i))) := by
  conv =>
    lhs
    rw [← Category.id_comp (skyRow ..), ← (P.lie V.emptyMotive).total c,
      Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc,← sky_extend P j V,skyRow,Inlet.Full.col_row]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient
