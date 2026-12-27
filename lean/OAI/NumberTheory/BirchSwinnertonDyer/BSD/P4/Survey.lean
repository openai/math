module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Bushel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RankCompare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.GeoJet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RankAdd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnBasis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.PackAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaJet

/-!
# Consequences: reading off subobjects, ranks and unary maps
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Log Module Pool

namespace Zest

variable {C : Context} {S X Y : Raw C.R.A} {p : Nat.Primes}
  {V W : Type} [AddCommGroup V] [Module ℚ_[p] V]
  [AddCommGroup W] [Module ℚ_[p] W]


local notation "rk" => P2.Realization.rankA C.R

lemma compare (b : Columns ℚ_[p] V (S.finite p) (X.finite p))
    (d : Columns ℚ_[p] V (S.finite p) (Y.finite p)) :
    (rk).mat X.proj ≤ (rk).mat Y.proj :=
  C.R.rankA_le_of_finite_retract p (b.map d .id) (d.map b .id)
    (b.col_ext fun v => by simp [Columns.col_map_assoc, Columns.col_map])

/-- Arithmetic rank read off at one finite realization. -/
public theorem rank (b : Columns ℚ_[p] V (S.finite p) (X.finite p)) :
    (rk).mat X.proj = (finrank ℚ_[p] V : ℝ) * (rk).mat S.proj := by
  classical
  obtain ⟨ι,_,a,_⟩ := b.span
  let F := dip C p
  let s := fun _ : ι => S
  let i := Raw.sumIncl s
  let r := Raw.sumProj s
  have ir (j) : i j ≫ r j = 𝟙 _ := Raw.sumIncl_proj ..
  have ij {j k} (e : j ≠ k) : i j ≫ r k = 0 := Raw.sumIncl_proj_ne e
  have total : ∑ j, r j ≫ i j = 𝟙 _ := Raw.sum_total ..
  let d : Columns ℚ_[p] V (F.obj S) (F.obj (Raw.sum s)) :=
    .ofBasis a (fun j => F.map (i j)) (fun j => F.map (r j))
      (fun j k => by
        rw [← F.map_comp]; split
        · subst k; rw [ir, F.map_id]
        · rw [ij (by assumption), F.map_zero])
      (by simp only [← F.map_comp, ← F.map_sum, total, F.map_id])
  rw [le_antisymm (compare b d) (compare d b), C.R.rankA_direct_sum i r ir (@ij) total,
    finrank_eq_card_basis a]
  change ∑ _ : ι, (rk).mat S.proj = _
  simp

local instance : (dip C p).Faithful := by
  have := Raw.faithful_baseChange _ C.R.W.aAQ_injective
  have := Raw.faithful_baseChange _ (C.R.af_injective p)
  exact inferInstanceAs (Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange (C.R.af p)).Faithful

variable {b : Columns ℚ_[p] V (S.finite p) (X.finite p)}
    {d : Columns ℚ_[p] W (S.finite p) (Y.finite p)}
    {U U' : Submodule ℚ_[p] V} {T : Submodule ℚ_[p] W}
    {e e' : X ⟶ X} {g : Y ⟶ Y}

/-- Nesting; includes idempotence and uniqueness of the split subobject. -/
public lemma contains (h : b.Crop U ((dip C p).map e)) (k : b.Crop U' ((dip C p).map e'))
    (w : U ≤ U') :
    e ≫ e' = e := by
  apply (dip C p).map_injective
  rw [Functor.map_comp]
  exact (h.lands.mono w).app_self k.left

/-- Preservation of such steps. -/
public lemma preserves {f : X ⟶ Y} (h : b.Crop U ((dip C p).map e))
    (k : d.Crop T ((dip C p).map g)) (c : b.Carries d U T ((dip C p).map f)) :
    (e ≫ f) ≫ g = e ≫ f := by
  apply (dip C p).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  exact (h.lands.thenLands c).app_self k.left

public theorem step_columns
    (h : b.Crop U ((dip C p).map e)) (z : e ≫ e = e) :
    ∃ c : Columns ℚ_[p] U (S.finite p) ((Raw.slice z).finite p),
      ∀ u, c.col u ≫ (dip C p).map (Raw.sliceInc z) = b.col (U.subtype u) := by
  obtain ⟨_,_,a,_⟩ := b.span
  have := Module.Finite.of_basis a
  refine Columns.Crop.exists_columns (r := (dip C p).map (Raw.sliceOut z)) ?_ ?_ U.subtype_injective
  · rw [Submodule.range_subtype, ← Functor.map_comp, Raw.sliceOut_inc]
    exact h
  · rw [← Functor.map_comp, Raw.sliceInc_out, (dip C p).map_id]

public theorem step_rank (h : b.Crop U ((dip C p).map e)) :
    (rk).mat e.matrix = (finrank ℚ_[p] U : ℝ) * (rk).mat S.proj :=
  rank (step_columns h (contains h h le_rfl)).choose

public theorem step_rank_unit
    {b : Columns ℚ_[p] V ((Raw.unit C.R.A).finite p) (X.finite p)}
    (h : b.Crop U ((dip C p).map e)) :
    (rk).mat e.matrix = finrank ℚ_[p] U := by
  rw [step_rank h, show (rk).mat (Raw.unit C.R.A).proj = 1 from (rk).scalar_one, mul_one]

/-- Chart consequence of crystalline integral bases: columns at
all basis vectors in the step, and rows at all basis covectors
restricted to the step, on the split piece. Applied with a filtered
basis this gives all its step coordinates in both directions. -/
public theorem step_integral
    {ι : Type} (a : Basis ι ℚ_[p] V) (basis : b.IntegralAt (C.R.fi p) a)
    (h : b.Crop U ((dip C p).map e)) (z : e ≫ e = e) :
    ∃ c : Columns ℚ_[p] U (S.finite p) ((Raw.slice z).finite p),
      (∀ u, c.col u ≫ (dip C p).map (Raw.sliceInc z) = b.col (U.subtype u)) ∧
      (∀ i (m : a i ∈ U), (c.col ⟨a i,m⟩).over (C.R.fi p)) ∧
      (∀ i, (c.row ((a.coord i).comp U.subtype)).over (C.R.fi p)) := by
  obtain ⟨c,k⟩ := step_columns h z
  refine ⟨c,k,fun i m => ?_,fun i => ?_⟩
  · have t : c.col ⟨a i,m⟩ = b.col (a i) ≫ (dip C p).map (Raw.sliceOut z) := by
      rw [show b.col (a i) = _ from (k ⟨a i,m⟩).symm, Category.assoc, ← Functor.map_comp,
        Raw.sliceInc_out, (dip C p).map_id, Category.comp_id]
    rw [t]
    exact (basis.col i).comp fun _ _ => C.R.af_aAQ_mem p _
  · have t : c.row ((a.coord i).comp U.subtype) =
        (dip C p).map (Raw.sliceInc z) ≫ b.row (a.coord i) :=
      c.col_ext fun _ => by rw [← Category.assoc, k, c.col_row, b.col_row]; rfl
    rw [t]
    exact Proj.Hom.over.comp (fun _ _ => C.R.af_aAQ_mem p _) (basis.row i)

end Zest

namespace Pool

open Pack

/-- Negative counterpart to `jetD_dmap`: geometric action in
dual coordinates. -/
public theorem jetN_nmap
    {C : Context} (P : Pool C) (U V : Primary)
    (p : Nat.Primes) (f : Coeff.GeoMap U.obj V.obj) (x : U.dR p)
    {ι : Type*} [Fintype ι] (a : ι → AlgebraicClosure ℚ)
    (y : ι → V.dR p) (h : f.DRFormula x a y) :
    (P.nmap U V f).finite p ≫ (P.jetN U p).row (Dual.eval ℚ_[p] _ x) =
      ∑ i, (P.jetN V p).row (Dual.eval ℚ_[p] _ (y i)) ≫
        (P.alphaHom (a i)).toFinite p := by
  apply (((P.has_nmap U V f).finite p).comp ((P.has_jetN U p).row _)).eq_of_eq
    ((armedFinite C p).sep P)
    (Patch.Has.sum _ (fun i _ =>
      ((P.has_jetN V p).row _).comp ((P.has_alphaHom (a i)).map (C.R.af p))))
  intro n
  rw [(P.trial n).jetN_nmap U V p f x a y h]
  exact Finset.sum_congr rfl (fun i _ => by rw [← Bead.alpha_jet _ _ (Or.inl rfl)])

end Pool

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
