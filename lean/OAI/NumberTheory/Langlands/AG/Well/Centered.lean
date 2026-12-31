module

public import OAI.NumberTheory.Langlands.AG.Well
public import OAI.NumberTheory.Langlands.AG.SupMul.Coords.CoordEuler
public import OAI.NumberTheory.Langlands.AG.EulerAt
public import OAI.NumberTheory.Langlands.AG.SpaceBase
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.Separated

/-! # Normalized local Euler calculation at an isolated zero -/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Well

open Space QC SupMul locus

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable {X Y : Space k} {ι : Type}

/-- A tuple of functions cuts to a marked point, normalized with multiplicity 1
in the Chow orientation. -/
structure Centered (α : Op (toPt X)) (x : ι → (QC.unit X).Sec)
    (l : List ι) (o : pt k ⟶ X) : Prop where
  rep : BRep (toPt X)
  range : Set.range (ptMap o) = zeros x l
  cost :
    α.thenAs (eulerList x l) (Subsingleton.elim _ (toPt _)) =
      (Op.unit (pt k)).post (lift o (fun _ ↦ range.le ⟨_, rfl⟩)) (Subsingleton.elim ..)

namespace Centered

open Langlands

variable [CycleAPI k] [FlatAPI k] [TotalChowAPI k]
variable {α : Op (toPt X)} {x : ι → (QC.unit X).Sec}
variable {l : List ι} {o : pt k ⟶ X} {o' : pt k ⟶ Y} {f : Y ⟶ X}

omit [ChowBM k] [Biv (Space k)] [Orientation k] [CycleAPI k] [FlatAPI k] [TotalChowAPI k] in
private lemma rank (X : Space k) : (QC.unit X).HasRank 1 := (Line.one X).isLine

lemma of_coords (hc : Coords (toPt X) x l)
    (ho : ∀ (A : CommAlgCat.{0} k) i, i ∈ l → (x i).eval (o.app (A := A) ()) = 0) :
    Centered (flatOp (toPt X)) x l o := by
  obtain ⟨w, ew, tz, hw⟩ := hc.normalize
  have := hc.smooth
  have h : w ≫ incl _ = o := Space.hom_ext fun _ _ ↦ hc.ext _ _ rfl
    (fun i hi ↦ (tz _ _ i hi).trans (ho _ i hi).symm)
  have r : Set.range (ptMap o) = zeros x l := by
    apply Set.Subset.antisymm
    · rw [← h]
      rintro _ ⟨p, rfl⟩
      rw [ptMap_comp]
      exact locus.mem _
    · intro p
      induction p using Pt.inductionField with
      | point K u =>
        intro hu
        refine ⟨point (X := pt k) (A := CommAlgCat.of k K) () ⊥, ?_⟩
        have e : o.app () = u := hc.ext _ _ rfl (fun i hi ↦ (ho _ i hi).trans
          ((Sec.zeroSet_field _ _).mp ((mem_zeros ..).mp hu i hi)).symm)
        erw [ptMap_point, e]
  refine ⟨this.rep, r, ?_⟩
  subst o
  exact hw

private lemma after (h : Centered α x l o) (hf : BRep f) (β : Op f) :
    let R := pbEq f (zeros_pull x l f).symm
    (α.thenAs β (Subsingleton.elim _ (toPt _))).thenAs
      (eulerList (fun i ↦ (x i).pull f) l) (Subsingleton.elim _ (toPt _)) =
    ((Op.unit (pt k)).post (lift o (fun _ ↦ h.range.le ⟨_, rfl⟩))
      (f := toPt _) (Subsingleton.elim ..)).thenAs (β.base R.flip)
        (Subsingleton.elim ..) := by
  intro R
  have hs := (proper (closed_zeros (rank _).isBundle x l)).rep
  rw [← h.cost, ← eulerList_pull (rank _) x l f]
  rw [Op.assoc _ _ _ h.rep hf (hs.base R) _ _ rfl (Subsingleton.elim ..),
    Op.interchange _ _ hs hf R R.w rfl,
    ← Op.assoc _ _ _ h.rep hs (hf.base R.flip) (Subsingleton.elim _ (toPt _))
      (Subsingleton.elim ..) R.w]

lemma equiv (h : Centered α x l o) (hf : BEquiv f) (hi : Function.Injective (ptMap f))
    (e : o' ≫ f = o) :
    Centered (α.thenAs hf.op (Subsingleton.elim ..)) (fun i ↦ (x i).pull f) l o' := by
  have r : Set.range (ptMap o') = zeros (fun i ↦ (x i).pull f) l := by
    rw [zeros_pull, ← h.range, ← e]
    ext p
    simp [Set.mem_range, hi.eq_iff]
  have R := pbEq f (zeros_pull x l f).symm
  have hr := hf.base R.flip
  have hd := (proper (closed_zeros (rank _).isBundle x l)).rep.comp h.rep
  refine ⟨hf.proper.rep.comp h.rep, r, ?_⟩
  apply (Op.post_bijective hd hr (Subsingleton.elim ..)).1
  dsimp only
  erw [h.after hf.proper.rep hf.op, hf.op_base,
    Op.thenEquiv_post hd hr,
    Op.post_post _ (.of_comp (g := toPt _)
      (by exact BProper.id _) (hr.proper.rep.comp hd)) hr.proper hd _ _ (Subsingleton.elim ..)]
  subst o
  rfl

lemma flat (h : Centered α x l o) {n} (hf : BFlat f n)
    (s : IsPullback o' (𝟙 _) f o) :
    Centered (α.thenAs (flatOp f) (Subsingleton.elim ..)) (fun i ↦ (x i).pull f) l o' := by
  have r : Set.range (ptMap o') = zeros (fun i ↦ (x i).pull f) l := by
    rw [zeros_pull, ← h.range, s.range_ptMap]
  have R := pbEq f (zeros_pull x l f).symm
  let k₁ := lift o (fun _ ↦ h.range.le ⟨_, rfl⟩)
  let k₂ := lift o' (fun _ ↦ r.le ⟨_, rfl⟩)
  have t : IsPullback k₂ (𝟙 _) (locus.map f (zeros_pull x l f).le) k₁ :=
    .of_right (by exact s) ((cancel_mono (incl _)).mp (by exact s.w)) R.flip
  have hd := (proper (closed_zeros (rank _).isBundle x l)).rep.comp h.rep
  have hk : BProper k₁ := .of_comp (by exact BProper.id _) hd
  refine ⟨hf.rep.comp h.rep, r, ?_⟩
  erw [h.after hf.rep, flatOp_base hf R.flip,
    Op.post_thenAs _ _ hk hd (hf.base R.flip).rep t _ _ (Subsingleton.elim _ (𝟙 _))
      (Subsingleton.elim ..),
    flatOp_base (hf.base R.flip) t, flatOp_id, Op.thenAs_unit _ (.id _)]
  rfl

end Centered

variable [CycleAPI k] [FlatAPI k] [EulerAPI k]

private lemma eval_at [Good X] [Good Y] {s} (L : Line X) (D : L.sheaf.Sec)
    (hs : D.zeroSet ⊆ s) (i : Y ⟶ X) (hi : Carries i s) (z : CH X) (β : A X) :
    (SupMul.act β (eulerOn D s)).eval z =
      push hi.map (A.cap i β ((eulerAt D i).eval z)) := by
  rw [← eulerAt_map L.isLine D hi hs]
  change (Op.thenAs _ _ _).eval z = _
  rw [Op.thenAs_eval _ _ _ (proper hi.closed).rep,
    Op.post_eval _ hi.bequiv.proper (proper hi.closed).rep]
  exact congrArg _ (A.act_cap (eulerAt D i) (.id_horiz i) (𝟙 X) β z)

variable [ChartChow k] [ECyAPI k] [ChartDimAPI k] [CarrierAPI k]
variable [EulerOnAPI k] [ChernAPI k] [Good (pt k)] [Inputs k] [Finite ι]

/-- Euler calculation for a modification class over a centered chart.
`z` is a top class on Y lifting the orientation of X. `U` covers the
full-dimensional components generically. `F` is the fiber over the center. -/
lemma Centered.bill {α : Op (toPt X)} {x : ι → (QC.unit X).Sec} {l : List ι}
    {o : pt k ⟶ X} (hc : Centered α x l o) (hall : ∀ i, i ∈ l) (hl : l ≠ [])
    [Good Y] (hx : PerfectQP X) (hy : PerfectQP Y) {f : Y ⟶ X} (hf : BProper f)
    {F : Space k} [Good F] (i : F ⟶ Y) (sq : IsPullback i (toPt F) f o)
    {m} (hd : DimLE Y m) {U} (hu : IsOpen U) (htop : ∀ p, HasDim p m → p ∈ U)
    {z : CH Y} (hz : z ∈ grade Y m)
    {c : CH (pt k)} (he : push f z = α.eval c)
    (L : Line Y) (D : L.sheaf.Sec) (hg : U ⊆ D.nonvanishing)
    (hs : D.zeroSet ⊆ Set.range (ptMap i))
    (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (ha : Agree U (QIdeal.span (fun i ↦ (Sec.pullUnit (x i) f)^n i))
      (QIdeal.Stamp.ofSec L D).ideal)
    : push (toPt F) (A.cap i ((-c1 L) ^ (l.length - 1)) ((eulerAt D i).eval z)) =
      ((l.map n).prod : ℚ) • c := by
  have := hx.good
  have := hx.qcSepScheme
  have ho : ClosedImm o := .of_comp (by exact ClosedImm.of_isIso (𝟙 _)) QcSepScheme.separated
  have hco : Carries o (zeros x l) := hc.range ▸ ho.carries
  let y := fun i ↦ Sec.pullUnit (x i) f
  have e : zeros y l = ptMap f ⁻¹' zeros x l := zeros_pull x l f
  have hi : Carries i (zeros y l) := e.symm ▸ hco.base sq.flip
  have hs' : D.zeroSet ⊆ zeros y l := hs.trans (Set.range_subset_iff.mpr hi.mem)
  have h := residual hy hd hu htop hz L D hg y n hn l hall hl ha hs'
  rw [eval_at L D hs' i hi] at h
  have r := pbEq f e.symm
  have := locus.good hco.closed
  have := locus.good hi.closed
  apply (hco.bequiv.bijective (.id_horiz _)).1
  rw [map_smul, push_push_eq (hf.base sq) hco.bequiv.proper
    (show toPt F ≫ hco.map = hi.map ≫ locus.map (t := zeros x l) f e.le from
      (cancel_mono (incl _)).mp sq.w.symm),
    push_comp hi.bequiv.proper (hf.base r.flip), ← h]
  have nat : push (locus.map (t := zeros x l) f e.le) ((eulerList y l).eval z) =
      (eulerList x l).eval (push f z) := by
    have ey : (eulerList x l).base r = eulerList y l :=
      eulerList_pull (rank _) x l f
    rw [← ey, Op.base_eval]
    exact ((eulerList x l).natural r (.id_horiz _) hf (Category.comp_id _)
      (Category.comp_id _) r.w z).symm
  rw [Op.eval, Op.smul_act]
  change push _ (((l.map n).prod : ℚ) • ((eulerList y l).eval z)) = _
  rw [map_smul, nat, he, ← Op.thenAs_eval _ _ (Subsingleton.elim _ (toPt _))
    (proper hco.closed).rep, hc.cost]
  erw [Op.post_eval _ hco.bequiv.proper ((proper hco.closed).rep.comp hc.rep), Op.unit_eval]

end OAI.NumberTheory.Langlands.AG.Well
