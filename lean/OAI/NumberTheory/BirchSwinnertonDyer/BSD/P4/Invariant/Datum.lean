module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Invariant

open Log P3 P3.Vol

/-- Axes in the model blocks of B, in physical coordinates. -/
abbrev footprint (B : Basin) : Set ℝ := physical (B.model.spread B.model.axes)

open Ban

/-- Intersect with a power of a subspace H. -/
def trip {P : Probe} [P.Saturated] {W : Ban ℝ P} {R : Type*} [Ring R]
    (ρ : R →+* End W) (X : Raw R) (H : W.Space) : ((evalRaw ρ).obj X).Space :=
  ⨅ i, H.pull (evalProj ρ X i)

structure Datum (B : Basin) where
  /-- The invariant subquotient. -/
  base : FlagOn B.R.W.arch
  base_pres {f : End B.R.W.arch} (h : f ∈ B.R.realSupport (footprint B)) :
    base.bundle.Pres base.bundle f
  /-- Trip to each depth slot by intersection. -/
  slot (X : Raw (End B.R.W.arch)) :
    FlagOn ((evalRaw (RingHom.id _)).obj X)
  slot_hi (X) : (slot X).bundle.hi = trip _ X base.bundle.hi
  slot_lo (X) : (slot X).bundle.lo = trip _ X base.bundle.lo

namespace Datum

variable {B : Basin} (d : Datum B)

abbrev main := d.base.bundle
abbrev Y := d.main.Y
def degree : ℝ := d.Y.dim

theorem Y_finite : d.Y.Finite := FlagBan.Y_finite B.R.W.finite

theorem degree_nonneg : 0 ≤ d.degree := dim_nonneg _

theorem degree_le_one : d.degree ≤ 1 :=
  (FlagBan.Y_dim_le B.R.W.finite).trans B.R.W_dim.le

theorem main_pres {f : End B.R.W.arch} (h : f ∈ B.R.realSupport (footprint B)) :
    d.main.Pres d.main f := d.base_pres h

section eval
variable {R : Type*} [Ring R] (ρ : R →+* End B.R.W.arch)

abbrev eval (X : Raw R) :=
  FlagBan.mk ((evalRaw ρ).obj X) (d.slot ((Raw.baseChange ρ).obj X))

theorem eval_hi (X : Raw R) : (d.eval ρ X).hi = trip ρ X d.main.hi :=
  d.slot_hi _

theorem eval_lo (X : Raw R) : (d.eval ρ X).lo = trip ρ X d.main.lo :=
  d.slot_lo _

theorem eval_main_proj (X : Raw R) (i) :
    (d.eval ρ X).Pres d.main (evalProj ρ X i) := by
  constructor
  · rw [eval_hi, Space.push_le_iff_le_pull]
    exact iInf_le _ i
  · rw [eval_lo, Space.push_le_iff_le_pull]
    exact iInf_le _ i

variable {ρ}

theorem eval_pres_of_proj {X : Raw R} {Z : FlagBan ℝ _}
    {f : Z.obj ⟶ (evalRaw ρ).obj X} (h : ∀ i, Z.Pres d.main (f ≫ evalProj ρ X i)) :
    Z.Pres (d.eval ρ X) f := by
  constructor
  · rw [eval_hi]
    refine le_iInf fun i => ?_
    rw [← Space.push_le_iff_le_pull, ← Space.push_comp]
    exact (h i).1
  · rw [eval_lo]
    refine le_iInf fun i => ?_
    rw [← Space.push_le_iff_le_pull, ← Space.push_comp]
    exact (h i).2

theorem eval_pres_of_corner_mem {R' : Type*} [Ring R']
    {ρ' : R' →+* End B.R.W.arch} {X : Raw R} {Z : Raw R'}
    {f : (evalRaw ρ).obj X ⟶ (evalRaw ρ').obj Z}
    (h : ∀ i j, (evalIncl ρ X i ≫ f ≫ evalProj ρ' Z j : End B.R.W.arch) ∈
      B.R.realSupport (footprint B)) :
    (d.eval ρ X).Pres (d.eval ρ' Z) f := by
  refine d.eval_pres_of_proj (fun j => ?_)
  rw [← Category.id_comp (f ≫ _)]
  rw [show 𝟙 ((evalRaw ρ).obj X) = ∑ i, evalProj ρ X i ≫ evalIncl ρ X i from
    (rawFrame ρ X).total.symm, Preadditive.sum_comp]
  refine FlagBan.Pres.sum _ fun i _ => ?_
  rw [Category.assoc]
  exact (d.eval_main_proj ρ X i).comp (d.main_pres (h i j))

theorem eval_main_incl {X : Raw R}
    (h : X.over ((B.R.realSupport (footprint B)).toSubring.comap ρ)) (i) :
    d.main.Pres (d.eval ρ X) (evalIncl ρ X i) := by
  refine d.eval_pres_of_proj (fun j => ?_)
  rw [evalIncl_proj]
  exact d.main_pres (h j i)

theorem eval_pres {X Z : Raw R} {f : X ⟶ Z}
    (h : f.over ((B.R.realSupport (footprint B)).toSubring.comap ρ)) :
    (d.eval ρ X).Pres (d.eval ρ Z) ((evalRaw ρ).map f) := by
  refine d.eval_pres_of_corner_mem fun i j => ?_
  rw [evalIncl_map_proj]
  exact h j i

def evalUnitIso (ρ : R →+* End B.R.W.arch) :
    d.eval ρ (Raw.unit R) ≅ d.main :=
  FlagBan.isoOfPres (rawFrame ρ _).unitIso
    (d.eval_main_proj ρ (Raw.unit R) ()) (d.eval_main_incl (ρ := ρ) (X := Raw.unit R) (by
      rintro ⟨⟩ ⟨⟩
      rw [show (Raw.unit R).proj () () = 1 from Matrix.one_apply_eq _]
      exact Subring.one_mem _) ())

end eval

abbrev raw (X : Raw B.R.W.A) := d.eval B.R.W.actArchA X

theorem raw_main_proj (X : Raw B.R.W.A) (i) :
    (d.raw X).Pres d.main (evalProj B.R.W.actArchA X i) :=
  d.eval_main_proj _ X i

theorem raw_main_incl {X : Raw B.R.W.A} (h : X.over (B.R.Asupport (footprint B))) (i) :
    d.main.Pres (d.raw X) (evalIncl B.R.W.actArchA X i) :=
  d.eval_main_incl h i

theorem raw_pres {X Z : Raw B.R.W.A} {f : X ⟶ Z} (h : f.over (B.R.Asupport (footprint B))) :
    (d.raw X).Pres (d.raw Z) ((evalRaw B.R.W.actArchA).map f) :=
  d.eval_pres h

theorem raw_pres_of_corner_mem {X Z : Raw B.R.W.A}
    {f : (evalRaw B.R.W.actArchA).obj X ⟶ (evalRaw B.R.W.actArchA).obj Z}
    (h : ∀ i j, (evalIncl B.R.W.actArchA X i ≫ f ≫
      evalProj B.R.W.actArchA Z j : End B.R.W.arch) ∈ B.R.realSupport (footprint B)) :
    (d.raw X).Pres (d.raw Z) f :=
  d.eval_pres_of_corner_mem h

def unitIso : d.raw (Raw.unit _) ≅ d.main :=
  d.evalUnitIso _

end Datum

section
variable {P : Probe} [P.Saturated] {W : Ban ℝ P} {R : Type*} [Ring R]
  (ρ : R →+* End W) (X : Raw R)

theorem trip_mono : Monotone (trip ρ X) :=
  fun _ _ h => iInf_mono fun _ => Space.pull_mono _ h

theorem trip_top : trip ρ X ⊤ = ⊤ := by simp [trip]

theorem trip_bot : trip ρ X ⊥ = ⊥ := by
  rw [← Space.range_ι (trip ρ X ⊥), range_eq_bot_iff]
  apply (rawFrame ρ X).proj_ext
  intro i
  rw [Limits.zero_comp, ← le_ker_iff, ← Space.pull_bot]
  exact iInf_le _ i

end

namespace Datum

variable (B : Basin)

/-- Trivial flags throughout (so recovers W). -/
def trivial : Datum B where
  base := FlagBan.trivFlag _
  base_pres {_} _ := by simp [FlagBan.Pres]
  slot _ := FlagBan.trivFlag _
  slot_hi _ := by rw [FlagBan.hi_trivFlag, FlagBan.hi_trivFlag, trip_top]
  slot_lo _ := by rw [FlagBan.lo_trivFlag, FlagBan.lo_trivFlag, trip_bot]

@[simp] theorem trivial_degree : (trivial B).degree = 1 := B.R.W_dim

/-- Stable under the supported real operators. -/
def RealStable (H : B.R.W.arch.Space) : Prop :=
  ∀ f ∈ B.R.realSupport (footprint B), H.push f ≤ H

variable {B} {L H : B.R.W.arch.Space} (e : L ≤ H) (hL : RealStable B L) (hH : RealStable B H)

/-- Present a given invariant pair. -/
def ofStable (e : L ≤ H) (hL : RealStable B L) (hH : RealStable B H) : Datum B where
  base := FlagBan.standard L H
  base_pres {f} hf := by
    rw [FlagBan.Pres, FlagBan.hi_standard, FlagBan.lo_standard e]
    exact ⟨hH _ hf, hL _ hf⟩
  slot X := FlagBan.standard (trip _ X L) (trip _ X H)
  slot_hi X := by rw [FlagBan.hi_standard, FlagBan.hi_standard]
  slot_lo X := by rw [FlagBan.lo_standard (trip_mono _ X e), FlagBan.lo_standard e]

theorem ofStable_hi : (ofStable e hL hH).main.hi = H := FlagBan.hi_standard _ _
theorem ofStable_lo : (ofStable e hL hH).main.lo = L := FlagBan.lo_standard e

end Datum

end BSD.P4.Invariant

end OAI.NumberTheory.BirchSwinnertonDyer
