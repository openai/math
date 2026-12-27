module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RawTrunc

/-!
# Truncation triangles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory CategoryTheory.Limits

variable {X Y : Land} {A B C : Box X} {i j k : ℤ}
  {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A}

/--
A (weak) truncation triangle cutting after degree `i`.
The standard choices come from `tau` and `low`.
-/
structure Cut (i : ℤ) (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ A) : Prop
    extends Triangle f g h where
  boundL : A.LE i
  boundR : C.GE (i+1)

namespace Cut
variable (s : Cut i f g h)
include s

theorem Hmap_zero : Hmap h = 0 :=
  s.boundR.raw.raw s.boundL.raw (show i-(i+1) < 1 by omega) s.dh.deg_Hmap

theorem monic : (Hmap f).Monic := by
  intro x
  rw [injective_iff_map_eq_zero]
  intro a e
  obtain ⟨c,rfl⟩ := (s.left.hmap s.dh x a).mp e
  rw [s.Hmap_zero]
  rfl

theorem epic : (Hmap g).Epic := by
  intro x c
  refine (s.right.hmap s.dg x c).mp ?_
  rw [s.Hmap_zero]
  rfl

theorem ses : (Hmap f).SES (Hmap g) :=
  ⟨s.df.closed_Hmap, s.dg.closed_Hmap, s.monic, s.middle.hmap s.df, s.epic⟩

theorem vanishesL (b : B.Vanishes k) : A.Vanishes k :=
  s.monic.vanishes₀ s.df.deg_Hmap b.raw
theorem vanishesR (b : B.Vanishes k) : C.Vanishes k :=
  s.epic.vanishes₀ s.dg.deg_Hmap b.raw

theorem geL (b : B.GE k) : A.GE k :=
  s.monic.ge₀ s.df.deg_Hmap b.raw
theorem geR (b : B.GE k) : C.GE k :=
  s.epic.ge₀ s.dg.deg_Hmap b.raw

theorem leL (b : B.LE k) : A.LE k :=
  s.monic.le₀ s.df.deg_Hmap b.raw
theorem leR (b : B.LE k) : C.LE k :=
  s.epic.le₀ s.dg.deg_Hmap b.raw

theorem singleL (b : B.Single k) : A.Single k :=
  s.monic.single₀ s.df.deg_Hmap b.raw
theorem singleR (b : B.Single k) : C.Single k :=
  s.epic.single₀ s.dg.deg_Hmap b.raw

theorem isoL_iff : IsIso f ↔ B.LE i :=
  ⟨fun _ ↦ (s.df.le_iff₀ _).mp s.boundL,
    fun b ↦ s.les.isIso_iff.mpr (s.boundR.isZero (s.leR b) (by omega))⟩

theorem isoR_iff : IsIso g ↔ B.GE (i+1) :=
  ⟨fun _ ↦ (s.dg.ge_iff₀ _).mpr s.boundR,
    fun b ↦ s.les.rotate.isIso_iff.mpr ((s.geL b).isZero s.boundL (by omega))⟩

theorem zeroL_iff : IsZero A ↔ B.GE (i+1) :=
  s.les.rotate.isIso_iff.symm.trans s.isoR_iff

theorem zeroR_iff : IsZero C ↔ B.LE i :=
  s.les.isIso_iff.symm.trans s.isoL_iff

end Cut

section
variable (i : ℤ) (A : Box X)

/-- Truncation through degree `i`, using cycles. -/
abbrev τle : Box X := (A.tau i).sub

/-- Complementary quotient to `τle`. -/
abbrev τgt : Box X := (A.tau i).quot

def τin : τle i A ⟶ A := dcl (A.tau i).ι
def τout : A ⟶ τgt i A := dcl (A.tau i).π
def τδ : τgt i A ⟶ τle i A := (A.tau i).ses.δ

theorem τtriangle : Triangle (τin i A) (τout i A) (τδ i A) :=
  (A.tau i).ses.triangle

theorem rawLE_τle : (τle i A).RawLE i := A.rawLE_tau i

theorem le_τle : (τle i A).LE i := (rawLE_τle i A).derived

theorem ge_τgt : (τgt i A).GE (i+1) := by
  intro x n e
  rcases lt_or_eq_of_le (show n ≤ i by omega) with e'|en
  · exact (A.rawGE_tau_quot i).derived x e'
  subst n
  rw [DG.vanishes_H_iff]
  intro c d hc
  suffices c = 0 by rw [this]; exact DG.boundary_zero _
  obtain ⟨a,da,rfl⟩ := (A.tau i).epic_π.lift_deg (A.tau i).closed_π.deg x d
  rw [sub_zero] at da
  refine ((A.tau i).π_eq_zero ..).mpr (da.mem_tau le_rfl ?_)
  apply da.d.eq_zero_of_tau _ (show i < i+1 by omega)
  exact ((A.tau i).π_eq_zero ..).mp ((((A.tau i).closed_π.hom x).d_apply₀ a).symm.trans hc)

theorem τcut : Cut i (τin i A) (τout i A) (τδ i A) :=
  ⟨τtriangle i A, le_τle i A, ge_τgt i A⟩

@[simp] theorem deg_τin : Deg 0 (τin i A) := (τcut i A).df
@[simp] theorem deg_τout : Deg 0 (τout i A) := (τcut i A).dg
@[simp] theorem deg_τδ : Deg 1 (τδ i A) := (τcut i A).dh

/-- Alternate truncation beginning in degree `i`. -/
abbrev τge : Box X := (A.low i).quot

def toGE : A ⟶ τge i A := dcl (A.low i).π

theorem rawGE_τge : (τge i A).RawGE i := A.rawGE_low_quot i

theorem lowCut :
    Cut (i-1) (dcl (A.low i).ι) (toGE i A) (A.low i).ses.δ :=
  ⟨(A.low i).ses.triangle, fun _ ↦ DG.low_H_le ..,
    by rw [sub_add_cancel]; exact (rawGE_τge i A).derived⟩

@[simp] theorem deg_toGE : Deg 0 (toGE i A) := (lowCut i A).dg

end

theorem LE.iso_τin (a : A.LE i) : IsIso (τin i A) :=
  (τcut i A).isoL_iff.mpr a

theorem GE.iso_τout (a : A.GE (i+1)) : IsIso (τout i A) :=
  (τcut i A).isoR_iff.mpr a

theorem GE.iso_toGE (a : A.GE i) : IsIso (toGE i A) :=
  (lowCut i A).isoR_iff.mpr (by simpa using a)

theorem LE.qi_tau (a : A.LE i) : (A.tau i).ι.QI 0 :=
  (A.tau i).closed_ι.qi_iff.mpr a.iso_τin

theorem GE.qi_low (a : A.GE i) : (A.low i).π.QI 0 :=
  (A.low i).closed_π.qi_iff.mpr a.iso_toGE

theorem pb_τin (p : Y ⟶ X) : pb p (τin i A) = τin i (pull p A) :=
  pb_dcl p (A.tau i).closed_ι.cyc

theorem pb_τout (p : Y ⟶ X) : pb p (τout i A) = τout i (pull p A) :=
  pb_dcl p (A.tau i).closed_π.cyc

theorem pb_τδ (p : Y ⟶ X) : pb p (τδ i A) = τδ i (pull p A) :=
  (A.tau i).ses.pb_δ p

theorem pb_toGE (p : Y ⟶ X) : pb p (toGE i A) = toGE i (pull p A) :=
  pb_dcl p (A.low i).closed_π.cyc

/-! ## Orthogonality -/

private theorem zero_raw (a : A.RawLE i) (b : B.RawGE j) (df : Deg k f)
    (h : i+k < j) : f = 0 := by
  rw [← cancel_mono (dcl B.embed),zero_comp]
  obtain ⟨u,cu,e⟩ := df.exists_rep
  rw [← e,a.raw b.resolve (show k < j-i by omega) cu.deg,dcl_zero]

theorem Deg.zero_of_bounds (df : Deg k f) (a : A.LE i) (b : B.GE j)
    (h : i+k < j) : f = 0 := by
  have := a.iso_τin
  have := b.iso_toGE
  rw [← cancel_mono (toGE j B),zero_comp,← cancel_epi (τin i A),comp_zero]
  exact zero_raw (rawLE_τle i A) (rawGE_τge j B)
    ((deg_τin ..).compL (df.compR (deg_toGE ..))) h

theorem LE.ge_D (a : A.LE i) (b : B.GE j) : (A.D B).GE (j-i) :=
  fun _ _ _ d ↦ Deg.zero_of_bounds d a b (by omega)

theorem ge_of_orthogonal
    (h : ∀ T : Box X, T.LE (i-1) → ∀ f : T ⟶ A, Deg 0 f → f = 0) :
    A.GE i := by
  have s := τcut (i-1) A
  have z := h _ s.boundL _ s.df
  suffices IsZero (τle (i-1) A) by simpa using s.zeroL_iff.mp this
  rw [isZero_iff]
  intro x
  refine DG.acyclic_iff.mpr fun a ↦ s.monic x ?_
  rw [z,map_zero]; rfl

theorem le_of_orthogonal
    (h : ∀ T : Box X, T.GE (i+1) → ∀ f : A ⟶ T, Deg 0 f → f = 0) :
    A.LE i := by
  have s := τcut i A
  have z := h _ s.boundR _ s.dg
  refine s.zeroR_iff.mp (isZero_iff.mpr fun x ↦ DG.acyclic_iff.mpr fun a ↦ ?_)
  obtain ⟨a,rfl⟩ := s.epic x a
  rw [z,map_zero]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
