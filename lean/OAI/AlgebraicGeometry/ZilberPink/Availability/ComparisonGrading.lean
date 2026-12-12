module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.TensorGrading
public import OAI.AlgebraicGeometry.ZilberPink.Availability.DiagramMaps
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Specialization
import OAI.AlgebraicGeometry.ZilberPink.Availability.BoundedFiltrations

/-!
# de Rham filtration vs comparison grading
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open PeriodBounds Function
open FlagInterpolation MarkedSystems.FormalFlags

variable {i j : Type} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
variable {R : Diagram}

namespace ComparisonFamily

structure GradingCompatibility (X : ComparisonFamily R i) (p : R.Pick) (F : ModuleFlag R.K i) : Prop where
  casts : ∃ m, Casts (X.H p) m
  eq : push (X.P p).val (F.vecScale (R.σ p)) = quiescent (X.H p)

namespace GradingCompatibility

variable {X : ComparisonFamily R i} {Y : ComparisonFamily R j} {p : R.Pick}
variable {F : ModuleFlag R.K i} {F₂ : ModuleFlag R.K j}

lemma iff :
    X.GradingCompatibility p F ↔ (∃ m, Casts (X.H p) m) ∧
      F.vecScale (R.σ p) = push (X.P p)⁻¹.val (quiescent (X.H p)) := by
  constructor
  · rintro ⟨c,e⟩
    refine ⟨c,?_⟩
    rw [← e, ← push_mul, Units.inv_mul, push_one]
  · rintro ⟨c,e⟩
    refine ⟨c,?_⟩
    rw [e, ← push_mul, Units.mul_inv, push_one]

lemma unique {F' : ModuleFlag R.K i} (h : X.GradingCompatibility p F) (h' : X.GradingCompatibility p F') : F = F' := by
  apply ModuleFlag.scale_injective (R.σ p)
  rw [(iff.mp h).2, (iff.mp h').2]

lemma iff_hue :
    X.GradingCompatibility p F ↔ ∃ (g : GL i R.C) (d : i → ℤ), DiagonalGrading (X.H p) g d ∧
      F.vecScale (R.σ p) = framed ((X.P p)⁻¹ * g).val d := by
  have key {g : GL i R.C} {d} (h : DiagonalGrading (X.H p) g d) :
      push (X.P p)⁻¹.val (quiescent (X.H p)) = framed ((X.P p)⁻¹ * g).val d := by
    rw [h.read]
    exact (push_mul _ _ (std d)).symm
  rw [iff]
  constructor
  · rintro ⟨⟨_,g,d,h,_⟩,e⟩
    exact ⟨g,d,h,e.trans (key h)⟩
  · rintro ⟨g,d,h,e⟩
    refine ⟨⟨Finset.univ.sup (fun i => (d i).natAbs),g,d,h,?_⟩,
      e.trans (key h).symm⟩
    intro i
    have := Finset.le_sup (f := fun i => (d i).natAbs) (Finset.mem_univ i)
    omega

lemma good (h : X.GradingCompatibility p F) : F.Good := by
  obtain ⟨_,_,_,e⟩ := iff_hue.mp h
  rw [← ModuleFlag.scale_good (R.σ p), e]
  exact ModuleFlag.frame_good (Units.isUnit _) _

lemma unit (p : R.Pick) : (ComparisonFamily.unit R).GradingCompatibility p (ModuleFlag.jump 0) := by
  refine ⟨⟨_,Casts.one⟩,?_⟩
  change push 1 _ = quiescent 1
  rw [FlagGeneration.scale_jump, push_one, quiescent_one]

lemma sum (hx : X.GradingCompatibility p F) (hy : Y.GradingCompatibility p F₂) :
    (X.sum Y).GradingCompatibility p (F.plus F₂) := by
  obtain ⟨_,_,x,e⟩ := iff_hue.mp hx
  obtain ⟨_,_,y,f⟩ := iff_hue.mp hy
  refine iff_hue.mpr ⟨_,_,x.sum y,?_⟩
  rw [ModuleFlag.scale_plus, e, f, FlagGeneration.plus_framed]
  simp only [ComparisonFamily.sum, ← map_inv, ← _root_.map_mul]
  rfl

lemma tensor (hx : X.GradingCompatibility p F) (hy : Y.GradingCompatibility p F₂) :
    (X.tensor Y).GradingCompatibility p (F.tensor F₂) := by
  obtain ⟨_,_,x,e⟩ := iff_hue.mp hx
  obtain ⟨_,_,y,f⟩ := iff_hue.mp hy
  refine iff_hue.mpr ⟨_,_,x.tensor y,?_⟩
  rw [FlagGeneration.scale_tensor, e, f, FlagGeneration.tensor_framed]
  simp only [ComparisonFamily.tensor, ← map_inv, ← _root_.map_mul]
  rfl

lemma dual (hx : X.GradingCompatibility p F) : X.dual.GradingCompatibility p (FlagGeneration.dualF F) := by
  obtain ⟨_,_,x,e⟩ := iff_hue.mp hx
  refine iff_hue.mpr ⟨_,_,x.dual,?_⟩
  rw [FlagGeneration.scale_dual, e, FlagGeneration.dual_framed]
  simp only [ComparisonFamily.dual, ← map_inv, ← _root_.map_mul]

variable {f : Matrix j i R.K}

lemma comap (hy : Y.GradingCompatibility p F₂) (h : X.GoodMap Y f) (hi : Injective f.mulVec) :
    X.GradingCompatibility p (F₂.comap f) := by
  obtain ⟨b,d,h⟩ := h
  have i : Injective ((b p).map (Rat.castHom R.C)).mulVec := by
    rwa [h.betti,minj_betti]
  obtain ⟨⟨_,y⟩,e⟩ := iff.mp hy
  have x := y.of_inj (h.H p) i
  refine iff.mpr ⟨⟨_,x⟩,?_⟩
  obtain ⟨_,hl⟩ := minj_iff_leftInverse.mp i
  obtain ⟨_,_,k⟩ := x.split_left y (h.H p) (P := fun _ => True) (fun _ _ _ => trivial) trivial hl
  rw [ModuleFlag.scale_comap,e]
  exact (k.act_left (msq_inv (h.P p))).pull_eq

lemma map (hx : X.GradingCompatibility p F) (h : X.GoodMap Y f) (hs : Surjective f.mulVec) :
    Y.GradingCompatibility p (F.map f) := by
  have := (hx.dual.comap h.dual (minj_transpose.mpr hs)).dual
  rw [FlagGeneration.dualF_comap, FlagGeneration.dualF_dualF, transpose_transpose] at this
  exact this

lemma comap_eq (hx : X.GradingCompatibility p F) (hy : Y.GradingCompatibility p F₂) (h : X.GoodMap Y f)
    (hi : Injective f.mulVec) : F₂.comap f = F :=
  (hy.comap h hi).unique hx

lemma map_eq (hx : X.GradingCompatibility p F) (hy : Y.GradingCompatibility p F₂) (h : X.GoodMap Y f)
    (hs : Surjective f.mulVec) : F.map f = F₂ :=
  (hx.map h hs).unique hy

lemma maps (hx : X.GradingCompatibility p F) (hy : Y.GradingCompatibility p F₂) (h : X.GoodMap Y f) :
    F.map f ≤ F₂ := by
  suffices (F.map f).vecScale (R.σ p) ≤ F₂.vecScale (R.σ p) from
    fun i => (vecSpan_le_vecSpan_iff _).mp (this i)
  obtain ⟨b,d,h⟩ := h
  obtain ⟨⟨_,x⟩,ex⟩ := iff.mp hx
  obtain ⟨⟨_,y⟩,ey⟩ := iff.mp hy
  rw [ModuleFlag.scale_map,ex,ey]
  change push _ _ ≤ _
  rw [← push_mul, msq_inv (h.P p), push_mul]
  have := push_le.mpr (x.maps y (h.H p))
  exact fun i => Submodule.map_mono (this i)

end GradingCompatibility
end ComparisonFamily
end OAI.AlgebraicGeometry.ZilberPink.Availability
