module
public import OAI.NumberTheory.EllipticRank.Dense.Canopy
public import OAI.NumberTheory.RankCircuits.Rectangle.Tariff

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX NumberField
open scoped Classical
set_option synthInstance.maxSize 4096

namespace Kit

variable {K L : Type} [Field K] [NumberField K] [Fintype L]
  (k : Kit K)

def table (A : Matrix L L K) : Matrix (L × Arch K) (L × Arch K) ℤ :=
  LinearMap.toMatrix' <| ((((k.coord L).toAddMonoidHom.comp (Track.act A)).comp
    (k.coord L).symm.toAddMonoidHom)).toIntLinearMap

theorem table_coord (A : Matrix L L K) (x) :
    (k.table A).mulVec (k.coord L x) = k.coord L (Track.act A x) := by
  rw [table, LinearMap.toMatrix'_mulVec]
  change k.coord L (Track.act A ((k.coord L).symm _)) = _
  rw [AddEquiv.symm_apply_apply]

theorem table_eq {M} {A : Matrix L L K} (h :
    ∀ x, Matrix.mulVec M (k.coord L x) = k.coord L (Track.act A x)) :
    k.table A = M := by
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨x,rfl⟩ := (k.coord L).surjective v
  rw [h, table_coord]

theorem table_one : k.table (1 : Matrix L L K) = 1 := by
  apply k.table_eq
  intro x
  rw [Matrix.one_mulVec]
  congr
  funext i
  apply Subtype.ext
  have t := Track.coe_act integral_one x
  rw [Matrix.one_mulVec] at t
  exact congrFun t.symm i

theorem table_add {A B : Matrix L L K} (ha : Integral A) (hb : Integral B) :
    k.table (A+B) = k.table A + k.table B := by
  apply k.table_eq
  intro x
  rw [Matrix.add_mulVec, table_coord, table_coord, ← map_add]
  apply congrArg
  funext i
  apply Subtype.ext
  have t := Track.coe_act (ha.add hb) x
  rw [Matrix.add_mulVec, ← Track.coe_act ha, ← Track.coe_act hb] at t
  exact congrFun t.symm i

theorem table_mul {A B : Matrix L L K} (ha : Integral A) (hb : Integral B) :
    k.table (A*B) = k.table A * k.table B := by
  apply k.table_eq
  intro x
  rw [←Matrix.mulVec_mulVec, table_coord, table_coord]
  apply congrArg
  funext i
  apply Subtype.ext
  have t := Track.coe_act (ha.mul hb) x
  rw [←Matrix.mulVec_mulVec, ← Track.coe_act hb, ← Track.coe_act ha] at t
  exact congrFun t.symm i

theorem table_nat {m : ℕ} :
    k.table ((m : K) • (1 : Matrix L L K)) = m • (1 : Matrix _ _ ℤ) := by
  apply k.table_eq
  intro x
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, ← map_nsmul]
  apply congrArg
  funext i
  apply Subtype.ext
  have t := Track.coe_act (integral_one.smul (isIntegral_natCast m)) x
  rw [Matrix.smul_mulVec, Matrix.one_mulVec] at t
  refine Eq.trans ?_ (congrFun t.symm i)
  simp
  change (algebraMap (𝓞 K) K) (m * x i) = _
  rw [map_mul,map_natCast]

end Kit

namespace Params
variable (z : Params)

@[internal] def table (A : z.mat) : z.intGrid :=
  ★[k:=z.k, kit:=z.kit, fin:=z.finite](letI := @Fintype.ofFinite _ fin; kit.table A)

theorem represents_iff {M A} : z.Represents M A ↔ z.OK A ∧ z.table A = M := by
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  constructor
  · rintro ⟨ha,h⟩; exact ⟨ha,Kit.table_eq _ h⟩
  · rintro ⟨ha,rfl⟩; exact ⟨ha,Kit.table_coord _ _⟩

theorem table_one : z.table 1 = 1 := by
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  exact Kit.table_one _

theorem table_add {A B} (ha : z.OK A) (hb : z.OK B) :
    z.table (A+B) = z.table A + z.table B := by
  have f := z.finite
  standardize with f ha hb
  let := @Fintype.ofFinite _ f
  exact Kit.table_add _ ha hb

theorem table_mul {A B} (ha : z.OK A) (hb : z.OK B) :
    z.table (A*B) = z.table A * z.table B := by
  have f := z.finite
  standardize with f ha hb
  let := @Fintype.ofFinite _ f
  exact Kit.table_mul _ ha hb

theorem table_natMat (d : ℕˢ) : z.table (z.natMat d) = d • (1 : z.intGrid) := by
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  exact Kit.table_nat _

end Params

namespace GridMotor

variable {z : Chassis} (g : GridMotor z)

@[legal] theorem legal_slide : Legal g.slide := by unfold slide; legal

theorem strut_table {A} (ha : z.OK A) : g.strut (z.table A) = z.track A :=
  g.strut_track (z.represents_iff.mpr ⟨ha,rfl⟩)

theorem slide_track (d : ℕˢ) : g.slide d = z.track (z.natMat d) := by
  rw [← g.strut_table (z.ok_natMat d), z.table_natMat]
  rfl

theorem strut_zero : g.strut 0 = 0 := by
  have h := g.strut_add 0 0
  rw [show (0:z.intGrid)+0=0 by standardize; simp] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem strut_sub (M N) : g.strut (M-N) = g.strut M - g.strut N := by
  rw [eq_sub_iff_add_eq, ←g.strut_add]
  congr 1
  standardize; simp

theorem strut_smul (d : ℕˢ) (M) :
    g.strut (d • M) = (g.slide d).comp (g.strut M) := by
  rw [slide, ←g.strut_mul]
  congr 1
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  rw [Matrix.smul_mul, Matrix.one_mul]

theorem strut_smul' (d : ℕˢ) (M) :
    g.strut (d • M) = (g.strut M).comp (g.slide d) := by
  rw [slide, ←g.strut_mul]
  congr 1
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  rw [Matrix.mul_smul, Matrix.mul_one]

end GridMotor

end OAI.NumberTheory.RankCircuits.Square
