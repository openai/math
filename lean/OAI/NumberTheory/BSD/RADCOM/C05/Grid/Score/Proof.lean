module

public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.PositiveScore
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Sections
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Coordinates
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.HMat
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Mom

/-!
# Decode moment laws in coordinate planes and prove PositiveScore
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four

open GridLaw MeasureTheory Gauss
open QMat (unitCol)

variable {k : Kinds}

namespace Plane

variable {c : Bool} (q : Plane k c)

def col : Fin 3 → QCol ℕ :=
  ![unitCol q.i, unitCol q.j, unitCol q.i + unitCol q.j]

theorem active (t) : Active k c (q.col t) := by
  have a {x} (h : k x = c) : Active k c (unitCol x) := by
    rw [← h]
    exact .unitCol _
  fin_cases t
  · exact a q.ki
  · exact a q.kj
  · exact (a q.ki).add (a q.kj)

theorem eval (e : Scale) (A) (t) :
    probe (q.dec e A) t = e.L⁻¹ * A.quad (q.col t) := by
  fin_cases t <;> simp [probe, dec, read, col, HMat.quad_add]
  simp [QMat.inner_eq_tr, QMat.tr_fintype, QMat.unitRow_mul_apply, QMat.mul_unitCol_apply]
  ring

end Plane

variable {p : Pairs} {pool : Set ℕ}

def layout (hp : p.Valid k pool) : Layout k := fun c =>
  { i := p.axis c (cond c 1 0)
    j := p.axis c (cond c 0 1)
    ne := (hp.axis_injective c).ne (by cases c <;> decide)
    ki := hp.kind_axis ..
    kj := hp.kind_axis .. }

theorem layout_axes (hp : p.Valid k pool) : (layout hp).axes = p.axes 2 := by
  simp [Layout.axes, Plane.axes, layout, Pairs.axes, Pairs.axisSet, Finset.range_add_one,
    Finset.pair_comm]

theorem layout_pair (hp : p.Valid k pool) (i j) :
    (((layout hp false).col i).adj * p.pairing 2 * (layout hp true).col j).tr = cross i j := by
  have z := hp.pairing_apply_axis 2 (show 0 < 2 by decide)
  have t := hp.pairing_apply_axis 2 (show 1 < 2 by decide)
  fin_cases i <;> fin_cases j <;>
    simp [cross, Plane.col, layout, QMat.add_mul, QMat.mul_add, QMat.tr_fintype,
      QMat.mul_unitCol_apply, QMat.unitRow_mul_apply, z, t, (hp.axis_injective true).eq_iff]
  all_goals first | rfl | exact one_add_one_eq_two

def decode (hp : p.Valid k pool) (e : Scale) (A : HMat ℕ) : Duo :=
  fun c => (layout hp c).dec e A

variable (e : Scale)
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  {g : X → HMat ℕ} {h : Y → HMat ℕ} {β : ℝ} {M : ℕ → ℝ}

theorem entry (s : IsShift k p 2 M μ g) (i j : ℕ) :
    Moment3 μ (fun x => e.L⁻¹ * (g x i j).re) (e.L⁻¹ ^ 3 * M 3) where
  mom := s.hasMom.comp (show Pleasant (fun A : HMat ℕ => e.L⁻¹ * (A i j).re) by fun_prop)
  le := by
    have nn := (inv_nonneg.mpr e.pos.le)
    have eq (x) : |(g x i j).re| = ‖g x i j‖ := by
      obtain ⟨_, e⟩ := mem_qReal.mp ((s.valid x).real_entries i j)
      rw [← e, Quaternion.re_coe, Quaternion.norm_coe, Real.norm_eq_abs]
    simp only [abs_mul, abs_of_nonneg nn, eq, mul_pow, avg_const_mul]
    exact mul_le_mul_of_nonneg_left (s.moment ..) (pow_nonneg nn _)

theorem bounded (hp : p.Valid k pool) (s : IsShift k p 2 M μ g) :
    Bounded μ (fun x => decode hp e (g x)) (e.L⁻¹ ^ 3 * M 3) where
  a c := by
    simp only [decode, Plane.dec, Plane.read, Block.smul_a, Block.of_a]
    exact entry e s _ _
  b c := by
    simp only [decode, Plane.dec, Plane.read, Block.smul_b, Block.of_b]
    exact entry e s _ _
  x c := entry e s _ _

theorem orth (hp : p.Valid k pool) (c) {n} (i : Fin n → Fin 3) :
    Orth k p 2 (fun _ => c) (fun a => (layout hp c).col (i a)) where
  active _ := Plane.active ..
  eq_zero _ _ f t := by cases f.symm.trans t

theorem prod_probe (hp : p.Valid k pool) (A : HMat ℕ) (b c) (i j) :
    probe (decode hp e A b) i * probe (decode hp e A c) j =
      e.L⁻¹ ^ 2 * (A.quad ((layout hp b).col i) * A.quad ((layout hp c).col j)) := by
  simp only [decode, Plane.eval, sq]
  exact mul_mul_mul_comm ..

theorem moment [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : p.Valid k pool) (law : Law k p 2 β M μ ν g h) :
    DeltaLaw (delta μ ν (fun x => decode hp e (g x)) (fun y => decode hp e (h y)))
      (e.L⁻¹ ^ 2 * β) := by
  apply delta_law
  · intro b i
    have u := law.orth _ _ (orth hp b (fun _ : Fin 1 => i))
    simp only [Fin.prod_univ_one] at u
    simp only [delta, decode, Plane.eval, avg_const_mul, u, sub_self]
  · intro b i j
    have u := law.orth _ _ (orth hp b ![i, j])
    simp [Fin.prod_univ_two] at u
    simp only [delta, prod_probe, avg_const_mul, u, sub_self]
  · intro i j
    simp only [delta, prod_probe, avg_const_mul]
    rw [← mul_sub, law.mixed _ _ (Plane.active ..) (Plane.active ..),
      layout_pair, mul_assoc]

theorem decoder [HMat.RegionTheory] (hp : p.Valid k pool) :
    Nonempty (Decoder k p e.L) := by
  have enc := (layout hp).exists_chart e
  rw [layout_axes] at enc
  obtain ⟨c, r⟩ := enc
  exact ⟨{ chart := c
           dec := decode hp e
           roundtrip := fun h => r h
           bounded := bounded e hp
           moment := moment e hp }⟩

public theorem positiveScore [Grid.SectionsTheory] [HMat.RegionTheory] : PositiveScore :=
  assemble fun hp n hn => decoder ⟨n, hn, fun S => natCast_mem S _⟩ hp

end OAI.NumberTheory.BSD.RADCOM.C05.Four
