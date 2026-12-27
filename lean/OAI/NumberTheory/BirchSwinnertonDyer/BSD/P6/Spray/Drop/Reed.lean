module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Border
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Marks

/-!
# Weight one at the puncture
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter Topology
open scoped LaurentSeries PowerSeries

namespace BSD.P6.Spray.Drop

variable {p : Nat.Primes}

open Esis Polar
open BSD.Modular hiding Cp
open GF
open scoped Matrix MatrixGroups
open UpperHalfPlane

variable (Φ : Sea p ≃+* ℂ) {D : ℕ} [NeZero D]
open Ell

private lemma arch_X (t : Mark D) (A : Auto.GL2 (ZMod D)) :
    ∃ a, Mists Φ D (X (t.act A)) a := by
  obtain ⟨s,q,-,b⟩ := X_q (t.act A)
  exact arch_of_bound Φ (wt_X t) A q b

private lemma arch_Y (t : Mark D) (A : Auto.GL2 (ZMod D)) :
    ∃ a, Mists Φ D (Y (t.act A)) a := by
  obtain ⟨s,q,-,b⟩ := Y_q (t.act A)
  exact arch_of_bound Φ (wt_Y t) A q b

private def reed (t : Mark D) (A : Auto.GL2 (ZMod D)) : Mer :=
  (X (t.act A) - X ((t+t).act A)) ^ 2 * Y (t.act A) ^ 3 * delta⁻¹

private lemma reed_weight (t : Mark D) : Weight D 1 (reed t) :=
  ((((wt_X t).sub (wt_X (t+t))).pow 2).mul ((wt_Y t).pow 3)).mul (wt_delta.lift_const D).inv

private lemma reed_spec (t : Mark D) (A) (z : ℍ) :
    (reed t A).Spec z ((X (t.act A) z - X ((t+t).act A) z) ^ 2 *
      Y (t.act A) z ^ 3 * (delta z)⁻¹) :=
  ((((hol_X _ z).spec.sub (hol_X _ z).spec).pow 2).mul
    ((hol_Y _ z).spec.pow 3)).mul ((hol_delta z).spec.inv (delta_nz z))

private lemma reed_ne (t : Mark D) (ht : 4 ≤ addOrderOf t) (A) (z) :
    reed t A z ≠ 0 := by
  rw [← order_act t A] at ht
  rw [(reed_spec t A z).eq, Mark.act_add]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_double ht z))
    (pow_ne_zero _ (Y_nz (by omega) z))) (inv_ne_zero (delta_nz z))

private lemma arch_delta : ∃ a, Mists Φ D (fun z => (delta z)⁻¹) a := by
  obtain ⟨a,h⟩ := arch_of_bound Φ wt_delta.inv 1 q_delta.inv
    ⟨1,one_ne_zero,fun i => by
      obtain ⟨z,hz⟩ := good_delta.inv.int i
      rw [Nat.cast_one, one_mul, ← hz]
      exact isIntegral_intCast (R := ℤ) z⟩
  exact ⟨_, (h.pull (D':=D) (NeZero.pos D) (by simp)).cong fun z =>
    ((hol_delta z).spec.inv (delta_nz z)).eq⟩

private lemma arch_reed (t : Mark D) (A) : ∃ a, Mists Φ D (reed t A) a := by
  obtain ⟨_,f⟩ := arch_X Φ t A
  obtain ⟨_,g⟩ := arch_X Φ (t+t) A
  obtain ⟨_,k⟩ := arch_Y Φ t A
  obtain ⟨_,d⟩ := arch_delta Φ (D:=D)
  exact ⟨_, ((((f.sub g).pow 2).mul (k.pow 3)).mul d).cong fun z =>
    (reed_spec t A z).eq.symm⟩

public lemma arch_one {f : Auto.GL2 (ZMod D) → Mer} (n : 4 ≤ D)
    (w : Weight D 1 f) (A) (hol : (f A).Hol) :
    ∃ a, Mists Φ D (f A) a := by
  let t := unitRow D 0
  have ht : 4 ≤ addOrderOf t := by rwa [order_unitRow]
  have ratio z : (f A / reed t A).Spec z (f A z / reed t A z) :=
    (hol z).spec.div (reed_spec t A z).reg.spec (reed_ne t ht A z)
  obtain ⟨_,h⟩ := arch_zero Φ (w.div (reed_weight t)) A (fun z => (ratio z).reg)
  obtain ⟨_,m⟩ := arch_reed Φ t A
  exact ⟨_, (h.mul m).cong fun z => by
    rw [(ratio z).eq, div_mul_cancel₀ _ (reed_ne t ht A z)]⟩

public lemma edging_one {f : Label D → Mer} (n : 4 ≤ D)
    (w : Weight D 1 (fun A => f A.gl)) (hol : ∀ M, (f M).Hol) :
    ∃ a, Edging Φ D (fun M => f M) a := by
  have h M : ∃ a, Mists Φ D (f M) a := by
    obtain ⟨A,rfl⟩ := Auto.GL2.gl.surjective M
    exact arch_one Φ n w A (hol _)
  choose a ha using h
  exact ⟨a, edging_of_weight w ha⟩

end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
