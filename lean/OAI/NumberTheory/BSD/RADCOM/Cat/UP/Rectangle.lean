module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Extras
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.FitsCut
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Rectangle products in a rank ultraproduct
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
open Ob Arr Cut

theorem FitsCut.mul (ha : FitsCut U A) (hb : FitsCut U B) :
    FitsCut U (fun i => A i * B i) := by
  induction ha using FitsCut.induction_sup with
  | sup _ _ _ _ h k =>
    simp only [sup_mul_cut]
    exact h.sup k
  | single X A hx a =>
    induction hb using FitsCut.induction_sup with
    | sup _ _ _ _ h k =>
      simp only [mul_sup_cut]
      exact h.sup k
    | single Y B hy b =>
      exact (hx.mul hy).cut ((a.and b).mono fun _ h => mul_le_full h.1 h.2)

variable [Small.{1} ι] [UPTheory]
variable [∀ i, (C i).Reg]

@[instance_reducible, no_expose, instance] def instRectangle : (UP U C).Rectangle :=
  regRectangle _

theorem cut_one : cut U (C := C) (fun _ => 1) = 1 := by
  simp_rw [← full_one, cut_full fits_one, ob_one]

theorem cut_mul (ha : FitsCut U A) (hb : FitsCut U B) :
    cut U (fun i => A i * B i) = cut U A * cut U B := by
  induction ha using FitsCut.induction_sup with
  | sup _ _ a b h k =>
    simp only [sup_mul_cut]
    rw [cut_sup (a.mul hb) (b.mul hb), cut_sup a b, h, k, sup_mul_cut]
  | single X A hx a =>
    induction hb using FitsCut.induction_sup with
    | sup _ _ b c h k =>
      simp only [mul_sup_cut]
      rw [cut_sup ((hx.cut a).mul b) ((hx.cut a).mul c), cut_sup b c, h, k, mul_sup_cut]
    | single Y B hy b =>
      rw [← im_arr_incl hx a, ← im_arr_incl hy b, ← im_mul, ← arr_mul hx.incl hy.incl,
        ← cut_im (hx.incl.mul hy.incl)]
      exact cut_congr ((a.and b).mono fun i h => by rw [im_mul, im_incl h.1, im_incl h.2])

instance : (UP U C).ProductLength where
  len_one := by
    rw [← full_one, ← ob_one]
    exact tendsto_nhds_unique (ob_rk fits_one)
      (tendsto_const_nhds.congr fun _ => by rw [Ob.rk, full_one, ProductLength.len_one])
  len_mul hx hy := by
    obtain ⟨f, _, rfl⟩ := exists_im hx
    obtain ⟨g, _, rfl⟩ := exists_im hy
    rw [← im_mul]
    exact tensor_length f g

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
