module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Fubini
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.StrictBuilder

/-!
# Fubini functor is symmetric monoidal
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

section
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
variable [∀ i, (C i).Reg]
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]

open Arr

/-- To check strict tensor functoriality, test arrows given by families. -/
theorem strictData {D : Sheet} [D.Tensor] (F : (UP U C).Map D) [F.Total]
    (one : F.ob 1 = 1)
    (mul : ∀ f g, FitsArr U f → FitsArr U g →
      F.arr (arr U f * arr U g) = F.arr (arr U f) * F.arr (arr U g))
    (swap : ∀ x y : (UP U C).Ob, F.arr (x.swap y) = (F.ob x).swap (F.ob y)) :
    F.StrictData := by
  refine F.strictData one ?_ swap
  intro a b
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  obtain ⟨t, g, ht, hg, mt, et⟩ := exists_fraction b
  apply (F.iso_arr (hs.iso.mul ht.iso) (Map.dom_all ..)).epi.cancel
  · rw [Map.tgt_arr, tgt_mul, Map.src_arr, src_mul, ms, mt]
  · rw [mul _ _ hs.fits ht.fits, tgt_mul, src_mul]
    simp only [Map.tgt_arr, Map.src_arr, ms, mt]
  rwₒ [← Map.arr_comp, ← comp_mul_comp ms mt, mul _ _ hs.fits ht.fits,
    ← comp_mul_comp, ← Map.arr_comp, ← Map.arr_comp, es, et]
  exact mul _ _ hf hg

end

variable {ι : Type*} {κ : ι → Type*} {Ω : Type*}
variable {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
variable {C : Ω → Sheet} [∀ w, (C w).Length]
variable {X Y : ∀ w, (C w).Ob}
variable {A : ∀ w, (C w).Cut}
variable {f g : ∀ w, (C w).Arr}
variable [UPTheory] [∀ i, Small.{1} (κ i)] [Small.{1} ι] [Small.{1} Ω]
variable [∀ w, (C w).Reg]
local notation "W" => fubiniOn U V z

instance {K : Type*} [Field K] [∀ w, (C w).Linear K] :
    (fubini U V z C).Linear K where
  sca x _ a := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    rw [← arr_sca hx, fubini_arr (hx.sca a), fubini_ob hx, ← arr_sca hx.outer]
    exact arr_congr (hx.inner.mono fun _ h => arr_sca h a)

variable [∀ w, (C w).Tensor] [∀ w, (C w).Rectangle] [∀ w, (C w).ProductLength]

theorem fubini_strictData : (fubini U V z C).StrictData := by
  apply strictData
  · rw [← ob_one W C, fubini_ob fits_one]
    simp
  · intro f g hf hg
    rw [← arr_mul hf hg, fubini_arr (hf.mul hg), fubini_arr hf, fubini_arr hg,
      ← arr_mul hf.outer hg.outer]
    exact arr_congr ((hf.inner.and hg.inner).mono fun _ h => arr_mul h.1 h.2)
  · intro x y
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    obtain ⟨Y,hy,rfl⟩ := ob_lift y
    rw [← arr_swap hx hy, fubini_arr (hx.swap hy), fubini_ob hx, fubini_ob hy,
      ← arr_swap hx.outer hy.outer]
    exact arr_congr ((hx.inner.and hy.inner).mono fun _ h => arr_swap h.1 h.2)

instance : (fubini U V z C).Sym := fubini_strictData.sym
instance : (fubini U V z C).StrictMul := fubini_strictData.strictMul

instance [∀ w, (C w).Tag] : (fubini U V z C).StrictTag where
  enter x r _ := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    rw [← arr_enter hx, fubini_arr (hx.enter r), fubini_ob hx, ← arr_enter hx.outer]
    exact arr_congr (hx.inner.mono fun _ h => arr_enter h r)

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
