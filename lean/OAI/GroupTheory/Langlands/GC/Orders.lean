module

public import OAI.GroupTheory.Langlands.GC.Range
public import OAI.GroupTheory.Langlands.Fredholm
public import OAI.NumberTheory.Langlands.AdeleLevel
import OAI.NumberTheory.Langlands.FinitePlace
import OAI.NumberTheory.Langlands.CFT.Global.Upper

/-!
# Valuation matching
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

open Topology _root_.Filter Function

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
open Fredholm

abbrev sun (S : Finset (Place K)) := sUnits (S : Set (Place K))

abbrev uts (S : Finset (Place K)) : Additive (sun S) →+ Additive Kˣ :=
  (sun S).subtype.toAdditive

structure Rich (p : ℕ) (S : Finset (Place K)) : Prop extends Ample p S where
  level : IdeleClass.level (S : Set (Place K)) = ⊤
  ratio : powQ p (sun S) = p ^ (S.card - 1)

theorem rich (p : ℕ) [Fact p.Prime] :
    ∀ᶠ S : Finset (Place K) in atTop, Rich p S := by
  filter_upwards [ample p,CFT.Global.eventually_good K (NeZero.ne p)] with S h k
  exact ⟨h,k.level,k.powQ_units (NeZero.ne _)⟩

namespace Rich

open Out

variable {p : ℕ} {S : Finset (Place K)} (h : Rich p S)

private def io (v : W S) : Additive (Idele K) →+ ℤ where
  toFun x := ordInt ((Idele.eval v.val.toPlace x.toMul).val)
  map_zero' := by simp
  map_add' x y := by
    rw [toMul_add,map_mul,Units.val_mul,ordInt_mul (Units.ne_zero _) (Units.ne_zero _)]

private theorem io_zero (v : W S) (x : Idele K) :
    io v (.ofMul x) = 0 ↔ x v.val.toPlace ∈ v.val.toPlace.ringUnits :=
  (v.val.mem_ringUnits_iff_ordInt _).symm

private theorem place_inj : Injective (fun v : W S ↦ v.val.toPlace) :=
  fun _ _ e ↦ Subtype.ext (Place.finite.inj e)

private theorem prescribe (f : W S → ℤ) (hf : ∀ᶠ v in cofinite, f v = 0) :
    ∃ x : Idele K, ∀ v, io v (.ofMul x) = f v := by
  classical
  have fin : {v | ¬ f v = 0}.Finite := hf
  let z (v : W S) := Additive.ofMul (Idele.single v.val.toPlace (uniformizer v.val.Comp))
  have spec (v w) : io v (z w) = if v = w then 1 else 0 := by
    change ordInt (Idele.single _ _ _).val = _
    split
    · subst w
      rw [Idele.single_same,ordInt_uniformizer]
    · next hv =>
      rw [Idele.single_of_ne (fun e ↦ hv (place_inj e)),Units.val_one,ordInt_one]
  exact ⟨(∑ w ∈ fin.toFinset, f w • z w).toMul,fun v ↦ by
    simp [spec]
    exact Eq.symm⟩

private def ordV (v : W S) : Additive v.val.Compˣ →+ ℤ where
  toFun x := ordInt x.toMul.val
  map_zero' := ordInt_one
  map_add' x y := ordInt_mul x.toMul.ne_zero y.toMul.ne_zero

private theorem eo (v : W S) (x) :
    ordV v (embed v.val x) = io v (.ofMul (Idele.principal K x.toMul)) := by rfl

private def orders (h : Rich p S) : Orders S where
  ord := ordV
  fin x := (place_inj.tendsto_cofinite.eventually
    (Idele.eventually (Idele.principal K x.toMul))).mono fun _ hv ↦ by
      rwa [eo,io_zero]
  surj f hf := by
    obtain ⟨x,hx⟩ := prescribe f hf
    have hm : IdeleClass.mk K x ∈ IdeleClass.level (S : Set (Place K)) := h.level.symm ▸ trivial
    obtain ⟨y,hy,e⟩ := IdeleClass.mem_level.mp hm
    obtain ⟨a,ha⟩ := (IdeleClass.mk_eq_one (x/y)).mp (by rw [map_div,e,div_self'])
    refine ⟨.ofMul a,fun v ↦ ?_⟩
    rw [eo,toMul_ofMul,ha,ofMul_div,map_sub,hx,
      (io_zero v y).mpr (Idele.mem_level.mp hy _ v.prop),sub_zero]

include h

private theorem units (x) :
    (∀ v, h.orders.ord v (embed v.val x) = 0) ↔ ∃ y, uts S y = x := by
  have k : x.toMul ∈ sun S ↔ ∃ y, uts S y = x :=
    ⟨fun h ↦ ⟨.ofMul ⟨_,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.toMul.prop⟩
  rw [← k,mem_sUnits,Idele.mem_level]
  change (∀ v : W S, ordV v (embed v.val x) = 0) ↔ _
  simp only [eo,io_zero]
  refine ⟨fun e v hv ↦ ?_,fun e v ↦ e _ v.prop⟩
  cases v with
  | finite v => exact e ⟨v,hv⟩
  | infinite v => exact (hv (h.arch v)).elim

variable [Fact p.Prime] {A : GMod (GS S)} [DiscreteTopology A]

theorem base (c : KSeq p (Out.abs A)) : KBase c (uts S) :=
  Out.base (o := h.orders)
    (fun v x ↦ h.toAmple.unram (show p ∣ p^1 by simp) c v x)
    _ (fun _ _ e ↦ Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul e))) h.units

theorem inf_two {m r} [NeZero m] (e : m ∣ p ^ r)
    (c : KSeq m (Out.abs A)) : Injective (A.resH (GS.pi S) 2) :=
  Out.injective A degrees sparse (canMatch (o := h.orders) (c := c)
    (fun v x ↦ h.toAmple.unram e c v x))

end Rich

end OAI.GroupTheory.Langlands.GC
