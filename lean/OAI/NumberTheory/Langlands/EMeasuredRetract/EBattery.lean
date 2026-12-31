module

public import OAI.NumberTheory.Langlands.EMeasuredRetract
public import OAI.NumberTheory.Langlands.TensorBattery
public import OAI.NumberTheory.Langlands.TensorMeasured
public import Mathlib.Order.Filter.CardinalInter
import OAI.NumberTheory.Langlands.ETFun.EFrame

/-!
# Large battery from a germ return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EMeasuredRetract

open scoped Ac


open Filter Cardinal

variable {A B : Ac.{0}} [Tensor A] [Tensor B] [Abel A] [Abel B]
    [Measured A] [Measured B] {I : Type} {l : Filter I} {F : TFun A B}

lemma fits (r : EMeasuredRetract l F) {W : A} {Y : B} (h : FitsIn (F W) Y) :
    ∀ᶠ i in l, FitsIn W (r.g Y i) := by
  obtain ⟨Z,⟨e⟩⟩ := h
  let x := r.g.idFrame (F W ⊗ₒ Z)
  let y := r.g.idFrame Y
  filter_upwards [(x.link y e.hom).isIso e.hom_isIso, r.g.iso_mul (F W) Z, r.ret.iso W]
    with i e' a b
  exact ⟨r.g Z i,⟨(b.iso.symm.tensor (.refl _)).trans (a.iso.trans e'.iso)⟩⟩

theorem large [TensorMeasured A] [l.NeBot] {κ : Cardinal.{0}} [CardinalInterFilter l κ]
    (r : EMeasuredRetract l F) (Y : B) (hy : len B Y = 1)
    (h : ∀ W, len A W = 1 → FitsIn (F W) Y) :
    CardinalInterFilter (batteryFilter (len A)) κ := by
  have hm : ∀ X Y : A, len A (X ⊗ₒ Y) = len A X * len A Y := len_tObj
  refine ⟨fun S hS hs => ?_⟩
  choose W hw hmem using (fun s : S =>
    (batteryFilter.mem_iff (len_tUnit A) hm).mp (hs s.1 s.2))
  have hf : ∀ᶠ i in l, ∀ s, FitsIn (W s) (r.g Y i) :=
    (eventually_cardinal_forall hS).mpr fun s => r.fits (h _ (hw s))
  obtain ⟨i,a,b⟩ := (hf.and (r.length Y)).exists
  refine (batteryFilter.mem_iff (len_tUnit A) hm).mpr ⟨r.g Y i, b.trans hy, fun Z c d => ?_⟩
  exact Set.mem_sInter.mpr fun s hs => hmem ⟨s,hs⟩ Z ((a _).trans c) d

end OAI.NumberTheory.Langlands.EMeasuredRetract
