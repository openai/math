module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.FlagSystems
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Lattice
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Shifts
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Operators
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Invariance
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Order.Minimal

/-!
# Generation of transverse flags on objects with scalar action
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

namespace FlagCategory

theorem generates {K : Type} [Field K] [CharZero K] (C : FlagCategory K) : C.Generates := by
  intro rich finite x _ _ X pin F f t
  have reg := pin.regulated rich finite f.anti t
  obtain ⟨a,fa⟩ := f.top
  obtain ⟨b,ab,fb⟩ : ∃ b, a ≤ b ∧ F b = ⊥ := by
    obtain ⟨b,e⟩ := f.bot
    exact ⟨max a b, le_max_left .., le_bot_iff.mp ((f.anti (le_max_right ..)).trans_eq e)⟩
  let box (H : ModuleFlag K x) (j : Set.Icc a b) := H j
  obtain ⟨H, ⟨gen,sub⟩, greatest⟩ := exists_minimalFor_of_wellFoundedLT
    (fun H => C.CR X.obj H ∧ box H ≤ box F)
    (fun H j => OrderDual.toDual (box H j))
    (by
      obtain ⟨L,g,h⟩ := X.cr_low rich a
      exact ⟨L,g,fun j => le_trans ((C.cr_good g).anti j.property.1) (h ▸ bot_le)⟩)
  have matchbox : box H = box F := by
    refine le_antisymm sub ?_
    intro i v hv
    obtain ⟨J, ⟨g,place⟩, mn⟩ := exists_minimalFor_of_wellFoundedLT
      (fun J => C.CR X.obj J ∧ v ∈ J i) box (by
        obtain ⟨U,g,h⟩ := X.cr_high rich i
        exact ⟨U,g,by rw [h]; exact Submodule.mem_top⟩)
    have least (J') (g' : C.CR X.obj J') (place' : v ∈ J' i) : box J ≤ box J' :=
      le_trans (mn ⟨C.cr_inf g g', place, place'⟩ inf_le_left) inf_le_right
    have cover : box J ≤ box F := by
      intro j w hw
      let m := (i : ℤ) - j
      have e : (i : ℤ) - m = j := sub_sub_cancel _ _
      have forced (U) (h : C.CR X.obj U) (p : v ∈ U i) : w ∈ U (i-m) := by
        rw [e]
        exact least U h p j hw
      obtain ⟨T,rfl⟩ := value rich (X := X) forced
      simpa only [e] using reg m T i _ hv
    have bound : (box H ⊔ box J) ≤ box H :=
      greatest ⟨C.cr_sup gen g, sup_le sub cover⟩ (show box H ≤ box H ⊔ box J from le_sup_left)
    exact ((sup_le_iff.mp bound).2 i) place
  have eq (j) (aj : a ≤ j) (jb : j ≤ b) : H j = F j :=
    congrFun matchbox ⟨j,aj,jb⟩
  suffices H = F from this ▸ gen
  funext j
  have h := C.cr_good gen
  rcases le_total j a with ja | aj
  · exact (top_unique (((eq _ le_rfl ab).trans fa).ge.trans (h.anti ja))).trans
      (top_unique (fa.ge.trans (f.anti ja))).symm
  rcases le_total j b with jb | bj
  · exact eq j aj jb
  · exact (bot_unique ((h.anti bj).trans_eq ((eq _ ab le_rfl).trans fb))).trans
      (bot_unique ((f.anti bj).trans_eq fb)).symm

end FlagCategory
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
