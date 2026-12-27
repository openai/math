module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Recurrence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Charts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.EntireBounds

/-! # Expansion + area criterion in the fixed-level Euler formula -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv

open _root_.CategoryTheory CategoryTheory BSD.P3 Vol Germ Paired ArcCat Potential Filter Topology MeasureTheory
open scoped ENNReal

variable {S : Probe} [S.Saturated] {A B : Entire (Ban ℂ S)} {f : A ⟶ B}

def Expanded (f : A ⟶ B) : Prop :=
  ∃ a : Disk → Series A.base B.base, ∀ D : Disk, 0 < D.r →
    Thin (a D) ∧
    ∀ z : ℂ, ‖z‖ < 1 → Tendsto
      (fun n => ∑ k ∈ Finset.range n, z^k • a D k)
      atTop (𝓝 ((Entire.eval (D.c + D.r*z)).map f))

theorem Expanded.nColumn (h : Expanded f) : NColumn ((ofEntire ⊤).map f) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨t,ht,_,he⟩ := exists_compatible_thin (U := ⊤)
    (fun z => (Entire.eval z).map f) a (fun D _ hp => (h D hp).1) (fun D _ hp => (h D hp).2)
  have e : (ofEntire ⊤).map f = ht.fits.hom := by
    refine Column.ext (column_ofEntire _ _) ht.fits ?_
    intro z hz
    rw [eval_ofEntire]
    exact (he ⟨z,hz⟩).symm
  rw [e]
  exact ht.nColumn

variable (F : Pair (Entire (Ban ℂ S)) ℤ)

structure Area : Prop where
  expanded (j : ℤ) : Expanded (F.blocks.p j - 𝟙 _)
  integral (K : Set ℂ) (hK : IsCompact K) : ∫⁻ z in K, Jensen.absSum F.blocks.p z < ∞

theorem Area.charge (h : Area F) : Charge F := by
  let G := F.map (ofEntire ⊤)
  have cols (j : ℤ) : NColumn (G.blocks.p j - 𝟙 _) := by
    have e := (h.expanded j).nColumn
    rwa [CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_id] at e
  refine .of_regularity (PV.regularity_of_area cols fun K hK => ?_)
  rw [PV.absSum_of_entire]
  exact h.integral K hK

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv
