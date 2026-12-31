module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Invoice.InvoiceItems
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Receipt

/-!
Line stocks as invoice items.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Run

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {c : LocalScene p N} {m n : ℕ} (x : Run r t a c m n)

/-- Records-only stock. -/
def bare : Kit c.s p N L := ⟨x.air, r.scroll a⟩

lemma air_cut (o) : (x.air.port o).cut = 0 := by
  by_cases h : o ∈ x.air.dom
  · obtain ⟨⟨i,s,_|j⟩,rfl⟩ := (x.station_dom ..).mp h
    · obtain ⟨_,_,e⟩ := (x.flew 0 i s).port
      exact (congrArg Port.cut e)
    · exact congrArg Port.cut (x.peg_port 0 (i,s,j))
  · rw [(x.air.outside o h).1]; rfl

lemma air_valid : x.air.Valid := (x.station_good 0).toValid

lemma bare_good : x.bare.Good := by
  refine ⟨⟨x.air_valid, ?_⟩, Kit.legal_slates⟩
  intro o l l' he
  have ec : (x.bare.osc.port o).cut = 0 := x.air_cut o
  rw [ec] at he
  obtain ⟨w,hw⟩ := x.hr.zero_mem
  have hs : slate (a.site (r.w w)) id ⊆ x.bare.stock :=
    fun _ h => Set.mem_iUnion.mpr ⟨w,h⟩
  rw [hw,Apt.site_zero] at hs
  rw [show l = l' from Kit.control_slate hs he]

def lineStock : Line I J W → Set (Offer c.s p N L)
  | (i,s,j,none) => full c.frame (0,0) (x.U i s j) (r.d i s j)
  | (i,s,j,some w) => {x.dye 0 (i,s,j,w)}

lemma lines : x.bare.add (⋃ z, x.lineStock z) = x.base := by
  have ex : ((x.strip 0).kit c L).stock =
      ⋃ k : Slot I J, x.lineStock (k.1,k.2.1,k.2.2,none) := by
    rw [Pad.kit_stock]
    refine Set.iUnion_congr fun ⟨i,s,j⟩ => ?_
    have h : (x.strip 0).center (i,s,j) = r.d i s j := sub_zero _
    rw [h]
    rfl
  refine Kit.ext rfl ?_
  rw [Kit.add_stock,base,Kit.add_stock, station, Pad.over, Kit.union_stock,
    Set.union_assoc,x.stock,ex]
  refine congrArg (x.bare.stock ∪ ·) ?_
  ext y
  simp only [Set.mem_iUnion,Set.mem_union,Set.mem_range]
  constructor
  · rintro ⟨⟨i,s,j,_|w⟩,h⟩
    · exact .inl ⟨(i,s,j),h⟩
    · exact .inr ⟨_,(Set.mem_singleton_iff.mp h).symm⟩
  · rintro (⟨_,h⟩|⟨⟨i,s,j,w⟩,rfl⟩)
    · exact ⟨_,h⟩
    · exact ⟨(i,s,j,some w),rfl⟩

variable [Process] [Helpers]

lemma line_item (φ z) :
    Invoice.Item True c x.bare (x.lineStock z) (x.chip φ (.inr z)) 0 := by
  rcases z with ⟨i,s,j,_|w⟩
  · rw [funext (x.chip_center φ i s j)]
    exact Invoice.full_item ⟨_,(x.live_U 0 i s j).here⟩
  · rw [funext (x.chip_side φ i s j w)]
    exact Invoice.power_item (K := x.bare) (x.dye_legal 0 _ (Set.mem_range_self _))
      (g := Prod.fst) (fun k => ⟨(k,0),rfl⟩)

lemma special_item (i) :
    Invoice.Item True c x.base {x.special i} (x.chip 0 (.inl i)) 0 := by
  rw [funext (x.chip_special_zero i)]
  exact Invoice.power_item (K := x.base) (x.special_legal _ (Set.mem_range_self _))
    (g := Prod.fst) (fun k => ⟨(k,0),rfl⟩)

end Run

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
