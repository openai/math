module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Roll
public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
import OAI.NumberTheory.Langlands.PNT.Consequences
import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

variable (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]

open IdeleClass Set PNT

theorem ScalarAPI.proved [Chebotarev] : ScalarAPI E where
  time := time_mk
  compact := by
    choose K kc kh using fun x : Idele E => exists_compact_mem_nhds x
    obtain ⟨s,hs⟩ := (isCompact_modOne E).elim_finite_subcover
      (fun x => IdeleClass.mk E '' interior (K x))
      (fun x => (isOpenQuotientMap_mk E).isOpenMap _ isOpen_interior) (by
        intro y _
        obtain ⟨x,rfl⟩ := mk_surjective E y
        exact mem_iUnion.mpr ⟨x,_,mem_interior_iff_mem_nhds.mpr (kh x),rfl⟩)
    refine ⟨_, s.finite_toSet.isCompact_biUnion fun x _ => kc x, ?_⟩
    intro a ha
    have ha' : a ∈ modOne E := by simpa [ct, mem_modOne_iff_time] using ha
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_iUnion₂.mp (hs ha')
    exact ⟨y, mem_iUnion₂.mpr ⟨x,hx,interior_subset hy⟩, rfl⟩
  cheb S σ := by
    classical
    by_contra! h
    have model : ElementModel S σ (fun _ => 0) := by
      refine ⟨fun _ => le_rfl, fun _ => zero_le_one, ?_⟩
      intro v _ _ hv
      unfold elementWeight
      rw [Finset.sum_eq_zero, zero_div]
      intro u hu
      rw [FinPlace.mem_over] at hu
      have hp : u.p = v.p := by rw [← hu, FinPlace.p_restrict]
      exact ite_eq_right (h v.p hv ⟨u,hp⟩)
    have : 0 < Module.finrank ℚ E := Module.finrank_pos
    obtain ⟨_,e⟩ := ((Chebotarev.standard.model model).frequently (by positivity)).exists
    exact e rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
