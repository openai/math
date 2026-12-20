module

public import OAI.NumberTheory.BSD.Central.UltraSplit.Rules
import OAI.NumberTheory.BSD.C06.Split.Triangle
import OAI.NumberTheory.BSD.Cat.Ultra.Mk
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Vert
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Compare
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Desc

/-!
Ultra splitting persists by factoring the upstairs map using an
ultrapower of the middle term and two induced squares.
-/

open OAI.NumberTheory.ShaFiniteness Stage

public theorem OAI.NumberTheory.BSD.ultraSplitRules : OAI.NumberTheory.BSD.UltraSplitRules where
  compose {C D E} := fun F => fun G => fun K => fun h => {
    maps {I u} := fun hp hq σ hσ => by
      obtain ⟨M, _, _, _, _, _, T, _, _, ht⟩ :=
        Transport.exists_ultra_full (fun _ => D) u
      obtain ⟨R, _, _, _, τ, hτ⟩ :=
        Transport.Square.exists_monoidal_ultra (fun i => i) (fun _ => F) hp ht
          (Ultrafilter.map_id' _)
      obtain ⟨S, _, _, _, υ, hυ⟩ :=
        Transport.Square.exists_monoidal_ultra (fun i => i) (fun _ => G) ht hq
          (Ultrafilter.map_id' _)
      let := TopologicalSpace.metrizableSpaceMetric K
      have hm : (S.comp R).MapsSplit K := by
        rcases h with h | h
        · exact (h.maps hp ht τ hτ).post S
        · exact (h.maps ht hq υ hυ).pre R
      exact hm.congr ((τ.vert υ).compare_mono σ hp.presents (hτ.vert hυ) hσ)
  }
