module

public import OAI.Geometry.PlaneColoring.Book.Gap
public import OAI.Geometry.PlaneColoring.Book.Core

/-! Path extensions in the gap alphabet. -/

namespace OAI.Geometry.PlaneColoring

namespace Pipes

/-- If e is odd, move from a convenient half-step; if even, add an
integer. -/
private lemma any_gap (a : Ang) (e : Gap) : ∃ c, gap a c = e := by
  have parity : ∃ z : Fin 6, e = 2 * ((z.val : ℤ) : Gap) ∨
      e = 2 * ((z.val : ℤ) : Gap) + 1 := by
    revert e; decide
  obtain ⟨z,rfl | rfl⟩ := parity
  · exact ⟨_, (gap_eq_even (z.val : ℤ)).mpr rfl⟩
  · exact ⟨_, (gap_eq_odd (z.val : ℤ)).mpr
        ⟨1/2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩

public lemma extend_gap (a b : Ang) (e : Gap) :
    ∃ c, gap a c = e ∧ gap b c = e - gap a b := by
  let even (r : Gap) := ∃ z : Fin 6, r = 2 * ((z.val : ℤ) : Gap)
  have parity (e d : Gap) : even e ∨ even (e - d) ∨ even d := by
    unfold even
    revert e d; decide
  rcases parity e (gap a b) with ⟨z,rfl⟩ | ⟨z,h⟩ | ⟨z,h⟩
  · refine ⟨a + ((z.val : ℤ) : Ang), (gap_eq_even _).mpr rfl, ?_⟩
    rw [gap_add_intCast, gap_swap b]
    abel
  · rw [h]
    refine ⟨b + ((z.val : ℤ) : Ang), ?_, (gap_eq_even _).mpr rfl⟩
    rw [gap_add_intCast, ← h, add_sub_cancel]
  · obtain ⟨c,hc⟩ := any_gap a e
    exact ⟨c,hc, by rw [h, (gap_eq_even _).mp h, gap_intCast_add, hc]⟩

end Pipes
namespace Book
open Pipes

public lemma gapI_add (d e : Gap) : gapI (d+e) = (gapI d).plus (gapI e) := by
  revert d e; decide

public lemma View.extend_gap {H : Cover} {s : Score H} (v : View s)
    (a b : Ang) (e f : GapI) (he : e.valid) (hf : f.valid)
    (h : e = (v.gap a b).plus f) :
    ∃ c, v.gap a c = e ∧ v.gap b c = f := by
  rw [← gapI_decode _ he, ← gapI_decode _ hf] at *
  rw [View.gap, ← gapI_add, gapI_injective.eq_iff] at h
  obtain ⟨c,hac,hbc⟩ := Pipes.extend_gap
    (v.f.frame.sgn a) (v.f.frame.sgn b) e.decode
  rw [gap_sgn, h, add_sub_cancel_left] at hbc
  refine ⟨v.f.frame.sgn c, ?_, ?_⟩
  · simpa [hac] using v.gap_local (v.f.frame.sgn a) c
  · simpa [hbc] using v.gap_local (v.f.frame.sgn b) c

end Book
end OAI.Geometry.PlaneColoring
