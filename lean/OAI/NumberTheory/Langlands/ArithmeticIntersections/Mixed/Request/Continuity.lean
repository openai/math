module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.MotionActual
public import OAI.NumberTheory.Langlands.Study.StudyWittRect

/-!
# Classical local constancy of contact data for regular paths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Filter Topology BLine ArithmeticGeometry.Langlands.AinfOrder

variable {p : ℕ} [Fact p.Prime] {F : GField} {r : Request F} {ι : F →+* Cp p}

namespace Request

open ArithmeticGeometry.Langlands

variable [BoxBranchAPI]

lemma At.pow_mem {e : ℕ} (hl : r.At ι e) {δ d : ℚ} (hδ : 0 < δ)
    {y} (hy : Thick δ y) {n : ℕ} (hd : d ≤ n * δ) :
    (p : AinfOrder p F)^n ∈ boxSlice p (r.letter ι y) d := by
  have hm : (p : AinfOrder p F) ∈ boxSlice p (r.letter ι y) δ :=
    slice_anti p _ (le_mul_of_one_le_left hδ.le
      (by exact_mod_cast (Uniform.pos hl)))
      ((hl.motionInfo (hy.isRoot hδ)).p_mem hy)
  obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp hm
  apply slice_anti p _ hd
  let z := b * boxScale p _ δ
  rw [← sub_add_cancel ((p : AinfOrder p F)^n) (z^n)]
  apply add_mem
  · apply Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _)
    rw [← he, add_sub_cancel_right]
    exact Ideal.mul_mem_left _ _ slice_first
  · simp only [z, boxScale, mul_pow, ← map_pow, ← boxBracket_nat_mul _ _ hδ.le]
    exact Ideal.mul_mem_left _ _ slice_second

lemma Local.close_of_sub_mem_rect (hl : r.Local ι)
    {δ d : ℚ} (hδ : 0 < δ) {y y'} (hy : Thick δ y) (hy' : Thick δ y')
    {n : ℕ} (hd : d ≤ n * δ) (h : y' - y ∈ boxRect p n d) : r.Close ι y y' d := by
  obtain ⟨e,he⟩ := hl
  have hs {z} (hz : Thick δ z) : r.letter ι y - r.letter ι y' ∈ boxSlice p (r.letter ι z) d := by
    rw [letter_sub]
    apply Ideal.mul_mem_left
    obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp h
    rw [← h,map_add,map_mul,map_mul,map_pow,map_natCast]
    exact add_mem (Ideal.mul_mem_left _ _ (he.pow_mem hδ hz hd))
      (Ideal.mul_mem_left _ _ slice_second)
  apply le_antisymm <;> refine slice_le ?_ slice_second
  · simpa using add_mem (hs hy') slice_first
  · simpa using sub_mem slice_first (hs hy)

lemma Local.eventually_close (hl : r.Local ι)
    {S : Study (Tilt p (Cp p))} {V} (hr : V ⊆ S.region) {f} (hf : S.WRegOn V f)
    {z₀} (hz : pt z₀ ∈ V) {δ : ℚ} (hδ : 0 < δ) (ht : ∀ᶠ z in 𝓝 z₀, Thick δ (f z))
    (d : ℚ) : ∀ᶠ z in 𝓝 z₀, r.Close ι (f z₀) (f z) d := by
  obtain ⟨n,hn⟩ := exists_nat_gt (d/δ)
  filter_upwards [hf.eventually_sub_mem_rect hr hz n d,ht] with z hz ht'
  exact hl.close_of_sub_mem_rect hδ ht.self_of_nhds ht' ((div_lt_iff₀ hδ).mp hn).le hz

end Request
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
