module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.MotionActual

/-!
# Numerical contact test with an actual return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands

open AinfOrder

variable {p : ℕ} [Fact p.Prime] {F : GField}

section
variable {T : Type*} [CommRing T] [Algebra (AinfC p) T]

/-- A slice equality criterion when the letters agree up to
a difference divisible by a positive bracket. -/
theorem slice_eq {x x' : T} {δ d : ℚ} (hδ : 0 < δ)
    (hx : BoxLetter p x) (he : boxScale p T δ ∣ x' - x)
    (hi : x' ∈ boxSlice p x d) :
    boxSlice p x' d = boxSlice p x d := by
  let θ := boxScale p T
  rcases le_total d δ with hlo | hhi
  · exact slice_eq_of_dvd_sub ((map_dvd _ (boxBracket_dvd p hlo)).trans he)
  refine le_antisymm (slice_le hi slice_second) (slice_le ?_ slice_second)
  obtain ⟨b,hb⟩ := he
  obtain ⟨c,z,h⟩ := Ideal.mem_span_pair.mp (sub_mem hi slice_first)
  have hθ : θ d = θ δ * θ (d-δ) := by
    unfold θ boxScale
    rw [← map_mul, ← boxBracket_add p hδ.le (sub_nonneg.mpr hhi), add_sub_cancel]
  have hdiv : x ∣ b - θ (d-δ)*z := by
    refine hx.cancel_scale δ _ ⟨c,?_⟩
    rw [mul_sub,← mul_assoc,← hθ,← hb,← h,mul_comm x,mul_comm (θ d),add_sub_cancel_right]
  obtain ⟨c',hc'⟩ := hdiv
  let q := Ideal.Quotient.mk (boxSlice p x' d)
  have qz : q (θ d) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr slice_second

  have qnil : IsNilpotent (q (θ δ * c')) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (d / δ)
    refine ⟨n,?_⟩
    rw [map_mul,mul_pow,← map_pow]
    have hz : q (θ δ ^ n) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      unfold θ boxScale
      rw [← map_pow,← boxBracket_nat_mul _ _ hδ.le]
      exact Ideal.mem_of_dvd _ (map_dvd _ (boxBracket_dvd p ((div_lt_iff₀ hδ).mp hn).le)) slice_second
    rw [hz,zero_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (qnil.isUnit_one_add).mul_right_eq_zero.mp
  have he : (1+θ δ*c')*x = x' - θ d * z := by
    have htmp := congrArg (θ δ * ·) hc'
    rw [mul_sub,← hb,← mul_assoc,← hθ] at htmp
    linear_combination -htmp
  have he' := congrArg q he
  have qx : q x' = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr slice_first
  simpa only [map_mul,map_add,map_one,map_sub,qz,qx,zero_mul,sub_self] using he'
end

namespace Request

variable [BoxBranchAPI] {r : Request F} {ι : F →+* Cp p} {k : ℤ} {h : F.G}
    {y y' : AinfC p}

theorem Local.close_iff (hl : r.Local ι) (hy : IsRoot y) (hy' : IsRoot y') (d : ℚ) :
    r.Close ι y y' d ↔ r.letter ι y' ∈ boxSlice p (r.letter ι y) d := by
  constructor
  · intro eq; rw [show _ = _ from eq]; exact slice_first
  · intro hi
    obtain ⟨δ,hδ,hy⟩ := hy
    obtain ⟨δ',hδ',hy'⟩ := hy'
    refine (slice_eq (lt_min hδ hδ') (hl.boxLetter (hy.isRoot hδ)) ?_ hi).symm
    rw [letter_sub]
    exact dvd_mul_of_dvd_right (map_dvd _ (dvd_sub (hy.mono (min_le_left ..))
      (hy'.mono (min_le_right ..)))) _

def error (r : Request F) (ι : F →+* Cp p) (k : ℤ) (h : F.G) (y : AinfC p) : ℝ :=
  ‖σ ι h r.π - (Ainf.thetaIterate p (Cp p) (-k) y : Cp p)‖

theorem Return.hits_iff (hw : r.Return ι k h) (hl : r.Local ι) (hy : IsRoot y) (d : ℚ) :
    r.Hits ι k h y d ↔ r.error ι k h y ≤ pRad p ((p:ℝ)^(-k) * d) := by
  obtain ⟨e,he⟩ := hl
  obtain ⟨z,hz,hzw⟩ := hw.actual he
  have hp := (Fact.out : p.Prime).pos
  have he0 := (hw.uniform he).pos
  have hzr := hz.isRoot (by positivity)
  specialize hzw d
  rw [Hits, ← (show _ = _ from hzw), eq_comm,
      ← Close, Local.close_iff ⟨e,he⟩ hzr hy, show _ = _ from hzw, twig]
  have b := BoxBranchAPI.branch (σ ι h) (-k)
  rw [b.mem_slice, letter, motion, map_add,map_sub,map_one,map_mul,map_sub,eval_left,
    eval_right, show _ = _ from hw, b.eval_idem_same, sub_self, zero_add, one_mul]
  rfl

theorem Hits.isReturn {d : ℚ} (hd : 0 < d) (hw : r.Hits ι k h y d) : r.Return ι k h := by
  by_contra hr
  have b := BoxBranchAPI.branch (σ ι h) (-k)
  have hm : r.letter ι y ∈ boxSlice p (twig ι k h) d := by
    rw [← (show _ = _ from hw)]
    exact slice_first
  rw [twig,b.mem_slice,letter,motion,map_add,map_sub,map_one,map_mul,sheet,
    b.eval_idem_diff (Ne.symm hr),sub_zero,zero_mul,add_zero,norm_one] at hm
  have hp := (Fact.out : p.Prime).pos
  rw [← pRad_zero p] at hm
  exact ((pRad_strictAnti p) (by positivity)).not_ge hm

end Request
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
