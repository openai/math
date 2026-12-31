module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.Line
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Loads

/-!
Reading evidence from the physical kit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Easel

open Assembly Oscillator Filter Literal Mask Capture

variable {p : ℕ} [Fact p.Prime] {I J W N L M : Type}

open Classical in
def ink (p : ℕ) [Fact p.Prime] (b : I → Set M) : Tape I M (QpBar p) where
  y i v := if v ∈ b i then 1 else 0
  gauge i := MvPolynomial.X i
  degree _ := 1

lemma ink_bit (b : I → Set M) (i) : (ink p b).ink i = bit (b i) := by
  classical
  funext v
  by_cases h : v ∈ b i <;> simp [ink, Tape.ink, bit, h]

lemma ink_valid [Fintype I] (b : I → Set M) (h) : (ink p b).Valid h := by
  classical
  refine ⟨?_,?_,?_,fun _ => Nat.zero_lt_succ _,?_⟩
  · intro i l
    simp only [ink]
    split <;> simp
  · simp [ink]
  · intro i z hf h
    simp [ink] at h
    simp [ink,MvPolynomial.coeff_X,Ne.symm h] at hf
  · intro i z hz
    simp [ink] at hz
    simp [ink,MvPolynomial.coeff_X,Ne.symm hz, Real.exp_pos]

namespace Design

variable [Fintype I] [Finite M] {b : I → Set M}
variable {cut : I → Cell Plane} {g : Design cut}
variable {a : Apt N} {k m n : ℕ} {c : LocalScene p N}
variable (x : Run (g.palette k) (ink p b) a c m n)

def layout (i : I) : g.Line :=
  ⟨fun u => x.wire (i,u,none), fun u j => x.peg (i,u,j)⟩
private lemma peg (i u j) : Peg c x.kit 0 n (-1 - n * g.far) (x.peg (i,u,j)) := by
  let z := (i,u,j)
  have span : (g.palette k).span n = n := by simp [Config.span,palette]
  have p : x.kit.osc.port (x.peg z) = Run.port (g.palette k) n 0 z :=
    x.peg_port 0 _
  have d : Run.depth (g.palette k) 0 z = -1 := by simp [Run.depth,palette]
  refine ⟨x.peg_mem 0 _,x.peg_delta 0 _, ?_,?_,?_,?_,?_⟩
  · rw [p,x.lo,span,zero_sub]
  · rw [p,x.hi,span,zero_add]
  · rw [p]
    simp only [Run.port,d,span]
    exact le_trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) g.positive.le))
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) g.pos.le))
  · rw [p]
    simp only [Run.port,d,span]
    exact le_refl _
  · rw [← d]
    exact ((x.strip 0).kit_full c z).trans ((x.strip_station 0).trans x.station_kit).stock

private lemma bolt_zero (k f) : bolt 0 k f = dart k f := by
  apply Prod.ext <;> simp [bolt,dart,vert]

lemma layout_hung (i) : (layout x i).Hung c x.kit a 0 k m n i (bit (b i)) := by
  rw [← ink_bit]
  refine ⟨?_,peg x i, ?_, ?_⟩
  · intro u
    have e : (g.palette k).flight n i u = g.sweep 0 n u := by
      simp [Config.flight, Config.speed, Config.span, sweep, palette]
    rw [← e]
    exact (x.flew 0 i u).extend x.station_kit
  · rw [Shot,bolt_zero]
    suffices Offer.step _ _ (x.V i) _ _ ∈ x.kit.stock by exact this
    refine Set.mem_union_right _ (Set.mem_union_right _ ⟨i,?_⟩)
    have G : x.G i = x.V i := MvPolynomial.aeval_X _ _
    have d : ((ink p b).degree i : ℝ) = 1 := Nat.cast_one
    rw [Run.special,G,d,one_mul]
    rfl
  · intro u j f hf
    obtain ⟨w,rfl⟩ := g.tipped hf
    rw [Shot,bolt_zero]
    refine Set.mem_union_right _ (Set.mem_union_left _ ⟨(i,u,j,.inl w),?_⟩)
    rw [Run.dye,sub_zero]
    rfl

end Design

end Easel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
