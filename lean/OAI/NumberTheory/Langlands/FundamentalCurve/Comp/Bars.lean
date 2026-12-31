module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Voice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-! Initial bars of local specialization. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [Venue B]
namespace Span
variable (s : Span B)

abbrev thru (c : ℝ) : Span B := ({s with b := c})
abbrev after (c : ℝ) : Span B := ({s with a := c})
abbrev inc (c) (A : B.R.Bundle) := s.place.slide s.a c s.a s.b A.obj
abbrev ender (c) (A : B.R.Bundle) := s.place.slide s.a s.b c s.b A.obj

abbrev chunk (A) (c) (x) := (s.inc c A).push ((s.thru c).sp A x)

abbrev Fits (c : ℝ) := s.a ≤ c ∧ c ≤ s.b
variable {c d : ℝ}

lemma strip (h : s.Fits c) (A x) :
    s.chunk A c x = s.sp A x ⊓ (s.ender c A).ker := by
  rw [←ExactA.iff_range.mp (s.place.slide_exact h.1 h.2 _)]
  exact s.place.canSpec.slide_prefix_push_sp h.1 h.2 A x

lemma strip_size (h : s.Fits c) (A x) :
    rk (s.chunk A c x) = (c-s.a)*rk x := by
  trans rk ((s.thru c).sp A x)
  · exact B.R.deg_push_of_monic (s.place.slide_prefix_monic h.1 h.2 _) _
  rw [(s.thru c).size]
  rw [time,width,max_eq_left (by exact sub_nonneg.mpr h.1)]

lemma ending (h : s.Fits c) (A x) :
    (s.ender c A).push (s.sp A x) = (s.after c).sp A x :=
  s.place.canSpec.slide_suffix_push_sp h.1 h.2 A x


lemma suffix_gap (h : s.Fits c) (A x) (Z : (s.after c).cuts A) :
    rk ((s.ender c A).pull Z ⊓ s.sp A x) =
    rk (Z ⊓ (s.after c).sp A x) + (c-s.a)*rk x := by
  rw [inf_comm,inf_comm Z,←s.ending h,←Mor.push_inf_pull,←s.strip_size h,s.strip h]
  set f := s.ender c A
  have m : f.ker ≤ f.pull Z := f.pull_mono bot_le
  apply eq_add_of_sub_eq ?_
  rw [show s.sp A x ⊓ f.ker = (s.sp A x ⊓ f.pull Z) ⊓ f.ker by rw [inf_assoc,inf_of_le_right m]]
  exact (B.R.deg_push ..).symm

lemma chunk_end (h : s.Fits c) (k : c ≤ d) (j : d ≤ s.b) (A x) :
    (s.ender c A).push (s.chunk A d x) = (s.after c).chunk A d x := by
  unfold chunk inc ender
  rw [←Mor.seq_push,s.place.slide_seq_slide le_rfl j h.1 le_rfl,
      ←s.place.slide_seq_slide h.1 le_rfl le_rfl j,Mor.seq_push]
  rw [(s.thru d).ending (c:=c) ⟨h.1,k⟩]

lemma section_toll {A} (t : Till A) (h : s.Fits c) (x)
    (y : (s.thru c).sp A x ≤ t.toll (s.thru c)) :
    s.chunk A c x ≤ t.toll s := by
  rw [chunk,Mor.push_le_iff,Till.toll,←Mor.seq_pull,←s.place.slide_nat,
      Mor.seq_pull,s.place.canSpec.slide_prefix_pull_sp h.1 h.2]
  exact y


def part (A) (Z : s.cuts A) c := Z ⊓ (s.ender c A).ker

lemma part_growth (h : s.Fits c) (k : c ≤ d) (j : d ≤ s.b) (A Z x)
    (i : s.chunk A d x ≤ Z) :
    (d-c)*rk x ≤ rk (s.part A Z d) - rk (s.part A Z c) := by
  rw [←(s.after c).strip_size (c:=d) ⟨k,j⟩,←s.chunk_end h k j]
  apply (rk_mono ((s.ender c A).push_mono (show _ ≤ s.part A Z d from
    le_inf i ((s.strip ⟨h.1.trans k,j⟩ A x).le.trans inf_le_right)))).trans
  have m : (s.ender c A).ker ≤ (s.ender d A).ker := by
    unfold ender
    rw [←s.place.slide_seq_slide h.1 le_rfl k le_rfl,Mor.ker_seq]
    exact Mor.pull_mono _ bot_le
  conv_rhs =>
    rw [show s.part A Z c = s.part A Z d ⊓ (s.ender c A).ker by
      rw [part,part,inf_assoc,inf_of_le_right m]]
  exact le_of_eq (B.R.deg_push ..)


end Span

lemma Cable.trap {f F G : ℝ → ℝ} {z} (p : 0 ≤ z)
    (l : ∀ ⦃a b⦄, 0 ≤ a → a ≤ b → b ≤ z → F b-F a ≤ (b-a)*f a)
    (r : ∀ ⦃a b⦄, 0 ≤ a → a ≤ b → b ≤ z → (b-a)*f b ≤ G b-G a) :
    F z-F 0 ≤ G z-G 0 := by
  refine dilute (K:=f 0-f z) p fun n d _ hd _ e => ?_
  suffices ∀ k : ℕ, k*d ≤ z →
      F (k*d) - F 0 ≤ G (k*d) - G 0 + d * (f 0 - f (k*d)) by simpa only [e] using this n e.le
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    intro b
    have q : 0 ≤ k*d := by positivity
    have j := le_add_of_nonneg_right (a:=(k:ℝ)*d) hd
    linarith only [ih (j.trans b),l q j b,r q j b]

namespace Span
variable (s : Span B)

lemma part_volume (A Z) (F : ℝ → A.Cut) (x : A.Cut)
    (r : Cable.Falling (fun a => rk (x ⊓ F a)))
    {z q ν c} (p : 0 ≤ z) (l : 0 ≤ q) (n : 0 ≤ ν) (lo : s.a ≤ c)
    (hi : c + max (z-q) 0 * ν ≤ s.b)
    (h : ∀ a, 0 ≤ a → a ≤ z → s.chunk A (c + max (a-q) 0 * ν) (x ⊓ F a) ≤ Z) :
    ν*((∫ a in 0..z, rk (x ⊓ F a))-q*rk x) + rk (s.part A Z c) ≤ rk Z := by
  let d (a : ℝ) := c + max (a-q) 0 * ν
  have d0 : d 0 = c := by unfold d; rw [max_eq_right (by linarith),zero_mul,add_zero]
  have m : Monotone d := fun a b k => by unfold d; gcongr
  have g := Cable.trap (f:=fun a => ν*rk (x ⊓ F a))
    (F:=fun a => ν*∫ t in 0..a, rk (x ⊓ F t))
    (G:=fun a => rk (s.part A Z (d a))+ν*min a q*rk x)
    p (fun a b u v _ => by
      linarith only [mul_le_mul_of_nonneg_left (r.integral u v).2 n]) (fun a b u v w => by
        have j := s.part_growth ⟨lo.trans (d0.ge.trans (m u)),(m (v.trans w)).trans hi⟩
          (m v) ((m w).trans hi) A Z _ (h b (u.trans v) w)
        have e (a : ℝ) : d a = c + (a-min a q)*ν := by
          unfold d; rw [show a-min a q = max (a-q) 0 by cases min_cases a q <;> cases max_cases (a-q) 0 <;> linarith]
        rw [show d b - d a = ((b-a)-(min b q-min a q))*ν by rw [e,e]; ring] at j
        linarith only [j,mul_le_mul_of_nonneg_left (rk_mono (inf_le_left (a:=x) (b:=F b)))
          (mul_nonneg (sub_nonneg.mpr (min_le_min v le_rfl (d:=q))) n)])
  rw [d0,min_eq_left l,intervalIntegral.integral_same] at g
  linarith only [g,rk_mono (show s.part A Z (d z) ≤ Z from inf_le_left),
    mul_le_mul_of_nonneg_left (min_le_right z q) (mul_nonneg n (rk_nonneg x))]

end Span
end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
