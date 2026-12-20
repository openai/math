module

public import OAI.NumberTheory.BSD.C13.Light.Scalar
public import OAI.NumberTheory.BSD.C06.Lex.DiagAffine
import OAI.NumberTheory.BSD.C13.Frame.Positive
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.C07.Pair.Plus.Width

/-!
# Separate affinity of blind functions
-/

public section
namespace OAI.NumberTheory.BSD.Split

variable {J : Scope} (S : Split J)
variable {a b : Axis → ℚ} {x : Width} {f : Width → ℝ} {i : Axis}

lemma diag_bump_two (a) (hi : i ∈ S.m) :
    S.diag (a + Pi.single i 2) = S.diag a + 2 • i.sq := by
  rw [diag_add]
  simp [diag, Pi.single_apply, hi, Axis.sq, two_smul]

lemma inTail_of_positive (ha : S.Positive (a - b)) :
    S.inTail (S.diag b) (S.diag a) :=
  S.inTail_diag (fun i hi => sub_pos.mp (ha i hi))

theorem sepTwo_of_diagAffine
    (h : ∀ ⦃a⦄, S.Positive (a - b) → DiagAffine J (S.diag a) f) :
    S.SepTwo b (fun a => f (S.diag a)) := by
  intro a ha i hi
  simp only [S.diag_bump_two _ hi]
  simpa only [add_zero] using h ha .zero i (S.m_sub hi)

private theorem slide {d : Width} (hd : DiagonalWidthIn J d)
    (hx : S.mm x = S.diag a) (ha : S.Positive (a - b)) :
    ∃ a, S.mm (x+d) = S.diag a ∧ S.Positive (a - b) := by
  have hd' : DiagonalWidthIn S.m (S.mm d) := hd.restrict S.m
  obtain ⟨p, hp, e⟩ := hd'.1.exists_diagW hd'.2
  let c (i : Axis) := if hi : i ∈ S.m then p ⟨i,hi⟩ else 0
  refine ⟨a + c, ?_, fun i hi => ?_⟩
  · have eq : S.diag c = diagW p := by
      rw [diag, ← S.m.sum_attach]
      simp [c, diagW, Axis.w, Axis.sq]
    rw [map_add, hx, e, ← eq, diag_add]
  rw [add_sub_right_comm]
  apply add_pos_of_pos_of_nonneg (ha i hi)
  simpa [c,hi] using hp ⟨i,hi⟩

variable {S}

theorem Blind.diagAffine (hf : S.Blind f) (ha : S.Positive (a - b))
    (h : S.SepTwo b (fun a => f (S.diag a)))
    (hx : GoodWidthIn J x) (e : S.mm x = S.diag a) :
    DiagAffine J x f := by
  intro d hd i hi
  obtain ⟨p, e', hp⟩ := S.slide hd e ha
  have h0 := hx.add hd.valid
  have h1 := h0.add (.step hi)
  have h2 := h1.add (.step hi)
  rcases S.m_or_u hi with him | hiu
  · have he := h hp i him
    simp only [S.diag_bump_two _ him] at he
    have hd0 := S.good_diag p
    have hd1 := hd0.add (.step hi)
    have hd2 := hd1.add (.step hi)
    rw [← S.mm_diag p, map_add] at e'
    rw [hf h0 hd0, hf h1 hd1, hf h2 hd2]
    · exact he
    all_goals simp only [map_add, e']
  · have hm := S.mm_of_u (GoodWidthIn.step hiu).2
    rw [hf h2 h1, hf h1 h0, two_mul]
    · rw [map_add, hm, add_zero]
    · rw [map_add, hm, add_zero]

open scoped ComplexOrder
open Filter in
theorem inTail.lower_diag (hx : S.inTail (S.diag b) x) :
    ∃ a y, S.Positive (a-b) ∧ S.inTail (S.diag b) y ∧
      S.mm y = S.diag a ∧ (x-y).PD J := by
  obtain ⟨n, h, hn⟩ := ((hx.lower_sandwich_tail (S.good_diag _)).and
    (eventually_gt_atTop 0)).exists
  let a := b + (fun _ => 1/(n:ℚ))
  have ha : S.Positive (a-b) := by
    simpa [a, Positive] using (show ∀ i ∈ S.m, 0 < 1/(n:ℚ) from fun _ _ => by positivity)
  have hu := (GoodWidthIn.proj S.allDiv_u).nsmul n
  refine ⟨a, S.diag a - _, ha, (S.inTail_of_positive ha).sub_u hu, ?_, ?_⟩
  · rw [map_sub, mm_diag, S.mm_of_u hu.2, sub_zero]
  · simpa only [a, diag_add, diag_const] using h

end OAI.NumberTheory.BSD.Split
