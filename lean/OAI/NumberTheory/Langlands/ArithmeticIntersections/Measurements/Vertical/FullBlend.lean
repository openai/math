module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.FullCap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas

/-!
# Affine interpolation for the final request
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L : Type}

variable [Nontrivial N] {ι : Type} [Finite ι]

private lemma centered (w : Weight ι) (T : Tag N)
    (ds : ι → T.Val → ℝ) (ok : ∀ i, T.fmt.LocalSum (ds i))
    (hd : ∀ t, T.score t = w.bary (fun i => ds i t)) :
    TagPose.Centered (T := T) w (fun i => ⟨T.fmt,ds i,ok i⟩) := by
  have aux (x : Book N) : ∃ a : Apt N, ∃ z : Plane, a.site z = x := by
    obtain ⟨a,h,_⟩ := Book.exists_apt x x
    exact ⟨a,h⟩
  choose a z hz using aux
  have eq : T.fmt = T.fmt.map id := by ext; simp
  refine ⟨hd, Book N, T.fmt, a, fun _ => z, ok, ?_,?_⟩
  · exact fun _ => by rw [show (fun x => (a x).site (z x)) = id from funext hz]; exact eq
  · change T.fmt = T.fmt.map (fun x => (a x).site (w.bary (fun _ => z x)))
    rw [show (fun x => (a x).site (w.bary (fun _ => z x))) = id by
      funext x; rw [w.bary_const,hz]; rfl]
    exact eq

variable [Process] [Finite L]
variable {c : LocalScene p N} {K : Kit c.s p N L} {Z : Signal p L}

open scoped NNRat

private lemma capBlend (w : Weight ι) (b : ι → ℝ) (x : Book N) (q : ℚ≥0) (n : ℕ)
    (cap : Caps) {T : Stamp c.s p N L}
    (hK : K.Good) (hz : K.Open Z) (ht : T.Legal K.osc) :
    let R := fun d => T.pair ((Offer.step c.frame x Z d q).powers n)
    let X := fun d => c.frame.cap c.reader K.osc noPenalty cap (R d)
    c.D.Blend w (X (w.bary b)) (fun i => X (b i)) := by
  intro R X
  have hv (d) := Process.valid c.frame noPenalty cap hK.toValid
    (show (R d).Legal K.osc from ht.pair (Offer.legal_powers (hz.legal_full _ (step_mem_full ..))))
  have mul (r : ℝ) (g : ι → ℝ) : w.bary (fun i => r * g i) = r * w.bary g := by
    let := Fintype.ofFinite ι
    rw [Weight.bary, Weight.bary, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  refine c.blends.blend w _ _ _ (Frame.centered_current _ _ w.sum)
    (Frame.centered_current _ _ w.sum)
    (centered w (R (w.bary b)).tag (fun i => (R (b i)).tag.score) (fun i => (R (b i)).tag.ok) ?_)
    (hv (w.bary b)) (fun i => hv (b i))
  rintro ⟨t,j⟩
  change T.tag.score t + j.val * (q * w.bary b) =
    w.bary (fun i => T.tag.score t + j.val * (q * b i))
  rw [w.bary_add, w.bary_const, mul, mul]

lemma blend_bill_full [Helpers] (w : Weight ι) (b : ι → ℝ) (x : Book N)
    (hK : K.Good) (hz : K.Open Z) :
    c.D.Blend w
      (bill c (K.add (full c.frame x Z (w.bary b))) .one)
      (fun i => bill c (K.add (full c.frame x Z (b i))) .one) := by
  simp only [← total_one_bg, total_full_cap hK hz Stamp.legal_one, one_mul]
  apply Scene.Blend.iSup; intro j
  apply Scene.Blend.iSup; intro n
  apply Scene.Blend.iSup; intro u
  apply Scene.Blend.iSup; intro hu
  apply Scene.Blend.iSup; intro cap
  exact capBlend _ _ _ _ _ _ hK hz (hu.roll_legal hK.legal Stamp.legal_one)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
