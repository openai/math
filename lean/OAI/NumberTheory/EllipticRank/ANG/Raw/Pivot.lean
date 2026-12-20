module

public import OAI.NumberTheory.EllipticRank.ANG.Raw.Rise

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Wind
open Filter MeasureTheory
open scoped Topology Classical

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α A B : Type} {ι : Type} [Fintype ι]

variable {a : Chart S ι} {p q : Face ι} {f : α → A} {g : α → B}
variable {x : Station C α} {b : Booth C α} {u : Config S K α} {k l : Sector ι}

lemma rangeLog_nonneg (f : α → A) : 0 ≤ rangeLog f := by
  unfold rangeLog
  cases Nat.card (Set.range f) with
  | zero => simp
  | succ _ => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)

namespace Offer

lemma mix {s c d : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (h : Offer b u (tap a f p) c) (j : Offer b u (tap a f q) d) :
    Offer b u (tap a f ((1-s) • p + s • q)) ((1-s)*c + s*d) := by
  refine ⟨good_record, fun {_} hz =>
    (b.convex (hz.add good_record) (hz.add good_record) hs
      (.add (.refl _) (mix_tap ..))).trans ?_⟩
  apply (add_le_add
    (mul_le_mul_of_nonneg_left (h.le hz) (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left (j.le hz) hs.1)).trans
  exact le_of_eq (by ring)

lemma mix_free {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (h : Knows b u a f p) (j : Knows b u a f q) :
    Knows b u a f ((1-s) • p + s • q) :=
  (h.mix hs j).weaken (by simp)

lemma discount {c : ℝ} {v : Config S K α} (h : Offer b u v c) (d : ℝ)
    (dec : ∀ e > d, Offer b u v e → ∃ e' < e, Offer b u v e') :
    Offer b u v d := by
  by_cases z : Offer b u v d
  · exact z
  let F := {e | Offer b u v e}
  have bound : d ∈ lowerBounds F :=
    fun e m => le_of_not_gt fun q => z (weaken m q.le)
  have ne : F.Nonempty := ⟨_,h⟩
  have k : Offer b u v (sInf F) := by
    refine of_le_all fun _ j => ?_
    obtain ⟨_,m,lt⟩ := exists_lt_of_csInf_lt ne j
    exact weaken m lt.le
  apply k.weaken
  by_contra! r
  obtain ⟨_,lt,m⟩ := dec _ r k
  exact lt.not_ge (csInf_le ⟨_,bound⟩ m)

private lemma small (tf : Hue a b.x k f) (r : Face ι) (ne : r ≠ 0)
    (m : k.carrier ⊆ side r) (p : Face ι) (e : ℝ) (ep : 0 < e) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, solo b.x a f (r + s • p) < s * e := by
  have pos : 0 < ‖dual ι r‖ := norm_pos_iff.mpr (by simpa)
  have t : Tendsto (fun s => s * (2 * ‖dual ι p‖^2 * rangeLog f)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      nhdsWithin_le_nhds).mul_const (2 * ‖dual ι p‖^2 * rangeLog f))
  obtain ⟨s,hs,j⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
    (t.eventually (gt_mem_nhds (mul_pos pos ep)))).exists
  refine ⟨s,hs, lt_of_le_of_lt (tf.solo_le_rise _) ?_⟩
  apply lt_of_mul_lt_mul_left _ pos.le
  rw [← mul_assoc]
  apply lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (rise_quadratic m _) (rangeLog_nonneg f))
  rw [map_smul,norm_smul,Real.norm_of_nonneg hs.1.le]
  convert mul_lt_mul_of_pos_left j hs.1 using 1 <;> ring

variable [AddCommGroup A] {g : α → A}

/-- Two taps of the sum at a displacement pointing towards one sector.
Contract any proposed positive price to tap f alone; a small extra
displacement of f in the return leg costs quadratically. -/
private lemma tilted
    (tf : Hue a b.x k f) (tg : Hue a b.x l g)
    (r : Face ι) (ne : r ≠ 0)
    (kf : k.carrier ⊆ side r) (lg : ∀ s ∈ l, 0 ≤ r (dir s))
    (h : Knows b u a (f+g) p) (j : Knows b u a (f+g) (p+r)) :
    Knows b u a f p := by
  refine (base.copy _).discount _ fun e ep rt => ?_
  obtain ⟨s,hs,low⟩ := small tf r ne kf p e ep
  have o := mix ⟨hs.1.le, hs.2.le⟩ rt base
  rw [smul_zero,add_zero,mul_zero,add_zero] at o
  have t := o.copy (p+r)
  rw [show p + r - (1-s) • p = r + s • p by rw [sub_smul (1:ℝ) s p,one_smul]; abel] at t
  have back := (t.fetch₂ (k := g) j (fun _ _ l m => by
    simpa using congrArg₂ (fun (a b : A) => b-a) l m)).move (q := p) tg
    (fun s m => by rw [add_apply]; exact le_add_of_nonneg_right (lg s m))
  refine ⟨_, ?_, back.fetch₂ h (fun _ _ l m => by
    simpa using congrArg₂ (fun (a b : A) => b-a) l m)⟩
  linarith only [low]

lemma pivot
    (tf : Hue a b.x k f) (tg : Hue a b.x l g)
    (r : Face ι) (ne : r ≠ 0)
    (kf : ∀ s ∈ k, r (dir s) ≤ 0) (lg : ∀ s ∈ l, 0 ≤ r (dir s))
    (h : Knows b u a (f+g) p) :
    Knows b u a f p := by
  obtain ⟨B,bound⟩ := l.compact.bddAbove_image
    (show Continuous (fun s => r (dir s)) by fun_prop).continuousOn
  let w : Face ι := -(max B 0) • coord none
  have w0 (s) : w (dir s) ≤ 0 := by simp [w]
  have lo (v : Face ι)
      (m : ∀ s ∈ k, v (dir s) ≤ 0) (n : ∀ s ∈ l, v (dir s) ≤ 0) :
      Knows b u a (f+g) v :=
    ((tf.knows m).fetch₂ (tg.knows n) (fun _ _ => congrArg₂ (·+·))).weaken (by simp)
  have here := lo w (fun s _ => w0 s) (fun s _ => w0 s)
  have there := lo (w+r)
    (fun s m => by rw [add_apply]; exact add_nonpos (w0 s) (kf s m))
    (fun s m => by simpa [w] using (bound ⟨s,m,rfl⟩).trans (le_max_left B 0))
  have t : Tendsto (fun s => s * solo b.x a f (p-w)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      nhdsWithin_le_nhds).mul_const (solo b.x a f (p-w)))
  apply Offer.close t
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have h' := mix_free ⟨hs.1.le,hs.2.le⟩ h there
  rw [smul_add, ← add_assoc] at h'
  have m := tilted tf tg (s • r) (smul_ne_zero hs.1.ne' ne)
    (fun z hz => by
      change (s • r) (dir z) ≤ 0
      simpa using mul_nonpos_of_nonneg_of_nonpos hs.1.le (kf z hz))
    (fun z hz => by simpa using mul_nonneg hs.1.le (lg z hz))
    (mix_free ⟨hs.1.le,hs.2.le⟩ h here) h'
  apply (m.copy p).weaken
  rw [zero_add, show p - ((1-s) • p + s • w) = s • (p-w) by
        rw [sub_smul (1:ℝ) s p,one_smul,smul_sub]; abel,
      solo_smul _ _ _ hs.1.le]

end Offer
end OAI.NumberTheory.EllipticRank.ANG
