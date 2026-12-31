module

public import OAI.CategoryTheory.Langlands.Skew.Diag.Embed

/-!
# From the window formula to generic maximal projection

In fact on these cuts, reduction of the generic image is exactly
the window image. The calculated image lengths are linear in width,
so saturation has no room to add anything.
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open MeasureTheory Depths
open scoped Ac NNReal

set_option autoImplicit false

variable {M : Model} {X C : Bundle M}

namespace Glance
variable (G : Glance M)

/-- Cut after amplification. -/
def amp (C : Bundle M) (U : Sb (G.F X)) : Sb (G.F (X ⊗ₒ C)) :=
  Sb.tensor (X := G.F X) (Y := G.F C) U ⊤

theorem amp_mono (C : Bundle M) : Monotone (G.amp (X := X) C) :=
  fun _ _ h => Sb.tensor_mono h le_rfl

theorem amp_range (C : Bundle M) {Y : Bundle M} (i : Mor Y X) :
    G.amp C (G.F.map i).range = (G.F.map (i ▷ₐ C)).range := by
  unfold amp
  rw [tensor_map, AF.map_aid, Mor.range_tensor, Mor.range_aid]

theorem _root_.OAI.CategoryTheory.Langlands.Skew.StrictIn.passive {Y : Bundle M}
    {i : Mor Y X} (hi : StrictIn i) (C : Bundle M) : StrictIn (i ▷ₐ C) := by
  intro d
  rw [win_tensor_map, AF.map_aid]
  exact monic_passive C (killed X d) (hi d)

theorem amp_top (C : Bundle M) : G.amp (X := X) C ⊤ = ⊤ :=
  Sb.top_tensor_top (G.F X) (G.F C)

/-- Image under projection (after amplification). -/
def shot (p : Mor (X ⊗ₒ C) (X ⊗ₒ C)) (U : Sb (G.F X)) : Sb (G.F (X ⊗ₒ C)) :=
  (G.F.map p).push (G.amp C U)

theorem shot_top (p : Mor (X ⊗ₒ C) (X ⊗ₒ C)) : G.shot p ⊤ = (G.F.map p).range := by
  rw [shot, amp_top, Mor.push_top]

variable [LengthComplete M.C]

theorem red_top (d : ℝ≥0) : G.red (A := X) ⊤ d = ⊤ := by
  have h : StrictIn (aid X) := fun _ => by rw [AF.map_aid]; exact (Mor.IsIso.aid _).monic
  simpa using G.red_range h d

theorem see_red (e : M.w.Ω) (U : Sb (G.F X)) {d : ℝ≥0} {t : ℝ} (ht : 0 ≤ t) (hd : t < d) :
    see e (G.red U d) t = (G.ev e).sb U := by
  obtain ⟨Y, i, hi, rfl⟩ := G.lift U
  rw [G.red_range hi, see_range e (hi d), inside Y e ht hd,
    ← Length.rk, Length.rk_monic _ (G.behavior.mono hi)]
  rfl

theorem eval_amp (e : M.w.Ω) (C : Bundle M) (U : Sb (G.F X)) :
    (G.ev e).sb (G.amp C U) = (G.ev e).sb U * size e C := by
  obtain ⟨_, _, hi, rfl⟩ := G.lift U
  rw [amp_range, ← Length.rk, ← Length.rk, Length.rk_monic _ (G.behavior.mono hi),
    Length.rk_monic _ (G.behavior.mono (hi.passive C))]
  exact size_tensor ..

theorem red_amp (C : Bundle M) (U : Sb (G.F X)) (d : ℝ≥0) :
    G.red (G.amp C U) d = (G.red U d).tensor (⊤ : Sb (win d C)) := by
  obtain ⟨_, _, hi, rfl⟩ := G.lift U
  rw [amp_range, G.red_range (hi.passive C), G.red_range hi, win_tensor_map,
    AF.map_aid, Mor.range_tensor, Mor.range_aid]

theorem red_push (p : Mor X C) (U : Sb (G.F X)) (r : M.w.Ω → ℝ)
    (h : ∀ (d : ℝ≥0) e, (M.w.ev e).sb (((win d).map p).push (G.red U d)) = d * r e)
    (d : ℝ≥0) :
    G.red ((G.F.map p).push U) d = ((win d).map p).push (G.red U d) := by
  obtain ⟨_, i, hi, rfl⟩ := G.lift U
  rw [G.red_range hi, ← Mor.range_seq, ← AF.map_seq, ← Mor.range_seq, ← AF.map_seq]
  refine (G.of_linear _ (r := ∫ e, r e ∂M.w.μ) (fun b => ?_) d).symm
  rw [spanAt, AF.map_seq, Length.rk, Mor.range_seq, ← G.red_range hi, Length.sb, ← M.w.mean,
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun e => h b e)

end Glance

namespace Works

variable [LengthComplete M.C]
variable {p : Mor (X ⊗ₒ C) (X ⊗ₒ C)} {cap : M.w.Ω → ℝ} (h : Works p cap)
    (G : Glance M)
include h

theorem window_length (U : Sb (G.F X)) (d : ℝ≥0) (e : M.w.Ω) :
    (M.w.ev e).sb (((win d).map p).push (G.red (G.amp C U) d)) =
      d * min ((G.ev e).sb U) (cap e) := by
  rw [G.red_amp]
  change (M.w.ev e).sb (screen p (G.red U d)) = _
  refine (at_constant_profile _ ((killed (X ⊗ₒ C) d).sub _) (fun t ht hd => ?_)).2
  exact (h.profile e d _ t ht).trans (by rw [G.see_red e U ht hd])

theorem red_shot (U : Sb (G.F X)) (d : ℝ≥0) :
    G.red (G.shot p U) d = ((win d).map p).push (G.red (G.amp C U) d) :=
  G.red_push p _ (fun e => min _ (cap e)) (h.window_length G U) d

theorem eval_shot (U : Sb (G.F X)) (e : M.w.Ω) :
    (G.ev e).sb (G.shot p U) = min ((G.ev e).sb U) (cap e) := by
  have k := h.window_length G U 1 e
  rwa [← h.red_shot, G.eval_red, NNReal.coe_one, one_mul, one_mul] at k

theorem rank (e : M.w.Ω) : (G.ev e).rk (G.F.map p) = cap e := by
  rw [Length.rk, ← G.shot_top, h.eval_shot, Length.sb_top]
  exact min_eq_right (h.le e)

end Works

/-- On old generic cuts: attained projected rank at output evaluation. -/
theorem Light.old_generic {N : Model} (j : Diag M N)
    {r : ℝ} (l : Light (j.B X) r) [LengthComplete N.C]
    (G : Glance M) (H : Glance N) (U : Sb (G.F X)) (s : Set ℝ) (hs : MeasurableSet s)
    (e : N.w.Ω) :
    (H.ev e).sb (H.shot (l.slice s) ((j.through G H).sub (X := G.F X) U)) =
      min ((G.ev (j.point e)).sb U) (part s * r) := by
  rw [(l.works s hs).eval_shot]
  exact congrArg (min · (part s * r)) (j.through_sub G H e U)

end OAI.CategoryTheory.Langlands.Skew
