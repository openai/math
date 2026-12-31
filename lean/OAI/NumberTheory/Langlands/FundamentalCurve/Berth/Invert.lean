module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Berth.Cross
import OAI.NumberTheory.Langlands.Fat
import Mathlib.Tactic.LinearCombination

/-!
The nontrivial inverse step. Charge the deficit of the reversal in slices:
on each thin slice, the range of the relation must almost fill after
specialization, because the comparator is invertible.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Berth

open Payload Filter
open scoped Ac

variable {G : Ground} [G.Places] {A : Arena G} {k : Type} [Field k]
  {W : Wires A k} {D : W.Denoms} {C : Ac.{0}} {j : W.C → C}
  {γ : Ultrafilter G.Far} {χ : G.Pt} {v : ℝ}
  {p : Payload W j γ} {P H : Pattern G.Z} {X Y : W.C}

variable {f : G.Z → G.Z → Mor X Y} {g : G.Z → G.Z → Mor Y X}

namespace Payload.Valid

variable (hp : p.Valid D P χ v)
include hp

private theorem fixed_le (fit : Fits H P) {r : Mor X Y} (hr : W.Strict r) :
    p.U.image (p.fixed r) (p.note H X) ≤ p.note H Y :=
  (hp.good hr).inc <| p.ch.reflect_le
    (p.ch.image (hp.fix_rel hr) (hp.tab_rel fit X))
    (hp.tab_rel fit Y)
    (fun a => .of_forall fun i =>
      (hp.reads a i).carry hr (pulse_nonneg ..) (pulse_le fit.le ..))

private theorem fixed_eq (fit : Fits H P) {r : Mor X Y} {s : Mor Y X}
    (hr : W.Strict r) (hs : W.Strict s) (h : s ≫ₐ r = aid Y) :
    p.U.image (p.fixed r) (p.note H X) = p.note H Y := by
  apply PP.image_eq_of_cov _ (hp.fixed_le fit hr) (hp.fixed_le fit hs)
  rw [fixed, fixed, ← (hp.good hs).sp_seq (hp.good hr), ← p.σ.sp_graph]
  apply congrArg
  apply p.ch.reflect_eq (p.ch.seq (hp.fix_rel hs) (hp.fix_rel hr)) (p.ch.graph _)
  intro a
  filter_upwards with i
  rw [still, still, ← (hp.reads ..).view_seq hs hr, h, (hp.reads ..).view_aid]

private theorem rev_target (fit : Fits H P)
    (sf : ∀ x y, W.Strict (f x y)) (sg : ∀ x y, W.Strict (g x y))
    (hl : ∀ x y, f x y ≫ₐ g x y = aid X)
    (hr : ∀ x y, g x y ≫ₐ f x y = aid Y) (a i) :
    (p.T a i).rev (p.target H f a i) = p.target H g a i := by
  have k := hp.reads a i
  apply (k.fn (sf ..)).rev_fat (k.fn (sg ..))
  · rw [← k.view_seq (sf ..) (sg ..), hl, k.view_aid]
  · rw [← k.view_seq (sg ..) (sf ..), hr, k.view_aid]
  · exact k.carry (sf ..) (pulse_nonneg ..) (pulse_le fit.le ..)
  · exact k.carry (sg ..) (pulse_nonneg ..) (pulse_le fit.le ..)

end Payload.Valid

theorem Reach.inverse [W.Laws] [Pattern.CylRules G.K]
    (hf : Reach D j γ χ v f) (ef : W.score.Eligible f)
    (short : W.score.Short γ f)
    (sg : ∀ x y, W.Strict (g x y))
    (hl : ∀ x y, f x y ≫ₐ g x y = aid X)
    (hr : ∀ x y, g x y ≫ₐ f x y = aid Y) :
    Reach D j γ χ v g := by
  intro H hH ε he
  obtain ⟨δ, hd, hd'⟩ := small H.mass (half_pos he)
  let Inv (B : Pattern G.Z) := ∃ c : ℝ,
    ∀ (P : Pattern G.Z) (p : Payload W j γ), p.Valid D P χ v → Fits H P →
      ∀ R t, p.Hit R H f t →
      let r := p.U.ran (p.σ.sp R)
      gap ⊤ r ≤ v * (B.mass * δ + c * t) + gap (p.note B Y) r
  have inv : Inv H := by
    apply hH.thin_induction
    · refine ⟨0, fun P p hp fit R t hR => ?_⟩
      simp [hp.note_zero]
    · intro x _
      filter_upwards [short.thin ef x hd] with K near
      rintro hK B hB hle ⟨c, prev⟩
      refine ⟨c + 2, fun P p hp fit R t hR => ?_⟩
      intro r
      have fb : Fits B P := ⟨hB, (le_add_of_nonneg_right
        (Pattern.zero_le K)).trans (hle.trans fit.le)⟩
      have step := hp.cross hR fit ef.strict (ef.strict x 1) hB hK hle near
      rw [hp.fixed_eq fb (ef.strict x 1) (sg x 1) (hr x 1)] at step
      let N := p.note (B + K) Y
      have step' := (gap_triangle (p.note B Y) (r ⊔ N) r).trans (add_le_add step le_rfl)
      have jump : gap (r ⊔ N) r = gap N r := by
        rw [sup_comm, gap_eq, sup_assoc, sup_idem, ← gap_eq]
      rw [jump] at step'
      rw [Pattern.mass_add]
      linear_combination prev P p hp fit R t hR + step'
  obtain ⟨c, bound⟩ := inv
  obtain ⟨t, ht, ht'⟩ := small (max (c + 1) 1) (half_pos he)
  have te : t ≤ ε := calc
    t = 1 * t := (one_mul _).symm
    _ ≤ ε / 2 := (mul_le_mul_of_nonneg_right (le_max_right ..) ht.le).trans ht'
    _ ≤ ε := half_le_self he.le
  have charge : H.mass * δ + c * t + t ≤ ε := by
    have bc := (mul_le_mul_of_nonneg_right (le_max_left ..) ht.le).trans ht'
    linear_combination hd' + bc
  filter_upwards [hf hH ht, bulk_fits hH] with P prev fit p hp
  obtain ⟨R, hR⟩ := prev hp
  refine ⟨p.S.rev R, (hR.near.rev.mono te).congr
    (fun a => .of_forall (hp.rev_target fit ef.strict sg hl hr a)), ?_⟩
  rw [hp.scale, p.σ.deficit_rev]
  linear_combination bound P p hp fit R t hR + hp.gap_end hR fit +
    mul_le_mul_of_nonneg_left charge hp.pos.le

/-- Abstract propagation: packet stock turns the short-window theorem
into full propagation. -/
theorem Stock.horizon [W.Laws] [W.LongView] [Pattern.CylRules G.K]
    [G.LambdaRules] [G.CalibrationRules] [G.Top] [A.Top] [D.Laws]
    (stock : Stock D j γ)
    (profiles : ∀ {X Y : W.C} {U} {d : G.Z → G.Z → Mor X Y},
      D.Has U d → U.IsProfile)
    (short : D.HasShort γ) :
    D.Horizon γ := by
  apply Wires.Denoms.horizon_of_relay short
  intro X Y f hf
  refine stock.relay ?_ hf.eligible.strict
  intro χ v _
  induction hf with
  | left h => exact .left h
  | right h => exact .right h
  | add hf hg ih jh => exact ih.add jh hf.eligible.strict hg.eligible.strict
  | seq hf hg ih jh => exact ih.seq jh hf.eligible.strict hg.eligible.strict
  | inverse hf hl hr hg ih => exact ih.inverse hf.eligible (hf.short short) hg hl hr
  | limit f hf u hg ih => exact .limit f ih (fun n => (hf n).eligible.strict) hg u
  | divide hf hd hU hF ht hq ih _ =>
    exact ih.divide hU (profiles hU) hq hd.eligible.strict
      (Wires.Denoms.Flat.divide hf hd hU hF ht hq).eligible.strict (short.pole hU)

end OAI.NumberTheory.Langlands.FundamentalCurve.Berth
