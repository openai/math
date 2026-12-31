module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Sector
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel.Blend
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# Averaging relation on sectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open _root_.MeasureTheory
open scoped Ac NNReal

variable {R : Ac.{0}} [Tensor R] {S : WireSys R} {U : R}

lemma mark_clamp {r : WinRead S} {d : ℝ} (hd : 0 ≤ d) (g : r.Good d) (t : ℝ) :
    r.mark (min (max t 0) d) U = r.mark t U := by
  set a := min (max t 0) d
  have rk' : rk (r.mark a U) = rk (r.mark t U) := by
    have ha : 0 ≤ a := le_min (le_max_right ..) hd
    rw [g.rk_mark,g.rk_mark,max_eq_left hd,max_eq_left ha]
    rcases le_total (max t 0) d with l|l
    · rw [show a = _ from min_eq_left l]
    · rw [show a = _ from min_eq_right l,max_eq_right (sub_nonpos.mpr l),sub_self,max_self]
  rcases le_total a t with l|l
  · exact (eq_of_le_of_rk_ge (g.anti l _) rk'.le).symm
  · exact eq_of_le_of_rk_ge (g.anti l _) rk'.ge

open Reel

namespace Drum.Runs

open Combinatorics.Langlands

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℝ → ℝ≥0 → R} {K : Type} [TopologicalSpace K] [MeasurableSpace K] {m : Drum S T K}
    {j : ∀ k, Arc S (T k) Ω} {p : Ω → ℝ → WinRead S}
    (r : m.Runs μ j p) (e : Sector μ) {d : ℝ} (hd : 0 < d)

include r hd

lemma on_dial (t) (ω) :
    (p ω (e.span d ω)).mark (e.atTime d t ω - (0 : Ω → ℝ) ω) U =
      (p ω (e.span d ω)).mark t U := by
  have eq : e.atTime d t ω = min (max t 0) (e.span d ω) := by
    by_cases b : ω ∈ e.area
    · simp [Sector.atTime,Sector.span,Arc.spot,b]
    · simp [Sector.atTime,Sector.span,Arc.spot,b]
  rw [eq, Pi.zero_apply, sub_zero]
  exact mark_clamp ((e.date hd.le).nonneg ω) (r.good ..) t

lemma leaf_rel
    (w : (j e.tag).Walk μ (e.width d) 0 (e.span d) (fun ω => p ω (e.span d ω)))
    (a : KeyIn S U) :
    w.rel ((m.reel j μ).project e d a) (fun ω => watch (p ω (e.span d ω)) a) := by
  cases a with
  | inl x =>
    have h := w.cut x
    rw [(r.shows e.tag (e.date hd.le)).gCut_zero] at h
    exact h
  | inr t =>
    have b := e.earlier hd.le t
    have h := w.mark U b.nonneg b
    simp_rw [r.on_dial e hd] at h
    exact h

variable {α : Type}

lemma walk_rel
    (w : (j e.tag).Walk μ (e.width d) 0 (e.span d) (fun ω => p ω (e.span d ω)))
    (a : α → KeyIn S U) (x : LatExpr α) :
    w.rel (x.eval ((m.reel j μ).project e d ∘ a))
      (fun ω => x.eval (watch (p ω (e.span d ω)) ∘ a)) := by
  induction x with
  | leaf => exact r.leaf_rel e hd w _
  | sup _ _ i k => exact w.sup i k
  | inf _ _ i k => exact w.inf i k

lemma average (pos : 0 < S.mass U) (a : α → KeyIn S U) (x : LatExpr α) :
    let f := fun ω => e.span d ω * traceView (p ω d) a x
    Integrable f μ ∧
      ∫ ω, f ω ∂μ = e.width d * (m.reel j μ).traceProj e d a x := by
  have show' := r.shows e.tag (e.date hd.le)
  obtain ⟨w⟩ := show'.walk_zero
  have hw := r.walk_rel e hd w a x
  have rank := w.rank hw
  rw [show'.den_bot (e.full hd.le),RankPP.rk_bot,add_zero] at rank
  intro f
  have q : f = fun ω => e.span d ω -
      rk (x.eval (watch (p ω (e.span d ω)) ∘ a)) / S.mass U := by
    funext ω
    dsimp only [f]
    by_cases b : ω ∈ e.area
    · rw [show e.span d ω = d from Set.indicator_of_mem b _,traceView_eq hd pos (r.good ..)]
      unfold elapsed; field_simp
    · have z (u : (p ω 0).pred U) : rk u = 0 :=
        le_antisymm (by simpa using (r.good ω 0).rk_le u)
          ((p ω 0).rk_bot.ge.trans (rk_mono bot_le))
      rw [show e.span d ω = 0 from Set.indicator_of_notMem b _,z]
      simp
  have i := (e.date hd.le).integrable
  have k := (w.integrable hw).div_const (S.mass U)
  rw [q]
  refine ⟨i.sub k,?_⟩
  erw [integral_sub i k,integral_div, e.full hd.le,traceProj,rk_rev]
  have wpos : 0 < (e.width d : ℝ) := by rw [e.width_eq hd.le]; exact mul_pos e.pos hd
  have mass : S.mass ((m.reel j μ).W ((m.reel j μ).slot e d)) = (j e.tag).mult * e.width d :=
    show'.mass
  rw [S.rk_top,S.mass_tensor,mass]
  erw [rank]
  have := show'.mult_pos
  field_simp

omit hd

lemma blend {N : Set (ℝ → WinRead S)}
    (h : ∀ᵐ ω ∂μ, ω ∈ e.area → p ω ∈ N) :
    (m.reel j μ).Blend e N := by
  intro d hd U pos α a x y b c t hc
  obtain ⟨ix,hx⟩ := r.average e hd pos a x
  obtain ⟨iy,hy⟩ := r.average e hd pos a y
  have wpos : 0 < (e.width d : ℝ) := by rw [e.width_eq hd.le]; exact mul_pos e.pos hd
  apply le_of_mul_le_mul_right _ wpos
  rw [mul_comm _ (e.width d : ℝ), mul_sub,mul_left_comm _ b,mul_left_comm _ c,← hx,← hy,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (ix.const_mul b) (iy.const_mul c),← e.full hd.le,← integral_const_mul]
  apply integral_mono_ae ((ix.const_mul b).sub (iy.const_mul c)) ((e.date hd.le).integrable.const_mul _)
  filter_upwards [h] with ω hω
  simp only [Pi.sub_apply]
  by_cases mem : ω ∈ e.area
  · have := mul_le_mul_of_nonneg_left (hc _ (hω mem)) ((e.date hd.le).nonneg ω)
    linarith
  · simp [Sector.span,Arc.spot,mem]

end Drum.Runs

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
