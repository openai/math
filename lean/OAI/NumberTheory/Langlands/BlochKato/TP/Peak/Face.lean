module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.High
import OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof.Sector

/-! Face restriction: mask at amplified level using the scalar mask tensor. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Analysis.Langlands

open Tensor

variable {X I A : Type} [Ring A] [Algebra ℚ A] {D : Club}
  (x y : X) (F : Table X I) (f : I → A) {m : I → ℝ}

private def stencil (m : I → ℝ) (n : ℕ) (j : Fin n → I) : ℚ :=
  if ∑ i, m (j i) = 0 then 1 else 0

private theorem amp_face (hm : ∀ i, f i ≠ 0 → 0 ≤ m i)
    {n : ℕ} (a : Amplifier D A (Fin n)) (j : Fin n → I) :
    repOp a ({i | m i = 0}.indicator f) j =
      stencil m n j • repOp a f j := by
  simp only [repOp,Function.comp_def]
  by_cases hz : ∀ i, m (j i) = 0
  · simp [stencil,hz]
  obtain ⟨i,hi⟩ := not_forall.mp hz
  rw [a.run.map_coord_zero i (by simp [hi])]
  by_cases hj : ∃ i, f (j i) = 0
  · obtain ⟨k,hk⟩ := hj
    rw [a.run.map_coord_zero k hk, smul_zero]
  push Not at hj
  have ne : ∑ k, m (j k) ≠ 0 := fun e => hi
    ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hm _ (hj k))).mp e i (Finset.mem_univ i))
  simp [stencil,ne]

private abbrev blank (n : ℕ) : Table X (Fin n → I) :=
  { repTable F n with s := fun _ => 0, valid := .const _ }

variable [Finite I] [ScoreAPI] {p : Price X ℚ} (hp : p.Law .trivial)
include hp

open Price.ScoreProof in
private theorem cheap (hm : F.fmt.LocalSum m) :
    ∃ c : ℝ, ∀ n : ℕ, 0 < n →
      (blank F n).quote p (stencil m n) ≤ ↑(c * Real.log (2*n)) := by
  classical
  obtain ⟨w, hw, soft⟩ := soft_uniform hp F.fmt
  refine ⟨w * Nat.card I, fun n hn => ?_⟩
  let G := blank F n
  have q (t) : G.quote p t = p.eval G.fmt t := by simpa using hp.score.const G.fmt t 0
  let part (k : Hist F.fmt (Fin n)) :=
    (F.fmt.sector (rep k)).indicator (stencil m n)
  have sum : (fun j => ∑ᶠ k, part k j) = stencil m n := by
    funext j
    let k : Hist F.fmt (Fin n) := ⟨F.fmt.sector j,j,rfl⟩
    have e (l : Hist F.fmt (Fin n)) : F.fmt.sector (rep l) = l.1 :=
      Set.apply_rangeSplitting _ _
    rw [finsum_eq_single _ k]
    · exact Set.indicator_of_mem (by rw [e]; exact F.fmt.mem_sector_self j) _
    · intro l hl
      exact Set.indicator_of_notMem
        (fun h => hl (Subtype.ext ((e l).symm.trans (Format.sector_eq h).symm))) _
  have low k : p.eval (fmt F.fmt _) (part k) ≤ 0 := by
    change p.eval G.fmt (part k) ≤ 0
    let t (_ : Fin n → I) := stencil m n (rep k)
    have e : part k = (F.fmt.sector (rep k)).indicator t :=
      Set.indicator_congr fun j hj => by
        have h := hm.sum_eq hj
        simp only [finsum_eq_sum_of_fintype] at h
        simp [t,stencil,h]
    rw [← q,e]
    refine (hp.score.mask_le (A := G.fmt) (F.fmt.sector_isBox _) t G.s).trans ?_
    rw [hp.score.sep rfl G.full (fun _ _ _ _ _ _ _ => rfl) G.valid]
    apply ciSup_le'
    intro j
    rw [show G.s j = 0 from rfl,WithBot.coe_zero, add_zero]
    rcases eq_or_ne (t j) 0 with h|h
    · rw [h,Tariff.charge_zero]; exact bot_le
    · exact (Tariff.charge_trivial h).le
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [q, ← sum]
  refine (soft part).trans ?_
  simpa using hist_soft_le hw low

public theorem high_face (hD : D.Stable) (ha : Activates D p x y)
    (hm : F.fmt.LocalSum m) (hnn : ∀ i, f i ≠ 0 → 0 ≤ m i) :
    ∃ c : ℝ, ∀ n : ℕ, 0 < n → ∀ a : Amplifier D A (Fin n),
      high x y p a F ({i | m i = 0}.indicator f) ≤
        high x y p a F f + ↑(c * Real.log (2*n)) := by
  obtain ⟨c,hc⟩ := cheap F hp hm
  refine ⟨c, fun n hn a => ?_⟩
  unfold high
  rcases eq_or_ne ((blank F n).quote p (stencil m n)) ⊥ with e|e
  · have zero := hp.score.bot_iff.mp e
    rw [show repOp a ({i | m i = 0}.indicator f) = scalar _ 0 from
      funext fun j => by rw [amp_face f hnn,zero]; simp [scalar],
      Raw.scalar_eq hp hD ha a.ok]
    rw [Table.quote, hp.score.bot_iff.mpr rfl,wExtend_bot]
    exact bot_le
  obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp e
  have le : r ≤ c * Real.log (2*n) := WithBot.coe_le_coe.mp (hr.trans_le (hc n hn))
  refine le_trans ?_ (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr le))
  rw [← Raw.product hp _ _ _ _ _ hr.symm]
  refine Raw.copy hp (fun j => (j,j)) (fun _ _ _ h => ⟨h,h⟩) ?_ (amp_face f hnn a)
  intro j
  exact (add_zero _).ge

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
