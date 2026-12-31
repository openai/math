module

public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Posting scores in windows

Shared abstraction for the pairing projection argument in first (AR) and
second (Arith) systems. A Vista sees generic cuts as specialized across
windows; we only need prefixes. Post the positive part of a bounded score
as a window subobject: join the specialized cuts on all prefixes with
length given by the level. Charge for the posted score at a cut by rank
of the intersection with that specialization; it is stable as soon as
the window contains the score range. Ranks here can be scaled.
-/

@[expose] public noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable (L : Type) [CompleteLattice L] [Ranked L]

structure Vista (scale : ℝ → ℝ) where
  W : ℝ → Type
  [lattice (t : ℝ) : CompleteLattice (W t)]
  [ranked (t : ℝ) : Ranked (W t)]
  [ok (t : ℝ) : CutOK (W t)]
  sp (t : ℝ) : L → W t
  inc (t H : ℝ) : W t → W H
  back (t H : ℝ) : W H → W t
  gc (t H) : GaloisConnection (inc t H) (back t H)
  sp_mono {t} : 0 ≤ t → Monotone (sp t)
  rk_sp {t} (ht : 0 ≤ t) (u) : rk (sp t u) = scale t * rk u
  mass {t} (ht : 0 ≤ t) : rk (⊤ : W t) = scale t * rk (⊤ : L)
  inc_inc {t H K} (ht : 0 ≤ t) (h : t ≤ H) (h' : H ≤ K) (z) :
    inc H K (inc t H z) = inc t K z
  rk_inc_inf {t H} (ht : 0 ≤ t) (h : t ≤ H) (z u) :
    rk (inc t H z ⊓ sp H u) = rk (z ⊓ sp t u)

namespace Vista

attribute [instance] lattice ranked ok

variable {L} {scale : ℝ → ℝ} (R : Vista L scale)

def post (H : ℝ) (x : Score L) : R.W H :=
  ⨆ t ∈ Set.Ioc 0 H, R.inc t H (R.sp t (x.ge t))

def bill (x : Score L) (u : L) : ℝ :=
  limUnder atTop (fun H => rk (R.post H x ⊓ R.sp H u))

variable {x : Score L} {t H K : ℝ}

theorem le_post (ht : 0 < t) (h : t ≤ H) :
    R.inc t H (R.sp t (x.ge t)) ≤ R.post H x :=
  le_iSup₂_of_le t ⟨ht,h⟩ le_rfl

theorem extend (hH : 0 ≤ H) (h : H ≤ K) :
    R.post K x = R.inc H K (R.post H x) ⊔
      ⨆ t ∈ Set.Ioc H K, R.inc t K (R.sp t (x.ge t)) := by
  apply le_antisymm
  · refine iSup₂_le fun t ht => ?_
    rcases le_or_gt t H with h'|h'
    · rw [← R.inc_inc ht.1.le h' h]
      exact ((R.gc _ _).monotone_l (R.le_post ht.1 h')).trans le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le t ⟨h',ht.2⟩ le_rfl)
  · refine sup_le ?_ (iSup₂_le fun _ ht => R.le_post (hH.trans_lt ht.1) ht.2)
    rw [R.gc]
    refine iSup₂_le fun t ht => (R.gc ..).mp ?_
    rw [R.inc_inc ht.1.le ht.2 h]
    exact R.le_post ht.1 (ht.2.trans h)

variable [CutOK L]

theorem sp_bot (ht : 0 ≤ t) : R.sp t ⊥ = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by simp [R.rk_sp ht])).symm

theorem inc_post (hH : 0 ≤ H) (h : H ≤ K) (hx : x ≤ Score.constant H) :
    R.inc H K (R.post H x) = R.post K x := by
  rw [R.extend hH h]
  symm
  refine sup_eq_left.mpr (iSup₂_le fun t ht => ?_)
  have e : x.ge t = ⊥ :=
    bot_unique ((hx t).trans (by simp [ht.1.not_ge]))
  rw [e, R.sp_bot (hH.trans ht.1.le), (R.gc _ _).l_bot]
  exact bot_le

theorem bill_eq (hH : 0 ≤ H) (hx : x ≤ Score.constant H) (u) :
    R.bill x u = rk (R.post H x ⊓ R.sp H u) := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop H).mono fun K h => ?_)
  dsimp only
  rw [← R.inc_post hH h hx, R.rk_inc_inf hH h]

end Vista
end OAI.NumberTheory.Langlands.ArithmeticIntersections
