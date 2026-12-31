module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Twig
public import OAI.NumberTheory.Langlands.WireSys.FlagSpec
public import OAI.NumberTheory.Langlands.WireSys.Echo.FlagEcho

/-! Moving shear witnesses. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Twig
open scoped Ac
open Filter
variable {N : Ac} [Tensor N] {S T : WireSys N} [S.Complete] [T.Complete]
variable {X Q Y : N} {f : Mor (X ⊗ₒ Q) Y} {lo hi v ε : ℝ}
variable {z : S.Flag Y} {g : S.Flag (X ⊗ₒ Q)} {x : S.Flag X}
variable (h : Twig S f lo hi v ε z g x)
include h

lemma echo {I : Type*} {l : Filter I} [CountableInterFilter l] (e : S.Echo T l) :
    ∀ᶠ i in l, Twig T f lo hi v ε (e.flag z i) (e.flag g i) (e.flag x i) := by
  rcases eq_or_ne l ⊥ with hl | hl
  · subst l; simp
  have : l.NeBot := ⟨hl⟩
  have pre (u : ℚ) : ∀ᶠ i in l, (e.flag g i).ge u =
      (Score.constant hi).ge u ⊓ T.pre f ((e.flag z i).ge u) := by
    filter_upwards [(e.cut _).score2_ge g u, (e.cut _).score2_ge z u,
      e.pre f (z.ge u), (e.cut (X ⊗ₒ Q)).bot] with i hg hz h₁ h₂
    rw [hg, hz, h.pre, Score.ge_constant, Score.ge_constant]
    split
    · simpa only [top_inf_eq] using h₁
    · simpa only [bot_inf_eq] using h₂

  filter_upwards [eventually_countable_forall.mpr pre, (e.cut Y).score2_ge z lo,
    (e.cut Y).top, (e.cut Y).score2_law z, e.flag_rcyl x Q,
    (e.cut _).score2_dist ((S.rankCyl Q).mapScore2 x) g] with i hp hz ht hm hc hd
  refine ⟨?_, ?_, hp, ?_⟩
  · rw [hz, h.low, ht]
  · rw [← h.mean, Score.mean, Score.mean, hm]
  · rw [← hc, hd, ← e.mass_eq, ← e.mass_eq]
    exact h.near

lemma spec (s : S.Spec T) (pull : ∀ u : ℝ, u ≤ hi →
    rk (T.pre f (s.sp (z.ge u))) = rk (g.ge u)) :
    Twig T f lo hi v ε (s.flag z) (s.flag g) (s.flag x) where
  low := by rw [s.ge_flag, h.low, s.sp_top]
  mean := by rw [← h.mean, Score.mean, Score.mean, s.law_flag]
  pre u := by
    rw [s.ge_flag, s.ge_flag, Score.ge_constant]
    split
    · rw [top_inf_eq]
      rename_i hu
      apply eq_of_le_of_rk_ge
      · rw [h.pre, Score.ge_constant, ite_eq_left hu, top_inf_eq]
        exact s.sp_pre_le ..
      rw [s.rk_sp, pull _ hu]
    · rename_i hu
      rw [h.pre, Score.ge_constant, ite_eq_right hu, bot_inf_eq, bot_inf_eq, s.sp_bot]
  near := by
    have m (A) : T.mass A = S.mass A := by simpa using s.rk_sp (⊤ : S.pred A)
    have cyl : s.flag ((S.rankCyl Q).mapScore2 x) =
        (T.rankCyl Q).mapScore2 (s.flag x) := by
      ext t
      exact s.sp_cyl Q (x.ge t)
    rw [← cyl, m, m]
    exact (s.dist_flag_le ..).trans h.near

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Twig
