module

public import OAI.CategoryTheory.Langlands.Fishing.Join
import OAI.NumberTheory.Langlands.WireSys.AttainedTest

/-!
# Outer beacon
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Fishing

open NumberTheory.Langlands

open scoped Ac

open WireSys Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

open Meter Sample

namespace Buoy

/-- The unary hit: upper hull, least even universally, and splitting all compatible observers. -/
structure Beacon (s : Buoy S X) where
  p : S.pred X
  q : S.pred X
  compl : IsCompl p q
  le : s.p ≤ S.ten.cyl _ p
  upper (c : S.Sample X) : c.D s.yes ≤ c.avg - s.yes.avg → S.ten.cyl _ p ≤ c.p
  reads (c : S.Sample X) : s.Reads c →
    Binary (S.ten.cyl c.Y p) (S.ten.cyl c.Y q) c.p

variable {s : Buoy S X} {a : ℕ → Buoy S X} {p q : S.pred X}

private theorem far (b : Buoy S X) (p q : S.pred X) :
    S.mass X ≤ b.yes.err p + b.no.err q + dist p q := by
  have := b.add_D_bound (bare p)
  rw [bare_D, bare_D] at this
  linarith [b.no.err_le_dist_add p q]


private theorem cyl_compl (h : IsCompl p q) (Y) :
    IsCompl (S.ten.cyl Y p) (S.ten.cyl Y q) := by
  rw [← dist_max_iff, S.dist_cyl, mass_tensor]
  exact mul_le_mul_of_nonneg_right (dist_max_iff.mpr h) (S.mass_nonneg _)

private theorem success (hs : s.Joint s) (ha : ∀ n, s.Grows (a n))
    (hp : Converges (fun n => (a n).yes) p)
    (hq : Converges (fun n => (a n).no) q)
    (ht : ∀ b, s.Grows b → b.yes.avg ≤ rk p) : Nonempty (Beacon s) := by
  have hc : IsCompl p q := by
    rw [← dist_max_iff]
    simpa only [add_zero, zero_add] using
      ge_of_tendsto' ((hp.tendsto.add hq.tendsto).add_const (dist p q)) (fun _ => far ..)
  refine ⟨⟨p, q, hc, ?_, ?_, ?_⟩⟩
  · have hlim : s.yes.err p + rk p ≤ 2 * rk p - s.yes.avg := by
      apply le_of_tendsto' ((hp.tendsto_D s.yes).add hp.tendsto_avg)
      intro n
      rw [D_eq_avg, sub_add_cancel]
      gcongr
      exact ht _ (s.grows_self.join (ha n) ((ha n).joint_left hs).symm)
    have h : s.yes.err p ≤ rk p - s.yes.avg := by linarith
    rw [err, avg, div_le_iff₀ s.yes.pos, sub_mul, div_mul_cancel₀ _ s.yes.pos.ne',
      ← S.rk_cyl, dist_le_iff] at h
    exact h
  · intro c h
    have hlim : c.err p ≤ c.avg - rk p :=
      le_of_tendsto_of_tendsto' (hp.tendsto_D c) (hp.tendsto_avg.const_sub _) (fun n => (ha n).upper c h)
    rw [err, avg, div_le_iff₀ c.pos, sub_mul, div_mul_cancel₀ _ c.pos.ne',
      ← S.rk_cyl, dist_comm, dist_le_iff] at hlim
    exact hlim
  · intro c h
    have hlim : c.err p + c.err q ≤ S.mass X :=
      le_of_tendsto' ((hp.tendsto_D c).add (hq.tendsto_D c)) (fun n => (ha n).reads c h)
    rw [err, err, ← add_div, div_le_iff₀ c.pos, ← mass_tensor, dist_comm _ c.p, dist_comm _ c.p,
      add_dist_iff (cyl_compl hc _)] at hlim
    exact hlim

theorem beacon [S.Attained] (hs : s.Joint s) : Nonempty (Beacon s) := by
  let R : Set ℝ := {r | ∃ a, s.Grows a ∧ a.yes.avg = r}
  have hb : BddAbove R := ⟨S.mass X, by rintro _ ⟨a, -, rfl⟩; exact avg_le _⟩
  have hl a (ha : s.Grows a) : a.yes.avg ≤ sSup R := le_csSup hb ⟨a, ha, rfl⟩
  obtain ⟨u, -, hu, hu'⟩ := exists_seq_tendsto_sSup (S := R) ⟨_, s, s.grows_self, rfl⟩ hb
  choose a ha he using hu'
  have : (fun n => (a n).yes.avg) = u := funext he
  subst u
  have hp : IsCauchy (fun n => (a n).yes) := by
    constructor
    have H : Tendsto (fun i : ℕ × ℕ => 2 * sSup R - (a i.1).yes.avg - (a i.2).yes.avg) atTop (𝓝 0) := by
      rw [show 0 = 2 * sSup R - sSup R - sSup R by ring]
      exact (tendsto_const_nhds.sub (hu.comp fst_top)).sub (hu.comp snd_top)
    refine squeeze_zero (fun _ => D_nonneg ..) ?_ H
    rintro ⟨i,j⟩
    rw [D_eq_avg]
    gcongr
    exact hl _ ((ha i).join (ha j) ((ha i).joint (ha j) hs))
  have hq : IsCauchy (fun n => (a n).no) :=
    ⟨hp.tendsto.congr fun i => ((ha _).joint (ha _) hs).D_no.symm⟩
  obtain ⟨p, hp'⟩ := hp.exists_converges
  obtain ⟨q, hq'⟩ := hq.exists_converges
  apply success hs ha hp' hq'
  rw [tendsto_nhds_unique hp'.tendsto_avg hu]
  exact hl

end Buoy
end OAI.CategoryTheory.Langlands.Fishing
