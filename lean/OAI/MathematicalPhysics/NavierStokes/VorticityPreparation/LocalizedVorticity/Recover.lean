module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tools
import OAI.Analysis.IncompressibleFlow.Vorticity.Basic
import OAI.Analysis.Calculus.JetBounds.HolderComposition


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace VorticityPreparation.LocalizedVorticity

open Set
open scoped FastVector ContDiff Finance

/-! ## Uncut with a jump reserve

Choose how far to restore based on the gain. We need the extra
accuracy to cover a spectator installation.
-/

namespace Caps

structure Clearance (c : Caps) (d : ℕ) (g k : ℝ) : Prop where
  low : c.j 7750 ≤ k
  extra : g ≤ c.u 80000 → c.j 7950 ≤ k
  large : d ≤ k
  budget : c.wallet g ≤ ⟨k, k, k, (k ^ d)⁻¹⟩

variable {c : Caps} [c.Funds] {g : ℝ} {d : ℕ}

theorem clearance_aux {k : ℝ} (hd : d ≤ c.M) (hg : g ≤ c.u 100000)
    (hk : c.j 7750 ≤ k) (hk' : g ≤ c.u 80000 → c.j 7950 ≤ k)
    (h : k ^ d ≤ (c.reserve g) ^ (0.5 : ℝ))
    (hr : c.j 7750 ≤ c.reserve g) : Clearance c d g k where
  low := hk
  extra := hk'
  large := by finance [hd, hk]
  budget := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [wallet]
    · finance [hk]
    · exact (sub_le_self _ zero_le_one).trans (by finance [hk, hg])
    · finance [hk, hg]
    · have : 0 < k ^ d := pow_pos (by finance [hk]) _
      finance [this, h, hr, (sub_le_self _ zero_le_one).trans hg]

theorem exists_clearance (hd : d ≤ c.M) (hg : g ≤ c.u 100000) :
    ∃ k, Clearance c d g k := by
  have bump (i) : c.j i ^ d ≤ c.j (i + 1) := by
    rw [← Real.rpow_natCast]
    exact c.pow_j_bump i 1 (by finance [hd])
  by_cases small : g ≤ c.u 80000
  · refine ⟨_, clearance_aux hd hg ?_ (fun _ => le_refl _) ?_ ?_⟩
    · finance
    all_goals rw [reserve, ite_eq_left small]
    · exact (bump 7950).trans (show c.j 7951 ≤ _ by finance)
    · finance
  · refine ⟨_, clearance_aux hd hg le_rfl (fun h => (small h).elim) ?_ ?_⟩
    all_goals rw [reserve, ite_eq_right small]
    · exact (bump 7750).trans (show c.j 7751 ≤ _ by finance)
    · finance

end Caps

-- Rewrite rather than rely on (sometimes costly) defeq.
theorem Caps.delivery_eq (c : Caps) (S : MotionSchedule) {κ : Type} (B : Board κ) (e F) :
    c.delivery S B e F = B.extract 2 (run c.toRoom S e F S.b) :=
  rfl

namespace Restore

variable {c : Caps} [c.Funds]

/-! ## High recovery

Smooth exit comparisons by interpolation. Two cases:
* If the fee is not too small, can read the recovered payload
  with moderate high price; close to the anchor at recovery precision.
* At a tiny fee we still know a much stronger comparison to the
  **trail**, so if the trail payload has moderate high price then the
  recovered payload still gets it (at slightly lower exponent).
-/

theorem uplift (i : ℕ) (hi : 0 < i)
    {n} (hn : n ≤ c.depth) (cost : holderInterpCost n ≤ c.V)
    {f g : VF} {A B} (hf : Silky n 0.6 A f) (hg : Silky n 0.6 B g)
    (h : A + B ≤ c.u i)
    (hs : SupLe (f - g) (c.u (i + 1))⁻¹) :
    Silky n 0.5 (c.u i)⁻¹ (f - g) := by
  rw [← mul_one (c.u i)⁻¹]
  refine Caps.silk_raise i hi hn cost le_rfl (by norm_num) le_rfl ?_ hs
  rw [mul_one]
  exact (hf.sub hg).weaken h

theorem compare {n} (hn : n ≤ c.depth) (cost : holderInterpCost n ≤ c.V)
    {w : ℝ} (fee : c.Q ^ (-2 : ℝ) ≤ w) {f z y : VF}
    (hf : Silky n 0.6 (w⁻¹ * c.u 5) f)
    (hz : SupLe (f - z) (c.u 60001)⁻¹)
    (near : SupLe (z - y) (c.u 5000)⁻¹)
    (hy : Silky n 0.6 (c.u 1500) y)
    (kind : Silky n 0.65 (c.u 1500) z ∨ (c.u 100)⁻¹ ≤ w) :
    Silky n 0.5 (c.u 4900)⁻¹ (f - y) := by
  rcases kind with silk | paid
  · have zs := silk.softer (β := 0.6) (by norm_num) (by norm_num)
    have fr := uplift 60000 (by decide) hn cost hf zs (by finance [fee]) hz
    have zn := uplift 4950 (by decide) hn cost zs hy (by finance)
      (near.mono (show _ ≤ (c.u 4951)⁻¹ by finance))
    rw [← sub_add_sub_cancel f z y]
    exact (fr.add zn).weaken (by finance)
  · have nr := uplift 4950 (by decide) hn cost hf hy (by finance [paid])
      ((hz.trans near).mono (show _ ≤ (c.u 4951)⁻¹ by finance))
    exact nr.weaken (by finance)

/-! ## Finishing from an uncut replay -/

theorem emits_closed {r : Room} {S : MotionSchedule} {e F} {J : ℝ → VF} {p}
    (lt : S.a < S.b) (h : Plays r S e F)
    (hj : ∀ a, ContinuousWithinAt (fun t => J t a) S.I S.b)
    (aux : ∀ t ∈ S.J, SupLe (run r S e F t - J t) p) :
    ∀ t ∈ S.I, SupLe (run r S e F t - J t) p := by
  rintro t ⟨ha, hb⟩
  rcases hb.lt_or_eq with hl | rfl
  · exact aux t ⟨ha, hl⟩
  have exit := right_mem_Icc.mpr lt.le
  intro a
  change ‖run r S e F S.b a - J S.b a‖ ∈ Iic p
  rw [← isClosed_Iic.closure_eq]
  have hc := ((h.reg.continuousOn_apply a _ exit).sub (hj a)).norm
  refine (hc.mono Ico_subset_Icc_self).mem_closure ?_ (fun _ ht => aux _ ht a)
  rw [closure_Ico lt.ne]
  exact exit

theorem finish (heat : c.Heater) (sc : c.Scissors)
    (cost : ∀ n ≤ c.depth, holderInterpCost n ≤ c.V)
    {ι κ : Type} [Finite κ] {S : MotionSchedule} {A : Board ι} {B : Board κ}
    {d g k e y J p tag f z K}
    (grade : Grade c S) (ok : B.OK c) (apart : B.Apart)
    (calm : c.Calm S.I e) (clear : c.Clearance d g k)
    (low : c.Q⁻¹ ≤ p) (cap : p ≤ (c.u 5000)⁻¹)
    (hit : Replay.Hit c S A B y J g p tag e f z K)
    (hj : ∀ a, ContinuousWithinAt (fun t => J t a) S.I S.b)
    (u : Track.Uncut k c.toRoom S e g K (A.weight c f) (B.weight c z)) :
    Finds c S B e (A.weight c f) y J g (2 * p) tag := by
  have rough (t) (ht : t ∈ S.I) :
      SupLe (run c.toRoom S e (A.weight c f) t) (c.V ^ (1e7 : ℝ)) := by
    have r := (u.near t ht).add (hit.stamp.bound t ht)
    rw [sub_add_cancel] at r
    exact r.mono (by dsimp only [Caps.wallet]; finance [clear.low])

  -- Reading the actual payload. Very close to replay packets even after
  -- division by fees; this discrepancy stays at jump level.
  have exit : S.b ∈ S.I := right_mem_Icc.mpr grade.lt.le
  have sol : Sol (run c.toRoom S e (A.weight c f) S.b) := (u.plays.slice exit).toSol
  have has : (B.grow 2).Has (c.delivery S B e (A.weight c f)) :=
    ok.loose.has_extract (by norm_num) sol
  have diff (i) : SupLe (c.delivery S B e (A.weight c f) i - z i) k⁻¹ := by
    rw [Caps.delivery_eq]
    have a := ok.loose.extract_near_two apart hit.has sol.cont u.exit i
    rw [Pi.one_apply, one_smul] at a
    exact a.mono (by finance [extractCost_le, ok.fee i, clear.low])
  have residual : SupLe (c.loss S B e (A.weight c f)) ((k ^ 10)⁻¹ + c.V ^ 11 * k⁻¹) := by
    refine u.exit.trans ?_
    have wide := ok.widen (K := 2) (by norm_num) (by norm_num)
    exact (wide.sup_weight_sub has (ok.loose.has_grow (by norm_num) hit.has)
      (by finance [clear.low]) diff).symm

  refine {
    plays := u.plays
    gain := u.gain
    emits := emits_closed grade.lt u.plays hj ?_
    has := has
    near := fun i => ((diff i).trans (hit.near i)).mono
      (by rw [two_mul]; exact add_le_add (by finance [clear.low, low]) le_rfl)
    residual := residual.mono (by finance [clear.low])
    rough := rough
    trail := ⟨_, _, hit.stamp, hit.tagged, u.probe_near.mono (by finance [clear.low])⟩
    extra := fun hl => residual.mono (by finance [clear.extra hl])
    match_silky := ?_ }
  · intro t ht
    exact ((u.near t (Ico_subset_Icc_self ht)).trans (hit.emits t ht)).mono
      (by rw [two_mul]; exact add_le_add (by finance [low, clear.low]) le_rfl)
  · intro n hn pace i hy kind
    -- High price by heating this actual run; then the interpolation comparison.
    have high := (heat.active grade calm u.plays rough hn (by finance) pace).endpt
    have rd := ok.silk_extract sc hn (K := 2) (by norm_num) (by constructor <;> norm_num) high i
    have rs := rd.softer (β := 0.6) (by norm_num) (by norm_num)
    rw [← Caps.delivery_eq] at rs
    refine compare hn (cost n hn) (ok.fee i).1 (rs.weaken (by finance [ok.fee i]))
      ((diff i).mono (by finance [clear.low])) ((hit.near i).mono cap) hy (kind.imp ?_ id)
    rintro rfl
    exact hit.tagged n hn pace i

end Restore

/-! ## Uncut -/

open SDK

public theorem Caps.recovery {c : Caps} [c.Funds] (heat : c.Heater) (sc : c.Scissors)
    (cost : ∀ n ≤ c.depth, holderInterpCost n ≤ c.V)
    {d : ℕ} (law : Track.UncutLaw d) (hd : d ≤ c.M) :
    c.Recovery where
  recover {_ _ _ S A B e e₁ x x₁ _ _ u _ t _}
      sh grade ok apart hg hj calm has near bias low cap := by
    obtain ⟨a, ha⟩ := sh.replay
    obtain ⟨k, hk⟩ := Caps.exists_clearance hd hg
    have hit := ha.hit ⟨has, near, bias.relax (by finance [low]), low, cap⟩
    rw [mul_assoc]
    refine Restore.finish heat sc cost grade ok apart calm hk (by finance [low, sh.price])
      cap hit hj ?_
    -- Enough radius remains for a ball of replays including this hit.
    have admits (f : Env) (hf : e₁.Nudge c.toRoom S.I k⁻¹ f) :
        Replay.Admits c S A e x u t f x₁ := by
      refine ⟨has, near, ?_, low, cap⟩
      apply (bias.trans hf).relax
      exact (add_le_add le_rfl (by finance [low, hk.low])).trans (add_halves t).le
    refine law (grade.size calm hk.large (by finance [hk.low]) hk.budget)
      (J := fun f => a.record f x₁) (g := fun f => B.weight c (a.out f x₁)) ⟨?_, ?_⟩
    · exact fun f hf => (ha.hit (admits f hf)).stamp
    · intro E hE hol
      exact (ha.hol (fun z hz => admits _ (hE z hz)) (TestEnv.hol_iff.mpr hol)
        (fun _ => TestVF.hol_const)).1

end VorticityPreparation.LocalizedVorticity

end OAI.MathematicalPhysics.NavierStokes
