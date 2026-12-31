module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Decal
public import OAI.NumberTheory.Langlands.BlochKato.SR.Carry
public import OAI.NumberTheory.Langlands.BlochKato.SR.Fasten
import OAI.NumberTheory.Langlands.BlochKato.SR.Sizes

/-!
# Rendered fire at a desk seat
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

lemma Stakes.lotto_play (s : Stakes) (N : ℕ+) (u : unitInterval)
    (f : s.Ticket N → ℝ) (g : ℕ → ℝ)
    (hf : f (.inr false) = 0)
    (hg : ∀ j, f (.inl j) = s.d * g j.1) :
    (s.lotto N u).avg (fun k => s.P * f k) =
      (∑ j ∈ Finset.range (s.K+1), stakeW s.C j * g j) + u * s.vac * s.P * f (.inr true) := by
  change ∑ k : s.Ticket N, s.w N u k * (s.P * f k) = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]
  refine congrArg₂ _ ?_ ?_
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hg,w,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← s.charge,← mul_assoc,mul_div_cancel₀ _ (by positivity)]
    ring
  · rw [hf]; simp only [w]; ring

namespace Render.Pick

variable {r : Render a} {d : r.Tag} (p : r.Pick d) {i : T.I}

lemma tint_carry {t} (g : ∀ l, (t l).Good) (gn : ∀ l, 0 ≤ t l) :
    r.tint i d t = fun l => (p.use i).carry (t l) := by
  funext l
  rw [Tack.carry_proj _ (g l) (gn l),funext (p.get i)]
  rfl

lemma seated (x) :
    (p.use i).merge (T.meter i x (r.meter d)) (p.seat i 0) = r.ins i x 0 := by
  simpa only [Pi.zero_apply,Render.tuned_zero] using p.use_ins i x 0

end Render.Pick

namespace Render

variable {r : Render a} (h : r.A.Good) (v : r.q.Valid)
include h

lemma atStake (b i j x) :
    r.A.axis (r.o ^^ b) i (r.axis i b (.inl j)) (r.ins i x 0) =
      r.A.s.d * r.A.stakeJ (r.o ^^ b) i x (5*j.1.val) := by
  let p := r.pick (r.stake b j)
  have g := (h.stake_limited (a := a) (r.o ^^ b)).good i
  rw [axis,p.tint_carry g (fun l => (h.stake_fresh _ i l).nonneg),
    ← p.seated,h.axis_carry (p.use i) _ g,Venue.stakeJ,mul_div_cancel₀ _ r.A.s.dpos.ne']
  rfl

include v

lemma atPriv (b i j x) :
    T.relative r.o i b (r.q.slotAge (some j)) (r.leg i (some j)) (r.ins i x 0) =
      T.relative r.o i b (r.q.ages j) (r.q.priv j i) (T.meter i x (r.q.meter j)) := by
  let p := r.pick (r.priv j)
  have g := (v.priv j).good i
  rw [leg,p.tint_carry g (v.gentle j i),← p.seated]
  exact h.toRunning.rel_carry (p.use i) _ _ (v.nonneg (some j)) g ..

lemma atLeg (b i x) :
    T.relative r.o i b (r.q.slotAge none) (r.leg i none) (r.ins i x 0) =
      T.relative r.o i b r.q.age (r.q.rel i) x := by
  rw [show r.ins i x 0 = x ⊗ₑ r.arrayZero i from rfl, ← Tack.merge_prod]
  exact h.toRunning.rel_carry (Tack.prod ..) _ _ (v.nonneg none)
    (v.rel.choose_spec.good i) _ _

lemma atFill (i x) :
    r.A.axis r.o i (r.axis i false (.inr true)) (r.ins i x 0) =
      r.A.axis r.o i (r.q.axis i) x := by
  rw [show r.ins i x 0 = x ⊗ₑ r.arrayZero i from rfl, ← Tack.merge_prod]
  exact h.axis_carry (Tack.prod ..) _ (v.axis.choose_spec.good i) _ _

lemma atLotto (b i x) :
    (r.L b).avg (fun k => r.A.s.P * r.A.axis (r.o ^^ b) i (r.axis i b k) (r.ins i x 0)) =
      r.A.bass (r.o ^^ b) i x +
        (if b then 0 else r.q.fill * r.A.s.vac * r.A.s.P * r.A.axis r.o i (r.q.axis i) x) := by
  refine (r.A.s.lotto_play _ _ _ (fun j => r.A.stakeJ (r.o ^^ b) i x (5*j))
    (h.axis_silent ..) (fun j => atStake h b i j x)).trans (congrArg (_ + ·) ?_)
  cases b
  · simp [atFill h v]
  · simp

lemma atFire (b i x) :
    (r.decal i).fire b (r.ins i x 0) = r.A.bass (r.o ^^ b) i x + r.A.melody r.o r.q b i x := by
  dsimp only [Decal.fire,decal,outline]
  rw [Fintype.sum_option,atLotto h v,atLeg h v,Venue.melody]
  simp only [atPriv h v]
  abel

end Render
end OAI.NumberTheory.Langlands.BlochKato.SR
