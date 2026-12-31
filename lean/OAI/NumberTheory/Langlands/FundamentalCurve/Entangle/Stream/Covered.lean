module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Rest
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

/-!
# Coverage and profit convergence

A test is covered if the relaxed degree (even outside the chart domain)
can make no better profits with regular charges in the limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {I : Type*} {U : UFrame I}
  {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {M : Type*} [CompleteLattice M] [Ranked M]
  {s : I → ℝ} {q : RankLimit U L s M}
  {ι : Type} [Fintype ι] {X Y : Test ι}

namespace Stream

def atCharge (J : CutTilt (∀ i, L i)) (i) : CutTilt (L i) :=
  J.refMap (fun x => x i)

theorem tendsto_bonus (q : RankLimit U L s M) (a) (J : CutTilt (∀ i, L i)) :
    Tendsto (fun i => s i * (atCharge J i).bonus (a i))
      U.f (𝓝 ((J.refMap q).bonus (q a))) := by
  induction J with
  | nil => simp [atCharge]
  | cons r J ih =>
    simp only [CutTilt.refMap_cons, CutTilt.bonus_cons]
    rw [← show q (a ⊓ r.2) = q a ⊓ q r.2 by simp]
    refine (((q.tendsto_rk _).const_mul (r.1 : ℝ)).add ih).congr ?_
    intro i
    simp [atCharge]
    ring

def price {L : Type*} [CompleteLattice L] [Ranked L] (c : Chart L ι) (X) (J : CutTilt L) :=
  rawProfit c.reg (c.d X + J.bonus)

variable (S : Stream q ι) [∀ i, CutOK (L i)] [U.CI] [CutOK M]

def Covered (X : Test ι) : Prop :=
  ∀ J : CutTilt M, J.Uses S.rest.reg → ∀ t a (z : ℝ), S.val X a = z →
    z + J.bonus (q a) - t*rk (q a) ≤ price S.rest X J t

theorem covered_int (hx : X ∈ interior (tests ι)) : S.Covered X := by
  intro J _ t a z hz
  have v := S.le X a
  rw [hz] at v
  have g := (S.regular_iff hx (q a)).mpr ((bot_lt_iff_ne_bot.mpr
    (EReal.coe_ne_bot _)).trans_le v).ne'
  rw [S.cap_rate g (interior_subset hx), EReal.coe_le_coe_iff] at v
  change z ≤ S.rest.d X (q a) at v
  exact le_trans (sub_le_sub_right (add_le_add v le_rfl) _)
    (((S.rest.raw (interior_subset hx)).tilt J).net_le g t)

theorem covered_price (h : S.Covered X) (hx : X ∈ tests ι) (J : CutTilt (∀ i, L i))
    (hj : (J.refMap q).Uses S.rest.reg) (t) :
    Tendsto (fun i => s i * price (S.c i) X (atCharge J i) t)
      U.f (𝓝 (price S.rest X (J.refMap q) t)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨z,g,g'⟩ : ∃ z, S.rest.reg z ∧
        b < S.rest.d X z + (J.refMap q).bonus z - t*rk z := by
      by_contra! r
      exact hb.not_ge (((S.rest.raw hx).tilt _).profit_le r)
    obtain ⟨a,rfl,k⟩ := S.recover g
    filter_upwards [k.regular,
      (((k.tendsto X).add (tendsto_bonus q a J)).sub ((q.tendsto_rk a).const_mul t)).eventually
        (lt_mem_nhds g')] with i gi vi
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
      ((((S.c i).raw hx).tilt (atCharge J i)).net_le gi t) (S.scale i).le)
    rw [Pi.add_apply]
    linarith
  · intro b hb
    obtain ⟨d,hd,gt⟩ := exists_between hb
    have u : ∀ᶠ i in U.f, ∀ x, (S.c i).reg x →
        (S.c i).d X x + (atCharge J i).bonus x - t*rk x ≤ d / s i := by
      apply U.eventually_forall.mpr
      intro a
      have v : S.val X a < ↑(d + t*rk (q a) - (J.refMap q).bonus (q a)) := by
        by_cases g : S.val X a = ⊥
        · rw [g]; exact bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _)
        obtain ⟨z,hz⟩ := S.val_real hx g
        rw [hz,EReal.coe_lt_coe_iff]
        linarith [h _ hj t a z hz]
      filter_upwards [(S.tendsto_val X a).eventually_lt
        (EReal.tendsto_coe.mpr ((((q.tendsto_rk a).const_mul t).const_add d).sub
          (tendsto_bonus q a J))) v] with i vi
      intro gi
      rw [S.on gi,EReal.coe_lt_coe_iff] at vi
      unfold atCut at vi
      apply (le_div_iff₀ (S.scale i)).mpr
      linarith
    filter_upwards [u] with i ui
    apply lt_of_le_of_lt _ gt
    rw [mul_comm, ← le_div_iff₀ (S.scale i)]
    exact (((S.c i).raw hx).tilt _).profit_le ui

end Stream
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
