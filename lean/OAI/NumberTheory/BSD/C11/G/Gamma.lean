module

public import OAI.NumberTheory.BSD.C11.G.Pair
public import OAI.NumberTheory.BSD.C11.G.Comparison
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Comparison via a relation

Here Γ is a cut in Y×X (note this order) of full rank, with two
degree bounds and penalty control on omitted parts.  This gives
`Comparison`, and even isometry if the penalties are arbitrarily strong.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11.G

open HeckeWeil.AR ShaFiniteness Stage Obj Paints Plane
open scoped RealInnerProductSpace

variable {β : Set.Ioc (0 : ℝ) 1} {C : Stage} [C.Full] {X Y : C.Obj}

/-- Comparison data between X (from grading) and Y (from matching). -/
structure Gamma (flip : Bool) (D : PlaneDegree β X.Cut) (E : PlaneDegree β Y.Cut) where
  mass : X.vol = Y.vol
  zero : D.dm ⊤ = 0
  mixed : PlaneDegree β (Y ×ₒ X).Cut
  pair : Pairing E D mixed
  cut : (Y ×ₒ X).Cut
  length : len cut = X.vol
  reg : mixed.reg cut
  at_A : 0 ≤ ⟪A flip, mixed.dm cut⟫
  at_B : ⟪B flip, E.dm ⊤⟫ ≤ ⟪B flip, mixed.dm cut⟫

namespace Gamma

variable {flip : Bool} {D : PlaneDegree β X.Cut} {E : PlaneDegree β Y.Cut}
variable (g : Gamma flip D E)

def kernel : X.Cut := (inr ..).comap g.cut
def image : X.Cut := (snd ..).map g.cut

lemma reg_kernel : D.reg g.kernel := (g.pair.split_right g.reg).1
lemma reg_image : D.reg g.image := (g.pair.split_left g.reg).2.1

/-- Penalties on the two omitted parts. -/
structure Tails (K : ℝ) : Prop where
  kernel {U} : D.reg U → U ≤ g.kernel → (D.pp (A flip)).d U ≤ -K * len U
  image {V} : D.reg V → g.image ≤ V → (D.pp (A flip)).d V ≤ -K * (X.vol - len V)

lemma bound {L} (hL : D.reg L) :
    D.dm L + g.mixed.dm g.cut ≤
      E.dm (Pair.pull g.cut L) + D.dm (g.kernel ⊓ L) + D.dm (g.image ⊔ L) := by
  apply Plane.le_iff.mpr
  intro S hS
  rw [inner_add_right, inner_add_right, inner_add_right,
      ← D.d_pp hS, ← g.mixed.d_pp hS, ← E.d_pp hS, ← D.d_pp hS, ← D.d_pp hS]
  rw [add_comm, add_comm ((E.pp S).d _)]
  exact (g.pair.pp hS).pull_le g.reg hL

lemma comparison {K} (h : g.Tails K) : Comparison flip K D E where
  mass := g.mass
  dm := g.zero
  compare L hL := by
    let U := g.kernel ⊓ L
    let V := g.image ⊔ L
    let M := Pair.pull g.cut L
    have hu : D.reg U := D.reg_inf g.reg_kernel hL
    have hv : D.reg V := D.reg_sup g.reg_image hL
    have hh {S} (hs : 0 ≤ S) :
        (D.pp S).d L - (D.pp S).d U - (D.pp S).d V + ⟪S, g.mixed.dm g.cut⟫ ≤ (E.pp S).d M := by
      have hz := Plane.inner_mono hs (g.bound hL)
      rw [inner_add_right, inner_add_right, inner_add_right] at hz
      simp only [D.d_pp hs, E.d_pp hs]
      cash only [hz]
    refine ⟨M, U, V, g.pair.zero.reg_pull g.reg hL, hu, hv, ?_,
      h.kernel hu inf_le_left, h.image hv le_sup_left, ?_, ?_⟩
    · have hl : len g.cut + len L = len U + len M + len V := Pair.len_pull g.cut L
      rw [g.length] at hl
      change len M = len L - len U + (X.vol - len V)
      cash only [hl]
    · cash only [g.at_A, hh (A_pd flip).nonneg]
    · rw [E.d_pp (B_pd flip).nonneg ⊤]
      cash only [g.at_B, hh (B_pd flip).nonneg]

lemma bij (h : ∀ K : ℝ, 1 ≤ K → g.Tails K) : Pair.Bij g.cut := by
  have z (a b : ℝ) (hb : ∀ K : ℝ, 1 ≤ K → a ≤ -K * b) : b ≤ 0 := by
    by_contra! hb'
    specialize hb (max 1 ((1-a)/b)) (le_max_left ..)
    have : 1-a ≤ max 1 ((1-a)/b) * b := (div_le_iff₀ hb').mp (le_max_right ..)
    cash only [this,hb]
  apply Pair.bij (g.length.trans g.mass) g.length
  · symm
    apply eq_of_len bot_le
    rw [len_bot]
    exact z _ _ fun K hK => (h K hK).kernel g.reg_kernel le_rfl
  · apply eq_of_len le_top
    exact sub_nonpos.mp (z _ (X.vol - len g.image)
      fun K hK => (h K hK).image g.reg_image le_rfl)

private lemma pd_strict {R T : Plane} (h : 0 ≤ R) (ht : T.PD) (hh : ⟪T,R⟫ ≤ 0) :
    R = 0 := by
  let b : Set.Ioc (0 : ℝ) 1 := ⟨1,one_pos,le_rfl⟩
  suffices ∀ M : (twoInk b).Swatch, 0 ≤ M → ⟪T, M ()⟫ ≤ 0 → M () = 0 from
    this (sw b R) (sw_nonneg b h) hh
  intro M hM
  induction M, hM using (twoInk b).test_induction with
  | probe i x =>
    cases i
    rw [Paint.probe_self]
    intro hx
    rw [real_inner_comm, inner_outer] at hx
    have h0 : x = 0 := by
      by_contra hne
      exact (ht.quad_pos hne).not_ge hx
    subst x
    ext
    rw [Herm.outer_apply, Pi.zero_apply, zero_mul]
    rfl
  | add M N hm hn ihm ihn =>
    have h₁ := Plane.inner_nonneg ht.nonneg (hm ())
    have h₂ := Plane.inner_nonneg ht.nonneg (hn ())
    simp only [Pi.add_apply, inner_add_right]
    intro he
    rw [ihm (by cash only [he,h₂]), ihn (by cash only [he,h₁]), add_zero]

/-- If penalties are arbitrarily strong, then μ=0 and there is no discrepancy at all. -/
lemma iso (h : ∀ K : ℝ, 1 ≤ K → g.Tails K) :
    E.dm ⊤ = 0 ∧
    ∃ e : Y.Cut ≃o X.Cut, (∀ U, len (e U) = len U) ∧
      ∀ (S) (_ : 0 ≤ S) (U), (D.pp S).extd (e U) = (E.pp S).extd U := by
  have b := g.bij h
  have hm : g.mixed.dm g.cut = 0 := by
    have hx := (g.pair.split_left g.reg).2.2
    rw [b.left, b.snd, E.dm_bot, g.zero, add_zero] at hx
    have hy : ⟪A flip, -g.mixed.dm g.cut⟫ ≤ 0 := by
      rw [inner_neg_right]
      exact neg_nonpos.mpr g.at_A
    exact neg_eq_zero.mp (pd_strict (neg_nonneg.mpr hx) (A_pd flip) hy)
  have he : E.dm ⊤ = 0 := by
    have hx := (g.pair.split_right g.reg).2.2
    rw [hm, b.right, b.fst, D.dm_bot, zero_add] at hx
    refine pd_strict hx (B_pd flip) (g.at_B.trans ?_)
    rw [hm, inner_zero_right]
  refine ⟨he,b.iso,b.len_iso,fun S hS =>
    b.extd_iso (g.pair.pp hS) g.reg ?_ ?_⟩
  · rw [g.mixed.d_pp hS, E.d_pp hS, hm, he]
  · rw [g.mixed.d_pp hS, D.d_pp hS, hm, g.zero]

end Gamma
end OAI.NumberTheory.BSD.C11.G
