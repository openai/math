module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Turn
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Lit.Rise

/-!
# Light: pair mark only

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}


def pair (p : Film K E A D) (a b : Pole K) (d : D) :=
  p.w (d - p.x a) ⊔ p.w (d - p.y b)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma turn_pair : p.turn.pair b a = p.pair a b := funext fun _ => sup_comm _ _

namespace Lit
variable (l : p.Lit R)
include l

variable {h k : Pole K}

open Beam (posL posR)

lemma pair_le (ha : 0 ≤ a) (hb : 0 ≤ b) (d) : p.pair a b d ≤ p.w d :=
  sup_le (l.shrink_x ha d) (l.shrink_y hb d)

private lemma pair_shrink (hh : 0 ≤ h) (d) :
    p.pair a b (d - p.x h) ≤ p.pair a b d := by
  rw [pair, pair, sub_right_comm, sub_right_comm _ (p.x h)]
  exact sup_le_sup (l.shrink_x hh _) (l.shrink_x hh _)

lemma pair_fill_x (m : h ⊓ a = 0) (hb : 0 ≤ b)
    (w : Pole.width a ≤ p.u (d - p.x h)) :
    p.w (d - p.x h) ⊔ p.pair a b d = p.w d := by
  have e := l.w_sup_x m (d := d) (by rwa [l.u_x,sub_nonneg])
  rw [pair, ← sup_assoc,e,sup_eq_left.mpr (l.shrink_y hb _)]

lemma w_bot (h : p.u d ≤ 0) : p.w d = ⊥ := by
  have := l.clear
  apply (l.small d).eq_bot
  rw [spanLen,l.length, max_eq_right h, zero_mul,zero_mul]


private lemma pair_high (m : h ⊓ a = 0) (hb : 0 ≤ b)
    (w : Pole.width a ≤ p.u (d - p.x h)) :
    p.w (d - p.x h) ⊓ p.pair a b d = p.pair a b (d - p.x h) := by
  have e := l.w_sup_x m (d := d - p.y b) (by
    rwa [sub_right_comm d, l.u_x, l.u_y, sub_nonneg])
  rw [sub_right_comm d, sub_right_comm d _ (p.x a)] at e
  rw [pair,← e, sup_comm (p.w (_ - p.y b)),← sup_assoc,
    sup_eq_left.mpr (l.shrink_y hb (d - p.x a)),
    ← inf_sup_assoc_of_le _ (l.shrink_y hb _),l.meet_x m]
  rfl

private lemma trim (ha : 0 ≤ a) (hu : 0 < p.u d) :
    ∃ c, 0 ≤ c ∧ c ≤ a ∧ Pole.width c ≤ p.u d ∧ p.w (d - p.x c) ≤ p.w (d - p.x a) := by
  rcases le_or_gt (Pole.width a) (p.u d) with w|w
  · exact ⟨a,ha,le_rfl,w,le_rfl⟩
  have pos := hu.trans w
  let c := (p.u d / Pole.width a) • a
  have e : Pole.width c = p.u d := by
    unfold c
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ pos.ne']
  refine ⟨c, smul_nonneg (div_nonneg hu.le pos.le) ha,
    smul_le_of_le_one_left ha ((div_le_one pos).mpr w.le), e.le, ?_⟩
  exact (l.w_bot (d := d - p.x c) (by rw [l.u_x,e,sub_self])).le.trans bot_le

lemma pair_reflect_x (m : h ⊓ a = 0) (hb : 0 ≤ b) (d) :
    p.w (d - p.x h) ⊓ p.pair a b d = p.pair a b (d - p.x h) := by
  refine le_antisymm ?_ (le_inf (l.pair_le (posR m) hb _) (l.pair_shrink (posL m) d))
  rcases le_or_gt (p.u (d - p.x h)) 0 with u|u
  · rw [l.w_bot u,bot_inf_eq]; exact bot_le
  obtain ⟨c,hc,i,w,j⟩ := l.trim (posR m) u
  have n : h ⊓ c = 0 :=
    le_antisymm ((inf_le_inf le_rfl i).trans m.le) (le_inf (posL m) hc)
  have t : p.pair a b d ≤ p.pair c b d := sup_le_sup (l.mono_x i d) le_rfl
  exact ((inf_le_inf le_rfl t).trans (l.pair_high n hb w).le).trans (sup_le_sup j le_rfl)

variable [R.Valid]

lemma pair_fill_y (m : k ⊓ b = 0) (ha : 0 ≤ a)
    (w : Pole.width b ≤ p.v (d - p.y k)) :
    p.w (d - p.y k) ⊔ p.pair a b d = p.w d := by
  rw [← turn_pair]
  exact l.turn.pair_fill_x m ha w

lemma pair_reflect_y (m : k ⊓ b = 0) (ha : 0 ≤ a) (d) :
    p.w (d - p.y k) ⊓ p.pair a b d = p.pair a b (d - p.y k) := by
  rw [← turn_pair]
  exact l.turn.pair_reflect_x m ha d


lemma pair_reflect (m : h ⊓ a = 0) (n : k ⊓ b = 0) (d) :
    p.w d ⊓ p.pair a b (d + p.x h + p.y k) = p.pair a b d := by
  have u := l.pair_reflect_y n (posR m) (d + p.x h + p.y k)
  have v := l.pair_reflect_x m (posR n) (d + p.x h)
  rw [add_sub_cancel_right] at u v
  rw [← v, ← u, ← inf_assoc, inf_eq_left.mpr (l.grow_x (posL m) _)]

lemma pair_fill (m : h ⊓ a = 0) (n : k ⊓ b = 0)
    (wa : Pole.width a ≤ p.u d) (wb : Pole.width b ≤ p.v d) :
    p.w d ⊔ p.pair a b (d + p.x h + p.y k) = p.w (d + p.x h + p.y k) := by
  have u := l.pair_reflect_y n (posR m) (d + p.x h + p.y k)
  have v := l.pair_fill_x m (posR n) (d := d + p.x h) (by simpa)
  have t := l.pair_fill_y n (posR m) (d := d + p.x h + p.y k) (by simpa [l.v_add_x])
  rw [add_sub_cancel_right] at u v t
  rw [← u] at v
  rw [← t]
  conv_rhs => lhs; rw [← v]
  rw [sup_assoc]
  exact congrArg _ (sup_eq_right.mpr inf_le_right).symm

end Lit
end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
