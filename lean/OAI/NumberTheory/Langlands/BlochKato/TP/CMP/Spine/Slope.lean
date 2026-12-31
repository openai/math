module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Sail

/-!
# Near-sharp slope with polynomial cost
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Spine

open Real (exp)

private lemma tilt {H : ℝ} (h : 1 ≤ H) (l : ℝ) {d : ℝ} (n : 0 ≤ d) :
    exp (-l) * d / (1 - (1/H)/4)^2 ≤ exp (-l+1/H) * d := by
  have p : 0 < 1/H := one_div_pos.mpr (by linarith)
  have e := Real.add_one_le_exp (1/H)
  have b : 1/H ≤ 1 := (div_le_one (by linarith)).mpr h
  rw [Real.exp_add]
  generalize (1/H) = t at *
  have g : 1 ≤ exp t * (1 - t/4)^2 :=
    calc
      1 ≤ (t+1) * (1-t/2) := by nlinarith
      _ ≤ _ := mul_le_mul e (by nlinarith) (by linarith) (Real.exp_pos _).le
  rw [div_le_iff₀ (pow_pos (by linarith) 2)]
  exact (le_mul_of_one_le_right (by positivity) g).trans (le_of_eq (by ring))

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (J : Spine S)
variable {M N O : Coef} {X Y T : Test}
variable {a : Dye M} {P : Finset VPlace} {B : ℝ} {b : Holes}

private lemma local_slope (w : J.Wind a B b) (ch : (S.F M).Chord)
    (l : X ≤ Y) (ne : X.root ≠ Y.root) (s : (X.win Y.root).Short B)
    {lo L H} (p : Reach X Y.root lo L H) (h : 1 ≤ H)
    (v : VPlace) {d d' C : ℝ} (n : 0 ≤ d)
    (c : (L + 3 * (v.period + 1)) * 16 + b v ≤ C)
    (bd : exp (-lo + 1/H) * d + C * H^3 ≤ d') :
    (J.port M Y).raft.Moves (J.port M X).raft (J.shift a l) v d' d := by
  have pH : 0 < H := by linarith
  have e : 1/H ≤ 1 := (div_le_one pH).mpr h
  let c' := (L + 3 * (v.period + 1)) * 16
  have pay : c' * H^3 + H * b v ≤ C * H^3 :=
    calc
      _ ≤ c' * H^3 + H^3 * b v :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (by simpa using pow_le_pow_right₀ h (show 1 ≤ 3 by decide)) (w.nonneg v))
      _ = (c'+b v) * H^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c (by positivity)
  have cp : 0 ≤ c' * H^3 := by
    have := v.period_nonneg
    have := p.length
    unfold c'; positivity
  rw [← sub_add_cancel d' (H * b v)]
  refine w.moves l ne s p.bound v (J.lift_gain ch l ne p v
    (η:=(1/H)/4) (by positivity) (by linarith) n ?_ ((tilt h lo n).trans (by linarith)))
  rw [show (L + 3 * (v.period + 1)) / ((1/H)/4)^2 * H = c' * H^3 by
    unfold c'; field_simp; ring]
  have f : 0 ≤ exp (-lo + 1/H) * d := by positivity
  linarith

private lemma lifts_slot (l : X ≤ Y) (d d' : Holes)
    (h : ∀ v, (J.port M Y).raft.Moves (J.port M X).raft (J.shift a l) v (d' v) (d v))
    {k k'} (e : J.affix.cut Y = k) (e' : J.affix.cut X = k') :
    let r := J.affix.place M Y e
    let s := J.affix.place M X e'
    ∃ f : Hold (S.F M) k Y.root d' ⟶d Hold (S.F M) k' X.root d,
      r.Fits s (J.shift a l) f ∧ ∀ v, r.raft.Moves s.raft (J.shift a l) v (d' v) (d v) := by
  subst k k'
  obtain ⟨f,hf⟩ := Raft.exists_over (J.on M X).toOK h
  exact ⟨f,hf.comm,h⟩

theorem brokers (m : J.Market) (ch : ∀ M, (S.F M).Chord) : J.affix.Brokers where
  kill := by
    intro M a ha X Y p
    exact (Dapper.bow m.dapper ha p).kill (J.silk m.dapper)
  buys := by
    intro P B c N a ha T ht
    obtain ⟨b,w⟩ := m.wind ha.toAction c.pos
    obtain ⟨C,g⟩ := (P.finite_toSet.image
      (fun v => (2*T + 3 * (v.period + 1)) * 16 + b v)).bddAbove
    refine ⟨max C 1, le_max_right .., ?_⟩
    intro H h X Y p short ne bound lo lot ran d d' n bd
    let l := Fan.test_mono p
    refine J.lifts_slot l _ _ (fun v => ?_) _ _
    have s : (X.test.win Y.test.root).Short B := short _ (turn_leaf l ne)
    by_cases i : v ∈ P
    · simp only [blanket_apply,i,ite_true]
      have r : Reach X.test Y.test.root lo (2*T) H := by
        refine ⟨by linarith, bound, fun t h => ⟨(ran t h).1,?_⟩⟩
        linarith [(abs_le.mp lot).1,(abs_le.mp (ran t h).2).2]
      exact J.local_slope w (ch N) l ne s r h v n
        (le_max_of_le_left (g ⟨_, i, rfl⟩)) bd
    · simpa [i,w.calm v (calm_hand c ha v i)] using w.moves l ne s bound v (t:=0) (u:=0)
        (by simpa using (J.port N X.test).gain_zero)

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
