module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Jitter
public import OAI.Geometry.Langlands.CAT0Products

/-!
# Projection in pairs

Project simultaneously on two factors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open _root_.Filter WithLp
open scoped Topology

namespace Jitter

open Geometry.Langlands

variable {X : Type*} [MetricSpace X]

def pair (J : Jitter X) : Jitter (WithLp 2 (X × X)) where
  j k x := toLp _ (J.j k x.fst,J.j k x.snd)
  dist_j k y z := by
    suffices dist (toLp 2 (J.j k y.fst,J.j k y.snd)) (toLp _ (J.j k z.fst,J.j k z.snd)) ^ 2 =
      dist y z ^ 2 from (sq_eq_sq₀ dist_nonneg dist_nonneg).mp this
    rw [dist_sq_toLp, dist_sq_prodLp y z, J.dist_j, J.dist_j]
  invol k y := by simp [J.invol]; rfl

lemma pair_holds (J : Jitter X) (x : WithLp 2 (X × X)) :
    J.pair.Holds x ↔ J.Holds x.fst ∧ J.Holds x.snd := by
  constructor
  · intro h
    exact ⟨(WithLp.continuous_fst 2 X X).continuousAt.tendsto.comp h,
      (WithLp.continuous_snd 2 X X).continuousAt.tendsto.comp h⟩
  · rintro ⟨h₁,h₂⟩
    exact (WithLp.prod_continuous_toLp _ _ _).continuousAt.tendsto.comp
      (Tendsto.prodMk_nhds h₁ h₂)

variable {J : Jitter X} {x p x' p' : X}

lemma Projects.pair (hp : J.Projects x p) (hp' : J.Projects x' p') :
    J.pair.Projects (toLp 2 (x,x')) (toLp 2 (p,p')) where
  holds := (J.pair_holds _).mpr ⟨hp.holds,hp'.holds⟩
  best y hy := by
    obtain ⟨h₁,h₂⟩ := (J.pair_holds _).mp hy
    apply le_of_sq_le_sq _ dist_nonneg
    rw [dist_sq_prodLp, dist_sq_prodLp y]
    exact add_le_add (pow_le_pow_left₀ dist_nonneg (hp.best y.fst h₁) _)
      (pow_le_pow_left₀ dist_nonneg (hp'.best y.snd h₂) _)

lemma improves_pair [CAT0 X] [CompleteSpace X]
    (hp : J.Projects x p) (hp' : J.Projects x' p') {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1)
    (L : X → X → ℝ → Prop) (hx : L x x' 0)
    (hb : ∀ y y', L y y' 0 → dist p y + dist p' y' ≤ ε⁻¹)
    (hn : ∀ y y' c, L y y' c → 0 ≤ c)
    (hj : ∀ k y y', L y y' 0 → L (J.j k y) (J.j k y') 0)
    (hc : ∀ z z' c y y', L z z' c → L y y' 0 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      L (interp z y s) (interp z' y' s) ((1-s)*c + ε^5)) :
    ∃ z z' c, L z z' c ∧ c + (dist z p + dist z' p') ≤ 5 * ε := by
  obtain ⟨z,c,hz,hd⟩ := J.pair.improves (hp.pair hp') he he'
    (fun y => L y.fst y.snd) hx (fun y hy => by
      refine le_trans ?_ (hb _ _ hy)
      apply le_of_sq_le_sq _ (by positivity)
      rw [dist_sq_prodLp]
      change dist p _ ^ 2 + dist p' _ ^ 2 ≤ _
      nlinarith [mul_nonneg (dist_nonneg (x := p) (y := y.fst)) (dist_nonneg (x := p') (y := y.snd))])
    (fun _ => hn _ _) (fun k _ => hj k _ _) (fun z c y h h' s hs hs' => by
      rw [interp_prodLp]
      exact hc _ _ _ _ _ h h' s hs hs')
  refine ⟨_, _, _, hz, le_trans (add_le_add le_rfl ?_) hd⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, dist_sq_prodLp]
  change _ ≤ _ * (dist z.fst p ^ 2 + dist z.snd p' ^ 2)
  nlinarith [sq_nonneg (dist z.fst p - dist z.snd p')]

end Jitter

end OAI.NumberTheory.Langlands.BlochKato.Cal
