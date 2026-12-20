module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.MotionBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassSlab

/-!
# Compression and Euler comparison

Apply the radicial slab trade to each of the factors other than the spindle.
Then use projection at the spindle. This yields the bound estimate and an
exact Euler recipe. Iterate the former to get uniformity.
-/

open _root_.AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open Surf Scheme Scheme.TC

variable {k : Type} [Field k] {d q : ℕ} {B : Board k d q}
    [EtIntegralBC.{0}] [EtIntegralBC.{1}]
    {r : ℕ} {T : B.Tilt r}

private lemma bridge (h : B.Sync T.hom) :
    ∀ᶠ c : ℤ in atTop, ∀ {J : Type} [Fintype J] {G : Warp J q} {A D : B.X.TC},
      B.Motion G T.hom A D →
      ∃ M : B.X.TC,
        M.Neutral ∧ T.hom.tcPush M = D ∧
        M.euler B.π = (A * B.bonus G T.hom).euler B.π ∧
        ∀ {b}, A.Bound B.F.H b → M.Bound B.F.H (b + G.rest.card*c) := by
  filter_upwards [eventually_all.mpr (fun t =>
    trade_radicial T.tcFinite (B.swing t) _ (h.swing t) B.π B.polarized_X)]
    with c hc J _ G A D m
  obtain ⟨g,E,H,he,hh,rfl,rfl⟩ := m
  let E' := fun j => T.hom.tcPush (E j)
  have trade : Trade B.π B.F.H (G.rest.card*c)
      (T.hom.gerbMap (B.balance G g))
      (B.residual G E)
      (T.hom.tcMap (B.residual G E'))
      (B.bonus G T.hom) := by
    simp only [balance, residual, bonus, map_prod, ← Hom.gerbMap_comp, ← comp_tcMap]
    exact Trade.prod _ (fun j => hc _ (he j))
  exact ⟨_,by simpa [Neutral] using hh.mul trade.post,
    T.tcFinite.proj .., trade.euler hh, trade.bound hh⟩

public lemma Motion.euler {J : Type} [Fintype J] {G : Warp J q} {A D : B.X.TC}
    (m : B.Motion G T.hom A D) (h : B.Sync T.hom) (o : T.Over) :
    D.euler B.π = (A * B.bonus G T.hom).euler B.π := by
  obtain ⟨_,hc⟩ := (bridge h).exists
  obtain ⟨M,n,rfl,e,-⟩ := hc m
  exact (o.euler_push n).trans e

private lemma step (h : B.Sync T.hom) : ∃ c : ℤ, 0 ≤ c ∧ B.Compress T c := by
  obtain ⟨x,hx,br⟩ := ((eventually_ge_atTop 0).and (bridge h)).exists
  obtain ⟨y,hy,push⟩ := T.tcFinite.bound B.polarized_X B.polarized_X T.pos T.line_H
  refine ⟨x+y,by omega,?_⟩
  intro J _ G A D m b hb
  obtain ⟨M,-,rfl,-,bd⟩ := br m
  refine (push (d := b + G.rest.card*x) (bd hb) ?_).mono ?_
  · rw [mul_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (by exact_mod_cast T.pos))
  · rw [← G.card_rest_add_one, Nat.cast_add,Nat.cast_one,add_mul,mul_add,one_mul]
    have : 0 ≤ (G.rest.card : ℤ) * y := by positivity
    omega

public lemma eventually_compress (h : B.Sync T.hom) (hr : 2 ≤ r) :
    ∀ᶠ c in atTop, ∀ n, B.Compress (T.pow n) c := by
  obtain ⟨x,hx,once⟩ := step h
  have iter (n : ℕ) : B.Compress (T.pow n) (2*x) := by
    induction n with
    | zero =>
      intro J _ G A D m b hb
      rw [pow_zero,Nat.cast_one,one_mul] at hb
      rw [Panel.Tilt.pow_zero_hom] at m
      rw [← m.id]
      exact hb.mono (le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      intro J _ G A D m b hb
      rw [Panel.Tilt.pow_succ_hom] at m
      obtain ⟨C,ma,mc⟩ := m.split (T.pow n).tcFinite T.tcFinite h
      rw [pow_succ,Nat.cast_mul,mul_assoc] at hb
      rw [two_mul,mul_add,← add_assoc]
      refine once mc ((ih ma hb).mono ?_)
      rw [mul_add,mul_left_comm _ 2]
      gcongr
      exact_mod_cast hr
  filter_upwards [eventually_ge_atTop (2*x)] with c hc n J _ G A D m b hb
  exact (iter n m hb).mono (by gcongr)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
