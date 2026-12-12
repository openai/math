module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.FlatComparison
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.Cost

/-!
# Power token
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace PowerFrame
open Availability

lemma shot_lower : ∀ᵂ M, ∀ {X : InternalSystem} {e v t} {p : Z X t}
    {m h : ℕ} {G : GSpace X}, ShotAt e v (m*h) t p →
    Expect G e v h → Lower G t p ((m+1)^h) := by
  eventually M =>
  intro X e v t p m h G shot ex
  unfold Lower
  push_cast
  transfer [shot,ex]
  obtain ⟨rfl,rfl⟩ := shot
  change _ ≤ MumfordTate.orbitDim _ _ (Int.castRingHom ℂ ∘ _)
  erw [← beam_map]
  exact beam_dim ex _

lemma shot_curve (e : TensorExpr) (m h : ℕ) (pos : 0 < m) :
    Period.cost (power e (m*h)) + 1 ≤ ((stock e + 1 + 1 + 1) * h + 1 + 1) * m := by
  apply (Nat.succ_le_succ (cost_le_stock _)).trans
  rw [power, MumfordTate.stock_tensorPowerExpr, Period.stock, Period.stock,
    mul_comm m, ← mul_assoc]
  simp only [add_mul,one_mul]
  omega

lemma raise : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {X : InternalSystem} {H : Hall'} {f : Pass' H X} {F k G y P}, FieldPoint F f k G y P →
    ∀ (c : ℕ),
    ∀ {e} [Finite (IxOf X e)] {s : IxOf X e → F} {v h A},
    TensorConnection (inc F) X e y A →
    FieldDatum k P e s v → Expect G e v h →
    ∃ B, ∀ m, 0 < m →
      ∃ W : Token F y k P c (B*m),
        Lower G W.e W.v ((m+1)^h) ∧
        ∀ D, covK A D s = 0 → W.pen.X D W.z = 0 := by
  eventually M =>
  intro _ _ X H f F k G y P sun c e _ s v h A dot gem ex
  obtain ⟨a,cheap⟩ := (Poly.one sun.huge).add gem.cheap sun.huge
  have se := ((gem.stock.add standard_one).add standard_one).add standard_one
  obtain ⟨B,ab,pay⟩ := ‡allowance sun.limited
    (((se.mul (standard_natCast h)).add standard_one).add standard_one) c (a*h)
  refine ⟨B,?_⟩
  intro m pos
  have std := (standard_natCast m).mul (standard_natCast h) (M := M)
  obtain ⟨t,_,p,z,C,shot,comp,dot',zero⟩ := ‡lift sun dot gem _ std
  have st := ‡shot_stock shot gem.stock std
  have est : ☆‖p‖ ≤ (1 + ☆‖v‖) ^ (m*h) := by
    rw [pow_mul]
    transfer [shot]
    obtain ⟨rfl,rfl⟩ := shot
    rw [← pow_mul]
    exact beam_norm ..
  have cut : Cost k (B*m : ℕ) ☆‖p‖ := by
    refine (cost_pow sun.huge (B*m)).of_le (est.trans ?_)
    refine (pow_le_pow_left₀ ?_ cheap _).trans ?_
    · transfer; positivity
    · rw [← pow_mul, Nat.mul_comm m, ← Nat.mul_assoc]
      exact pow_le_pow_right₀ sun.huge.one_le (Nat.mul_le_mul_right _ ab)
  obtain ⟨nib,reads⟩ := (‡writing sun st).2
  refine ⟨⟨t,z,p,⟨st,cut.poly,comp⟩,nib,reads,
    fun i => cut.of_le (‡bead p i),pay m _ ?_⟩, ‡shot_lower shot ex,
    fun D a => (reads dot' D z).trans (zero D a)⟩
  have mp : (0 : ★ ℕ) < m := Nat.cast_pos.mpr pos
  transfer [shot,mp]
  rw [shot.1]
  exact shot_curve _ _ _ mp

end PowerFrame
end OAI.AlgebraicGeometry.ZilberPink.Jet
