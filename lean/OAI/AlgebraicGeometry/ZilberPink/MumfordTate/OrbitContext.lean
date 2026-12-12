module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Obstruction
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Subpower

/-!
# Featherweight palettes
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid

section
variable [M : World] [Arith M]

structure OrbitContext (X : InternalSystem) {Z : ★Hall} (f : ★(Pass Z X.X.H)) (m : ★(Z.Mark)) (C : ★ℝ) : Prop where
  im : ☆(Complex.I ∈ Z.E)
  bar : ☆(ReturnContext X.X f m C)
end

lemma rank_std : ∀ᵂ M, ∀ (X : InternalSystem) (e : ★TensorExpr) [Finite (X.track e).E],
    Standard ☆(Fintype.card (e.idx X.X.n)) := by
  eventually M =>
  intro X e _
  have := ‡indexWorld
  apply ((Ix.finite_iff (X.track e)).mp inferInstance).of_le
  transfer; exact le_rfl

lemma square_std : ∀ᵂ M, ∀ (X : InternalSystem) (e : ★TensorExpr) [Finite (X.track e).E],
    Standard ☆(squares X.X e) := by
  eventually M =>
  intro X e _
  have t := ‡rank_std X e
  apply (t.mul t).of_le
  transfer; rw [squares,Fintype.card_prod]

lemma palette : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M] {X : InternalSystem}, Scope X →
    ∀ {Z : ★Hall} {f : ★(Pass Z X.X.H)} {m : ★(Z.Mark)} {C u}, OrbitContext X f m C →
    ∀ {e : ★TensorExpr}, Standard ☆(stock e) → Huge u → Subpower u C →
    ∃ A, SubpowerBound u A ∧ ☆(TranslateBasis (gammaOn X.X f e) A) := by
  eventually M =>
  intro _ _ _ X s Z f m C u b e he hu hC
  let a := ☆(mast e)
  have ha : Standard ☆(stock a) :=
    ((standard_one.add he).add standard_one).of_le (by
      transfer +zeta; simp [mast,stock])
  have := ‡finite_track s.limited s.good ha
  obtain ⟨R⟩ := ‡receiver s ha
  obtain ⟨n,h⟩ := ‡square_std X a
  let D := 2*n+1
  let c := apart D (R.N R.B)
  have cp : 1 ≤ (c : ★ℕ) := Nat.one_le_cast.mpr (by change 0 < c; unfold c apart D; positivity)
  obtain ⟨T,hT⟩ : Standard ☆(horizon (squares X.X a) ⬡((c:★ℕ))) := by
    have g := ‡square_std X a
    have l := standard_natCast c
    apply (((standard_ofNat 2).mul ((l.mul g).add l)).add l).of_le
    transfer; exact le_rfl
  obtain ⟨r,hr,br,z,p⟩ := ‡feather_pace hu hC
  have bar := b.bar
  have cost : 1 ≤ C := by transfer [bar]; exact bar.cost
  have never (w : ★ℕ) (le : r ≤ w) :
      ¬ ☆(PacketPair X.X f a m C ⬡((c:★ℕ)) ⬡((T:★ℕ)) w) := by
    have i : radix r ≤ radix w := by transfer [le]; gcongr; norm_num
    exact ‡no_volley R T b.im cost (br.of_le i)
      (z.trans (Poly.self.of_le i) br.nonneg (br.of_le i)) h
      (Nat.succ_pos _) (Nat.le_succ _)
  have seed : SubpowerBound u ((2 : ★ℕ)^r) := ⟨hu,p.of_le (by transfer; simp)⟩
  refine ⟨_,‡SubpowerBound.yield seed (‡square_std X a) (standard_natCast c),?_⟩
  have good := s.good
  transfer +zeta [bar,good,cp,hT,hr,never]
  exact (bar.outlook good cp hr hT.ge).resolve_right
    (by rintro ⟨i,y,v⟩; exact never i y v)

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
