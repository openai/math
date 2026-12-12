module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.OrbitBasis
import OAI.AlgebraicGeometry.ZilberPink.Jet.Orbit.MarkedColumns
import OAI.AlgebraicGeometry.ZilberPink.Jet.Orbit.Columns
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.DyadicAction
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main

/-!
# OrbitColumns requests by orbit bases
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise

namespace Orbit
open MumfordTate
local notation "O" => ℤ_[2]

private lemma cut {I : Type} [DecidableEq I] [Fintype I] {q : ℕ} {D : ℝ}
    {A : Matrix I (Fin q) O} (s : MinorBound A D) :
    ∃ B : Matrix (Fin q) I ℤ, (∀ i j, B i j = 0 ∨ B i j = 1) ∧
      1 ≤ D * ‖(B.map Int.cast * A).det‖ := by
  obtain ⟨e,h⟩ := s
  refine ⟨of (fun i j => if e i = j then 1 else 0),
    (fun i j => by simp only [of_apply]; split <;> simp), ?_⟩
  have v : (of (fun i j => if e i = j then 1 else 0)).map Int.cast * A =
      A.submatrix e id := by
    ext i j
    simp [Matrix.mul_apply]
  rw [v]
  exact h

private abbrev drive (X : SystemData) (e : TensorExpr) {H : Hall}
    (f : Pass H X.X.H) (a : H.Anchor) : GL (X.tensorSystem e).X.n O :=
  gammaOn X.X f e a

end Orbit
open Orbit MumfordTate
local notation "O" => ℤ_[2]

theorem orbiter : ∀ᵂ M, ∀ [BandRules M], OrbitColumns M := by
  eventually M =>
  intro _ X H f k δ good g pos G compensates e _ stock p pp d lo
  obtain ⟨h,c,r⟩ := compensates e stock
  have nonneg : 0 ≤ h + ☆‖p‖ := by
    transfer [r]
    exact add_nonneg (zero_le_one.trans r.base) (norm_nonneg _)
  let n := (X.track e).card
  have std : Standard n := (Ix.finite_iff _).mp inferInstance
  let x := h + ☆‖p‖
  let D := ☆(allowance n x)
  have pay : Poly k D := ‡allowance_poly g std nonneg (c.add pp g)
  obtain ⟨m,life,b⟩ := depth g pos (std.pow 2)
  obtain ⟨reach,limited,wide⟩ := covers g pay
  obtain ⟨P,Q,o,pin,A,cnt,qe,le,allows,peaks⟩ :
      ∃ (P Q : Ix) (o : Ask H P) (pin : ★(Q.α → P.α))
        (A : iMat O (IxOf X e) Q.E),
      P.card = Q.card + 1 ∧ Q.card ≤ n ∧ d ≤ Q.card ∧ Allows k δ o ∧
        ∀ i a, Routes o i a →
          ☆(Peak D ((drive X e f a).val * A) p pin i m) := by
    transfer +zeta [good,r,b,lo]

    obtain ⟨q,A,rays,lower,s⟩ := r.rays p
    have bound : q ≤ Fintype.card (X.tensorSystem e).X.n.α := by
      rw [← Fintype.card_fin q]
      obtain ⟨u,-⟩ := s
      exact Fintype.card_le_of_embedding u
    obtain ⟨o,small,moves,fires⟩ := beacon rays s (gammaOn_continuous good f e) m
    refine ⟨.of (Option (Fin q)),.of (Fin q),o,some,A,Fintype.card_option,
      (Fintype.card_fin _).le.trans bound,
      (lo.trans lower).trans (Fintype.card_fin _).ge, ?_, ?_⟩
    · refine le_trans (Nat.cast_le.mpr small) (le_trans ?_ b.le)
      push_cast
      gcongr
      norm_num
    · intro i a hit
      exact ⟨cut (moves a),fun j h => fires a j (h ▸ hit)⟩
  have sq := std.of_le qe
  have fq : Finite Q.E := Q.finite_iff.mpr sq
  have fp : Finite P.E := P.finite_iff.mpr (cnt ▸ (sq.add standard_one))

  have pinning : ∀ j : Q.E, ∃ y : P.E, ☆(y = pin j) := by
    transfer
    exact fun _ => ⟨_,rfl⟩
  choose t ht using pinning
  refine ⟨P,Q,fp,fq,o,t,m,reach,asMat O (IxOf X e) Q.E A,
    Nat.cast_le.mp (le.trans (ixOf_card Q.E).ge), allows,life,limited,?_⟩
  intro i a ha J K T s w
  unfold rider
  lin_simp only [asGL_val.linRule, asMat_mul.linRule]
  exact ‡hit g (Band.len_mono s.left) (wide s w) m _ p pin i (by
    transfer [peaks i a ha]; assumption) _ ht

end OAI.AlgebraicGeometry.ZilberPink.Jet
