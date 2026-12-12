module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.StepComparison
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.MeasurementBound

/-!
# Closing the probe obstruction
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid

private abbrev castArm [M : World] (i : Ix) := ★(MumfordTate.Cast i.α)

lemma closed : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M] {X : InternalSystem} {e : ★TensorExpr}
    [Finite (X.track e).E] {R : ExpressionBounds X e} {I : Ix} {Z : ★Hall}
    {f : ★(Pass Z X.X.H)} {b : PacketSteps Z I} {k} {r : ★ℕ} {c T : ℕ},
    ProbeInterval k r c T (R.N R.B) → PacketMeasurements R k f b → Huge k →
    ¬ ☆(∃ a j h,
      (∀ p : HodgeBounds.Pick b.leaf j, Send ⬡((c : ★ℕ)) ⬡((T : ★ℕ)) r a
        (journey X.X f e b p).val) ∧
      ∀ p : HodgeBounds.Pick b.leaf h, Catch a (journey X.X f e b p).val) := by
  eventually M =>
  intro _ _ _ X e _ R I Z f b k r c T W B hk g
  obtain ⟨a,j,h,y,n⟩ : ∃ (a : castArm (X.track e)) (j h : I.E),
      ☆(∀ p : HodgeBounds.Pick b.leaf j, Send ⬡((c : ★ℕ)) ⬡((T : ★ℕ)) r a
        (journey X.X f e b p).val) ∧
      ☆(∀ p : HodgeBounds.Pick b.leaf h, Catch a (journey X.X f e b p).val) := by
    transfer [g]; exact g
  obtain ⟨t,tt⟩ := (sync_test B.U hk W (acts _ a) (ask _ a)
    (B.read W.valid)).exists
  exact (‡blocked W (B.meter (t,h)).toBandSelector a _ (B.cost (t,h)) (by
    transfer [n]; exact n _)) ((tt j h).mp
      (‡launched W (B.meter (t,j)).toBandSelector a _ (B.cost (t,j)) (by
        transfer [y]; exact y _)))

abbrev bitIx [M : World] : Ix := ☆(FI.of Bool)

lemma finite_bitIx : ∀ᵂ M, Finite bitIx.E := by
  eventually M =>
  have := ‡indexWorld
  apply Ix.finite
  apply (standard_ofNat 2).of_le
  transfer; exact Nat.le_refl _

lemma no_volley : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M]
    {X : InternalSystem} {e : ★TensorExpr} [Finite (X.track e).E] (R : ExpressionBounds X e)
    {Z : ★Hall} {f : ★(Pass Z X.X.H)} {m : ★(Z.Mark)} {C}
    {r : ★ℕ} {D n : ℕ} (T : ℕ),
    ☆(Complex.I ∈ Z.E) → 1 ≤ C → Huge (radix r) → Subpower (radix r) C →
    (n : ★ℕ) = ☆(squares X.X e) → 0 < D → 2*n ≤ D →
    ¬ ☆(PacketPair X.X f e m C ⬡((apart D (R.N R.B) : ★ℕ)) ⬡((T : ★ℕ)) r) := by
  eventually M =>
  intro _ _ _ X e _ R Z f m C r D n T im ge hr hC square d g volley
  let i := bitIx
  have : Finite i.E := ‡finite_bitIx
  obtain ⟨b,mail,swing⟩ : ∃ b : PacketSteps Z i,
      ☆(Mail X.X f m C ⬡(((2 : ★ℕ)^r)^n) b) ∧
      ☆(∃ a j h, (∀ p : HodgeBounds.Pick b.leaf j, Send ⬡((apart D (R.N R.B) : ★ℕ)) ⬡((T : ★ℕ)) r a
        (journey X.X f e b p).val) ∧
        ∀ p : HodgeBounds.Pick b.leaf h, Catch a (journey X.X f e b p).val) := by
    transfer +zeta [volley,square]
    obtain ⟨b,t,a,u,v⟩ := volley
    rw [Nat.cast_id] at square
    rw [square, ← pow_mul]
    exact ⟨b,t,a,false,true,u,v⟩
  have p := ‡paced hr d
  have le : radix r ≤ radix r ^ D := le_self_pow₀ hr.one_le d.ne'
  obtain ⟨W⟩ := pane p T (R.N R.B)
  have k := p.count g
  rw [‡two_radix] at k
  obtain ⟨B⟩ := ‡beacon R im ge mail p.huge
    (hC.trans (Poly.self.of_le le) hr.nonneg p.huge)
    (k.of_le (by transfer; simp)) (by norm_num)
  exact ‡closed W B p.huge swing

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
