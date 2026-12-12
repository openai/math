module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Balance
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.LineReturn
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.StandardInt

/-!
# Stable line argument
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid ArithmeticOrbits Filter

lemma offset_std : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X → ∀ {e : ★TensorExpr},
    Standard ☆(stock e) → Standard ☆(offset X.X e) := by
  eventually M =>
  intro X h e s
  apply (s.mul (‡LimitedSize.bud h)).of_le
  transfer; exact Nat.mul_le_mul_right _ (cost_le_stock _)

lemma singleton_bay : ∀ᵂ M, ∀ {X : InternalSystem} {Z : ★Hall} {f : ★(Pass Z X.X.H)}
    {s : Head X},
    ☆(Tune.Spot Z) → ☆(Complex.I ∈ Z.E) → ☆(f.lift Z.zero = s) → ☆(X.X.Here s) →
    ∃ m C, OrbitContext X f m C ∧ ☆(f.lift m = s) ∧ C = ☆(toll X.X s Z.E) ∧
      ∀ y, Within X f m C y → y = s := by
  eventually M =>
  intro X Z f s spot im eq here
  refine ⟨✧Z.zero,_,⟨im,?_⟩,?_,rfl,?_⟩
  · transfer [spot,eq,here]; subst s; exact spot_returnContext spot here
  · transfer [eq]; exact eq
  unfold Within
  transfer [spot,eq]
  have := (caps.point spot).2
  rintro _ ⟨p,_,rfl⟩
  rwa [Subsingleton.elim p Z.zero]

lemma jump_fix : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M]
    {X : InternalSystem}, Scope X → ∀ {e : ★TensorExpr}, Standard ☆(stock e) →
    ∀ {Z : ★Hall} {f : ★(Pass Z X.X.H)} {s : Head X},
    ☆(Tune.Spot Z) → ☆(Complex.I ∈ Z.E) → ☆(f.lift Z.zero = s) → ☆(X.X.Here s) →
    ∀ {v : IntegralColumns X e}, ☆(StableLine X.X f e v) →
    ☆(JumpBound ⬡(TensorFlag X e s) 0 (Int.cast ∘ v)) → ☆(Whole (gammaOn X.X f e) v) := by
  eventually M =>
  intro _ _ _ X sc e st Z f s spot im eq here v cord b
  have := ‡finite_track sc.limited sc.good st
  obtain ⟨R⟩ := ‡receiver sc st
  obtain ⟨m,C,bay,-,-,only⟩ := ‡singleton_bay spot im eq here
  obtain ⟨n,off⟩ := ‡offset_std sc.limited st
  obtain ⟨S,d,j,abs,wake,sub,ring⟩ :
      ∃ (S : WeightSummand (X.track e)) (d : ★ℕ) (j : ★ℤ),
        |j| ≤ (((n : ★ℕ) : ★ℤ)) ∧
        ☆(Wake (gammaOn X.X f e) v S d) ∧
        ☆(BelowThreshold (fun i => wt e X.X.weight i - j) v) ∧
        ☆(Rings S (fun i => wt e X.X.weight i - j) ⬡(TensorFlag X e s)) := by
    have g := sc.good
    transfer [g,off,cord,b]
    obtain ⟨S,d,w,l⟩ := cord.wake
    obtain ⟨j,a,q,r⟩ := trim (fits_eval g s e) (inScale_wt g.weight e) b l
    exact ⟨_,_,_,by rw [off]; omega,w,q,r⟩
  rw [coeNZ,map_natCast] at abs
  obtain ⟨p,rfl⟩ := standard_int_of_abs_le abs
  have := ‡finite_deck S
  apply ‡hush R p bay wake (by transfer [sub];exact sub)
  filter_upwards [‡steady_late R S s] with k t y hy
  rw [only y hy]
  exact ⟨t,by transfer [ring];exact ring, ‡leads X e k v s (by transfer [b];exact b.1)⟩

lemma dove : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M]
    {X : InternalSystem}, Scope X → ∀ {e : ★TensorExpr}, Standard ☆(stock e) → ☆(LineReturn X.X e) := by
  eventually M =>
  intro _ _ _ X sc e st
  have h : ∀ (Z : ★Hall) (f : ★(Pass Z X.X.H)) (s : Head X),
      ☆(Tune.Spot Z) → ☆(Complex.I ∈ Z.E) → ☆(f.lift Z.zero = s) → ☆(X.X.Here s) →
      ∀ v : IntegralColumns X e, ☆(StableLine X.X f e v) →
      ☆(JumpBound ⬡(TensorFlag X e s) 0 (Int.cast ∘ v)) → ☆(Whole (gammaOn X.X f e) v) :=
    fun _ _ _ a b c d _ => ‡jump_fix sc st a b c d
  transfer [h]
  exact fun Z f a b d => h Z f _ a b rfl d

lemma bright : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M]
    {X : InternalSystem}, Scope X → ∀ {e : ★TensorExpr}, Standard ☆(stock e) →
    ∀ {Z : ★Hall} {f : ★(Pass Z X.X.H)} {m : ★(Z.Mark)}, ☆(Complex.I ∈ Z.E) →
    ☆(X.X.Here (f.lift m)) → ☆(Bright X.X f e (f.lift m)) := by
  eventually M =>
  intro _ _ _ X sc e st Z f m im here
  let a := ☆(bandEnd X.X e)
  have small : Standard ☆(stock a) := by
    have c := ((standard_ofNat 7).mul (‡offset_std sc.limited st)).add standard_one
    apply ((standard_one.add st).add c).of_le
    transfer +zeta; rw [bandEnd,stock,stock_coil,Nat.cast_id]; omega
  have d := ‡dove sc small
  transfer +zeta [d,im,here,sc.good,sc.tate,sc.weightCondition]
  rename_i g t r
  exact RigidLines.bright g t (d.spark g r im) here

lemma shining : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M]
    {X : InternalSystem}, Scope X → ∀ {e : ★TensorExpr}, Standard ☆(stock e) →
    ∀ {Z : ★Hall} {f : ★(Pass Z X.X.H)} {m : ★(Z.Mark)} {C}, OrbitContext X f m C →
    ☆(Shining X.X f e (f.lift m)) ∧ ☆(Bright X.X f (e.plus .one) (f.lift m)) := by
  eventually M =>
  intro _ _ _ X sc e st Z f m C bay
  have := ‡finite_track sc.limited sc.good st
  have here : ☆(X.X.Here (f.lift m)) := by transfer [bay.bar]; rename_i b; exact b.here
  constructor
  · have h : ∀ r : ★ℕ, r ≤ ☆(Fintype.card (e.idx X.X.n)) →
        ☆(Bright X.X f (tensorPowerExpr e r) (f.lift m)) := by
      intro r le
      let a := ☆(tensorPowerExpr e r)
      have small : Standard ☆(stock a) := by
        apply (((st.add standard_one).mul ((‡rank_std X e).of_le le)).add standard_one).of_le
        transfer +zeta; rw [stock_tensorPowerExpr]
      have t := ‡bright sc small bay.im here
      transfer +zeta [t];exact t
    transfer [h]; exact h
  · let a := ☆(e.plus .one)
    have small : Standard ☆(stock a) := by
      apply ((st.add standard_one).add standard_one).of_le
      transfer +zeta; rw [stock,stock]
    have t := ‡bright sc small bay.im here
    transfer +zeta [t];exact t

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
