module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Finite
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GlobalFacts
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TraceSeparation
import OAI.FieldTheory.Langlands.Fixed

/-!
# Good reduction bridge at the level of representations

We use trace separation already on special fibres, so we need not
spread cohomology for two primes *and all degrees* at once.
`HasSpecializations` gives the needed specializations two primes
and one degree at a time.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

open FieldTheory.Langlands NumberTheory.Langlands

set_option autoImplicit false

open CategoryTheory Filter

/-- Rational descent, cf. the version internal to `TraceSeparation`. -/
private lemma rat {l l' : ℕ} [Fact l.Prime] [Fact l'.Prime] (x : QpBar l) (y : QpBar l')
    (h : ∀ (ι : QpBar l ≃+* ℂ) (ι' : QpBar l' ≃+* ℂ), ι x = ι' y) :
    ∃ t : ℚ, x = t ∧ y = t := by
  obtain ⟨ι⟩ := exists_padic_complex_equiv l
  obtain ⟨ι'⟩ := exists_padic_complex_equiv l'
  obtain ⟨t,e⟩ := mem_complex_range_of_fixed (algebraMap ℚ ℂ) (ι x)
    (fun σ _ => (h (ι.trans σ) ι').trans (h ι ι').symm)
  exact ⟨t, ι.injective (by rw [map_ratCast]; exact e.symm),
    ι'.injective (by rw [← h ι, map_ratCast]; exact e.symm)⟩

@[expose] public section

variable [Cohomology] [FiniteDimensionality]

theorem weilTrace [WeilPure] [WeilAlternating] : WeilTrace where
  compatible {k} _ _ X i g l _ l' _ Ω _ _ _ _ _ _ n hn := by
    refine rat _ _ fun ι ι' => ?_
    obtain ⟨s,h,hi⟩ := ((WeilAlternating.compatible X g l l' Ω).and
      (eventually_ge_atTop {i})).exists
    unfold twistTrace
    rw [map_pow,map_pow]
    refine twistedPowerTrace_eq ι ι' _ _ _
      (fun j => X.barMap l j Ω g) _ (fun j => X.barMap l' j Ω g) s _
      (strictMono_magnitude (show 1 < Nat.card k from Finite.one_lt_card)).injective
      (fun j _ z hz => WeilPure.pure X l j Ω ι hz)
      (fun j _ z hz => WeilPure.pure X l' j Ω ι' hz)
      ?_ i (hi (Finset.mem_singleton_self i)) n hn
    intro m hm
    obtain ⟨t,e,e'⟩ := h m hm
    simp only [twistTrace,map_pow] at e e'
    refine Eq.trans (b := (t : ℂ)) ?_ (Eq.symm ?_)
    · simpa using congrArg ι e
    · simpa using congrArg ι' e'

variable {F : Type} [Field F] [NumberField F] (X : Var F)

/-- A specialization at the given place, two operators matched
under the same isomorphism. -/
def Specializes (g : End X.obj) (l : ℕ) [Fact l.Prime] (i : ℕ)
    (v : FinPlace F)
    {k : Type} [Field k] [Finite k] (Y : Var k) (h : End Y.obj)
    (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [IsAlgClosure k Ω]
    [NeZero (l : Ω)] : Prop :=
  (X.rep l i).UnramifiedAt v ∧
  ∃ e : X.rep l i ≃ₗ[QpBar l] Y.bar l i Ω,
    Matches e ((X.rep l i).ρ v.gFrob) ((Y.bar l i Ω).ρ (finiteFrob k Ω)⁻¹) ∧
    Matches e (repMap l i g).toLinearMap (Y.barMap l i Ω h)

/-- Almost everywhere simultaneous specialization. -/
class HasSpecializations : Prop where
  almost {F : Type} [Field F] [NumberField F] (X : Var F) (i : ℕ) (g : End X.obj)
      (l : ℕ) [Fact l.Prime] (l' : ℕ) [Fact l'.Prime] :
    ∀ᶠ v : FinPlace F in cofinite,
      ∃ (k : Type) (_ : Field k) (_ : Finite k) (Y : Var k) (h : End Y.obj)
        (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω)
        (_ : IsAlgClosure k Ω) (_ : NeZero (l : Ω)) (_ : NeZero (l' : Ω)),
        Nat.card k = v.q ∧
        X.Specializes g l i v Y h Ω ∧ X.Specializes g l' i v Y h Ω

lemma Specializes.trace {X : Var F} {g : End X.obj} {l : ℕ} [Fact l.Prime]
    {i : ℕ} {v : FinPlace F}
    {k : Type} [Field k] [Finite k] {Y : Var k} {h : End Y.obj}
    {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [IsAlgClosure k Ω]
    [NeZero (l : Ω)] (s : X.Specializes g l i v Y h Ω) (n : ℕ) :
    X.traceFrob l i g v n =
      Y.twistTrace l i Ω h ((finiteFrob k Ω)⁻¹ ^ n) := by
  obtain ⟨_,e,f,p⟩ := s
  rw [traceFrob,twistTrace,map_pow,map_pow]
  exact (p.mul (f.pow n)).trace

variable [HasSpecializations]

lemma finitely_ramified (l : ℕ) [Fact l.Prime] (i : ℕ) :
    (X.rep l i).FinitelyRamified := by
  refine (HasSpecializations.almost X i 1 l l).mono ?_
  rintro v ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,s,_⟩
  exact s.1

theorem globalPure [WeilPure] : GlobalPure where
  pure X l _ i := by
    refine (HasSpecializations.almost X i 1 l l).mono ?_
    rintro v ⟨k,_,_,Y,h,Ω,_,_,_,_,_,_,hq,⟨_,e,f,_⟩,_⟩ ι z hz
    rw [← hq]
    refine WeilPure.pure Y l i Ω ι ?_
    unfold FRep.roots FRep.charpoly
    rw [← f.charpoly]
    exact hz

theorem globalTrace [WeilTrace] : GlobalTrace where
  compatible X i g _ l _ l' _ := by
    refine (HasSpecializations.almost X i g l l').mono ?_
    rintro v ⟨k,_,_,Y,h,Ω,_,_,_,_,_,_,_,s,s'⟩ n hn
    rw [s.trace,s'.trace]
    exact WeilTrace.compatible Y i h l l' Ω n hn

end

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
