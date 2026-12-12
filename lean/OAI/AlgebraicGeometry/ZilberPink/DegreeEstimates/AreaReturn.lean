module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.AreaGroup
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.OrbitEstimates
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.LocalEstimates
import Mathlib.Analysis.Complex.IsIntegral

/-!
# ReturnContext for an area
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open ReturnEstimates MumfordTate

lemma bar {ι : Type} [Fintype ι] {i : FI}
    {X : AffineSystem i} {π : i → ι} {j : X.patch} {r : Root ι} {x : ι → ℂ}
    (g : X.Good) (h : InArea X π j r x)
    {D : RootModel ι X} (a : D.Aligned π j r x)
    {C} (le : 1 ≤ C) (c : D.Coarse π j r x C) :
    ∃ m, ReturnContext X D.f m C ∧ (X.V.fiber (D.f.lift m)).mt = sym X π j r x := by
  obtain ⟨y,hy,e⟩ := attains_sym g h
  obtain ⟨m,hm,rfl⟩ := a.surj hy
  have u : (X.V.fiber (D.f.lift m)).mt = sym X π j r x := by rw [hm.2]; exact e
  refine ⟨m,⟨le,D.here g hm,(a.supply c).mono ?_ (fun _ _ _ => id)⟩,u⟩
  rintro w ⟨hw,b⟩
  refine ⟨D.here g hw,b,?_⟩
  rw [u,hw.2]
  exact le_sym hw.1

open Nonstandard

abbrev pass [M : World] (X : InternalSystem) (Z : ★Hall) := ★(Pass Z X.X.H)

lemma trophy :
    ∀ᵂ M, ∀ (X : InternalSystem), ☆(X.X.Good) → HodgeEstimates X →
      ∀ u, Huge u →
        ∀ {i : Ix} {π : ★(X.i → i.α)} {j : ★X.X.patch} {r : Chart i} {x : Space i},
          ☆(InArea X.X π j r x) →
            ∀ {D}, Returns X u π j r x D → ☆(Complex.I ∈ D.Y.E) →
              ∀ {e : ★ TensorExpr}, Standard ☆(stock e) →
                ∃ H, Subpower u H ∧ ☆(OrbitEstimate (sym X.X π j r x) e (gammaOn X.X D.f e) H) := by
  eventually M =>
  intro X g rich u hu i π j r x h D returns cx e he
  obtain ⟨C,hC,le,c⟩ := returns.coarse
  obtain ⟨f,m,hf,b,mx⟩ : ∃ f : pass X ☆D.Y, ∃ m : ★D.Y.Mark, ☆(f = D.f) ∧
      ☆(ReturnContext X.X f m C) ∧ ☆((X.X.V.fiber (f.lift m)).mt = sym X.X π j r x) := by
    have a := returns.aligned
    transfer [g,h,a,le,c]
    obtain ⟨m,b,mx⟩ := bar g h a le c
    exact ⟨_,m,rfl,b,mx⟩

  obtain ⟨H,hH,p⟩ := rich.orbitBounds (f := f) (m := ☆m) hu he hC
    (by transfer [cx]; exact cx) (by transfer [b]; exact b)
  refine ⟨H,hH,?_⟩
  transfer [mx,hf,p]
  rw [← mx, ← hf]
  exact p

theorem berth (l : Bridges) :
    ∀ᵂ M, ∀ (X : InternalSystem), ReadyArea X →
      ∀ u, Huge u → ∀ {i : Ix}, StdArity i →
        ∀ {π : ★(X.i → i.α)} {j : ★X.X.patch} {r : Chart i} {x : Space i},
          ☆(InArea X.X π j r x) → RootPay (.low u) r →
            ∃ D, Returns X u π j r x D ∧ ☆(Complex.I ∈ D.Y.E) := by
  let E := IntermediateField.adjoin ℚ {Complex.I}
  eventually M =>
  intro X a u hu i si π j r x h lp
  obtain ⟨D,e,re⟩ := ‡(l.packets) si hu a h lp ☆E
    (by transfer; exact IntermediateField.adjoin.finiteDimensional (Complex.isIntegral_I ℚ))
    (by
      apply Limited.subpower _ hu
      refine (congrArg Limited ?_).mp (‡(standard_fixed (Module.finrank ℚ E))).limited
      transfer; rfl)
  exact ⟨D,re,by transfer [e]; exact e (IntermediateField.mem_adjoin_simple_self ℚ Complex.I)⟩

theorem cheap (l : Bridges) :
    ∀ᵂ M, ∀ (X : InternalSystem), ReadyArea X → HodgeEstimates X →
      ∀ {e : ★ TensorExpr}, ☆(HasDetector X.X e) → Standard ☆(stock e) →
        ∀ u, Huge u → ∀ {i : Ix}, StdArity i →
          ∀ {π : ★(X.i → i.α)} {j : ★X.X.patch} {r : Chart i} {x : Space i},
            ☆(InArea X.X π j r x) → RootPay (.low u) r →
              ∃ H, Subpower u H ∧ ☆(∃ v, TensorDetector (sym X.X π j r x) e v ∧ ‖v‖ ≤ H) := by
  eventually M =>
  intro X a rich e se he u hu i si π j r x h lp
  obtain ⟨D,re,cx⟩ := ‡(berth l) X a u hu si h lp
  have g := a.good
  obtain ⟨H,hH,b⟩ := ‡trophy X g rich u hu h re cx he
  refine ⟨H,hH,?_⟩
  transfer [g,h,se,b]
  obtain ⟨_,_,k⟩ := attains_sym g h
  rw [← k] at b ⊢
  exact se _ _ (zero_le_one.trans b.base) b.short

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
