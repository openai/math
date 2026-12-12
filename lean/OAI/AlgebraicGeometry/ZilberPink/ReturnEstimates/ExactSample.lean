module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.TestDisks
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnPoints

/-!
# The exact horizontal graph sample
-/

public section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard Period

private theorem witness :
    ∀ᵂ M, ∀ {i k : Ix}, StdArity k → ∀ {u : ★ ℝ}, Huge u →
      ∀ {S : Region i} {b : SpaceMap i k}, SampleInput u S b →
        (∃ y : Space i, ☆(y ∈ S) ∧ Pays (.poly u) y) →
        (∀ v, Huge v → Subpower v u →
          ∀ T : Region k, ☆(T = b '' S) → SecondScale v T) →
          ∃ y byVal, IsSample u S b y byVal := by
  eventually M =>
  rintro i k hk u hu S b input ⟨y,hy,py⟩ hold
  obtain ⟨T,e⟩ : ∃ T : Region k, ☆(T = b '' S) := by transfer; exact ⟨_,rfl⟩
  have m : ☆(⬡(b.val y) ∈ T) := by transfer [hy,e]; rw [e]; exact ⟨_,hy,rfl⟩
  obtain ⟨z,hz,pz,cover⟩ := ‡sample_of_holding hk hu T
    ⟨_,m,input u le_rfl y hy py⟩ (fun v hv uv => hold v hv uv T e)
  obtain ⟨x,hx,bx⟩ : ∃ x : Space i, ☆(x ∈ S) ∧ ☆(z = b x) := by
    transfer [hz,e]
    rw [e] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact ⟨_,hx,rfl⟩
  refine ⟨x,z,hx,bx,pz,fun r cap => ?_⟩
  have c := cover r cap
  transfer [c,e]; exact Set.image_subset_iff.mp (e ▸ c)

theorem sample :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ {A : InternalSystem}, ReadyArea A →
      ∀ {π : ★ (A.i → i.α)} {j : ★ A.X.patch} {r : Chart i} {x : Space i},
        ☆(InArea A.X π j r x) → RootPay (.poly u) r →
      ∀ {S : ★ (Set (i.α → ℂ))}, ☆(S = area A.X π j r x) →
      ∀ v : ★ (A.X.n → ℂ), Poly u ☆‖v‖ →
      ∀ {b : SpaceMap i (i.sum ☆(A.X.n))}, ☆(b = horizontal A.X π j v) →
        SampleInput u S b →
        ∃ y byVal, IsSample u S b y byVal := by
  eventually M =>
  intro i hi u hu A ready π j r x zone cost S es v pv b eb input
  have hd := ‡std_deck hi ready.size
  refine ‡witness hd hu input ?_ (fun w hw uw T et z p moor => ?_)
  · obtain ⟨y,hy,py⟩ := ‡pays_area hi (strongPoly hu) ready.safe zone cost
    exact ⟨y, by transfer [es,hy]; rw [es]; exact hy, py⟩
  · have cheap := ‡RootPay.step (soundPoly hu) (poly_low hw uw hu.nonneg) cost
    have sample' : SampleInput w S b := fun _ le => input _ (((uw.lt hw).le).trans le)
    have m := moor.mem
    obtain ⟨y,hy,ey,ez⟩ : ∃ y : Space i, ☆(InArea A.X π j r y) ∧
        ☆(S = area A.X π j r y) ∧ ☆(z = b y) := by
      transfer [m,et,es,zone]
      rw [et,es] at m
      obtain ⟨y,hy,rfl⟩ := m
      exact ⟨_,zone.repoint hy, es.trans (area_eq hy).symm,rfl⟩
    obtain ⟨o,test⟩ := ‡glide_tests hi hw ready hy cheap ey
      (pv.trans uw.poly hu.nonneg hw) eb sample' (T := T)
      (by transfer [et]; exact et) ez moor.pay
    exact ‡Tests.hull hw hd moor test

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
