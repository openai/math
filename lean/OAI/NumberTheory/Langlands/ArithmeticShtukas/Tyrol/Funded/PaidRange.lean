module

public import OAI.NumberTheory.Langlands.Buy

/-! # Uniform pool criterion -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications Lab Venue Teller Wall _root_.CategoryTheory _root_.Filter DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {σ I : Type} [Finite σ]
variable {U : UFrame I} {V W : I → Venue (orthant σ)}
variable {R : Roster} {D : Wall.Shape R} {Q : Counter D σ}

structure Funded (U : UFrame I) (V : I → Venue (orthant σ))
    (x : ∀ i, (V i).C.Obj → ℂ) : Prop where
  crew : Crew U V
  purse : Purse U V (orthant σ).base x

namespace Funded

variable [Price.InitialAPI] [BookLaw]
variable {x : ∀ i, (V i).C.Obj → ℂ}

lemma wage [OfficeLaw] {a : Q.dir.desk.Script} (e : Q.dir.Eligible a)
    (ci : U.CI) (n : ℕ)
    (ae : ∀ᶠ i in U.f, ∃ X : Stall Q (V i), X.Certified n ∧ x i = X.wage a) :
    Funded U V x where
  crew := ⟨ci,inferInstance,n,ae.mono fun _ h => h.choose_spec.1.wide⟩
  purse := by
    obtain ⟨k,_,p⟩ := Stall.funds n e (orthant σ).base_mem
    exact ⟨ae.mono fun _ h => h.choose_spec.2.symm ▸ h.choose_spec.1.charge e,k,
      ae.mono fun _ h => h.choose_spec.2.symm ▸ p h.choose_spec.1⟩


lemma charge (p : Funded U V x) :
    IsCharge (C := (mix U V).C.triCat) (pool U V x) :=
  (p.purse.pool p.crew ((orthant σ).tube_subset_ctube (orthant σ).base_mem)).isCharge

lemma via {y : ∀ i, (W i).C.Obj → ℂ}
    (src : Crew U V) (p : Funded U W y)
    (f : ∀ i, (V i).C ⟶ (W i).C)
    (ae : ∀ᶠ i in U.f, (V i).Passport (W i) (.id _) 1 (f i) ∧
      (f i).collect 1 (y i) = x i) :
    (mixMap U V W f).collect 1 (pool U W y) = pool U V x :=
  have t : PoolLeg U V W (.id _) f 1 :=
    let ⟨_,k⟩ := ae.exists
    ⟨src,p.crew,k.1.safe,ae.mono fun _ h _ a => h.1.quotes a⟩
  t.collect p.purse (ae.mono fun _ h => h.2)

end Funded
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
