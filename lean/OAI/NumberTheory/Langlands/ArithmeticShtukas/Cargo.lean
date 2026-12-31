module

public import OAI.NumberTheory.Langlands.TyrolAccount
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Funded.PaidRange
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Bill

/-!
# Cargo through a portal
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications Lab Venue
open _root_.CategoryTheory DG Wedge

set_option backward.isDefEq.lazyProjDelta false

variable {σ I : Type} [Finite σ] {U : UFrame I}
variable {V : I → Venue (orthant σ)} {A : Venue (orthant σ)}
variable {x : ∀ i, (V i).C.Obj → ℂ}

abbrev window (A : Venue (orthant σ)) (V : I → Venue (orthant σ))
    (f : A.C ⟶ (mix U V).C) :=
  portal A V (P := (Catalog.family U V).canon) f

namespace Funded

variable [Price.InitialAPI] [BookLaw]

lemma fits {r n z} {f : A.C ⟶ (mix U V).C}
    (c : Crew U V) (a : A.P.Bench n) (hz : z ∈ (orthant σ).tube)
    (w : A.Passport (mix U V) (.id _) r f) :
    (window A V f).Fits (A.P.price z) (fun i => (V i).P.price z) r :=
  Tyrol.fits a c.stock.inPrint w hz

omit [Price.InitialAPI]

lemma functional (p : Funded U V x) :
    (Catalog.family U V).bup.functional x = pool U V x :=
  (p.purse.cash.summable p.crew.stock.inPrint).functional_eq p.crew.stock.inPrint.valid

lemma collect (p : Funded U V x) (f : A.C ⟶ (mix U V).C) (r : ℝ) :
    (window A V f).collect r x = r⁻¹ • bill U V f x :=
  congrArg (f.collect r) p.functional

end Funded
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Badge

open _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

variable {G H : Graph} {ι : Type*} {X : ι → Badge G} {Y : ι → Badge H}

lemma across_inverse {k} (cap : ∀ i, (Y i).Capped k)
    {f : ∀ i, (X i).C ⟶ (Y i).C} [∀ i, IsIso (f i)]
    (p : Picture.Pass (fun i => (Y i).toPicture) (fun i => (X i).toPicture)
      (fun i => inv (f i)))
    (h : ∀ i, (f i).Shows (X i).price (Y i).price 1)
    (bill : ∀ i, (f i).collect 1 (Y i).pay = (X i).pay) :
    PaysAcross Y X 1 := by
  intro a
  obtain ⟨b,e⟩ := p a
  refine ⟨b,fun i s => ?_⟩
  have t := (e i).inverse
  rw [IsIso.inv_inv] at t
  rw [value_sends (cap i) (X := X i) t (h i) (bill i),one_smul,one_smul]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Badge
