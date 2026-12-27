module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.P3RangeAssemble
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.FormalRangeAssemble
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Final
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.StableAPI


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common Recovery

namespace Matinee

variable {C : P4.Context} {S : Finset Nat.Primes}
    {K : Type} [Field K] [NumberField K] [Places K]
    {J : Finset ℝ}
    (D : Sheet C) (two : dyad ∈ S)

include two

lemma trivial_bulk (N : FRep (GalS ℚ S))
    (adm : Admissible S N.obj) (triv : ∀ g x, N.obj.ρ g x = x) :
    Bulk D N :=
  ⟨adm, fun _ i _ room =>
    (compact_trivial D N room.live two adm triv).iso i (by have := room.le; omega)⟩

lemma dyadic_bulk (N : FRep (GalS ℚ S))
    (primary : Admissible {dyad} N.obj) :
    Bulk D N :=
  (results (Stable.output C)).two.bulk D ⟨two, two, primary⟩

variable (live : (J : Set ℝ) ⊆ C.model.axes)
include live

theorem trivial_rational (N : FRep (GalS ℚ S))
    (adm : Admissible S N.obj) (triv : ∀ g x, N.obj.ρ g x = x) :
    Attains J.card ((rational S).alpha D J N) ∧
      Attains J.card ((rational S).alphaC .f D J N) :=
  ⟨compact_trivial D N live two adm triv,
   (trivial_bulk D two N adm triv).rational_fcompact live⟩

theorem dyadic_rational (N : FRep (GalS ℚ S))
    (primary : Admissible {dyad} N.obj) :
    Attains J.card ((rational S).alpha D J N) ∧
      Attains J.card ((rational S).alphaC .f D J N) :=
  have b := dyadic_bulk D two N primary
  ⟨b.rational_compact live, b.rational_fcompact live⟩

variable (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K) (N : FRep (GalS K S))

theorem trivial_geographic (hk : Module.finrank ℚ K = 1)
    (adm : Admissible S N.obj) (triv : ∀ g x, N.obj.ρ g x = x) :
    Attains J.card ((geographic i h r).alpha D J N) ∧
      Attains J.card ((geographic i h r).alphaC .f D J N) := by
  suffices b : Bulk D (N.coindRam i h) from
    ⟨b.geographic_compact live r, b.geographic_fcompact live r⟩
  refine trivial_bulk D two _ (admissible_coind i h N adm) (fun g x => ?_)
  have t (a : GalS ℚ S) : x.1 a = x.1 1 := by
    obtain ⟨y, rfl⟩ : a ∈ (GalRam.restrict S i).range := by
      rw [Subgroup.index_eq_one.mp ((GalRam.index_range_restrict i h).trans hk)]
      exact Subgroup.mem_top a
    simpa only [mul_one] using (x.2 y 1).trans (triv _ _)
  exact Subtype.ext (funext fun a => (t (a * g)).trans (t a).symm)

theorem dyadic_geographic (primary : Admissible {dyad} N.obj) :
    Attains J.card ((geographic i h r).alpha D J N) ∧
      Attains J.card ((geographic i h r).alphaC .f D J N) :=
  have b := dyadic_bulk D two _ (admissible_coind i h N primary)
  ⟨b.geographic_compact live r, b.geographic_fcompact live r⟩

end Matinee

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
