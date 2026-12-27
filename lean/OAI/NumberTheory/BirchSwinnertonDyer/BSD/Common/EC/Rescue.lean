module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Anchorage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection.Screen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Rescue

/-!
Intersection specialization for Kato columns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open Filter

variable {p : Primes}

open PowerSeries Function
open Intersection

variable {E : EC ℚ} {τ : Branch p} {vertical : Prop}


namespace Anchorage

section

variable {R I U : Type} [CommRing R] [Fintype I] {D : Screen R U}

lemma afford (y : I → D.space R) (q : Ideal R) [q.IsPrime] :
    D.Afford q.primeCompl (fun i => (y i).val) ↔ Enough (present y) q := by
  rw [Enough, mass_h1, mass_h2]
  exact D.afford_iff_gauge _ y (fun _ => rfl)

end

variable (a : E.Anchorage τ vertical) (v : Ideal (Λ p)) [v.IsPrime]

lemma specialize_afford (ht : v.height = 1) (hp : (p.val : Λ p) ∈ v → vertical) :
    (a.D.map constantCoeff).Afford v.primeCompl (E.columns a.S τ a.y a.z) := by
  rw [← a.columns]
  refine (afford (reduce a.Y constantCoeff) v).mpr ?_
  refine Intersection.specialize _ constantCoeff_surj X_ne_zero kernel ht
    (fun q _ hq le => (afford _ q).mp (a.bound a.generic v hp q hq le)) ?_
  intro q _ hq ker
  rw [mass_h1,mass_h2]
  exact (a.zero q hq ker).symm

lemma safe (ht : v.height = 1) (two : (2 : Λ p) ∉ v) (hp : (p.val : Λ p) ∈ v → vertical) :
    Length.Safe a.kato v := by
  refine Length.safe_of_afford _ _ ht a.model two ?_ (a.specialize_afford v ht hp)
  by_cases h : (p.val : Λ p) ∈ v
  · exact fun hb => Ideal.IsPrime.ne_top inferInstance
      (v.eq_top_of_isUnit_mem hb ((a.denom (hp h)).map _))
  · exact Length.horizontal_half _ v h a.kato.ne

end Anchorage

lemma Jacket.rescue (h : E.Jacket τ vertical) {v : Ideal (Λ p)} [v.IsPrime]
    (ht : v.height = 1) (two : (2 : Λ p) ∉ v) (hp : (p.val : Λ p) ∈ v → vertical) :
    Length.Rescue E τ v := by
  obtain ⟨a⟩ := h.anchorage
  exact ⟨_,_,_,_,_,a.safe v ht two hp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
