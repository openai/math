module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Funding
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Eligible.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Rescue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.JacketAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.NonCM
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchEll

/-!
# From fixed-support inequalities to the local dividends
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

noncomputable section

open P6 Patch Brand Length Filter _root_.CategoryTheory CategoryTheory
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {E A : EC ℚ} {S : Finset Primes} {τ : Branch p}
variable {v : Ideal (Λ p)} [v.IsPrime]

section

variable (hh : v.height = 1) (two : (2 : Λ p) ∉ v)
include hh two

private lemma carry (u : A.toGS ⟶ E.toGS) (w) {n : ℕ}
    (eu : u ≫ w = n • 𝟙 _) (ew : w ≫ u = n • 𝟙 _)
    (hn : (n : Λ p) ∉ v) (h : Rescue A τ v) : E.Dividend τ v := by
  obtain ⟨_,_,_,_,k,s⟩ := h
  intro S y b z D t hd
  have a := aligned_iso k t u w eu ew v hh hn
  exact (a.safe_iff hh |>.mp s).pay hh hd two

/-- One sponsorship suffices to establish the minimal length bound.
In particular we do not need a new Euler system at enlarged support. -/
private lemma sponsor {y b z} (k : E.Kato S τ y b z)
    (hb : PowerSeries.C b ∉ v)
    (hs : E.Sponsored S τ z v)
    (o : Opener (E.cof.act p) (sign τ))
    (hv : (p.val : Λ p) ∈ v → Vertical (E.cof.act p) (sign τ)) :
    E.Dividend τ v := by
  obtain ⟨D,hd⟩ := k.eligible.model τ
  have pay : Pay v.primeCompl (wedge (E.columns S τ y z)) D.psi := by
    obtain ⟨c,hc,d,w,e,⟨hw⟩⟩ := hs
    obtain ⟨a,ha,f,h⟩ := k.eligible.euler_payment k.vane hw hd v o hv
    refine ⟨_,v.primeCompl.mul_mem ha hc,d * f,fun _ => ?_⟩
    rw [mul_assoc,← wedge_scale,e,wedge_scale,mul_left_comm,h,mul_assoc]
  have s : Safe k v := safe_of_pay k v hh hd two hb pay
  refine carry hh two (n := 1) (𝟙 E.toGS) (𝟙 _) (by simp) (by simp)
    (by rw [Nat.cast_one]; exact v.primeCompl.one_mem) ⟨_,_,_,_,k,s⟩

end

public theorem horizontal_prize (hh : v.height = 1) (hp : (p.val : Λ p) ∉ v) :
    E.Dividend τ v := by
  have hn {n : ℕ} (h : 0 < n) : (n : Λ p) ∉ v := by
    rw [← map_natCast (PowerSeries.C : ℤ_[p] →+* Λ p)]
    exact horizontal_half p v hp (by exact_mod_cast h.ne')
  have two : (2 : Λ p) ∉ v := by simpa only [Nat.cast_ofNat] using hn (n := 2) (by decide)
  by_cases h : Prim.CM E
  · obtain ⟨A,⟨w,n,hpos,u,ew,eu⟩,coat,-⟩ := E.cm_jacket h
    exact carry hh two u w eu ew (hn hpos) ((coat p τ).rescue hh two hp)
  · obtain ⟨_,hs⟩ := E.exists_eligible p
    obtain ⟨_,hy⟩ := E.exists_vane (sign_cases τ)
    obtain ⟨_,_,k,e⟩ := exists_sponsored hs hy
    exact sponsor hh two k (horizontal_half p v hp k.ne) (e v hh hp)
      (.latch (E.patch_latch p)) (fun x => (hp x).elim)

private lemma ebig {n : ℕ} (hn : 0 < n) :
    ∀ᶠ p : Primes in cofinite, IsUnit (n : Λ p) := by
  have big : ∀ᶠ p : Primes in cofinite, n < p.val :=
    (Set.finite_Iic _).preimage (Set.injOn_of_injective Subtype.val_injective) |>.subset
      (fun _ h => not_lt.mp h)
  filter_upwards [big] with p h
  rw [← map_natCast (PowerSeries.C : ℤ_[p] →+* Λ p)]
  refine IsUnit.map _ ?_
  rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff,p.prop.coprime_iff_not_dvd]
  exact Nat.not_dvd_of_pos_of_lt hn h

private lemma good {a : Λ p} (h : IsUnit a) : a ∉ v :=
  fun h' => (Ideal.IsPrime.ne_top inferInstance) (v.eq_top_of_isUnit_mem h' h)

public theorem vertical_prize (E : EC ℚ) :
    ∀ᶠ p in cofinite, ∀ (τ : Branch p) (v : Ideal (Λ p)) [v.IsPrime], v.height = 1 →
      (p.val : Λ p) ∈ v → E.Dividend τ v := by
  have etwo : ∀ᶠ p : Primes in cofinite, IsUnit (2 : Λ p) := by
    simpa only [Nat.cast_ofNat] using ebig (n := 2) (by decide)
  by_cases h : Prim.CM E
  · obtain ⟨A,⟨w,n,hpos,u,ew,eu⟩,-,coat⟩ := E.cm_jacket h
    filter_upwards [coat,ebig hpos,etwo] with p c hn two τ v _ hh _
    exact carry hh (good two) u w eu ew (good hn) ((c τ).rescue hh (good two) fun _ => trivial)
  · filter_upwards [E.rake (not_not.mp h),E.patch_vertical,E.eventually_sponsored,etwo] with
      p rake vt spons two τ v _ hh hp
    obtain ⟨_,hs⟩ := E.exists_eligible p
    obtain ⟨_,hy⟩ := E.exists_vane (sign_cases τ)
    obtain ⟨_,_,k,hb,e⟩ := spons _ τ _ hs hy
    exact sponsor hh (good two) k (good (hb.map _)) (e v hh hp) (.rake (vt _) rake) (fun _ => vt _)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
