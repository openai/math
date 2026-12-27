module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Claim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Dowse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Tuned
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Restriction

/-!
# H¹ on a branch via Galois cohomology

At any eligible support with full unramifiedness, H¹ on the branch is
ordinary H¹ with restricted ramification.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open Common _root_.CategoryTheory CategoryTheory Function CRep
open P6 Length Patch
open Nat (Primes)

variable {p : Primes} {S : Finset Primes} {R : Type} [CommRing R]
    {M N : CRep R (GalS ℚ S)}

private lemma inertia_action (M : CRep R (GalS ℚ S))
    (q : Primes) (hq : q ∉ S) (g) (hg : g ∈ (ratPlace q).inertia) :
    M.absGal.ρ g = 1 := by
  have h : g ∈ (GalRam.proj ℚ S).ker :=
    GalRam.proj_ker ℚ S ▸ GalRam.inertia_le_subgroup (ratPlace q) hq hg
  exact M.res_ρ_eq_one _ _ h

lemma quiet_of_calls (hp : p ∈ S) (z : calls p M.absGal) : Quiet S z.val 0 := by
  rintro q hq g hg
  obtain ⟨x,hx⟩ := z.property.2 q (ne_of_mem_of_not_mem hp hq).symm
  obtain ⟨g,hg,rfl⟩ := hg
  exact (hx g hg).trans (by
    rw [inertia_action M q hq (Cabinet.loc q g) ⟨g,hg,rfl⟩]
    exact sub_self _)

variable (hp : p ∈ S) (u : FullyUnram p M) (v : FullyUnram p N)

/-- Inflation. -/
def callsInf (u : FullyUnram p M) : M.Z1 →ₗ[R] calls p M.absGal where
  toFun z := ⟨_, (M.restZ1 (GalS.proj ℚ S) z).property, fun q hq =>
    u q hq (M.restZ1 (GalS.loc S (.canon ℚ) (.finite (ratPlace q))) z)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [T2Space M] [T2Space N]

include hp in
lemma callsInf_bijective : Bijective (callsInf u) := by
  constructor
  · intro x y h
    apply Z1.ext
    intro g
    obtain ⟨g,rfl⟩ := GalRam.proj_surjective _ _ g
    exact congrFun (congrArg Subtype.val h) g
  · intro z
    let w : M.absGal.Z1 := ⟨z.val,z.property.1⟩
    have hk : (GalRam.proj ℚ S).ker ≤ w.ker := by
      rw [GalRam.proj_ker]
      exact GalRam.subgroup_le w.isClosed_ker fun q hq g hg =>
        ⟨inertia_action M q hq g hg, quiet_of_calls hp z q hq g hg⟩
    obtain ⟨x,hx⟩ := (M.mem_range_restZ1 _ (GalRam.isQuotientMap_proj _ _) w).mpr
      (fun _ hg => (hk hg).2)
    exact ⟨x, Subtype.ext (congrArg (fun y : M.absGal.Z1 => y.val) hx)⟩

def callsEquiv (hp : p ∈ S) (u : FullyUnram p M) :
    M.Z1 ≃ₗ[R] calls p M.absGal :=
  LinearEquiv.ofBijective (callsInf u) (callsInf_bijective hp u)

/-- Ordinary Galois cohomology computes H¹ under full unramifiedness. -/
def galoisPanel (hp : p ∈ S) (u : FullyUnram p M) : Panel p M.absGal M.H1 where
  cls := H1.mk.comp (callsEquiv hp u).symm.toLinearMap
  onto := H1.mk_surjective.comp (callsEquiv hp u).symm.surjective
  zero z := by
    obtain ⟨w,rfl⟩ := (callsEquiv hp u).surjective z
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, H1.mk_eq_zero_iff]
    refine exists_congr fun x => ⟨?_, fun h => Z1.ext fun g => ?_⟩
    · rintro rfl; exact fun _ => rfl
    · obtain ⟨g,rfl⟩ := GalRam.proj_surjective _ _ g
      exact (h g).symm

lemma galois_cls (z) :
    (galoisPanel hp u).cls (callsInf u z) = H1.mk z :=
  congrArg H1.mk ((callsEquiv hp u).symm_apply_apply z)

lemma galois_cls_of (z) (w : M.Z1)
    (h : ∀ g, w (GalS.proj ℚ S g) = z.val g) :
    (galoisPanel hp u).cls z = H1.mk w := by
  rw [← galois_cls hp u]
  exact congrArg _ (Subtype.ext (funext h)).symm

lemma galois_naturality (f : M ⟶ N) (z) :
    f.H1 ((galoisPanel hp u).cls z) =
      (galoisPanel hp v).cls (callL f.absGal z) := by
  obtain ⟨z,rfl⟩ := (callsInf_bijective hp u).2 z
  rw [galois_cls, Hom.H1_mk, ← galois_cls hp v]
  rfl

open Brand
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {τ : Branch p} {y : E.cofShape → ℤ} {b : ℤ_[p]}

abbrev crewCalls (hs : E.Eligible p S) (τ : Branch p) :=
  calls p (Crew hs τ).absGal

lemma crewRelative {hs : E.Eligible p S} (z : crewCalls hs τ) (hz : z.val qbarConj = 0) :
    Relative S (E.gear p (wind τ)) z.val :=
  ⟨z.property.1.2, z.property.1.1, quiet_of_calls hs.mem z, hz⟩

abbrev Mates (hs : E.Eligible p S) (τ : Branch p) (L : Berth (E.cof.act p)) :=
  roster ((L.float τ).ready (hs.ready_wind τ)) (Λ p)

abbrev passage (hs : E.Eligible p S) (τ : Branch p) (L : Berth (E.cof.act p)) :
    Mates hs τ L ⟶ Crew hs τ := (L.float τ).includeMap (hs.ready_wind τ)

section

variable (hs : E.Eligible p S)

lemma unramMates (τ : Branch p) (L : Berth (E.cof.act p)) :
    FullyUnram p (Mates hs τ L) :=
  hail.unram L.action _

lemma unramCrew (τ : Branch p) : FullyUnram p (Crew hs τ) :=
  unramMates hs τ (.standard _)

def mates (τ : Branch p) (L : Berth (E.cof.act p)) : Panel p (Mates hs τ L).absGal (Mates hs τ L).H1 :=
  galoisPanel hs.mem (unramMates hs τ L)

def crew (τ : Branch p) : Panel p (Crew hs τ).absGal (Crew hs τ).H1 :=
  galoisPanel hs.mem (unramCrew hs τ)

lemma inCalls {z} (h : E.Kato S τ y b z) : z ∈ crewCalls hs τ := by
  obtain ⟨W,hW⟩ := descend (Crew hs τ) z h.relative.continuous h.relative.law
    h.relative.quiet h.relative.arch
  let w : (Crew hs τ).Z1 := ⟨W.val, W.property.1⟩
  rw [← show (callsInf (unramCrew hs τ) w).val = z from funext hW]
  exact Subtype.property _

lemma ofClaim (z : crewCalls hs τ) (h : E.Kato S τ y b z.val)
    (h' : Claim h) (L : Berth (E.cof.act p)) :
    Settlement p (passage hs τ L) ((crew hs τ).cls z)
      (algebraMap _ (Λ p) b) (L.input y) := by
  obtain ⟨_,W,_,hW,_,settle⟩ := h'
  let w : (Crew hs τ).Z1 := ⟨W.val, W.property.1⟩
  rw [crew, galois_cls_of _ _ _ w hW]
  exact settle L

lemma crewFree {z} (h : E.Kato S τ y b z) (h' : Claim h)
    (v : Ideal (Λ p)) [v.IsPrime]
    (hv : v.height = 1) (ha : (2 : Λ p) ∉ v) :
    Nonempty (LocalizedModule v.primeCompl (Crew hs τ).H1 ≃ₗ[Localization v.primeCompl]
      Localization v.primeCompl) := by
  obtain ⟨_,_,_,_,_,settle⟩ := h'
  exact ((settle (.standard _)).at_prime v hv ha).1

lemma passage_cls (τ : Branch p) (L : Berth (E.cof.act p)) (z) :
    (passage hs τ L).H1 ((mates hs τ L).cls z) =
      (crew hs τ).cls (callL (passage hs τ L).absGal z) :=
  galois_naturality hs.mem (unramMates hs τ L) (unramCrew hs τ) _ _

end

open BSDSpec.Kato (Contains Located)

omit [T2Space M] [T2Space N] in
private lemma settlement_located {V : Type} {i : N ⟶ M}
    {z : M.H1} {b : R} {r : V → R} (h : Settlement p i z b r) :
    Located i.H1 b (fun v => r v • z) (minimal p N) := by
  intro v _ hv ha
  have hc : (fun x => LocalizedModule.mk (r x • z) (1 : v.primeCompl)) =
      (fun x => algebraMap R (Localization v.primeCompl) (r x) •
        LocalizedModule.mk z (1 : v.primeCompl)) :=
    by
      funext x
      rw [algebraMap_smul]
      exact map_smul (LocalizedModule.mkLinearMap v.primeCompl _) _ _
  rw [hc]
  exact h.at_prime v hv ha

lemma located (hs : E.Eligible p S)
    (z : crewCalls hs τ) (h : E.Kato S τ y b z.val) (h' : Claim h)
    (L : Berth (E.cof.act p)) :
    Located (passage hs τ L).H1 (algebraMap _ (Λ p) b)
      (fun v => L.input y v • (crew hs τ).cls z) (minimal p (Mates hs τ L)) :=
  settlement_located (ofClaim hs z h h' L)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
