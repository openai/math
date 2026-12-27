module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round.Sink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerMod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Unramified
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special

/-!
# Fair places

Some arithmetic wrappers for a number field abelian variety:
Kummer obstruction of a finite torsion class,
and good-place Selmer tests, also after base change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
open CategoryTheory Common CRep
open Filter Topology

variable {K L : Type} [Field K] [NumberField K] [Places K]
    [Field L] [NumberField L] [Places L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

variable (A : AV K) (p : Nat.Primes) (t : ℕ)

abbrev stage := A.torsGal (p.val ^ t)

abbrev obs := (A.galPts.ctorsIncl (p.val ^ t)).H1

abbrev obsOver : (over i (stage A p t)).H1 →ₗ[ℤ] (A.bc (algebraMap K L)).galPts.H1 :=
  (A.galPtsRes i).H1 ∘ₗ ((A.galPts.ctorsIncl _).res (GalAbs.restrict i)).H1

omit [NumberField K] [Places K] [NumberField L] [Places L] in
lemma obs_pulled (y : (stage A p t).H1) :
    obsOver i A p t (pull i _ y) = A.galResH1 i (obs A p t y) := by
  cases y; rfl

structure Fair (v : FPlace K) : Prop where
  norm : ‖(p.val : (pl v).Completion)‖ = 1
  chill : localInertia (pl v).Completion ≤ ((A.TpRep p).res (pl v).loc).ρ.ker

lemma eventually_fair : ∀ᶠ v in cofinite, Fair A p v := by
  filter_upwards [A.eventually_goodAt, FPlace.tendsto_p.eventually (eventually_cofinite_ne p)]
    with v hv hp
  constructor
  · change ‖(p.val : v.Completion)‖ = 1
    rw [← map_natCast (algebraMap ℚ_[v.p] v.Completion), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff, v.p.prop.coprime_iff_not_dvd,
      Nat.prime_dvd_prime_iff_eq v.p.prop p.prop]
    exact fun h => hp (Subtype.ext h)
  · exact fun σ hσ => A.unram_ρT v hv p hp.symm ⟨σ,hσ,rfl⟩

variable {A p} {v : FPlace K}

include i in
lemma Fair.up {w : FPlace L} (h : Fair A p (w.below K)) :
    Fair (A.bc (algebraMap K L)) p w := by
  let v := w.below K
  have e : (pl w).below K = pl v := rfl
  let := (pl w).completionAlg e
  constructor
  · rw [← map_natCast (algebraMap (pl v).Completion (pl w).Completion), norm_algebraMap', h.norm]
  intro σ hσ
  have e' : ((A.TpRep p).res (GalAbs.restrict i)).ρ ((pl w).loc σ) = 1 := by
    have m : (pl v).loc (localRestrict e σ) ∈ (A.TpRep p).ρ.ker :=
      h.chill ((restrict_mem_localInertia (localLift e) σ).mpr hσ)
    have r := Ref.translator_comm i (.canon K) (.canon L) e σ
    rw [← eq_mul_inv_iff_mul_eq] at r
    change GalAbs.restrict i ((Ref.canon L).loc (pl w) σ) ∈ (A.TpRep p).ρ.ker
    rw [r]
    exact Subgroup.Normal.conj_mem inferInstance _ m _
  change ((A.toGS.bc _).TpRep p).ρ ((pl w).loc σ) = 1
  refine LinearMap.ext fun x => ?_
  let eT := A.resTpRep p i
  obtain ⟨x,rfl⟩ := (show Function.Surjective eT.hom from (linearEquiv eT).surjective) x
  rw [← eT.hom.comm,e']
  rfl

private lemma ker_ab {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    (M : CRep R G) (x : M.ab.H1) : (M.abH1 x).ker = x.ker := by
  cases x with
  | mk z =>
    rw [abH1_mk, H1.ker_mk,H1.ker_mk]
    ext σ
    rw [Z1.mem_ker,Z1.mem_ker, LinearMap.ext_iff,LinearMap.ext_iff]
    rfl

lemma Fair.local_iff (h : Fair A p v) (x : (stage A p t).H1) :
    A.galLocH1 (pl v) (obs A p t x) = 0 ↔ Clear v x := by
  let H := A.toGS.bc (algebraMap K (pl v).Completion)
  let N := (A.torsGalP p t).res (GalAbs.restrict (pl v).prolong)
  let e := h1Congr (A.resCtorsP p t (pl v).prolong)
  let d := N.abH1 (loc (pl v) _ x)
  have q : A.galLocH1 (pl v) (obs A p t x) = H.galPts.ctorsObs p t (e d) := by
    unfold d
    cases x
    rfl
  have r : (A.kummerPowBounded p t (pl v).prolong).range =
      (A.kummerPowLoc p t (pl v).prolong).range :=
    A.range_kummerPowBounded p t (.canon K) v
  have s := A.mem_range_kummerPowBounded_iff_unram p t (pl v).prolong h.norm h.chill d
  have hd : d.ker = (loc (pl v) _ x).ker := ker_ab N _
  rw [hd,r] at s
  rw [q,H.kummerPow_exact, Clear, UR, ← s]
  change (∃ y, _ = e d) ↔ (∃ y, _ = d)
  refine exists_congr fun y => ?_
  have hy : e (A.kummerPowLoc p t (pl v).prolong y) = H.kummerPow p t y :=
    A.kummerPowLoc_res p t (pl v).prolong y
  rw [← hy,e.injective.eq_iff]

lemma Fair.over_iff {w : FPlace L} (h : Fair A p (w.below K))
    (x : (over i (stage A p t)).H1) :
    (A.bc (algebraMap K L)).galLocH1 (pl w) (obsOver i A p t x) = 0 ↔ Clear w x := by
  let B := A.bc (algebraMap K L)
  let e : over i (stage A p t) ≅ stage B p t := A.resCtors (p.val ^ t) i
  have he : obsOver i A p t x = obs B p t (h1Congr e x) := by cases x; rfl
  rw [he, (h.up i).local_iff]
  unfold Clear UR loc
  rw [ker_restH1,ker_restH1,ker_h1Congr]

lemma Fair.mild (h : Fair A p v) : Mild (here (pl v) (stage A p t)) := by
  have he : Clear v (M := stage A p t) 0 := (h.local_iff t _).mp (by rw [map_zero,map_zero])
  intro σ hσ
  obtain ⟨m,-⟩ := (H1.mem_ker ..).mp (he hσ)
  exact m

omit [NumberField K] [Places K] in
lemma over_zero (w : Place L) {x : (over i (stage A p t)).H1}
    (h : loc w _ x = 0) :
    (A.bc (algebraMap K L)).galLocH1 w (obsOver i A p t x) = 0 := by
  let f := ((A.galPts.ctorsIncl (p.val ^ t)).res (GalAbs.restrict i)) ≫ A.galPtsRes i
  let B := A.bc (algebraMap K L)
  have e : (A.bc (algebraMap K L)).galLocH1 w (obsOver i A p t x) =
      ((f.res w.loc) ≫ B.galPtsRes w.prolong).H1 (loc w _ x) := by cases x; rfl
  rw [e,h,map_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
