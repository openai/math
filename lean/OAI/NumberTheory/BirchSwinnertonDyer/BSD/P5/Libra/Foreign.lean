module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Core

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerLoc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLimit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ChartTopology

/-!
# Kummer points for the geometric tag

Over each finite extension the Lie interpretation is compatible
with that over the base. Construct witnesses here realizing
the cocycle both as Kummer and via a period-ring primitive.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra

open Filter Topology
open Common Hodge P4.Spec P6.SampleSpec
open BSDSpec.Abelian BSDSpec.Libra

variable {p : Nat.Primes} (K : Base p)

open scoped Analytic in
private lemma small (G : GS K) [G.IsSplitSemiAV] (x : G.Lie) :
    ∃ (N : ℕ) (y : G.bounded), 0 < N ∧
      G.padicLog y = N • x ∧ Shrinks p G.spec y.val (N • x).val := by
  obtain ⟨m,z,hm,hz⟩ := GS.exists_nsmul_padicLog K x
  obtain ⟨k,hk,h⟩ := G.exists_tendsto_padicLog p (by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap' _ _]
    exact Padic.norm_p_lt_one)
  have e : G.padicLog (k • z) = (k*m) • x := by rw [map_nsmul, hz, smul_smul]
  refine ⟨k*m, k • z, mul_pos hk (Nat.pos_of_ne_zero hm), e, ?_⟩
  rw [← e]
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains (0 : G.pt (.id K))
  let v := G.padicLog (k • z)
  have hv : c.contains v.val := by
    rw [← G.lieTangent_val]
    exact c.contains_split hc _
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((h z).1.eventually
    ((c.isOpen_contains _).mem_nhds hc))
  have hg (n : ℕ) : c.contains (p.val ^ max n M • k • z.val) :=
    hM _ (le_max_right _ _)
  let := c.a.toAlgebra
  refine ⟨v.reduce_eq_zero, c.S, inferInstance, inferInstance, c.pt,
    fun n => ⟨c.lift (hg n), RingHom.congr_fun (c.lift_a (hg n))⟩,
    ⟨c.lift hv, RingHom.congr_fun (c.lift_a hv)⟩, ?_, ?_, c.map_lift hv⟩
  · intro s
    change Tendsto (fun n => (c.lift (hg n) s - (c.lift hv s).fst) / _) _
      (𝓝 (c.lift hv s).snd)
    rw [← c.coord_of_contains]
    have hv0 := v.reduce_eq_zero
    have hv1 : (c.coord s v.val).fst = c.coord s (0 : G.pt (.id K)) := by
      rw [← hv0]
      exact (c.coord_map hv (g := .id _) (DualNum.proj K) rfl s).symm
    rw [hv1, ← c.dlie_apply hc]
    have ht := (h z).2 c hc s
    rw [← map_nsmul, ← map_nsmul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop M] with n hn
    rw [← c.coord_of_contains, max_eq_left hn, div_eq_inv_mul]
  · filter_upwards [eventually_ge_atTop M] with n hn
    exact (c.map_lift (hg n)).trans (by rw [max_eq_left hn]; rfl)

variable (Y : GS ℚ) [Y.IsSplitSemiAV]

open CategoryTheory
open scoped TensorProduct

private lemma hasLog (x : Y.boundedOver K) (c : GalAbs K → Y.cofShape → ℤ_[p])
    (h : Y.IsKummerLoc p K.ratProlong x.val (fun g => Y.tateCofEquiv p (c g))) :
    HasLog K ((Y.cof.localRep p).V.res K.iota) (fun g i => (c g i : ℚ_[p]))
      ((Y.cofLieChartOver K).symm (Y.padicLogOver K x)) := by
  have hy := ((Y.bc (algebraMap ℚ K)).hasLog K x
    (fun g => (Y.tpCofIsoOver p K.ratProlong).hom (c g)) h).map (Y.vpCofIsoBase K).inv
  have he (g : GalAbs K) : (Y.vpCofIsoBase K).inv
      ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (Y.tpCofIsoOver p K.ratProlong).hom (c g)) = fun i => (c g i : ℚ_[p]) := by
    have he' : (Y.vpCofIsoBase K).hom (fun i => (c g i : ℚ_[p])) = _ :=
      Y.vpCofIsoOver_coe p K.ratProlong (c g)
    rw [← he', ← LinearMap.comp_apply, ← CRep.hom_comp, Iso.hom_inv_id]
    rfl
  simp -index only [he] at hy
  exact hy

private lemma matchesPath (x : Y.pts K) (c : GalAbs K → Y.cofShape → ℤ_[p])
    (h : Y.IsKummerLoc p K.ratProlong x (fun g => Y.tateCofEquiv p (c g))) :
    ∃ t : ℕ → Y.pts (AlgebraicClosure ℚ_[p]),
      t 0 = Y.map (algebraMap K (PadicAlgCl p)) (Subsingleton.elim _ _) x ∧
      (∀ n, p.val • t (n+1) = t n) ∧
      ∀ g, ReadsTate (AnchorImpl.betti Y) atlas (c g)
        (fun n => Y.map (K.iota g).toAlgHom.toRingHom (Subsingleton.elim _ _) (t n) - t n) := by
  obtain ⟨t,h0,hstep,hc⟩ := h
  let f : AlgebraicClosure K →+* AlgebraicClosure ℚ_[p] := K.clos.toAlgHom.toRingHom
  refine ⟨fun n => Y.map f (Subsingleton.elim _ _) (t n), ?_, ?_, ?_⟩
  · dsimp only
    rw [h0]
    exact Y.map_map_eq (RingHom.ext K.clos.commutes) _
  · intro n
    rw [← map_nsmul, hstep]
  · intro g n
    refine ⟨_, ?_, AnchorImpl.betti_tate Y p n (c g)⟩
    have hm := congrArg (Y.map (g := algebraMap ℚ _) f (Subsingleton.elim _ _)) (hc g n)
    rw [map_sub] at hm
    refine Eq.trans (Y.map_map_eq (RingHom.ext K.clos_ratProlong) _).symm (hm.trans ?_)
    congr 1
    rw [Y.map_map]
    exact Y.map_map_eq (RingHom.ext fun z => (K.iota_apply g z).symm) _

public lemma foreign (x : Y.Lie) (d : Tangent (base p) (Y.cof.localRep p).V)
    (hd : Y.cofLieChart p d = Y.lieExtend ℚ_[p] x) (s : K) :
    ∃ (N : ℕ) (y : Y.pts K) (c : GalAbs K → Y.cofShape → ℤ_[p]),
      0 < N ∧
      Shrinks p (Y.spec.over K) y (Y.spec.extend (algebraMap ℚ K) (N * s) x.val) ∧
      HasLog K ((Y.cof.localRep p).V.res K.iota) (fun g i => (c g i : ℚ_[p]))
        ((N * s) • Tangent.resBase K _ d) ∧
      ∃ t : ℕ → Y.pts (AlgebraicClosure ℚ_[p]),
        t 0 = Y.map (algebraMap K (PadicAlgCl p)) (Subsingleton.elim _ _) y ∧
        (∀ n, p.val • t (n+1) = t n) ∧
        ∀ g, ReadsTate (AnchorImpl.betti Y) atlas (c g)
          (fun n => Y.map (K.iota g).toAlgHom.toRingHom (Subsingleton.elim _ _) (t n) - t n) := by
  obtain ⟨N,y,hN,hy,hy'⟩ := small K _ (s • Y.lieExtend K x)
  obtain ⟨c₀,hc₀⟩ := Y.exists_isKummerLoc p K.ratProlong y.val
  let c (g : GalAbs K) := (Y.tateCofEquiv p).symm (c₀ g)
  have hc : Y.IsKummerLoc p K.ratProlong y.val (fun g => Y.tateCofEquiv p (c g)) := by
    simpa only [c, LinearEquiv.apply_symm_apply]
  refine ⟨N,y.val,c,hN, ?_, ?_, matchesPath K Y y.val c hc⟩
  · rw [Lie.extend, mul_smul, Nat.cast_smul_eq_nsmul]
    exact hy'
  · have e : Y.cofLieChartOver K ((N * s) • Tangent.resBase K _ d) = Y.padicLogOver K y := by
      rw [map_smul, GS.cofLieChartOver_resBase, hd, GS.lieExtendOver_lieExtend,
        mul_smul, Nat.cast_smul_eq_nsmul]
      exact hy.symm
    rw [← (Y.cofLieChartOver K).symm_apply_apply ((N * s) • Tangent.resBase K _ d), e]
    exact hasLog K Y y c hc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
