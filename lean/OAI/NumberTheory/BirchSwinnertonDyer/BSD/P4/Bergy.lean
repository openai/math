module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Buoy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Echo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DCapture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TangentExact

/-!
# From exponential vectors to crystalline probes

For a lattice cocycle whose rational class is exp(b),
construct a crystalline lift d of the unit
equal to b modulo Fil⁰ in the probe extension.
Also show its potential semistability and weight bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Common _root_.CategoryTheory CategoryTheory Function

open Hodge


section
variable {p : Nat.Primes} {K : Base p} {V W T : CRep ℚ_[p] (GalAbs K)}
  (i : V ⟶ W) (π : W ⟶ T)
  (hi : Injective i.hom) (he : Exact i.hom π.hom)
include hi he

/-- If each vector in the quotient (typically trivial)
lifts to an invariant period, then admissibility is preserved. -/
lemma berg_adm [FiniteDimensional ℚ_[p] W]
    {k : Kind} (h : IsAdm k K V)
    (hd : ∀ x : T, ∃ d : D k K W, (D.map k K π d).val = Periods.pure p T x) :
    IsAdm k K W where
  finite := inferInstance
  spans w := by
    obtain ⟨d,hd⟩ := hd (π.hom w)
    rw [D.val_map] at hd
    obtain ⟨b,hb⟩ := (Periods.map_leftExact hi he (Periods.pure p W w - d.val)).mp
      (by rw [map_sub,Periods.map_pure,hd,sub_self])
    have ht : b ∈ D.span k K V := by
      rw [h.mem_span_iff]
      intro l
      obtain ⟨l,rfl⟩ := LinearMap.dualMap_surjective_of_injective hi l
      change Periods.map p i.hom b l ∈ _
      rw [hb]
      exact (k.ring p).sub_mem ((k.ring p).algebraMap_mem _) (d.property.2 l)
    rw [← sub_add_cancel (Periods.pure p W w) d.val, ← hb]
    refine Submodule.add_mem _ (D.map_span i ht) ?_
    rw [← one_smul (BDR p) d.val]
    exact D.smul_mem_span _ _ _ d.property (k.ring p).one_mem

lemma berg_potential [fd : FiniteDimensional ℚ_[p] W]
    (h : IsPotST K V) (hd : ∀ x : T, ∃ d : Cris K W, (Cris.map K π d).val = Periods.pure p T x) :
    IsPotST K W := by
  obtain ⟨L,l,h⟩ := h
  have : FiniteDimensional ℚ_[p] (W.res (K.res L l)) := fd
  refine ⟨L,l, berg_adm (i.res _) (π.res _) hi he h fun x => ?_⟩
  obtain ⟨d,hd⟩ := hd x
  exact ⟨D.res .st K W L l (Cris.toST K W d),hd⟩

lemma berg_lift {c : GalAbs K → V} (e : W) (hc : ∀ g, W.ρ g e - e = i (c g))
    (u : Tangent K V) :
    HasLog K V c u ↔
      ∃ d : Cris K W, Cris.phi K W d = d ∧
        (Cris.map K π d).val = Periods.pure p T (π e) ∧
        Tangent.mk K W (Cris.toDR K W d) = Tangent.map K i u := by
  refine ⟨?_,fun ⟨d,hp,hπ,h⟩ => hasLog_of_lift i π hi he e hc d hp hπ u h⟩
  rintro ⟨b,h,ph,t,rfl,ht⟩
  let d : Cris K W := ⟨Periods.pure p W e - Periods.map p i.hom b, by
    constructor
    · intro g
      rw [map_sub,Periods.gal_pure,Periods.gal_map K V W g _ (i.comm g),
        sub_eq_sub_iff_sub_eq_sub, ← map_sub, ← map_sub, hc,h.coboundary,Periods.map_pure]
    · exact fun l => (Kind.cris.ring p).sub_mem ((Kind.cris.ring p).algebraMap_mem _)
        (h.coeff (l.comp i.hom))⟩
  refine ⟨d, D.ext ?_,?_,?_⟩
  · change Periods.phi p W (_ - _) = _
    rw [map_sub,periods_phi_pure]
    exact congrArg (fun x => Periods.pure p W e - Periods.map p i.hom x) ph
  · change Periods.map p π.hom (_ - _) = _
    rw [map_sub, ← Periods.map_comp,he.linearMap_comp_eq_zero,
      Periods.map_zero_left,sub_zero,Periods.map_pure]
  · rw [Tangent.map_mk, ← sub_eq_zero, ← map_sub,Tangent.mk_eq_zero,DR.mem_fil]
    change Periods.pure p W e - Periods.map p i.hom b - Periods.map p i.hom t.val ∈ _
    rw [sub_sub, ← map_add]
    exact Submodule.sub_mem _ (periods_pure_fil K W e) (Periods.map_mem_fil _ ht)

end

namespace Springlet
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {X : LocalRep p ι}
  (s : Springlet X)

lemma vSes : Injective s.inj.Vhom.hom ∧ Exact s.inj.Vhom.hom s.proj.Vhom.hom ∧
    Surjective s.proj.Vhom.hom := by
  let d := (Matrix.Splitting.standard ι Unit ℤ_[p]).map (algebraMap ℤ_[p] ℚ_[p])
  exact ⟨d.injective,d.exact_iff,d.surjective⟩

lemma rays_iff (b : DR (base p) X.V) :
    bkExp (base p) X.V (Tangent.mk (base p) _ b) = X.zInc.H1 (CRep.H1.mk s.z) ↔ s.Rays b := by
  let e := s.E.zInc.hom s.lift
  let f := algebraMap ℤ_[p] ℚ_[p]
  have hc (g) : s.E.V.ρ g e - e = s.inj.Vhom.hom (X.zInc.Z1 s.z g) := by
    rw [← s.E.zInc.comm, ← map_sub, s.diff]
    exact funext (f.map_mulVec _ _)
  have hπ : s.proj.Vhom.hom e = fun _ => 1 := by
    calc
      _ = f ∘ s.proj.hom s.lift := (funext (f.map_mulVec _ _)).symm
      _ = _ := by rw [s.proj_lift]; exact funext fun _ => map_one f
  change _ = CRep.H1.mk (X.zInc.Z1 s.z) ↔ _
  rw [bkExp_eq_iff, berg_lift s.inj.Vhom s.proj.Vhom s.vSes.1 s.vSes.2.1 e hc, Rays,hπ]
  refine exists_congr fun d => and_congr_right' ?_
  rw [Tangent.map_mk, ← Tangent.mk_eq_zero,map_sub,sub_eq_zero]
  refine and_congr_left' ?_
  rw [← MatRep.val_trivCris]
  exact ⟨D.ext,congrArg D.val⟩

lemma weights {a : ℤ} (ha : 0 ≤ a) (w : X.DRWeights 0 a)
    {b : DR (base p) X.V} (hb : s.Rays b) : s.E.DRWeights 0 a := by
  obtain ⟨d,-,h,-⟩ := hb
  rw [MatRep.drWeights_iff,MatRep.isDR_iff] at w ⊢
  have pot : IsPotST (base p) s.E.V := by
    refine berg_potential _ _ s.vSes.1 s.vSes.2.1 w.1 fun x => ⟨x () • d,?_⟩
    change x () • (Cris.map (base p) s.proj.Vhom d).val = _
    rw [h]
    change x () • Periods.pure p _ _ = _
    rw [← map_smul]; congr
    funext ⟨⟩; exact mul_one _
  refine ⟨pot,.extension pot.isDR s.vSes.1 s.vSes.2.1 s.vSes.2.2 w.2 ?_⟩
  exact ((MatRep.drWeights_iff ..).mp ((MatRep.DRWeights.triv p Unit).mono le_rfl ha)).2

end Springlet

lemma berg (Y : Primary) (p : Nat.Primes) {ι : Type} [Finite ι]
    (b : Module.Basis ι ℚ_[p] (Y.tangent p)) :
    Nonempty (Strict.Iceberg Y p b) := by
  let X := Y.obj.localRep p
  have h : InvertsP X.zInc.H1 := X.zLattice.invertsP_H1
  choose m x hx using fun i => h.surj (Y.obj.bub p (b i))
  obtain ⟨n,hn⟩ := (Set.finite_range m).bddAbove
  have cl (i) : ∃ s : Springlet X, X.zInc.H1 (CRep.H1.mk s.z) = p.val ^ n • Y.obj.bub p (b i) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (hn (Set.mem_range_self i))
    obtain ⟨z,hz⟩ := CRep.H1.mk_surjective (p.val ^ k • x i)
    exact ⟨⟨z⟩, by rw [hz,map_nsmul,hx, ← mul_smul, ← pow_add,add_comm, ← hk]⟩
  choose s hs using cl
  choose v hv using fun i => Tangent.mk_surjective _ _ (b i)
  have r (i) : (s i).Rays (p.val ^ n • v i) := by
    rw [← Springlet.rays_iff, map_nsmul,hv,map_nsmul]
    exact (hs i).symm
  exact ⟨n,s,(fun i => (s i).weights (by simp) (Y.height_spec.localRep p) (r i)),
    (fun i => ⟨v i,r i,hv i⟩), hs⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
