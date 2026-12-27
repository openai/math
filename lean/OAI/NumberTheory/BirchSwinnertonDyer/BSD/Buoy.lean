module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Raft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TangentExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Exact

/-!
# Marking vectors in the strict pool
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Hodge

open _root_.CategoryTheory CategoryTheory Function

variable {p : Nat.Primes} {K : Base p} {V W T : CRep ℚ_[p] (GalAbs K)}
  {c : GalAbs K → V}
  (i : V ⟶ W) (π : W ⟶ T) (hi : Injective i.hom) (he : Exact i.hom π.hom)
  (e : W) (hc : ∀ g, W.ρ g e - e = i (c g))
  (d : Cris K W) (hp : Cris.phi K W d = d)
  (hπ : (Cris.map K π d).val = Periods.pure p T (π e))

include hi he hc hp hπ

lemma hasLog_of_lift (u : Tangent K V)
    (h : Tangent.mk K W (Cris.toDR K W d) = Tangent.map K i u) :
    HasLog K V c u := by
  obtain ⟨t,rfl⟩ := Tangent.mk_surjective _ _ u
  rw [D.val_map] at hπ
  obtain ⟨b,hb⟩ := (Periods.map_leftExact hi he (Periods.pure p W e - d.val)).mp (by
    rw [map_sub,hπ,Periods.map_pure,sub_self])
  refine ⟨b,⟨fun l => ?_,fun g => ?_⟩,?_,t,rfl,?_⟩
  · obtain ⟨l,rfl⟩ := LinearMap.dualMap_surjective_of_injective hi l
    change Periods.map p i.hom b l ∈ _
    rw [hb]
    exact (Kind.cris.ring p).sub_mem ((Kind.cris.ring p).algebraMap_mem _) (d.property.2 l)

  · apply Periods.map_injective hi
    rw [map_sub, ← Periods.gal_map K V W g _ (i.comm g),hb,map_sub,d.property.1 g,
      sub_sub_sub_cancel_right, Periods.gal_pure, ← map_sub,hc,Periods.map_pure]
  · have hd : Periods.phi p W d.val = d.val := congrArg D.val hp
    apply Periods.map_injective hi
    change Periods.phi p W (Periods.map p i.hom b) = _
    rw [hb,map_sub,hd,periods_phi_pure]
  · apply (Periods.map_mem_fil_iff hi ..).mp
    rw [map_add,hb,sub_add]
    rw [Tangent.map_mk, ← sub_eq_zero, ← map_sub,Tangent.mk_eq_zero] at h
    exact Submodule.sub_mem _ (periods_pure_fil K W e) h

lemma exists_hasLog_of_lift (dr : IsDR K W) (s : Surjective π.hom) :
    ∃ u, HasLog K V c u := by
  obtain ⟨u,hu⟩ := (Tangent.map_exact dr hi he s (Tangent.mk K _ (Cris.toDR K W d))).mp (by
    rw [Tangent.map_mk,Tangent.mk_eq_zero,DR.mem_fil]
    change (Cris.map K π d).val ∈ _
    rw [hπ]
    exact periods_pure_fil K T _)
  exact ⟨u, hasLog_of_lift i π hi he e hc d hp hπ u hu.symm⟩

end BSD.Common.Hodge

namespace BSD.P4.Marking

open _root_.CategoryTheory CategoryTheory Common Function
open scoped _root_.Matrix
variable {Y : Primary} (B : Marking Y) (p : Nat.Primes)
local notation "Γ" => GalAbs ℚ
local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "M" => Y.obj.rep p
local notation "W" => B.E.obj.rep p
local notation "j" => B.ι.hom.rep p

lemma inj_rep : Injective (B.ι.hom.rep p).hom :=
  (B.splitting.map (Int.castRingHom R)).injective

def star : W := fun i => B.lift i

lemma star_fixed : (W).ρ qbarConj (B.star p) = B.star p := by
  change B.E.obj.act p qbarConj *ᵥ _ = _
  rw [B.E.obj.act_conj]
  unfold star
  funext i
  simp [Matrix.mulVec,dotProduct, ← Int.cast_mul, ← Int.cast_sum]
  exact congrFun B.conj_lift i


lemma star_pre :
    ∃ x : (M).Z1, (j).Z1 x = (W).coboundary (B.star p) := by
  have hi := B.inj_rep p
  refine (j).exists_Z1_preimage hi ((j).cont.isClosedEmbedding hi).isInducing _ ?_
  intro σ
  refine ((B.splitting.map (Int.castRingHom R)).exact_iff _).mp ?_
  let q := B.π.hom.rep p
  change q.hom ((W).ρ σ (B.star p) - _) = 0
  rw [map_sub,q.comm,sub_eq_zero]
  change (MatRep.triv R Γ Shape.one).act σ *ᵥ _ = _
  rw [MatRep.triv_act, Matrix.one_mulVec]

def bow : (M).Z1 := (B.star_pre p).choose

lemma bow_spec (g) :
    (j).hom (B.bow p g) = (W).ρ g (B.star p) - B.star p :=
  DFunLike.congr_fun (B.star_pre p).choose_spec g

lemma bow_strict : (B.bow p : Γ → _) ∈ (M).PrAbs :=
  ⟨(B.bow p).prop, B.inj_rep p (by rw [LinearMap.proj_apply,B.bow_spec,B.star_fixed,sub_self,map_zero])⟩


lemma bow_z : Y.obj.rowCast p (B.bow p) = B.z p := by
  symm
  apply B.z_eq
  intro g
  let X := B.E.obj.matRep p
  have k : X.zInc.hom (B.star p) = fun i => (B.lift i : K) :=
    funext fun i => map_intCast (algebraMap R K) _
  suffices h : X.zInc.hom ((j).hom (B.bow p g)) =
      B.ι.hom.matrix.castInt K *ᵥ Y.obj.rowCast p (B.bow p) g by
    rw [← h,B.bow_spec,map_sub,X.zInc.comm,k]
    rfl
  let f := algebraMap R K
  have ht : (B.ι.hom.matrix.castInt R).map f = B.ι.hom.matrix.castInt K :=
    Matrix.ext fun _ _ => map_intCast f _
  rw [← ht]
  exact funext (f.map_mulVec _ _)

lemma z_strict : B.z p ∈ Y.obj.sDrops p :=
  B.bow_z p ▸ ((Y.obj.pr_abs_iff p _).mp (B.bow_strict p))

def float : B.E.obj.ι → K := fun i => B.lift i

lemma proj_float :
    B.π.hom.matrix.castInt K *ᵥ B.float p = Pi.single () 1 := by
  have h : B.π.hom.matrix *ᵥ B.lift = (1 : Matrix Shape.one Shape.one ℤ).col () :=
    congrArg (Matrix.col · ()) B.splitting.ps
  have t := funext ((Int.castRingHom K).map_mulVec B.π.hom.matrix B.lift)
  change B.π.hom.matrix.map _ *ᵥ _ = _
  exact t.symm.trans (by rw [h]; funext ⟨⟩; simp)


def floatZ (q : Nat.Primes) : (Y.obj.atPrime q p).V.Z1 :=
  (Y.obj.matRep p).V.restZ1 (ratPlace q).loc ⟨B.z p,(B.z_strict p).1⟩

lemma floatZ_spec (q : Nat.Primes) (g) :
    (B.E.obj.atPrime q p).V.ρ g (B.float p) - B.float p =
      (B.ι.hom.atPrimeV q p).hom (B.floatZ p q g) :=
  (B.hears_z p ((ratPlace q).loc g)).symm

open Hodge

lemma floatZ_log :
    ∃ u, HasLog (base p) (Y.obj.localRep p).V (B.floatZ p p) u := by
  let s := B.splitting.map (Int.castRingHom K)
  refine exists_hasLog_of_lift («K» := base p)
    (B.ι.hom.localV p) (B.π.hom.localV p) s.injective s.exact_iff
    (B.float p) (B.floatZ_spec p p) _ (B.input p).phi ?_ ?_ s.surjective
  · rw [Coeff.Hom.localV_apply,B.proj_float]
    exact (B.input p).period_proj
  · exact ((MatRep.isDR_iff _).mp (((MatRep.drWeights_iff ..).mp
      (B.E.height_spec.localRep p)).1)).isDR


lemma floatZ_zero {q : Nat.Primes} (ne : p ≠ q) :
    CRep.H1.mk (B.floatZ p q) = 0 := by
  let s := B.splitting.map (Int.castRingHom K)
  let i := B.ι.hom.atPrimeV q p
  let π := B.π.hom.atPrimeV q p
  have hi : Injective i.hom := s.injective
  have he : Exact i.hom π.hom := s.exact_iff
  have t : π.hom (B.float p - (B.input q).v p) = 0 := by
    rw [map_sub,Coeff.Hom.atPrimeV_apply,B.proj_float,sub_eq_zero]
    funext ⟨⟩
    rw [Pi.single_eq_same]
    exact ((B.input q).proj p ne).symm
  obtain ⟨x,hx⟩ := (he _).mp t
  refine (CRep.H1.mk_eq_zero_iff _).mpr ⟨x,?_⟩
  ext g : 1
  apply hi
  rw [CRep.coboundary_apply,map_sub,i.comm,hx,map_sub,(B.input q).fixed p ne,
    sub_sub_sub_cancel_right]
  exact B.floatZ_spec p q g


lemma z_mem_pool : B.z p ∈ Y.obj.pool p := by
  refine ⟨B.z_strict p,(Y.obj.mem_dwells ..).mpr fun q =>
    (Y.obj.mem_sponge p q (B.floatZ p q)).mpr ?_⟩
  by_cases h : p = q
  · subst q
    rw [Coeff.sheet_self]
    obtain ⟨u,hu⟩ := B.floatZ_log p
    exact ⟨u,(bkExp_eq_iff u _).mpr hu⟩
  · rw [B.floatZ_zero p h]
    exact Submodule.zero_mem _

def buoy : Y.obj.boat p :=
  ⟨B.bow p, Submodule.mem_comap.mpr (by rw [B.bow_z]; exact B.z_mem_pool p)⟩

lemma buoy_z : Y.obj.boatInc p (B.buoy p) = B.z p :=
  B.bow_z p


variable {p} {S : Finset Nat.Primes} (f : Y.obj.Flow) (hp : p ∈ S) (h : Y.obj.Small S p)
  (he : B.E.obj.Small S p)

include f hp

def floatS : (Y.obj.bay h).stays :=
  (f.ferry hp h).symm (B.buoy p)

abbrev prow : (Y.obj.repS h).Z1 :=
  (Y.obj.repS h).toZ (B.floatS f hp h).val

lemma prow_apply (g) :
    B.prow f hp h (GalS.proj ℚ S g) = B.bow p g :=
  congrFun (congrArg Subtype.val ((f.ferry hp h).apply_symm_apply (B.buoy p))) g

lemma prow_spec (σ) :
    (B.ι.hom.repS h he).hom (B.prow f hp h σ) =
      (B.E.obj.repS he).ρ σ (B.star p) - B.star p := by
  obtain ⟨g,rfl⟩ := GalRam.proj_surjective _ _ σ
  rw [B.prow_apply]
  exact B.bow_spec p g

lemma floatS_z :
    Y.obj.prLift h (B.floatS f hp h).val = B.z p := by
  rw [← f.ferry_apply hp h, floatS, LinearEquiv.apply_symm_apply, B.buoy_z]

end BSD.P4.Marking

end OAI.NumberTheory.BirchSwinnertonDyer
