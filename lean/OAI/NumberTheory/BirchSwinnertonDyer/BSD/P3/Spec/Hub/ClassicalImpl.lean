module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Source
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Classical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Survey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Good

/-!
# Classical Selmer specialization at the geographic atlas
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
set_option autoImplicit false
open BSDSpec.Abelian hiding H1
open _root_.CategoryTheory CategoryTheory _root_.HomologicalComplex HomologicalComplex BSDSpec.Laurent Impact Orchard
open Raw Common

variable {S : Finset Nat.Primes} {K : Type} [Field K] [NumberField K] [Places K]

namespace Harvest

variable (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K)

abbrev completion (v : Place K) : Orchard.Completion K where
  F := v.Completion
  dense := v.dense
  bar := (r v).toRingHom
  restricts := RingHom.ext fun x => (r v).commutes x
  loc := r.loc v
  loc_ok := GalAbs.restrict_apply (r v)

section
open scoped LocalNorm PlaceNorm
open P2.PlaceOver BSD.P3.Spec.Prolong Ref in
lemma realizes (w : Place K) (x) :
    ‖r w (i x)‖ = (above i r w).abs x := by
  rw [above, val_smul, P2.AbsPlace.abs_smul, P2.AbsPlace.abs_origin, path]
  have hw : w.below ℚ = _ := rfl
  let := w.completionAlg hw
  let t := translator i (canon ℚ) r hw
  obtain ⟨x,rfl⟩ := t.surjective x
  let := NormedAlgebra.restrictScalars (w.below ℚ).Completion w.Completion (AlgebraicClosure w.Completion)
  have k := norm_algHom (k := (w.below ℚ).Completion) (L := AlgebraicClosure w.Completion)
     (localLift hw) (canon ℚ (w.below ℚ) x)
  exact (congrArg norm (isTranslator i (canon ℚ) r hw x)).trans
    (k.trans (congrArg (w.below ℚ).absClosure (t.symm_apply_apply x).symm))

abbrev farm : Farm (nation i h r) where
  places := Place K
  index := BSDSpec.SAC.places
  field := completion r
  realizes _ _ := rfl
  here v := v.val
  agrees _ := rfl
  embed := i.toRingHom
  extends_j := GalAbs.embedding_commutes i
  above w := by
    refine ⟨NormedField.toAbsoluteValue (AlgebraicClosure w.val.Completion),
      fun x => norm_algebraMap' (AlgebraicClosure w.val.Completion) (x : w.val.Completion), fun x => ?_⟩
    change _ = ((survey S i r).ref (here w)).val x
    rw [survey_ref]
    exact realizes i r w.val x
  identify := .refl _
  identifies := GalAbs.restrict_apply i
  branch _ := .refl _
  comm _ _ := rfl

end

open CRep

lemma mk_zero_iff {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    {N : CRep R G} (z : N.Z1) :
    H1.mk z = 0 ↔ ∃ b : N, ∀ τ, z τ = N.ρ τ b - b := by
  rw [H1.mk_eq_zero_iff]
  exact exists_congr fun _ =>
    ⟨fun e τ => DFunLike.congr_fun e.symm τ,
     fun e => Z1.ext (fun τ => (e τ).symm)⟩

variable (A : AV K) (p : Nat.Primes) (n : ℕ) (v : Place K)

lemma local_iff (z : ((A.torsGalP p n).res (GalAbs.restrict (r v))).Z1) :
    H1.mk z ∈ (A.kummerPowLoc p n (r v)).range ↔
      Split A.spec (completion r v) (fun τ => (z τ).val) := by
  let G := A.bc (algebraMap K v.Completion)
  let f := (A.resCtorsP p n (r v))
  let t := f.hom.Z1 z
  calc
    _ ↔ H1.mk t ∈ (G.kummerPow p n).range := exists_congr fun x => by
      rw [← (h1Congr f).injective.eq_iff, A.kummerPowLoc_res]
      rfl
    _ ↔ G.galPts.ctorsObs p n (H1.mk t) = 0 := (G.kummerPow_exact ..).symm
    _ ↔ _ := mk_zero_iff ((G.galPts.ctorsIncl _).Z1
      ((G.torsGalP p n).abZ1.symm t))

lemma abs_iff (z : (A.torsGalP p n).Z1) :
    H1.mk z ∈ A.selmerPowAbs p n r ↔
      ∀ w, Split A.spec (completion r w) (fun τ => (z (r.loc w τ)).val) := by
  rw [A.mem_selmerPowAbs_av]
  exact forall_congr' fun w => local_iff r A p n w ((A.torsGalP p n).restZ1 (GalAbs.restrict (r w)) z)

section Cochains
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup G] [CompactSpace G]
  [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
  [SecondCountableTopology H]

lemma decode_value (j : G →ₜ* H) (hj : Function.Injective j) (M : Coeff G)
    (x : ((cochains j hj).obj M).cycles 1) :
    ∃ z : (rep M).obj.Z1,
      decode j hj M (((cochains j hj).obj M).homologyπ 1 x) = H1.mk z ∧
      ∀ g, z g = value (cochains j hj) M x g := by
  let R := (rep M).obj
  change ∃ z, R.h1Equiv (homologyMap (R.ambientRes j) 1 ((R.ambient j).homologyπ 1 x)) = H1.mk z ∧ _
  rw [← CochainComplex.cls_iCycles, CochainComplex.homologyMap_cls, h1Equiv_cls]
  refine ⟨_, rfl, fun g => ?_⟩
  have : (fun k : Fin (1 + 1) => if k = 0 then 1 else j g⁻¹) =
      fun k => j (walk 1 (fun _ => g) k) := by
    ext k; fin_cases k
    · exact (map_one j).symm
    · exact congrArg j (mul_one g⁻¹).symm
  rw [value, this]
  rfl

end Cochains

open Selmer
variable {A p} (d : Ready A p S)

abbrev coeffs (d : Ready A p S) (n : ℕ) := coeff (d.coeff n)

abbrev abs : CocycleGroup (farm i h r) (coeffs d n) where
  Z := ModuleCat.of ℤ (A.torsGalP p n).Z1
  read := { toFun := fun z g => z g, map_zero' := rfl, map_add' := fun _ _ => rfl }
  inj _ _ e := Z1.ext (congrFun e)
  range z := by
    constructor
    · rintro ⟨(z : (A.torsGalP p n).Z1), rfl⟩
      exact ⟨(IsLocallyConstant.iff_continuous (⇑z)).mpr z.continuous, z.mul⟩
    · rintro ⟨lc, hz⟩; exact ⟨Z1.mk _ lc.continuous hz, rfl⟩
  H1 := ModuleCat.of ℤ (A.torsGalP p n).H1
  cl := H1.mk.toAddMonoidHom
  surj := H1.mk_surjective
  ker := mk_zero_iff

local notation "L" => geographic i h r
local notation "Y" => source L
local notation "M" => coeffs d n

abbrev U : (Y).Conditions M := fun w =>
  ((d.kummer n r).U w).comap
    (decode _ (r.loc_injective w.val) ((M).res ((lobby L).loc w))).toAddMonoidHom

abbrev cla : ((Y).G.obj M).homology 1 ≃+ (d.coeff n).obj.H1 := classOf M

lemma selmer_iff (x : ((Y).G.obj M).homology 1) :
    cla i h r n d x ∈ (d.kummer n r).sel ↔
      ∀ w, homologyMap ((Y).loc M w) 1 x ∈ U i h r n d w := by
  rw [← sel_iff L (U i h r n d), Condition.mem_sel, Condition.mem_sel]
  refine forall_congr' fun w => ?_
  let e := decode _ (r.loc_injective w.val) ((M).res ((lobby L).loc w))
  change _ ↔ (show ((d.coeff n).obj.loc r w.val).H1 from e (e.symm _)) ∈ (d.kummer n r).U w
  rw [e.apply_symm_apply]
  rfl

/-- Local conditions from `Ready.kummer` are Kummer in the split sense. -/
lemma kummer (w : SPlace K S) (z : ((d.coeff n).obj.loc r w.val).Z1) :
    H1.mk z ∈ (d.kummer n r).U w ↔
    Split A.spec (completion r w.val) (fun τ => (z τ).val) := by
  let M' := d.tors n
  let z' := (M'.loc r w.val).abZ1 z
  let f := M'.inflateLocIso (d.inflateIso n) r w.val
  refine Iff.trans ?_ (local_iff r A p n w.val (f.hom.Z1 z'))
  change H1.mk z' ∈ (M'.kummerPowLoc (d.inflateIso n) r w.val).range ↔
    h1Congr f (H1.mk z') ∈ _
  refine exists_congr fun _ => ?_
  rw [← (h1Congr f).injective.eq_iff, M'.kummerPowLoc_inflate]

abbrev point : (M).B →+ A.spec.geom :=
  (ntors A.galPts (p.val ^ n)).subtype

abbrev inflate :=
  (d.inflate n).comp (cla i h r n d).toAddMonoidHom

lemma selmer (z : (A.torsGalP p n).Z1) :
    (∀ w, Split A.spec (completion r w) (fun τ => (z (r.loc w τ)).val)) ↔
      (∃ x, (∀ w, homologyMap ((Y).loc M w) 1 x ∈ U i h r n d w) ∧
        inflate i h r n d x = H1.mk z) := by
  rw [← abs_iff, d.range_inflate, (cla i h r n d).surjective.exists]
  exact exists_congr fun x => and_congr (selmer_iff i h r n d x) Iff.rfl

include d in
def fruit : Fruit (farm i h r) Y A.spec p n where
  «M» := M
  allowed := d.admissible n
  point := point n d
  inj := Subtype.val_injective
  torsion x :=
    ⟨by rintro ⟨t,rfl⟩; exact ntors.mem_iff.mp t.2, fun h => ⟨⟨x, ntors.mem_iff.mpr h⟩, rfl⟩⟩
  action _ _ := rfl
  U := U i h r n d
  kummer w := by
    dsimp only
    intro x
    obtain ⟨z, e, he⟩ := decode_value _ (r.loc_injective w.val)
      ((M).res ((lobby L).loc w)) x
    refine Iff.trans ?_ ((kummer r n d w z).trans ?_)
    · exact iff_of_eq (congrArg (fun b => b ∈ (d.kummer n r).U w) e)
    · exact iff_of_eq (congrArg (Split _ _) (funext fun τ =>
        congrArg (point n d) (he τ)))
  abs := abs i h r n d
  inflate := inflate i h r n d
  mono := (d.injective_inflate n).comp (cla i h r n d).injective
  inflation x := by
    obtain ⟨z, e, he⟩ := decode_value (ContinuousMonoidHom.id _) (fun _ _ h => h) M x
    exact ⟨(d.tors n).inflateZ1 (d.inflateIso n) ((d.tors n).abZ1 z),
      funext (he <| GalS.proj K S ·), congrArg (d.inflate n) e.symm⟩
  selmer := selmer i h r n d

end Harvest

/-- Geographical atlas has Kummer among its allowed conditions, realizing absolute
Selmer groups via inflation. -/
lemma classicalSelmer_impl (two : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ S)
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K) :
    ClassicalSelmer (nation i h r) (source (geographic i h r)) := by
  refine ⟨Harvest.farm i h r, fun A isav => ?_⟩
  let B := isav.av
  constructor
  · filter_upwards [Selmer.Ready.eventually B ⟨2, Nat.prime_two⟩] with S d
    exact (goodOutside_spec B S).mpr d.good
  · exact fun g p hp n => ⟨Harvest.fruit i h r n
      (A := B) ⟨two, h, hp, (goodOutside_spec B S).mp g⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
