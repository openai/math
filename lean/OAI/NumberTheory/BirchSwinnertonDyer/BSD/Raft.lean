module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1GalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.UnramCohom

/-!
# The exponential-condition lattice locally; descent of the pool
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4
open Common _root_.CategoryTheory CategoryTheory Function

namespace Coeff
open Hodge ZWeight
open Module hiding Finite Injective
open scoped BSD.ModuleTop

variable {V : Coeff} {p q : Nat.Primes} {S : Finset Nat.Primes}
local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]
local notation "L" => MatRep.toCRep (V.atPrime q p)
local notation "W" => MatRep.V (V.atPrime q p)

lemma fg_raft (V : Coeff) (p q : Nat.Primes) : Module.Finite ℤ_[p] (V.raft p q) := by
  have := V.fg_latticeH1 p q
  infer_instance

variable (V p q) in
abbrev page : V.raft p q →ₛₗ[toK] V.sheet p q :=
  (V.raftInc p q).codRestrict _ (fun x => x.prop)

variable (V p q) in
lemma page_invertsP : InvertsP (V.page p q) where
  surj y := by
    obtain ⟨n,x,h⟩ := (V.atPrime q p).zLattice.invertsP_H1.surj y
    have hx : x ∈ V.raft p q := Submodule.mem_comap.mpr
      (h.symm ▸ (V.sheet p q).toAddSubmonoid.nsmul_mem y.prop (p.val ^ n))
    exact ⟨n,⟨x,hx⟩,Subtype.ext h⟩
  ker {x} e := by
    have hi : InvertsP (V.atPrime q p).zInc.H1 := (V.atPrime q p).zLattice.invertsP_H1
    obtain ⟨n,h⟩ := hi.ker (x := x.val) (congrArg Subtype.val e)
    exact ⟨n,Subtype.ext h⟩

variable (V p q) in
lemma span_raftInc : Submodule.span K (Set.range (V.raftInc p q)) = V.sheet p q := by
  rw [show ⇑(V.raftInc p q) = (V.sheet p q).subtype ∘ V.page p q from rfl,
    Set.range_comp, ← Submodule.map_span, (V.page_invertsP p q).span,
    Submodule.map_top,Submodule.range_subtype]

lemma finite_raft_of_ne (V : Coeff) (ne : q ≠ p) : Finite (V.raft p q) := by
  have := V.fg_raft p q
  rw [FGP.finite_iff p, ← (V.page_invertsP p q).finrank, V.sheet_of_ne ne]
  simp

namespace Flow
variable (f : V.Flow)
include f

lemma lattice_h0 (p q : Nat.Primes) :
    Subsingleton (V.atPrime q p).toCRep.invariants :=
  letI := f.h0 p q
  (V.atPrime q p).zLattice.invertsP_invts.injective.subsingleton

end Flow

section

/-! ### At omitted places, precisely the inflated condition -/

open CRep

variable (f : V.Flow) (h : V.Small S p) (hq : q ∉ S) (ne : q ≠ p)

local notation "inflate" => CRep.mapH1 _ (Iso.hom (CRep.frobResIso L (Small.unram h hq)))
local notation "sect" => localFrobSection ℚ_[q]
local notation "dg" => localDegreeMap ℚ_[q]

include h hq ne in
lemma z_degree (z : (L).Z1) (hz : H1.mk z ∈ V.raft p q) (g) :
    z (sect (dg g)) = z g := by
  let ι := (V.atPrime q p).zInc
  change ι.H1 (H1.mk z) ∈ V.sheet p q at hz
  rw [V.sheet_of_ne ne] at hz
  rw [SHom.H1_mk] at hz
  have hn : H1.mk (ι.Z1 z) = 0 := hz
  obtain ⟨x,hx⟩ := (H1.mk_eq_zero_iff _).mp hn
  apply (V.atPrime q p).zLattice.injective
  change ι.Z1 z _ = ι.Z1 z _
  rw [← hx]
  change (W).ρ _ x - x = (W).ρ g x - x
  rw [← (h.unramQ hq).frobRes_degree g]
  rfl

include f in
lemma raft_inflate (a) : inflate a ∈ V.raft p q := by
  have := (seep_disc (f.h0 p q) h hq).1
  let := Fintype.ofFinite (L).frobRes.H1
  change (V.atPrime q p).zInc.H1 (inflate a) ∈ V.sheet p q
  suffices (V.atPrime q p).zInc.H1 (inflate a) = 0 from
    this.symm ▸ (V.sheet p q).zero_mem
  have t : (Fintype.card (L).frobRes.H1 : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply smul_right_injective _ t
  beta_reduce
  rw [smul_zero,Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_nsmul,card_nsmul_eq_zero,map_zero,map_zero]

include h hq in
lemma inflate_eq (z : (L).Z1) (u : ∀ g, z (sect (dg g)) = z g) :
    inflate ((L).restH1 sect (H1.mk z)) = H1.mk z := by
  rw [restH1_mk,mapH1_mk]
  congr 1
  ext g : 1
  exact u g

include f h hq ne

lemma raft_iff_degree (z : (L).Z1) :
    H1.mk z ∈ V.raft p q ↔ ∀ g, z (sect (dg g)) = z g := by
  refine ⟨z_degree h hq ne z, fun u => ?_⟩
  rw [← inflate_eq h hq z u]
  exact raft_inflate f h hq _

lemma disc_raft : Bijective ((L).restH1 sect ∘ (V.raft p q).subtype) := by
  let r := (inflate).codRestrict _ (raft_inflate f h hq)
  refine ⟨LeftInverse.injective (g := r) ?_,RightInverse.surjective (g := r) ?_⟩
  · rintro ⟨a,ha⟩
    obtain ⟨z,rfl⟩ := H1.mk_surjective a
    exact Subtype.ext (inflate_eq h hq z (z_degree h hq ne z ha))
  · intro a
    obtain ⟨z,rfl⟩ := H1.mk_surjective a
    change (L).restH1 sect (inflate (H1.mk z)) = _
    rw [mapH1_mk,restH1_mk]
    congr 1
    ext g : 1
    exact congrArg z (degree_frobSection _ _)

lemma disc_raft_length : (alog p (V.raft p q) : ℤ) = (V.seep p q).valuation := by
  rw [← (seep_disc (f.h0 p q) h hq).2]
  unfold alog
  rw [Nat.card_congr (Equiv.ofBijective _ (disc_raft f h hq ne))]

end

lemma Flow.thaw_insert_impl (f : V.Flow) {ι κ : Type}
    {z : ι → GalAbs ℚ → V.ι → K} {t : κ → V.tangent p}
    (h : V.Small (insert p S) p) (hq : q ∉ S) :
    V.thawIx (insert q S) p z t = V.thawIx S p z t +
      (if q = p then V.crys p else V.seep p q).valuation := by
  rw [thawIx,thawIx]
  by_cases eq : q = p
  · subst q
    rw [Finset.erase_insert hq,Finset.erase_eq_of_notMem hq,
      _root_.ite_eq_left (Finset.mem_insert_self ..),_root_.ite_eq_right hq,_root_.ite_eq_left rfl]
    abel
  have e : p ∈ insert q S ↔ p ∈ S := by rw [Finset.mem_insert,or_iff_right (Ne.symm eq)]
  have u : q ∉ S.erase p := fun k => hq (Finset.mem_of_mem_erase k)
  have k : q ∉ insert p S := by rw [Finset.mem_insert,or_iff_right eq]; exact hq
  simp_rw [e]
  rw [_root_.ite_eq_right eq,Finset.erase_insert_of_ne eq,Finset.sum_insert u,
    disc_raft_length f h k eq]
  abel

section
open CRep

lemma reflect_cocycle {G ι : Type} [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]
    (M : MatRep R G ι) {f : G → M.toCRep}
    (h : M.zInc ∘ f ∈ M.V.cocycles) : f ∈ M.toCRep.cocycles := by
  have ei : Injective M.zInc.hom := M.zLattice.injective
  refine ⟨(M.zInc.cont.isClosedEmbedding ei).isEmbedding.continuous_iff.mpr h.1,
    fun g g' => ei ?_⟩
  rw [map_add,M.zInc.comm]
  exact h.2 g g'

variable (V p q)

lemma reflect_sponge {f : GalAbs ℚ_[q] → L}
    (h : V.rowCast p f ∈ V.sponge p q) : f ∈ (L).cocycles :=
  reflect_cocycle _ (V.sponge_le p q h)

lemma raft_iff_sponge (z : (L).Z1) :
    H1.mk z ∈ V.raft p q ↔ V.rowCast p z ∈ V.sponge p q := by
  rw [raft,Submodule.mem_comap,SHom.H1_mk]
  exact (V.mem_sponge p q ((V.atPrime q p).zInc.Z1 z)).symm

variable (k : ℕ)

local notation "pow" => CRep.modPow L k
local notation "red" => CRep.toModPow L k

lemma lift_spongePow (z : (pow).Z1) :
    (z : _ → _) ∈ V.spongePow p q k ↔
      ∃ w : (L).Z1, H1.mk w ∈ V.raft p q ∧ (red).Z1 w = z := by
  simp_rw [V.raft_iff_sponge]
  constructor
  · rintro ⟨f,hf,e⟩
    exact ⟨⟨f,V.reflect_sponge p q hf⟩,hf,DFunLike.coe_injective e⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,hw,rfl⟩

lemma spongePow_iff (z : (pow).Z1) :
    (z : _ → _) ∈ V.spongePow p q k ↔ H1.mk z ∈ (V.raft p q).map (red).H1 := by
  rw [V.lift_spongePow]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨H1.mk w,hw,Hom.H1_mk _ _⟩
  · rintro ⟨a,ha,e⟩
    obtain ⟨w,rfl⟩ := H1.mk_surjective a
    rw [Hom.H1_mk] at e
    obtain ⟨x,hx⟩ := (H1.mk_eq_mk_iff ..).mp e.symm
    obtain ⟨y,rfl⟩ := (L).toModPow_surjective k x
    refine ⟨(L).coboundary y + w, ?_, ?_⟩
    · rw [map_add,H1.mk_coboundary,zero_add]
      exact ha
    · rw [map_add,Hom.Z1_coboundary,hx,sub_add_cancel]

variable {V p q}

local notation "sect" => localFrobSection ℚ_[q]
local notation "dg" => localDegreeMap ℚ_[q]

lemma spongePow_degree (f : V.Flow) (h : V.Small S p) (hq : q ∉ S) (ne : q ≠ p) (z : (pow).Z1) :
    (z : _ → _) ∈ V.spongePow p q k ↔ ∀ g, z (sect (dg g)) = z g := by
  rw [V.lift_spongePow]
  constructor
  · rintro ⟨w,hw,rfl⟩ g
    exact congrArg (red) (z_degree h hq ne w hw g)
  · intro hz
    obtain ⟨x,hx⟩ := (L).toModPow_surjective k (z (sect ZHat.gen))
    obtain ⟨w,hw⟩ := (L).frobRes.bijective_eval_gen.2 x
    let t := (L).frobRes.toModPow k
    have e : t.Z1 w = (pow).restZ1 sect z :=
      ((L).frobRes.modPow k).injective_Z1_gen ((congrArg t hw).trans hx)
    refine ⟨mapZ1 _ ((L).frobResIso (h.unram hq)).hom w, ?_, ?_⟩
    · rw [← mapH1_mk]
      exact raft_inflate f h hq _
    · ext g : 1
      exact (DFunLike.congr_fun e (dg g)).trans (hz g)

end

end Coeff
end BSD.P4

namespace BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory Function

variable {p : Nat.Primes} {S : Finset Nat.Primes}

local notation "R" => ℤ_[p]
local notation "Γ" => GalAbs ℚ
local notation "ΓS" => GalS ℚ S
local notation "r" => Ref.canon ℚ

variable (M : CRep ℤ_[p] (GalS ℚ S))

abbrev shore (q : Nat.Primes) : CRep ℤ_[p] (GalAbs ℚ_[q]) := M.loc r (.finite (ratPlace q))
abbrev landAt (q : Nat.Primes) : M.H1 →ₗ[R] (M.shore q).H1 :=
  M.locH1 r (.finite (ratPlace q))

/-- Local conditions. -/
abbrev Plan :=
  ∀ q : Nat.Primes, Submodule R (M.shore q).H1

namespace Plan
variable {M}
variable (T : M.Plan)

def pow [IsModuleTopology ℤ_[p] M] (a : ℕ) : (M.modPow a).Plan :=
  fun q => (T q).map ((M.shore q).toModPow a).H1

def keeps : Submodule R M.H1 :=
  ⨅ q : S, (T q).comap (M.landAt q)

lemma mem_keeps (x) : x ∈ T.keeps ↔ ∀ q ∈ S, M.landAt q x ∈ T q := by
  simp only [keeps,Submodule.mem_iInf,Submodule.mem_comap,Subtype.forall]

def stays : Submodule R M.Pr :=
  T.keeps.comap (H1.mk.comp M.toZ)

def Dark : Prop :=
  ∀ q ∉ S, ∀ z : (M.shore q).Z1,
    H1.mk z ∈ T q ↔ ∀ g, z (localFrobSection _ (localDegreeMap _ g)) = z g

def hoist : T.stays →ₗ[R] (Γ → M) where
  toFun z := z.val.val ∘ GalS.proj ℚ S
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma hoist_injective : Injective T.hoist := by
  intro z z' e
  exact Subtype.ext (Subtype.ext ((GalRam.proj_surjective _ _).injective_comp_right e))

def Hushed (z : M.absGal.Z1) : Prop :=
  ∀ q, H1.mk (M.absGal.restZ1 (ratPlace q).loc z) ∈ T q

variable {T}
lemma Dark.hushed (h : Dark T) (z : M.Z1) :
    T.Hushed (M.restZ1 (GalS.proj ..) z) ↔ H1.mk z ∈ T.keeps := by
  rw [mem_keeps]
  refine ⟨fun g q _ => g q, fun g q => ?_⟩
  by_cases k : q ∈ S
  · exact g q k
  apply (h q k _).mpr
  intro σ
  exact congrArg z (GalRam.unramLoc_degree r (ratPlace q) k σ)

variable [T2Space M]

lemma Dark.descend (h : Dark T) (z : M.absGal.Z1) (hz : T.Hushed z) :
    ∃ y, M.restZ1 (GalS.proj ..) y = z := by
  have ht : GalRam.subgroup ℚ S ≤ z.ker := by
    apply GalRam.subgroup_le z.isClosed_ker
    intro v hv γ hγ
    refine (z.mem_ker _).mpr ⟨unram_inflate M (Iso.refl _) v hv hγ, ?_⟩
    obtain ⟨σ,hσ,rfl⟩ := hγ
    let w : (M.shore v.p).Z1 := M.absGal.restZ1 v.loc z
    change w σ = 0
    erw [← (h v.p hv w).mp (hz _), localDegreeMap_eq_one_iff.mpr hσ,map_one,w.one]
  apply ((M.mem_range_restZ1 _ (GalRam.isQuotientMap_proj ..) z)).mpr
  intro γ hγ
  exact ((z.mem_ker _).mp (ht (by rw [← GalRam.proj_ker]; exact hγ))).2

lemma Dark.hoist_iff (h : Dark T) (z : Γ → M) :
    z ∈ T.hoist.range ↔ ∃ hz : z ∈ M.absGal.PrAbs, T.Hushed ⟨z,hz.1⟩ := by
  constructor
  · rintro ⟨x,rfl⟩
    let y := M.restZ1 (GalS.proj ..) (M.toZ x.val)
    exact ⟨⟨y.prop,x.val.prop.2⟩,(h.hushed _).mpr x.prop⟩
  · rintro ⟨hz,k⟩
    obtain ⟨y,hy⟩ := h.descend _ k
    refine ⟨⟨⟨y,y.prop,(DFunLike.congr_fun hy qbarConj).trans hz.2⟩,?_⟩,
      congrArg DFunLike.coe hy⟩
    exact (h.hushed y).mp (by rwa [hy])

end Plan
end BSD.Common.CRep

namespace BSD.P4
open Common Function

namespace Coeff
open Hodge ZWeight
open Module hiding Finite Injective
open scoped BSD.ModuleTop

variable {V : Coeff} {p q : Nat.Primes} {S : Finset Nat.Primes}
local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]
local notation "L" => MatRep.toCRep (V.atPrime q p)
local notation "W" => MatRep.V (V.atPrime q p)

open CRep
local notation "Γ" => GalAbs ℚ

variable (V p)

abbrev bay {S : Finset Nat.Primes} {p : Nat.Primes} (h : V.Small S p) :
    (V.repS h).Plan :=
  V.raft p

lemma pr_abs_iff (z : Γ → V.ι → R) :
    z ∈ (V.rep p).PrAbs ↔ V.rowCast p z ∈ V.sDrops p := by
  let M := V.matRep p
  constructor
  · intro h
    exact ⟨(M.zInc.Z1 ⟨z,h.1⟩).prop,(congrArg M.zInc.hom h.2).trans (map_zero _)⟩
  · intro h
    exact ⟨reflect_cocycle M h.1,M.zLattice.injective (h.2.trans (map_zero _).symm)⟩

lemma boat_inj : Injective (V.boatInc p) := by
  intro x y e
  exact Subtype.ext (funext fun g => (V.matRep p).zLattice.injective (congrFun e g))

abbrev toPool : V.boat p →ₛₗ[toK] V.pool p :=
  (V.boatInc p).codRestrict _ (fun z => z.prop)

lemma pool_invertsP : InvertsP (V.toPool p) where
  surj z := by
    obtain ⟨n,y,e⟩ := (V.matRep p).zLattice.invertsP_Z1.surj ⟨z,z.prop.1.1⟩
    have h : V.rowCast p y = p.val ^ n • z.val := congrArg DFunLike.coe e
    exact ⟨n,⟨y,Submodule.mem_comap.mpr (by
      rw [h]
      exact (V.pool p).toAddSubmonoid.nsmul_mem z.prop _)⟩,Subtype.ext h⟩
  ker {x} h := by
    obtain rfl : x = 0 := V.boat_inj p ((congrArg Subtype.val h).trans (map_zero _).symm)
    exact ⟨0,by rw [smul_zero]⟩

lemma span_boatInc : Submodule.span K (Set.range (V.boatInc p)) = V.pool p := by
  rw [show ⇑(V.boatInc p) = (V.pool p).subtype ∘ V.toPool p from rfl,
    Set.range_comp, ← Submodule.map_span,(V.pool_invertsP p).span,
    Submodule.map_top,Submodule.range_subtype]

variable {V p}

namespace Flow
variable (f : V.Flow) (hp : p ∈ S) (h : V.Small S p)

local notation "T" => bay V h

include f hp

lemma dark : (T).Dark :=
  fun _ hq => raft_iff_degree f h hq (by rintro rfl; exact hq hp)

lemma dark_pow (k : ℕ) : ((T).pow k).Dark :=
  fun q hq z => (V.spongePow_iff p q k z).symm.trans
    (spongePow_degree k f h hq (by rintro rfl; exact hq hp) z)

lemma hoist_bay : (T).hoist.range = V.boat p := by
  refine Submodule.ext (fun z => ((f.dark hp h).hoist_iff z).trans ?_)
  rw [boat,Submodule.mem_comap,V.mem_pool,← V.pr_abs_iff,V.mem_dwells]
  rw [← exists_prop]
  exact exists_congr (fun hz => forall_congr' fun q => V.raft_iff_sponge p q _)

lemma hoist_pow (k : ℕ) : ((T).pow k).hoist.range = V.trip p k := by
  refine Submodule.ext (fun z => ((f.dark_pow hp h k).hoist_iff z).trans ?_)
  rw [V.mem_trip]

  rw [← exists_prop]
  exact exists_congr (fun hz => forall_congr' fun q => (V.spongePow_iff p q k _).symm)

def ferry (f : V.Flow) (hp : p ∈ S) (h : V.Small S p) :
    (V.bay h).stays ≃ₗ[R] V.boat p :=
  (LinearEquiv.ofInjective _ (V.bay h).hoist_injective).trans
    (LinearEquiv.ofEq _ _ (f.hoist_bay hp h))

def ferry_pow (f : V.Flow) (hp : p ∈ S) (h : V.Small S p) (k : ℕ) :
    ((V.bay h).pow k).stays ≃ₗ[R] V.trip p k :=
  (LinearEquiv.ofInjective _ ((V.bay h).pow k).hoist_injective).trans
    (LinearEquiv.ofEq _ _ (f.hoist_pow hp h k))

lemma ferry_apply (z : (T).stays) :
    V.boatInc p (f.ferry hp h z) = V.prLift h z.val :=
  rfl

lemma stays_rank : finrank R (T).stays = finrank K (V.pool p) :=
  (f.ferry hp h).finrank_eq.trans (V.pool_invertsP p).finrank.symm

omit hp
include h

lemma fg_boat : Module.Finite R (V.boat p) := by
  have h' := h.mono (Finset.subset_insert p S)
  have := ((V.repS h').prRank (Finset.mem_insert_self ..)).pr
  have : Module.Finite R (V.bay h').stays := by infer_instance
  exact Module.Finite.equiv (f.ferry (Finset.mem_insert_self ..) h')

lemma fg_pool : Module.Finite K (V.pool p) :=
  letI := f.fg_boat h
  (V.pool_invertsP p).finite

lemma based_boat_iff {ι : Type} [Finite ι] {z : ι → Γ → V.ι → K}
    (card : Nat.card ι = finrank K (V.tangent p)) :
    Based p (V.boatInc p) z ↔ V.Frost p ∧ (∀ i, z i ∈ V.pool p) ∧ LinearIndependent K z := by
  rw [← V.span_boatInc]
  unfold Frost
  rw [(V.pool_invertsP p).finrank, ← card]
  exact ⟨fun ⟨_,c,I,m⟩ => ⟨c.symm,m,I⟩,fun ⟨c,m,I⟩ => ⟨f.fg_boat h,c.symm,I,m⟩⟩

end Flow
end Coeff
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
