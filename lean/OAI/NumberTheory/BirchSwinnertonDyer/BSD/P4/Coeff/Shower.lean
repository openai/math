module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Viscosity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKTate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Sill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Mag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1GalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiLocal

/-!
# Local lengths in the rigid case
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
open Common
open Function

open Module hiding Finite
open scoped BSD.ModuleTop

variable {V : Coeff} {S : Finset Nat.Primes} {p q : Nat.Primes}
local notation "Γ" => GalAbs ℚ
local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "W(" q ")" => MatRep.V (V.atPrime q p)
local notation "M(" q ")" => MatRep.toCRep (V.atPrime q p)

lemma rigid_iff :
    V.Rigid p ↔ (∀ q, Subsingleton W(q).invariants) ∧
      (∀ q, Subsingleton (W(q).tateDual p).invariants) := by
  have e (q) : Subsingleton (W(q).H 2) ↔ Subsingleton (W(q).tateDual p).invariants := by
    have := W(q).finite_H_Qp 2
    rw [← finrank_zero_iff («R» := K), W(q).finrank_H_two_Qp, finrank_zero_iff]
  exact ⟨fun h => ⟨h.h0, fun q => (e q).mp (h.h2 q)⟩,
    fun h => ⟨h.1, fun q => (e q).mpr (h.2 q)⟩⟩

lemma fg_latticeH1 (V : Coeff) (p q : Nat.Primes) : Module.Finite ℤ_[p] (V.atPrime q p).toCRep.H1 :=
  letI := (V.atPrime q p).toCRep.fg_H_nonarch 1
  Module.Finite.equiv (V.atPrime q p).toCRep.h1Equiv

namespace Rigid
variable (g : V.Rigid p)
include g

lemma local_rank (q) :
    finrank K W(q).H1 = if q = p then Nat.card V.ι else 0 := by
  have := g.h0 q
  have := (rigid_iff.mp g).2 q
  rw [W(q).euler_Qp' q, finrank_zero_of_subsingleton,
    finrank_zero_of_subsingleton, zero_add, zero_add, finrank_self]
  split <;> simp [show finrank K W(q) = _ from Module.finrank_fintype_fun_eq_card _,
    Nat.card_eq_fintype_card]

lemma away (ne : q ≠ p) : Subsingleton W(q).H1 := by
  have := W(q).finite_H1_Qp
  rw [← finrank_zero_iff («R» := K), g.local_rank, _root_.ite_eq_right ne]

lemma invts (q) : Subsingleton M(q).invariants := by
  have := g.h0 q
  exact (V.atPrime q p).zLattice.invertsP_invts.injective.subsingleton

lemma finite_away (ne : q ≠ p) : Finite M(q).H1 := by
  have := V.fg_latticeH1 p q
  rw [FGP.finite_iff p, ← (V.atPrime q p).zLattice.invertsP_H1.finrank, g.local_rank, _root_.ite_eq_right ne]

lemma finite_two (q) : Finite (M(q).H 2) := by
  have := M(q).fg_H_nonarch 2
  have := g.h2 q
  rw [FGP.finite_iff p, ← ((V.atPrime q p).zLattice.invertsP_H _).finrank, finrank_zero_of_subsingleton]

end Rigid

lemma Small.unram (h : V.Small S p) (hq : q ∉ S) : M(q).UnramifiedLocal :=
  (V.repS h).unramified_loc (.canon ℚ) (ratPlace q) hq

lemma Small.unramQ (h : V.Small S p) (hq : q ∉ S) : W(q).UnramifiedLocal := by
  intro g hg
  rw [MonoidHom.mem_ker]
  let L := (V.atPrime q p).zLattice
  apply L.invertsP.ext
  intro x
  have e : L.T.ρ g = 1 := h.unram hq hg
  rw [← L.inc.comm, e]
  rfl

section
variable (h0 : Subsingleton (V.atPrime q p).V.invariants)
include h0

lemma seep_bijective (u : W(q).UnramifiedLocal) :
    Bijective (1 - W(q).ρ (localFrob ℚ_[q])⁻¹ : Module.End K W(q)) := by
  refine (fun h => ⟨h, LinearMap.surjective_of_injective h⟩) ((injective_iff_map_eq_zero _).mpr ?_)
  intro x hx
  have t : W(q).frobRes.ρ ZHat.gen x = x := by
    change W(q).ρ (localFrobSection _ ZHat.gen) x = x
    rw [localFrobSection_gen]
    nth_rw 1 [show x = _ from sub_eq_zero.mp hx]
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  suffices m : x ∈ W(q).invariants from congrArg Subtype.val (h0.allEq ⟨x, m⟩ 0)
  intro σ
  rw [← u.frobRes_degree]
  refine ZHat.denseRange_pow_gen.induction_on (localDegreeMap ℚ_[q] σ) ?_ ?_
  · exact isClosed_eq (CRep.continuous_ρ (X := W(q).frobRes) continuous_id continuous_const) continuous_const
  · intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, map_mul, Module.End.mul_apply, t, ih]

lemma seep_disc (h : V.Small S p) (hq : q ∉ S) :
    Finite M(q).frobRes.H1 ∧ (alog p M(q).frobRes.H1 : ℤ) = (V.seep p q).valuation := by
  rw [seep_det]
  let L := (V.atPrime q p).zLattice
  refine M(q).frobRes.disc_length L.invertsP _ ?_ (seep_bijective h0 (h.unramQ hq))
  intro x
  change L.inc.hom (L.T.ρ (localFrobSection _ ZHat.gen⁻¹) _) = _
  rw [map_inv, localFrobSection_gen, L.inc.comm]

lemma seep_ne (h : V.Small S p) (hq : q ∉ S) : V.seep p q ≠ 0 := by
  rw [seep_det]
  exact (((Module.End.isUnit_iff _).mpr (seep_bijective h0 (h.unramQ hq))).map LinearMap.det).ne_zero

lemma unram_amplitude (h : V.Small S p) (hq : q ∉ S) (i : ℤ) (hi : i ≠ 1) :
    Subsingleton (M(q).frobRes.H i) := by
  rcases lt_or_gt_of_ne hi with l | l
  · rcases (show i ≤ 0 by omega).eq_or_lt with rfl | n
    · have : Subsingleton M(q).frobRes.invariants := by
        rw [(h.unram hq).invariants]
        exact (V.atPrime q p).zLattice.invertsP_invts.injective.subsingleton
      exact M(q).frobRes.h0Equiv.injective.subsingleton
    · exact M(q).frobRes.subsingleton_H_neg _ n
  · exact M(q).frobRes.subsingleton_H_disc i l

end

/-! ### Descent of integral cocycles -/

variable (V)

abbrev liftPr (h : V.Small S p) :
    (V.repS h).Pr →ₗ[R] (V.rep p).PrAbs :=
  let M := V.repS h
  { toFun z := ⟨M.restZ1 (GalS.proj ℚ S) (M.toZ z), (M.restZ1 (GalS.proj ℚ S) (M.toZ z)).prop, z.prop.2⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

variable {V}

lemma Rigid.descend (g : V.Rigid p) (hp : p ∈ S) (h : V.Small S p) :
    Surjective ((V.repS h).restZ1 (GalS.proj ℚ S)) := by
  intro z
  have ht : GalRam.subgroup ℚ S ≤ z.ker := by
    apply GalRam.subgroup_le z.isClosed_ker
    intro v hv γ hγ
    refine (z.mem_ker γ).mpr ⟨h v hv hγ, ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := hγ
    let q := v.p
    have := g.finite_away (q := v.p) (fun e => hv (e.symm ▸ hp))
    let w : M(q).Z1 := (V.rep p).restZ1 v.loc z
    change w σ = 0
    erw [← (h.unram hv).z_degree, localDegreeMap_eq_one_iff.mpr hσ, map_one, w.one]
  apply ((V.repS h).mem_range_restZ1 _ (GalRam.isQuotientMap_proj ..) z).mpr
  intro γ hγ
  exact ((z.mem_ker _).mp (ht (by rw [← GalRam.proj_ker]; exact hγ))).2

local notation "toK" => algebraMap ℤ_[p] ℚ_[p]

variable (V)

lemma mem_sDrops (h : V.Small S p) (x : (V.repS h).Pr) :
    V.prLift h x ∈ V.sDrops p := by
  let z : (V.rep p).Z1 := ⟨_, (V.liftPr h x).prop.1⟩
  exact ⟨((V.matRep p).zInc.Z1 z).prop,
    (congrArg (V.matRep p).zInc.hom (V.liftPr h x).prop.2).trans (map_zero _)⟩

abbrev spout (h : V.Small S p) : (V.repS h).Pr →ₛₗ[toK] V.sDrops p :=
  (V.prLift h).codRestrict _ (V.mem_sDrops h)

lemma prLift_injective (h : V.Small S p) : Injective (V.prLift h) := by
  intro x y he
  refine Subtype.ext (funext fun σ => ?_)
  obtain ⟨γ, rfl⟩ := GalRam.proj_surjective _ _ σ
  exact (V.matRep p).zLattice.injective (congrFun he γ)

lemma repS_rank (h : V.Small S p) :
    finrank R (V.repS h) = Nat.card V.ι :=
  (Module.finrank_fintype_fun_eq_card _).trans Nat.card_eq_fintype_card.symm

namespace Rigid

variable {V}
variable (g : V.Rigid p) (hp : p ∈ S)
include g hp

lemma spouts (h : V.Small S p) : InvertsP (V.spout h) where
  surj z := by
    let z' : (V.matRep p).V.Z1 := ⟨_, z.prop.1⟩
    obtain ⟨n, y, hy⟩ := (V.matRep p).zLattice.invertsP_Z1.surj z'
    obtain ⟨x, rfl⟩ := g.descend hp h y
    have hx := DFunLike.congr_fun hy qbarConj
    refine ⟨n, ⟨x, x.prop, ?_⟩, Subtype.ext (congrArg DFunLike.coe hy)⟩
    apply (V.matRep p).zLattice.injective
    exact hx.trans ((congrArg ((p.val ^ n) • ·) z.prop.2).trans (by rw [smul_zero]; exact (map_zero _).symm))
  ker {x} h0 := by
    have : x = 0 :=
      V.prLift_injective h ((congrArg Subtype.val h0).trans (map_zero _).symm)
    exact ⟨0, by rw [this, smul_zero]⟩

lemma full_impl (h : V.Small S p) : V.Full p ↔ (V.repS h).PrOK := by
  rw [Full, CRep.PrOK, V.repS_rank h, (g.spouts hp h).finrank]

lemma span_prLift (h : V.Small S p) :
    Submodule.span K (Set.range (V.prLift h)) = V.sDrops p := by
  rw [show ⇑(V.prLift h) = (V.sDrops p).subtype ∘ V.spout h from rfl, Set.range_comp,
    ← Submodule.map_span, (g.spouts hp h).span, Submodule.map_top, Submodule.range_subtype]

lemma based_impl {ι : Type} {z : ι → Γ → V.ι → K}
    (h : V.Small S p) (hf : V.Full p) (card : Nat.card ι = Nat.card V.ι)
    (hz : ∀ i, z i ∈ V.sDrops p) (hi : LinearIndependent K z) :
    ZWeight.Based p (V.prLift h) z :=
  ⟨((V.repS h).prRank hp).pr, by rw [card, ← (g.spouts hp h).finrank, hf], hi,
   by rw [g.span_prLift hp h]; exact hz⟩

end Rigid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
