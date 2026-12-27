module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Unramified
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal

/-!
# Selmer groups and orthogonality via Poitou–Tate

## Kummer away from S (general moduli)
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common
open _root_.CategoryTheory CategoryTheory

open CRep Filter Function

namespace CTGlobal
variable {K : Type} [Field K] [NumberField K] [Places K]
variable {A : AV K} {S : Finset Nat.Primes} {n : ℕ}

/-- Work at sufficiently large S throughout the global pairing calculation. -/
structure Large (A : AV K) (n : ℕ) (S : Finset Nat.Primes) : Prop where
  supp : SupportedOn S n
  good : ∀ v : FPlace K, v.p ∉ S → A.GoodAt v
  nonempty : S.Nonempty

namespace Large

lemma eventually (A : AV K) (n : ℕ) [NeZero n] : ∀ᶠ S in atTop, Large A n S := by
  have b : {v | ¬ A.GoodAt v}.Finite := A.eventually_goodAt
  filter_upwards [eventually_ge_atTop (b.image FPlace.p).toFinset,
    eventually_supportedOn (NeZero.ne n), eventually_ge_atTop ({⟨2, Nat.prime_two⟩} : Finset Nat.Primes)] with S g h i
  exact ⟨h, fun v hv => by_contra fun h => hv (g ((Set.Finite.mem_toFinset _).mpr ⟨v, h, rfl⟩)),
    ⟨2, Nat.prime_two⟩, i (Finset.mem_singleton_self _)⟩

variable (a : Large A n S)
include a

lemma sq : Large A (n*n) S := ⟨a.supp.mul a.supp, a.good, a.nonempty⟩

section Away
variable (v : FPlace K) (hv : v.p ∉ S)
include hv
local notation "w" => Place.finite v
local notation "C" => A.bc (algebraMap K v.Completion)
local notation "i" => Place.prolong w
local notation "Iner" => localInertia v.Completion

lemma lang : (C).Lang n := by
  refine AV.Good.lang (a.good v hv) ?_
  have := v.charP_localRes
  rw [Ne, CharP.cast_eq_zero_iff _ v.p.val]
  exact fun e => hv (a.supp v.p e)

variable [NeZero n]

lemma outside (c : ((A.torsGal n).res (GalAbs.restrict i)).H1) :
    c ∈ (A.kummerModLoc n i).range ↔ Iner ≤ c.ker := by
  rw [← (a.lang v hv).loc A.toGS i]
  constructor
  · rintro ⟨b,rfl⟩
    have hb : b ∈ (C).bounded := by
      rw [GS.bounded_eq_top_of_isAV]; trivial
    exact ⟨⟨b,hb⟩, rfl⟩
  · rintro ⟨b,rfl⟩
    exact ⟨_,rfl⟩

end Away

lemma unramOutside [NeZero n] : (A.torsGal n).UnramOutside S := by
  rintro v hv _ ⟨g, hg, rfl⟩
  have h := (a.outside v hv 0).mp (zero_mem _) hg
  exact ((H1.mem_ker ..).mp h).choose

variable [NeZero n]

/-- n-torsion module over GalS. -/
abbrev rep : CRep ℤ (GalS K S) := (A.torsGal n).descend a.unramOutside

lemma adm : Admissible S a.rep :=
  have h : KilledBy n a.rep := fun x => Subtype.ext x.property
  h.admissible a.supp

/-- Obstruction: pass to geometric points. -/
def obs : a.rep.H1 →+ A.galPts.H1 :=
  (mapH1 (GalRam.proj K S) (A.galPts.ctorsIncl n)).toAddMonoidHom

lemma killed (x : a.rep.H1) : n • a.obs x = 0 :=
  (A.kummerMod_ctors_exact n _).mpr ⟨a.rep.restH1 (GalRam.proj K S) x, by cases x; rfl⟩

local notation "r" => Ref.canon K

/-- Local Kummer condition. -/
abbrev L (v : Place K) : AddSubgroup ((a.rep.loc r v).H1) :=
  (A.kummerModLoc n v.prolong).range

omit a in
lemma loc_obs_abs (x : (A.torsGal n).H1) (v : Place K) :
    A.galLocH1 v ((A.galPts.ctorsIncl n).H1 x) = 0 ↔
      (A.torsGal n).restH1 (GalAbs.restrict v.prolong) x ∈ (A.kummerModLoc n v.prolong).range := by
  rw [Biext.mem_loc]
  exact (by cases x; rfl : _ ↔ _).trans (GS.kummerMod_exact _ n _)

lemma loc_obs (x : a.rep.H1) (v : Place K) :
    A.galLocH1 v (a.obs x) = 0 ↔ a.rep.locH1 r v x ∈ a.L v := by
  cases x with | mk z =>
  exact loc_obs_abs (a.rep.restH1 (GalRam.proj K S) (H1.mk z)) v

lemma rest_range (x : (A.torsGal n).H1)
    (hx : ∀ v, v ∉ Splaces K S → A.galLocH1 v ((A.galPts.ctorsIncl n).H1 x) = 0) :
    ∃ y, a.rep.restH1 (GalRam.proj K S) y = x := by
  have hc := (a.rep.mem_range_inflateH1 (Iso.refl (A.torsGal n)) x).mpr
    (fun v hv => (inertia_le_ker_iff r v x).mpr ((a.outside v hv _).mp
      ((loc_obs_abs ..).mp (hx _ hv))))
  obtain ⟨y, rfl⟩ := hc
  exact ⟨y, by cases y;rfl⟩

lemma mem_range (c : A.galPts.H1) :
    c ∈ a.obs.range ↔ n • c = 0 ∧ ∀ v, v ∉ Splaces K S → A.galLocH1 v c = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨a.killed x, ?_⟩
    rintro (v|v) hv
    · exact (a.loc_obs ..).mpr ((a.outside v hv _).mpr (a.rep.unram_locH1 r x v hv))
    · exact (hv trivial).elim
  · rintro ⟨hc, hc'⟩
    obtain ⟨x, rfl⟩ := (A.kummerMod_ctors_exact n c).mp hc
    obtain ⟨y, rfl⟩ := a.rest_range x hc'
    exact ⟨y, by cases y;rfl⟩

lemma lift (c : A.Sha) (hc : n • c = 0) : ∃ z : a.rep.Z1, a.obs (H1.mk z) = c := by
  obtain ⟨x, hx⟩ := (a.mem_range c).mpr
    ⟨congrArg Subtype.val hc, fun _ _ => A.galLocH1_sha _ _⟩
  cases x; exact ⟨_, hx⟩

lemma sha (x : a.rep.H1) :
    a.obs x ∈ A.sha ↔ ∀ v : SPlace K S, a.rep.locH1 r v x ∈ a.L v := by
  rw [A.mem_sha_iff]
  simp only [← a.loc_obs]
  refine ⟨fun h _ => h _, fun h v => ?_⟩
  by_cases hv : v ∈ Splaces K S
  · exact h ⟨_, hv⟩
  · exact ((a.mem_range _).mp ⟨_, rfl⟩).2 v hv

lemma loc_zero (hb : ∀ x : A.Sha, n • x = 0 → x = 0) (v : Place K)
    (c : (a.rep.loc r v).H1) :
    (∃ x, a.obs x ∈ A.sha ∧ a.rep.locH1 r v x = c) ↔
      ∃ y, A.kummerModLoc n v.prolong (A.locPoints v.Completion y) = c := by
  simp only [← A.kummerMod_rest]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 := hb ⟨_, hx⟩ (Subtype.ext (a.killed x))
    obtain ⟨y, hy⟩ := (A.kummerMod_exact n (a.rep.restH1 (GalRam.proj K S) x)).mp
      (by cases x; exact congrArg Subtype.val hx0)
    exact ⟨y, by rw [hy]; cases x; rfl⟩
  · rintro ⟨y, rfl⟩
    have h := (A.kummerMod_exact n (A.kummerMod n y)).mpr ⟨_, rfl⟩
    obtain ⟨x, hx⟩ := a.rest_range (A.kummerMod n y) (fun _ _ => by rw [h, map_zero])
    rw [← hx] at h ⊢
    have e : a.obs x = 0 := by cases x; exact h
    exact ⟨x, by rw [e]; exact zero_mem _, by cases x;rfl⟩

end BSD.Common.CTGlobal.Large

/-!
## Global annihilators and one-place relaxation
-/

namespace BSD.Common
open _root_.CategoryTheory CategoryTheory

open CRep FinitePair AddSubgroup

namespace CTGlobal.Large
variable {K : Type} [Field K] [NumberField K] [Places K]
variable {A B : AV K} {S : Finset Nat.Primes} {n : ℕ} [NeZero n]
variable (a : Large A n S) (b : Large B n S)

local notation "r" => Ref.canon K

section Terms

/-- Component of local H¹ tuple. -/
def view (v : SPlace K S) : b.rep.localH r 1 →+ (b.rep.loc r v).H1 :=
  (b.rep.loc r v).h1Equiv.toLinearMap.toAddMonoidHom.comp
    (b.rep.localProj r v 1).hom.toAddMonoidHom

lemma view_loc (v : SPlace K S) (y : b.rep.H 1) :
    b.view v (b.rep.locH r 1 y) = b.rep.locH1 r v (b.rep.h1Equiv y) := by
  change (b.rep.loc r v).h1Equiv (b.rep.localHEquiv _ _ _ v) = _
  rw [localHEquiv_locH]
  exact b.rep.h1Equiv_rest _ _

/-- Kummer everywhere and support in t. -/
def tuples (t : Set (SPlace K S)) : AddSubgroup (b.rep.localH r 1) :=
  ⨅ v : SPlace K S, (b.L v).comap (b.view v) ⊓ ⨅ (_ : v ∉ t), (b.view v).ker

lemma mem_tuples (t : Set (SPlace K S)) (y : b.rep.localH r 1) :
    y ∈ b.tuples t ↔ ∀ v : SPlace K S, b.view v y ∈ b.L v ∧ (v ∉ t → b.view v y = 0) := by
  simp only [tuples, mem_iInf, mem_inf, mem_comap, AddMonoidHom.mem_ker]

lemma mem_all (y : b.rep.localH r 1) :
    y ∈ b.tuples Set.univ ↔ ∀ v : SPlace K S, b.view v y ∈ b.L v := by simp [mem_tuples]

/-- Inclusion on one component. -/
def atOne (v : SPlace K S) (x : (b.rep.loc r v).H1) : b.rep.localH r 1 :=
  b.rep.localIncl r v 1 ((b.rep.loc r v).h1Equiv.symm x)

lemma view_same (v : SPlace K S) (x) : b.view v (b.atOne v x) = x :=
  (congrArg _ (ConcreteCategory.congr_hom (b.rep.localIncl_proj r v 1) _)).trans
    ((b.rep.loc r v).h1Equiv.apply_symm_apply x)

lemma atOne_mem {t : Set (SPlace K S)} {v : SPlace K S} (hv : v ∈ t) {x} (hx : x ∈ b.L v) :
    b.atOne v x ∈ b.tuples t := by
  rw [mem_tuples]
  intro w
  by_cases h : v = w
  · subst w
    rw [view_same]
    exact ⟨hx, fun h => (h hv).elim⟩
  · have : b.view w (b.atOne v x) = 0 :=
      (congrArg _ (ConcreteCategory.congr_hom (b.rep.localIncl_proj_ne r h 1) _)).trans
        (map_zero (b.rep.loc r w).h1Equiv)
    simp [this]

/-- Image in compact cohomology. -/
def group (t : Set (SPlace K S)) : AddSubgroup (b.rep.Hc r 2) :=
  (b.tuples t).map (b.rep.toCompact r 1).hom.toAddMonoidHom

end Terms

/-- Pairing with coefficients over GalS. -/
def pairing (P : Biext A.toGS B.toGS) : Pair a.rep b.rep (muS K n a.supp) where
  map := (P.torsPair n).map
  comm g := by
    obtain ⟨σ, rfl⟩ := GalRam.proj_surjective K S g
    exact (P.torsPair n).comm σ
  cont := (P.torsPair n).cont

lemma cycl : (muS K n a.supp).absGal.IsCycl n := muRep.cycl n

variable {P : Biext A.toGS B.toGS} (h : P.IsDuality)

section Pairing
include h

lemma good_pt : Good ((a.pairing b P).cupC r) :=
  let c := a.cycl.cyclic_Hc_three a.supp r
  ⟨a.rep.finite_H1_global a.adm, b.rep.finite_Hc r b.adm _, ⟨_, c.injective_embed⟩,
    (a.pairing b P).nondegenerate_cupC a.cycl a.supp (h.torsPair_nd n) r⟩

lemma loc_ann_aux (v : Place K) (x : (a.rep.loc r v).H1) :
    x ∈ a.L v ↔ ∀ y ∈ b.L v, ((a.pairing b P).loc r v).cup x y = 0 :=
  h.loc_left v x

omit h in
lemma one_iff (w : SPlace K S) (x : a.rep.H1) (y) :
    (a.pairing b P).cupC r x (b.rep.toCompact r 1 (b.atOne w y)) = 0 ↔
      ((a.pairing b P).loc r w).cup (a.rep.locH1 r w x) y = 0 := by
  change (a.pairing b P).cupC r x (b.rep.toCompactAt r w 1 ((b.rep.loc r w).h1Equiv.symm y)) = 0 ↔ _
  rw [Pair.cupC_toCompactAt]
  exact neg_eq_zero.trans (map_eq_zero_iff _ (a.cycl.injective_toCompactAt a.supp r w))

lemma loc_ann (x : a.rep.H1) (v : SPlace K S) :
    a.rep.locH1 r v x ∈ a.L v ↔ ∀ y ∈ b.L v,
      (a.pairing b P).cupC r x (b.rep.toCompact r 1 (b.atOne v y)) = 0 := by
  simp only [one_iff]
  exact a.loc_ann_aux b h v _

lemma ann_pt (t : Set (SPlace K S)) (x : a.rep.H1) :
    x ∈ ann ((a.pairing b P).cupC r) (b.group t) ↔
      ∀ v ∈ t, a.rep.locH1 r v x ∈ a.L v := by
  simp only [mem_ann, a.loc_ann b h]
  constructor
  · exact fun hx v hv y hy => hx _ ⟨_, b.atOne_mem hv hy, rfl⟩
  · rintro hx _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, b.mem_tuples] at hy
    change (a.pairing b P).cupC r x (b.rep.toCompact r 1 y) = 0
    let := Fintype.ofFinite (SPlace K S)
    rw [← b.rep.sum_localIncl _ _ y, map_sum]
    erw [map_sum ((a.pairing b P).cupC r x)]
    refine Finset.sum_eq_zero fun v _ => ?_
    have : (b.rep.loc r v).h1Equiv.symm (b.view v y) =
        b.rep.localProj r v 1 y :=
      (b.rep.loc r v).h1Equiv.symm_apply_apply _
    rw [← this]
    by_cases hv : v ∈ t
    · exact hx v hv _ (hy v).1
    · rw [(hy v).2 hv, map_zero, map_zero, map_zero]
      exact map_zero ((a.pairing b P).cupC r x)

lemma ann_all :
    ann ((a.pairing b P).cupC r) (b.group Set.univ) = A.sha.comap a.obs := by
  ext
  rw [a.ann_pt b h, mem_comap, a.sha]
  simp

lemma in_group (z : b.rep.Hc r 2)
    (hz : ∀ x, a.obs x ∈ A.sha → (a.pairing b P).cupC r x z = 0) :
    z ∈ b.group Set.univ := by
  rw [← (a.good_pt b h).bidual (b.group Set.univ), a.ann_all b h]
  exact hz

end Pairing

section Relax
variable (w : SPlace K S)

lemma mem_missing (y : b.rep.localH r 1) :
    y ∈ b.tuples {v | v ≠ w} ↔ y ∈ b.tuples Set.univ ∧ b.view w y = 0 := by
  simp [mem_tuples, forall_and]

lemma mem_missing_pull (y) (hy : y ∈ b.tuples Set.univ) :
    b.rep.toCompact r 1 y ∈ b.group {v | v ≠ w} ↔
      ∃ x, b.obs x ∈ B.sha ∧ b.rep.locH1 r w x = b.view w y := by
  have claim (x) : b.obs (b.rep.h1Equiv x) ∈ B.sha ↔
      b.rep.locH r 1 x ∈ b.tuples Set.univ := by
    rw [b.sha, b.mem_all]
    simp only [b.view_loc]
  rw [b.rep.h1Equiv.surjective.exists]
  simp only [claim, ← b.view_loc]
  constructor
  · rintro ⟨z, hz, e⟩
    obtain ⟨hz, hz0⟩ := (b.mem_missing w z).mp hz
    obtain ⟨x, hx⟩ := ((b.rep.loc_exact₃ r 1).ex (y - z)).mp (by
      rw [map_sub, sub_eq_zero]
      exact e.symm)
    refine ⟨x, ?_⟩
    rw [hx, map_sub, hz0, sub_zero]
    exact ⟨sub_mem hy hz, rfl⟩
  · rintro ⟨x, hx, hxw⟩
    refine ⟨_, (b.mem_missing w _).mpr ⟨sub_mem hy hx, by rw [map_sub, hxw, sub_self]⟩, ?_⟩
    change b.rep.toCompact r 1 _ = _
    rw [map_sub, ((b.rep.loc_exact₃ r 1).ex _).mpr ⟨_, rfl⟩, sub_zero]

end Relax
end BSD.Common.CTGlobal.Large

end OAI.NumberTheory.BirchSwinnertonDyer
