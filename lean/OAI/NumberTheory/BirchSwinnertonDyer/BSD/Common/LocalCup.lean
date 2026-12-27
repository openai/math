module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Standard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinitePair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CasselsIndex.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion

/-!
# Local duality at number field places
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open _root_.CategoryTheory CategoryTheory

variable {K : Type} [Field K]

open CRep Function FinitePair

namespace muRep

/-- μ is cyclotomic. -/
lemma cycl [CharZero K] (n : ℕ) [NeZero n] : (muRep K n).IsCycl n := by
  constructor
  · exact ⟨NeZero.ne n, inferInstance, card K n⟩
  · exact rho_eq_cycMod

end muRep

variable [NumberField K] [Places K] (v : Place K)

namespace CRep
variable {M N : CRep ℤ (GalAbs v.Completion)} [Finite M] [DiscreteTopology M]
  [Finite N] [DiscreteTopology N]
  {n : ℕ} [NeZero n] (p : Pair M N (muRep v.Completion n)) (nd : p.map.Nondegenerate)
include nd

omit nd in
lemma place_fin (M : CRep ℤ (GalAbs v.Completion)) [Finite M] [DiscreteTopology M] :
    Finite M.H1 :=
  have := finite_H_place v M 1
  Finite.of_equiv _ M.h1Equiv.toEquiv

lemma Pair.good_cup : Good p.cup := by
  have hi : Injective (Br.bhn.inv v.Completion) := by
    cases v with
    | finite w => exact (Br.bhn.bijective_local w.Completion).1
    | infinite w => exact (Br.bhn.arch w).1
  refine ⟨place_fin .., place_fin .., ⟨(Br.bhn.inv _).comp (muRep.toBr _ _), hi.comp (muRep.toBr_injective ..)⟩,?_⟩
  cases v with
  | finite v => exact Pair.nondegenerate_cup (F := v.Completion) p (muRep.cycl n) nd
  | infinite v => exact p.nondegenerate_arch v nd

lemma Pair.euler_cup :
    (Nat.card (M.H 0) : ℝ) * Nat.card (N.H 0) =
      ‖(Nat.card M : v.Completion)‖ ^ v.localDegree * Nat.card M.H1 := by
  rw [← Nat.card_congr M.h1Equiv.toEquiv]
  have cy := (muRep.cycl (K := v.Completion) n).cyclic
  cases v with
  | finite v =>
    rw [← Pair.card_two (F := v.Completion) p.flip (muRep.cycl n) ⟨nd.2,nd.1⟩]
    exact euler_local (F := v.Completion) M v.p
  | infinite v =>
    have e := card_H_one_arch v M (cy.killed_left nd)
    rw [p.card_cartier₀ cy nd] at e
    rw [mul_comm _ (Nat.card (M.H 1) : ℝ), show ‖(Nat.card M : v.Completion)‖ =
      (Nat.card M : ℝ) by simp]
    exact_mod_cast e.symm

end CRep

namespace CasselsIndex

lemma kcard (A : AV v.Completion) (n : ℕ) [NeZero n] :
    (Nat.card ((A.torsGal n).H 0) : ℝ) =
      ‖(n : v.Completion)‖ ^ (v.localDegree * A.dim) * Nat.card (A.kummerMod n).range := by
  have em : mass (A.pts v.Completion) n = ‖(n : v.Completion)‖ ^ (v.localDegree * A.dim) := by
    cases v with
    | finite v => exact mass_finite v.p (F := v.Completion) A n
    | infinite v =>
      rw [show ‖(n : v.Completion)‖ = (n : ℝ) by simp]
      let := v.rclike
      exact mass_arch (F := v.Completion) A n
  let N : A.pts v.Completion →+ _ := nsmulAddMonoidHom n
  have k : (A.kummerMod n).ker = N.range :=
    AddSubgroup.ext fun z => A.kummerMod_eq_zero_iff n z
  have e : N.ker ≃ (A.torsGal n).invariants := {
    toFun := fun x => ⟨⟨A.galPoint x, (map_nsmul ..).symm.trans
      ((congrArg _ x.2).trans (map_zero _))⟩,fun σ => Subtype.ext (A.ρ_galPoint σ x)⟩
    invFun := fun z => ⟨A.galPointEquiv.symm ⟨z, fun σ => congrArg Subtype.val (z.property σ)⟩,?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · have := place_fin v (A.torsGal n)
    rw [Nat.card_congr (A.torsGal n).h0Equiv.toEquiv, ← Nat.card_congr e]
    rw [mass,ratio,← k, AddSubgroup.index_ker] at em
    exact (div_eq_iff (by exact_mod_cast Nat.card_pos.ne')).mp em
  · change n • A.galPointEquiv.symm _ = 0
    rw [← map_nsmul, ← map_zero A.galPointEquiv.symm]
    exact congrArg _ (Subtype.ext z.val.property)
  · exact fun x => Subtype.ext (A.galPointEquiv.symm_apply_apply x)
  · intro z
    exact Subtype.ext (Subtype.ext (congrArg (fun z : A.galPts.invariants => z.val) (A.galPointEquiv.apply_symm_apply
      ⟨z,fun σ => congrArg Subtype.val (z.property σ)⟩)))

end CasselsIndex

namespace Biext

variable {A B C D : AV v.Completion}
variable {P : Biext A.toGS B.toGS} {Q : Biext C.toGS D.toGS}
variable {n : ℕ} [NeZero n]

lemma IsDuality.ann_kummer (h : P.IsDuality) :
    ann (P.torsPair n).cup (B.kummerMod n).range = (A.kummerMod n).range := by
  have hd : A.dim = B.dim := by
    have e := (muRep.cycl (K := v.Completion) 2).cyclic.card_pair (h.torsPair_nd 2)
    rw [Nat.card_congr (A.torsGalEquiv 2).toEquiv, Nat.card_congr (B.torsGalEquiv 2).toEquiv,
      A.card_ntors, B.card_ntors] at e
    exact mul_left_cancel₀ (by decide : (2:ℕ) ≠ 0) ((pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective e)
  refine (((P.torsPair n).good_cup v (h.torsPair_nd n)).eq _ _ (fun _ hx _ hy => P.cup_kummer hx hy) ?_).symm
  have e := (P.torsPair n).euler_cup v (h.torsPair_nd n)
  rw [CasselsIndex.kcard, CasselsIndex.kcard, Nat.card_congr (A.torsGalEquiv n).toEquiv, A.card_ntors,
    Nat.cast_pow, norm_pow, ← hd] at e
  have h0 : ‖(n : v.Completion)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (by exact_mod_cast NeZero.ne n)
  rw [mul_mul_mul_comm, ← pow_add, ← pow_mul,
    show 2 * A.dim * v.localDegree = v.localDegree * A.dim + v.localDegree * A.dim by ring] at e
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero _ h0) e

lemma IsDuality.kummer_left (h : P.IsDuality) (x : (A.torsGal n).H1) :
    x ∈ (A.kummerMod n).range ↔ ∀ y ∈ (B.kummerMod n).range, (P.torsPair n).cup x y = 0 := by
  rw [← h.ann_kummer]
  rfl

lemma IsDuality.kummer_right (h : P.IsDuality) (y : (B.torsGal n).H1) :
    y ∈ (B.kummerMod n).range ↔ ∀ x ∈ (A.kummerMod n).range, (P.torsPair n).cup x y = 0 := by
  have e := ((P.torsPair n).good_cup v (h.torsPair_nd n)).bidual (B.kummerMod n).range
  rw [h.ann_kummer] at e
  rw [← e]
  rfl

variable {v} {f : A.Hom C} {g : D.Hom B}

omit [NeZero n] in
lemma torsIncl_natural (f : A.Hom C) (x : (A.torsGal n).H1) :
    f.onGalPts.H1 ((A.galPts.ctorsIncl n).H1 x) =
      (C.galPts.ctorsIncl n).H1 ((f.onGalPts.ctors n).H1 x) := by
  cases x; rfl

lemma IsAdjoint.injective_impl (h : P.IsAdjoint Q f g)
    (hp : P.IsDuality) (hg : Surjective (g.onPts v.Completion)) :
    Injective (f.onGalPts.H1) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨m,hm,hz'⟩ := A.galPts.h1_torsion z
  have : NeZero m := ⟨hm⟩
  obtain ⟨x,rfl⟩ := (A.kummerMod_ctors_exact m _).mp hz'
  rw [torsIncl_natural,C.kummerMod_exact] at hz
  apply (A.kummerMod_exact _ _).mpr
  apply (hp.kummer_left v x).mpr
  rintro _ ⟨b,rfl⟩
  obtain ⟨d,rfl⟩ := hg b
  rw [← D.kummerMod_natural,← h.torsPair_cup]
  exact Q.cup_kummer hz ⟨_,rfl⟩

lemma IsAdjoint.zero_impl (h : P.IsAdjoint Q f g)
    (hq : Q.IsDuality) (m : ℕ) [NeZero m]
    (hg : ∀ y, ∃ x, m • x = g.onPts v.Completion y)
    (z : A.galPts.H1) (hz : m • z = 0) :
    f.onGalPts.H1 z = 0 := by
  obtain ⟨x,rfl⟩ := (A.kummerMod_ctors_exact m _).mp hz
  rw [torsIncl_natural,C.kummerMod_exact]
  apply (hq.kummer_left v _).mpr
  rintro _ ⟨d,rfl⟩
  rw [h.torsPair_cup,D.kummerMod_natural,(B.kummerMod_eq_zero_iff ..).mpr (hg d),map_zero]

end Biext

namespace Biext

variable {A B : AV K}
variable {P : Biext A.toGS B.toGS} {n : ℕ} [NeZero n]
local notation "r" => GalAbs.restrict v.prolong

lemma mem_loc (x : ((A.torsGal n).res r).H1) :
    x ∈ (A.kummerModLoc n v.prolong).range ↔ h1Congr (A.resCtors n v.prolong) x ∈
      ((A.bc (algebraMap K v.Completion)).kummerMod n).range :=
  exists_congr fun z => by
    rw [← (h1Congr (A.resCtors n v.prolong)).injective.eq_iff, A.kummerModLoc_res]; rfl

lemma IsDuality.loc_left (h : P.IsDuality) (x : ((A.torsGal n).res r).H1) :
    x ∈ (A.kummerModLoc n v.prolong).range ↔
      ∀ y ∈ (B.kummerModLoc n v.prolong).range, ((P.torsPair n).res r).cup x y = 0 := by
  have hl : (P.avOver v.Completion).IsDuality := h.bc _
  erw [mem_loc,hl.kummer_left,(h1Congr (B.resCtors n v.prolong)).surjective.forall]
  simp only [mem_loc,torsPair_cup_over_zero]

lemma IsDuality.loc_right (h : P.IsDuality) (y : ((B.torsGal n).res r).H1) :
    y ∈ (B.kummerModLoc n v.prolong).range ↔
      ∀ x ∈ (A.kummerModLoc n v.prolong).range, ((P.torsPair n).res r).cup x y = 0 := by
  have hl : (P.avOver v.Completion).IsDuality := h.bc _
  erw [mem_loc,hl.kummer_right,(h1Congr (A.resCtors n v.prolong)).surjective.forall]
  simp only [mem_loc,torsPair_cup_over_zero]

theorem IsDuality.one_place_impl (h : P.IsDuality) (n : ℕ) [NeZero n] (w : Place K)
    (x : (A.torsGal n).H1) (y : (B.torsGal n).H1) :
    let ξ (v : Place K) := (A.torsGal n).restH1 (GalAbs.restrict v.prolong) x
    let η (v : Place K) := (B.torsGal n).restH1 (GalAbs.restrict v.prolong) y
    (∀ v, ξ v ∈ (A.kummerModLoc n v.prolong).range) →
    (∀ v, v ≠ w → ξ v = 0 ∨ η v ∈ (B.kummerModLoc n v.prolong).range) →
    (∀ z ∈ (A.kummerModLoc n w.prolong).range, ∃ i : ℤ, i • ξ w = z) →
    η w ∈ (B.kummerModLoc n w.prolong).range := by
  intro ξ η hx hxy hs
  apply (h.loc_right w _).mpr
  intro z hz
  obtain ⟨i,rfl⟩ := hs z hz
  suffices e : (((P.torsPair n).res (GalAbs.restrict w.prolong)).cup (ξ w)) (η w) = 0 by
    let f := ((P.torsPair n).res (GalAbs.restrict w.prolong)).cup
    let g := AddMonoidHom.mk' (fun z => f z (η w)) (by intros; rw [map_add]; rfl)
    change g _ = 0
    rw [map_zsmul,show g (ξ w) = 0 from e, zsmul_zero]
  unfold ξ η
  rw [Pair.cup_res]
  apply (muRep.cycl n).one_place (Ref.canon K)
  intro v hv
  change (muRep K n).restH (GalAbs.restrict v.prolong) 2 _ = 0
  rw [← Pair.cup_res]
  rcases hxy v hv with e | hy
  · unfold ξ at e
    rw [e,map_zero]
    rfl
  · exact (h.loc_left v _).mp (hx v) _ hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext
