module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Step.Quiet.Quiet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.CasselsPairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Parity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Foam

/-!
# The trace sequence on Sha

Order comparison in a stable step; and the contact test for minimal Sha.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Function Function

namespace BSD.Common.Biext
open QModZ

variable {A B : AV ℚ}
  {P : Biext A.toGS A.toGS} {Q : Biext B.toGS B.toGS}

def ctRight (P : Biext A.toGS A.toGS) : A.Sha →+ Dual A.Sha :=
  (dual P.ct).comp AddMonoidHom.eval

theorem IsDuality.ctRight (h : P.IsDuality) : Bijective P.ctRight := by
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, (card_dual _).symm⟩
  intro y hy
  have : NeZero (Nat.card A.Sha) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨z,rfl⟩ := h.divisible y (fun x => DFunLike.congr_fun hy x) (Nat.card A.Sha)
  exact card_nsmul_eq_zero'

theorem IsAdjoint.sha_onto {f : A.Hom B} {g : B.Hom A} (h : P.IsAdjoint Q f g)
    (hp : P.IsDuality) (hq : Q.IsDuality) (hf : Injective f.onSha) :
    Surjective g.onSha := by
  intro y
  obtain ⟨v,hv⟩ := dual_surjective _ hf (P.ctRight y)
  obtain ⟨z,rfl⟩ := hq.ctRight.2 v
  refine ⟨z,hp.ctRight.1 ?_⟩
  rw [←hv]
  ext x
  exact h.ct_eq x z

end BSD.Common.Biext

namespace BSD.P8.Wheel.Step
open Common GS

attribute [local instance] AV.fg

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m]
  {W : Wheel E n} {V : Wheel E m} {L : Step W V}
  {P : Biext E.toGS E.toGS} {p : Nat.Primes}

theorem trace_range (hs : Surjective (L.Δ.onPts ℚ)) (y) :
    (∃ x, L.tr.onPts ℚ x = y) ↔ ∃ z, L.degree • z = y := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := hs x
    exact ⟨_, (L.tr_Δ_onPts z).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_, L.tr_Δ_onPts z⟩

theorem injective_sha (s : L.Sound) (c : Stage W p) (hs : Surjective (L.Δ.onPts ℚ)) :
    Injective L.Δ.onSha := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨y,rfl⟩ := V.X.selObs_all_bijective.surjective y
  rw [← selObs_onSel,map_eq_zero_iff _ W.X.selObs_all_bijective.injective] at hy
  have : y = 0 := Subtype.ext (s.stable _ hs (c.noP.lev (c.lev L)) (by
    rw [s1_val,s1_val,hy,map_zero]))
  rw [this,map_zero]

namespace Hushed

variable (h : L.Hushed)

def classMap : V.X.pts ℚ →+ L.A.Sha :=
  L.tau.codRestrict _ (fun y => (L.tau_mem_sha y).mpr (h.isLocal y))

theorem exact_classMap : Exact h.classMap L.i.onSha := by
  intro x
  rw [i_onSha_eq_zero]
  exact ⟨fun ⟨y,_,hy⟩ => ⟨y,hy⟩, fun ⟨y,hy⟩ => ⟨y,h.isLocal y,hy⟩⟩

include h in
theorem ratio (s : L.Sound) (c : Stage W p) (hd : P.IsDuality) (hs : Surjective (L.Δ.onPts ℚ)) :
    Nat.card L.A.Sha * Nat.card V.X.Sha = L.degree ^ V.X.rank * Nat.card W.X.Sha := by
  let f := Modn.lift L.degree h.classMap (fun y => L.nsmul_shaTau (h.isLocal y))
  let g := L.i.onSha
  let t := L.tr.onSha
  have hf : Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨y,rfl⟩ := Modn.mk_surjective _ a
    rw [Modn.mk_eq_zero, ←trace_range hs, ←tau_eq_zero]
    exact Subtype.ext_iff.mp ha
  have e : Exact f g := by
    intro x
    rw [h.exact_classMap x]
    constructor
    · rintro ⟨y,hy⟩; exact ⟨Modn.mk _ y,hy⟩
    · rintro ⟨a,ha⟩; obtain ⟨y,rfl⟩ := Modn.mk_surjective _ a; exact ⟨y,ha⟩
  have e' : Exact g t := L.tr_exact.exact_onSha h.cover
  have ht : Surjective t := (L.px_Δ P).sha_onto (V.px_isDuality hd)
    (W.px_isDuality hd) (injective_sha s c hs)
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup t.ker,
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective t ht).toEquiv,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv,
    e.addMonoidHom_ker_eq,e'.addMonoidHom_ker_eq,
    ←Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv,
    Modn.card_of_no_torsion _ ((c.down L).noP.lev (c.lev L))]
  unfold AV.rank
  ring

variable (c : Stage W p)
include h c in
theorem trace_onto (hs : NoP L.A.Sha p) : Surjective (L.tr.onPts ℚ) := by
  intro y
  rw [←tau_eq_zero]
  exact Subtype.ext_iff.mp (hs.lev (c.lev L) _ (L.nsmul_shaTau (h.isLocal y)))

def tauP : V.X.pts ℚ →+ L.A.ShaPrimary p :=
  h.classMap.codRestrict _ (fun y => c.lev L _ (L.nsmul_shaTau (h.isLocal y)))

theorem tauP_order (y) : addOrderOf (h.tauP c y) = addOrderOf (L.tau y) := by
  exact (AddSubgroup.addOrderOf_coe _).symm.trans (AddSubgroup.addOrderOf_coe _).symm

end Hushed

def incP (L : Step W V) (p : Nat.Primes) : L.A.ShaPrimary p →+ W.X.ShaPrimary p :=
  PPrimary.map p L.i.onSha

def diffP (L : Step W V) (p : Nat.Primes) : W.X.ShaPrimary p →+ L.A.ShaPrimary p :=
  PPrimary.map p L.d.onSha

def ringP (L : Step W V) (P : Biext E.toGS E.toGS) (p : Nat.Primes) :
    L.A.ShaPrimary p →+ QModZ.Dual (L.A.ShaPrimary p) :=
  (QModZ.dual (PPrimary.part _ p).subtype).comp
    ((L.PA P).ct.comp (PPrimary.part _ p).subtype)

theorem ring_diffP (L : Step W V) (P : Biext E.toGS E.toGS)
    (a : L.A.ShaPrimary p) (x : W.X.ShaPrimary p) :
    L.ringP P p a (L.diffP p x) = (W.PX P).ct (L.incP p a).val x.val :=
  (L.pa_i P).ct_eq _ _

theorem diffP_incP (x : L.SA p) :
    L.diffP p (L.incP p (L.A.selObsPri p x)) = L.A.selObsPri p ((L.ρ p ^ m - 1) x) := by
  rw [Smolder.diff,←diff_inA]
  apply Subtype.ext
  change _ = L.A.selObsSlice (.pri p) _
  rw [diffS,inA,selObs_onSel,selObs_onSel]
  rfl

namespace Hushed
variable (h : L.Hushed) (c : Stage W p)

theorem tauP_exact : Exact (h.tauP c) (L.incP p) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (h.exact_classMap x.val).mp (Subtype.ext_iff.mp hx)
    exact ⟨_,Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩
    exact Subtype.ext (h.exact_classMap.apply_apply_eq_zero y)

variable (hs : NoP V.X.Sha p)

include h c hs

theorem incP_onto : Surjective (L.incP p) :=
  L.tr_exact.surjective_shaPri (c.lev L) L.Δ_tr h.cover hs

variable (hd : P.IsDuality)

include hd in
theorem diffP_inj : Injective (L.diffP p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply (W.px_isDuality hd).primary_separating
  intro y
  obtain ⟨a,rfl⟩ := h.incP_onto c hs y
  rw [←ring_diffP,hx,map_zero]

omit hs
variable {y : V.X.pts ℚ} (gen : ∀ z : V.X.pts ℚ, ∃ k : ℤ, k • y = z)
include gen

theorem ker_incP {a} (ha : L.incP p a = 0) : ∃ k : ℤ, k • h.tauP c y = a := by
  obtain ⟨z,rfl⟩ := (h.tauP_exact c a).mp ha
  obtain ⟨k,rfl⟩ := gen z
  exact ⟨_,(map_zsmul ..).symm⟩

theorem generated (hw : NoP W.X.Sha p) (a : L.A.ShaPrimary p) :
    ∃ k : ℤ, k • h.tauP c y = a :=
  h.ker_incP c gen (hw.pri_subsingleton.allEq _ _)

include hs hd

theorem contact_iff :
    addOrderOf (L.ringP P p (h.tauP c y) (h.tauP c y)) = addOrderOf (h.tauP c y) ↔
      NoP W.X.Sha p := by
  constructor
  · intro he
    suffices z : ∀ x : L.SA p, L.incP p (L.A.selObsPri p x) = 0 by
      apply NoP.of_pri
      refine subsingleton_of_forall_eq 0 ?_
      intro w
      obtain ⟨a,rfl⟩ := h.incP_onto c hs w
      obtain ⟨x,rfl⟩ := L.A.surjective_selObsPri p a
      exact z x
    intro x
    induction x using (L.smolder_ρ c).induction with
    | zero => rw [map_zero,map_zero]
    | step x ih =>
      rw [←diffP_incP] at ih
      obtain ⟨k,hk⟩ := h.ker_incP c gen ih
      rw [←map_eq_zero_iff _ (h.diffP_inj c hs hd),←hk,
        ←addOrderOf_dvd_iff_zsmul_eq_zero,←he,addOrderOf_dvd_iff_zsmul_eq_zero,←map_zsmul,hk,
        ring_diffP,(h.tauP_exact c).apply_apply_eq_zero]
      simp
  · intro hw
    apply Nat.dvd_antisymm
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero,←map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      apply (L.pa_isDuality hd).primary_separating
      intro a
      change L.ringP P p a (addOrderOf (L.ringP P p (h.tauP c y) (h.tauP c y)) • h.tauP c y) = 0
      obtain ⟨k,rfl⟩ := h.generated c gen hw a
      rw [map_zsmul,AddMonoidHom.smul_apply,map_nsmul,addOrderOf_nsmul_eq_zero,smul_zero]

end Hushed
end BSD.P8.Wheel.Step

end OAI.NumberTheory.BirchSwinnertonDyer
