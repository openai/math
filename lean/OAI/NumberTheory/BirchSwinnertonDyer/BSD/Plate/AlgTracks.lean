module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PerBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheoryF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvSub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Print
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Reedy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheoryComparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.CompactPrint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PerSmooth

/-!
# Algebraic description of the Hodge filtration

We compute the Hodge filtration using the algebraic logarithmic
complex on any good compactification. In particular this algebraic
description is independent of the choice of compactification.

Over a field with an embedding in ℂ, the filtration is defined over
the de Rham form, and this rational filtration is independent of
the embedding.

This also gives compatibility with conjugation of complex points.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function

variable {R S : Type} [CommRing R] [CommRing S] {K : Type} [Field K]

namespace AlgLog

lemma toHol_ev_along (C : Dia (SNC ℂ)) (p : ℤ) :
    ((F ℂ p).eval C).Along ((HolLog.F p).eval C) (toHol.ev C) :=
  (toHol_F p).ev_along C (fun _ => toHol_qi _) (fun _ => toHol_F_qi _ _)

private lemma via_Hol :
    HolLog.toSm.comp toHol =
      ((Alg.toSmooth (.id ℂ)).pre (SNC.inside ℂ)).comp (restrict ℂ) := by
  rw [Alg.toSmooth_id]
  exact congrArg (fun g => (HolDR.toSmooth.pre (SNC.inside ℂ)).comp g)
    toHol_restrict.symm

lemma bc_F_eval_qbc [GoodBase R] [GoodBase S]
    (a : R →+* S) (ha : a.Flat) (C : Dia (SNC R)) (p : ℤ) :
    (((bc a).eval C).restrict _ _ ((bc_F a p).eval C)).QBC a :=
  (bc_F a p).eval_qbc C ha (fun _ => bc_F_qbc a ha p _)

end AlgLog

namespace Dia

/-- Logarithmic period: restrict to interior and take period. -/
@[expose, instance_reducible]
def logPer (C : Dia (SNC R)) (r : R →+* ℂ) : C.logDR.Hom ((C.inside.pt r).B ℂ) :=
  (C.inside.per r).comp C.fromLog

lemma logPer_semilinear (C : Dia (SNC R)) (r : R →+* ℂ) :
    (C.logPer r).Semilinear r :=
  (C.inside.per_semilinear r).comp C.fromLog_linear

lemma logPer_extLogDR (C : Dia (SNC R)) (a : R →+* S) (b : S →+* ℂ) (x) :
    (C.cbc a).logPer b (C.extLogDR a x) = C.logPer (b.comp a) x := by
  rw [logPer, DG.Hom.comp_apply, ← extDR_fromLog]
  exact C.inside.per_extDR a b _

private lemma holLogPer_toHol (C : Dia (SNC ℂ)) (x) :
    C.holLogPer (AlgLog.toHol.ev C x) = C.logPer (.id ℂ) x := by
  have h :
      HolLog.toSm.ev C (AlgLog.toHol.ev C x) =
      ((Alg.toSmooth (.id ℂ)).pre (SNC.inside ℂ)).ev C ((AlgLog.restrict ℂ).ev C x) := by
    rw [← DG.Hom.comp_apply, ← Theory.Hom.ev_comp, ← DG.Hom.comp_apply, ← Theory.Hom.ev_comp]
    exact congrArg (fun f => f.ev C x) AlgLog.via_Hol
  rw [logPer, DG.Hom.comp_apply, per_eq]
  exact without_expected_type congrArg (C.map HolLog.stage).smPer h

/-- The algebraic logarithmic filtration computes F. -/
theorem logPer_tracks (C : Dia (SNC ℂ)) (p : ℤ) :
    ((AlgLog.F ℂ p).eval C).Tracks ((C.inside.MH (.id ℂ)).F p) (C.logPer (.id ℂ)) := by
  rw [MH_inside₀]
  exact ((C.holLog_tracks p).pre (AlgLog.toHol_ev_along C p)).congr C.holLogPer_toHol

lemma logPer_mem_iff_ext (C : Dia (SNC R)) (r : R →+* ℂ) (p : ℤ) (x) :
    C.logPer r x ∈ (C.inside.MH r).F p ↔
      C.extLogDR r x ∈ (AlgLog.F ℂ p).ev (C.cbc r) := by
  rw [← ((C.cbc r).logPer_tracks p).mem, logPer_extLogDR]
  rfl

lemma logPer_mem (C : Dia (SNC R)) (r : R →+* ℂ) {p : ℤ} {x}
    (hx : x ∈ (AlgLog.F R p).ev C) :
    C.logPer r x ∈ (C.inside.MH r).F p :=
  (C.logPer_mem_iff_ext r p x).mpr ((AlgLog.bc_F r p).ev C x hx)

section Field

/-- Adaptedness before extending scalars. -/
theorem logF_adapted (C : Dia (SNC K)) (r : K →+* ℂ) (p : ℤ) :
    ((AlgLog.F K p).eval C).Adapted := by
  let := GoodBase.of_field r
  have h := field_flat r
  exact ((AlgLog.bc_eval_qbc r h C).adapted_iff (AlgLog.bc_F_eval_qbc r h C p)
    (field_faithfullyFlat r)).mp ((C.cbc r).logPer_tracks p).adapted

theorem logPer_mem_iff (C : Dia (SNC K)) (r : K →+* ℂ) (p : ℤ) (x) :
    C.logPer r x ∈ (C.inside.MH r).F p ↔ x ∈ (AlgLog.F K p).ev C := by
  let := GoodBase.of_field r
  have h := field_flat r
  rw [logPer_mem_iff_ext]
  exact without_expected_type (AlgLog.bc_eval_qbc r h C).mem_hIm
    (AlgLog.bc_F_eval_qbc r h C p) (field_faithfullyFlat r) x

lemma span_extLogDR_F (C : Dia (SNC K)) (r : K →+* ℂ) (p : ℤ) :
    Submodule.span ℂ (C.extLogDR r '' ((AlgLog.F K p).ev C : Set C.logDR)) =
      ((AlgLog.F ℂ p).ev (C.cbc r)).toSubmodule ℂ := by
  let := GoodBase.of_field r
  exact (AlgLog.bc_F_eval_qbc r (field_flat r) C p).span_hIm

lemma le_of_logPer (C : Dia (SNC K)) (r : K →+* ℂ) (p : ℤ)
    (V : Submodule ℂ ((C.inside.pt r).B ℂ))
    (h : ∀ x ∈ (AlgLog.F K p).ev C, C.logPer r x ∈ V) :
    (C.inside.MHS r).F p ≤ V := by
  let f : (C.cbc r).logDR →ₗ[ℂ] (C.inside.pt r).B ℂ :=
    ((C.cbc r).logPer_semilinear (.id ℂ)).map
  have l : ((AlgLog.F ℂ p).ev (C.cbc r)).toSubmodule ℂ ≤ V.comap f := by
    rw [← span_extLogDR_F, Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    change (C.cbc r).logPer (.id ℂ) (C.extLogDR r x) ∈ V
    rw [logPer_extLogDR]
    exact h x hx
  have t := (C.cbc r).logPer_tracks p
  intro y hy
  obtain ⟨x,rfl⟩ := t.bijective.surjective y
  exact l ((t.mem x).mp hy)

/-- F is spanned by the periods of the log step. -/
theorem span_logPer (C : Dia (SNC K)) (r : K →+* ℂ) (p : ℤ) :
    Submodule.span ℂ (C.logPer r '' ((AlgLog.F K p).ev C : Set C.logDR)) =
      (C.inside.MHS r).F p := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (C.le_of_logPer r p _ (fun x hx => Submodule.subset_span ⟨x,hx,rfl⟩))
  rintro _ ⟨x,hx,rfl⟩
  exact C.logPer_mem r hx

/-- In particular F is spanned by periods. -/
theorem MHS_F_le_span_aux (D : Dia (QP K)) (r : K →+* ℂ) (i) :
    (D.MHS r).F i ≤ Submodule.span ℂ (Set.range (D.per r) ∩ ((D.MHS r).F i : Set _)) := by
  let := r.charZero
  induction D using inside_induction with
  | _ C =>
    refine C.le_of_logPer r i _ fun x hx => Submodule.subset_span ?_
    exact ⟨⟨C.fromLog x,rfl⟩, C.logPer_mem r hx⟩

/-- F as a filtration on algebraic de Rham cohomology does not depend
on the embedding. -/
theorem per_mem_F_equiv (D : Dia (QP K)) (r s : K →+* ℂ) (i) (x) :
    D.per r x ∈ (D.MH r).F i ↔ D.per s x ∈ (D.MH s).F i := by
  let := r.charZero
  let := GoodBase.of_field r
  induction D using inside_induction with
  | _ C =>
    obtain ⟨x,rfl⟩ := C.fromLog_bijective.surjective x
    exact (C.logPer_mem_iff r i x).trans (C.logPer_mem_iff s i x).symm

end Field

lemma ptConj_extB_per (D : Dia (QP R)) {r s : R →+* ℂ}
    (h : (starRingEnd ℂ).comp r = s) (x) :
    (D.ptConj h).hom.B ℂ ((D.pt s).extB (starRingEnd ℂ) (D.per s x)) = D.per r x := by
  rw [← extB_B, ptConj_per, extB_extB]
  have e : (starRingEnd ℂ).comp (starRingEnd ℂ) = .id ℂ := RingHom.ext star_star
  rw [e, extB_id]
  rfl

private def PreservesF {S T : Dia TopCat.{0}} (f : S.Hom T 0)
    (m : (S.B ℂ).MH) (n : (T.B ℂ).MH) : Prop :=
  ∀ i, ∀ x ∈ n.F i, f.B ℂ (T.extB (starRingEnd ℂ) x) ∈ m.F i

private lemma conjugate (D : Dia (QP ℂ)) {r s : ℂ →+* ℂ}
    (h : (starRingEnd ℂ).comp r = s) (hs : Bijective s) :
    PreservesF (D.ptConj h).hom (D.MH r) (D.MH s) := by
  intro i x hx
  obtain ⟨x,rfl⟩ := (D.per_bijective s hs).surjective x
  rw [ptConj_extB_per]
  exact (D.per_mem_F_equiv r s i x).mpr hx

theorem MH_F_conj_aux (D : Dia (QP R)) {r s : R →+* ℂ}
    (h : (starRingEnd ℂ).comp r = s) {i : ℤ} {x} (hx : x ∈ (D.MH s).F i) :
    (D.ptConj h).hom.B ℂ ((D.pt s).extB (starRingEnd ℂ) x) ∈ (D.MH r).F i := by
  suffices PreservesF (D.ptConj h).hom (D.MH r) (D.MH s) from this i x hx
  subst s
  exact without_expected_type (D.bc r).conjugate (r := .id ℂ) (s := starRingEnd ℂ)
    rfl star_involutive.bijective

end Dia
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
