module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.StrictPoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Watch.WatchArrow
import OAI.NumberTheory.Langlands.WatchBasic

/-!
Strict identification with a subbundle or quotient: precisely giving
a strict map with the specified image or kernel and with
everywhere full column rank resp. full row rank.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rational

open FundamentalCurve
open scoped Ac

variable {R : Arith} {A B : R.Bundle} {U : A.Cut} (h : A.Rational U)

theorem strict_incl_iff (e : Mor B.gen U.obj) :
    B.Strict h.subbundle e ↔ B.Strict A (e ≫ₐ U.incl) := by
  refine ⟨fun he => he.seq (Integral.strict ⟨_, h.subbundle_map⟩), ?_⟩
  let f := e ≫ₐ U.incl
  intro hf
  have t : (B.tgt A f).range ≤ (A.sat U).incl.range := by
    rw [range_tgt, Sb.range_incl, h.le_sat_iff, hf.rat.fiber_im]
    exact (e.range_seq_le _).trans_eq U.range_incl
  obtain ⟨g, hg⟩ := (A.sat U).incl_monic.exists_lift (B.tgt A f) t
  have d : B.Roof h.subbundle e (B.src A f) g := by
    apply U.incl_monic.cancel.mp
    rw [Mor.seq_assoc]
    conv_rhs => rw [← h.subbundle_map]
    rw [mapIn_seq_map, hg]
    exact hf.rat.roof
  have hr := d.rat hf.rat.src_gen_epic
  refine ⟨hr, fun x => ⟨hr, le_antisymm ?_ (x.nonneg _)⟩⟩
  refine le_trans (x.probe.quot_anti ?_) (hf.strictAt x).eq.le
  rw [← B.range_src A]
  exact hr.range_le_domain_iff.mpr ⟨_, d⟩

theorem strict_proj_iff (e : Mor U.quot B.gen) :
    h.quotBundle.Strict B e ↔ A.Strict B (U.proj ≫ₐ e) := by
  constructor
  · exact (Integral.strict ⟨_, h.quotBundle_map⟩).seq
  · intro hf
    rw [← h.quotBundle_map] at hf
    exact hf.cancel_epic (A.sat U).proj_epic

private theorem spec_incl (P : PointFunctor R) :
    (P.specArrow h.subbundle A U.incl).Monic := by
  rw [← h.subbundle_map, P.specMap]
  have : IsBundle (A.sat U).quot := h.isSat.2
  exact (P.watch.map_short (A.sat U).short).monic

private theorem spec_proj (P : PointFunctor R) :
    (P.specArrow A h.quotBundle U.proj).Epic := by
  rw [← h.quotBundle_map, P.specMap]
  exact P.watch.rightExact.map_epic (A.sat U).proj_epic



theorem obs_incl {e : Mor B.gen U.obj} (he : B.Strict h.subbundle e) (x : Point R) :
    B.obsRank A x (e ≫ₐ U.incl) = B.obsRank h.subbundle x e := by
  let P := x.rep
  have hi : h.subbundle.Strict A U.incl := Integral.strict ⟨_, h.subbundle_map⟩
  rw [show x = P.point from x.rep_point.symm]
  rw [← P.specRank ((he.seq hi).strictAt _), ← P.specRank (he.strictAt _),
    P.specSeq (he.strictAt _) (hi.strictAt _)]
  exact (len _).rk_seq_monic _ (h.spec_incl _)

theorem obs_proj {e : Mor U.quot B.gen} (he : h.quotBundle.Strict B e) (x : Point R) :
    A.obsRank B x (U.proj ≫ₐ e) = h.quotBundle.obsRank B x e := by
  let P := x.rep
  have hi : A.Strict h.quotBundle U.proj := Integral.strict ⟨_, h.quotBundle_map⟩
  rw [show x = P.point from x.rep_point.symm]
  rw [← P.specRank ((hi.seq he).strictAt _), ← P.specRank (he.strictAt _),
    P.specSeq (hi.strictAt _) (he.strictAt _)]
  exact (len _).rk_epic_seq (h.spec_proj _) _

private theorem iso_obs {e : IsoA A.gen B.gen} (he : A.StrictIso B e) (x : Point R) :
    A.obsRank B x e.hom = B.rank :=
  ((strictAt_inv_iff he.hom.rat).mp (he.inv.strictAt x)).trans
    ((x.apply_bundle _).trans B.rank_eq_rk.symm)



theorem iso_subbundle_iff (f : Mor B.gen A.gen) :
    (∃ e, B.StrictIso h.subbundle e ∧ e.hom ≫ₐ U.incl = f) ↔
      B.Strict A f ∧ f.range = U ∧ ∀ x : Point R, B.obsRank A x f = B.rank := by
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨(h.strict_incl_iff _).mp he.hom,
      (e.hom_epic.range_seq _).trans U.range_incl,
      fun x => (h.obs_incl he.hom x).trans ((iso_obs he x).trans ((len _).iso e).symm)⟩
  · rintro ⟨hf, r, a⟩
    have hm := (len_faithful _).monic_iff.mpr
      ((Point.obsRank_generic hf.rat).symm.trans (a _))
    let e := hm.iso U.incl_monic (r.trans U.range_incl.symm)
    have ef : e.hom ≫ₐ U.incl = f := Mor.Monic.iso_hom ..
    rw [← ef] at hf a
    have he := (h.strict_incl_iff _).mpr hf
    exact ⟨e, he.strictIso (fun x =>
      (h.obs_incl he x).symm.trans ((a x).trans ((len _).iso e))), ef⟩

theorem iso_quotBundle_iff (f : Mor A.gen B.gen) :
    (∃ e, h.quotBundle.StrictIso B e ∧ U.proj ≫ₐ e.hom = f) ↔
      A.Strict B f ∧ f.ker = U ∧ ∀ x : Point R, A.obsRank B x f = B.rank := by
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨(h.strict_proj_iff _).mp he.hom,
      (e.hom_monic.ker_seq _).trans U.ker_proj,
      fun x => (h.obs_proj he.hom x).trans (iso_obs he x)⟩
  · rintro ⟨hf, r, a⟩
    have hm := (len_faithful _).epic_iff.mpr
      ((Point.obsRank_generic hf.rat).symm.trans (a _))
    let e := U.proj_epic.iso hm (U.ker_proj.trans r.symm)
    have ef : U.proj ≫ₐ e.hom = f := Mor.Epic.iso_hom ..
    rw [← ef] at hf a
    have he := (h.strict_proj_iff _).mpr hf
    exact ⟨e, he.strictIso (fun x => (h.obs_proj he x).symm.trans (a x)), ef⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rational
