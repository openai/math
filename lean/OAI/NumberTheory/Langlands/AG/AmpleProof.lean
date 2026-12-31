module

public import OAI.NumberTheory.Langlands.AG.Pic.Relative
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.Affinization

import OAI.NumberTheory.Langlands.AG.Small
import OAI.NumberTheory.Langlands.AG.AmpleLocalization

/-!
# Quasi-affines, and proof of the ample API
-/

public section

open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space QC

section

variable {k : Type} [CommRing k] {X Y : Space k} [ProjFacts k]
  [TargetLocal (k := k) Affine]

lemma IsAffinization.openImm {f : X ⟶ Y} (hf : IsAffinization f) (hx : IsQuasiAffine X) :
    OpenImm f := by
  have hp : Pic.IsAmple (0 : Pic X) := Pic.isAmple_cls.mpr hx.ample_one
  have := hp.qcSepScheme
  have := hf.isAffine.qcSepScheme
  have : QcqsScheme X := ⟨inferInstance, (QcSepScheme.sep X).quasiSeparated⟩
  have : QcqsScheme Y := ⟨inferInstance, (QcSepScheme.sep Y).quasiSeparated⟩
  suffices ∃ (U : Space k) (a : X ⟶ U) (i : U ⟶ Y), OpenImm i ∧ a ≫ i = f ∧ OpenImm a by
    obtain ⟨_, _, _, hi, rfl, ha⟩ := this
    exact ha.comp hi
  refine TargetLocal.factor_image OpenImm (relZariski _) fun p => ?_
  obtain ⟨_, ⟨n, _, hc⟩, hp, ha⟩ := hp.positive p
  rw [smul_zero, ← Line.cls_one, Pic.cut_cls] at hc
  obtain ⟨s, rfl⟩ := hc
  obtain ⟨t, rfl⟩ := hf.bijective.surjective s
  rw [Sec.nonvanishing_pullAlgHom] at hp ha
  have ht : OpenImm t.away.ι := Sec.awayOpenImm (L := Line.one Y) t
  refine ⟨_, _, ht, (range_ptMap_onSet _).ge hp, ?_⟩
  let sq := pb.isPullback f t.away.ι
  have hs : IsAffinization (pb.snd f t.away.ι) := by
    have := extensionAPI
    exact ⟨(Sec.affineAway (L := Line.one Y) t).isAffine hf.isAffine,
      bijective_pull_away hf.bijective t sq.w (ht.pb_fst f) ht (range_ptMap_onSet _)
      (sq.range_ptMap.trans (congrArg _ (range_ptMap_onSet _)))⟩
  have := hs.isIso (ha.pullback sq.flip)
  exact .of_isIso _

lemma qa_gamma_open (hx : IsQuasiAffine X) : OpenImm X.toGamma := by
  have := hx.ample_one.isScheme
  exact X.isAffinization_toGamma.openImm hx

end

open Pic

section
variable {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X}

lemma Ample.pic (h : Ample L) : IsAmple L.cls := isAmple_cls.mpr h
lemma Pic.IsAmple.line (h : IsAmple L.cls) : Ample L := isAmple_cls.mp h
lemma RelAmple.pic (h : RelAmple f L) : IsRelAmple f L.cls := isRelAmple_cls.mpr h
lemma Pic.IsRelAmple.line (h : IsRelAmple f L.cls) : RelAmple f L := isRelAmple_cls.mp h
lemma IsQuasiAffine.pic (h : IsQuasiAffine X) : IsAmple (0 : Pic X) := h.ample_one.pic
lemma QuasiAffine.pic (h : QuasiAffine f) : IsRelAmple f 0 := isRelAmple_zero.mpr h
end

theorem proveAmpleAPI
    [∀ (k : Type) [CommRing k], ProjFacts k]
    [∀ (k : Type) [CommRing k], TargetLocal (k := k) Affine]
    [∀ (k : Type) [CommRing k], TargetLocal (k := k) Separated] :
    AmpleAPI where
  of_iso := ample_iso
  pow_iff := ample_pow_iff
  qcSepScheme h := h.pic.qcSepScheme
  is_affine_ample h _ := (isAmple_affine h _).line
  pull_affine h a := isAmple_cls.mp (h.pic.pull_affine a)
  basis h _ _ ho hp := by
    obtain ⟨_, hc, hp, hs, ha⟩ := h.pic.basis ho hp
    obtain ⟨_, _, hn, rfl⟩ := pCut_cls.mp hc
    exact ⟨_, _, hn, hp, hs, ha.affine⟩
  eventually_generated h :=
    have := h.pic.qcSepScheme
    SectionExtension.eventually_generated (sectionExtension _) h
  eventually_line h M := by
    simp only [← isAmple_cls, Line.cls_mul, Line.cls_pow]
    exact h.pic.perturb M.cls
  mul_generated h g := isAmple_cls.mp (h.pic.add_free (free_cls.mpr g))
  mul h h' := isAmple_cls.mp (h.pic.add h'.pic)
  generated_finite h := h.exists_finite

  rel_of_iso h e := by rwa [← isRelAmple_cls, ← Line.cls_eq e, isRelAmple_cls]
  rel_pow_iff hn := by simp only [← isRelAmple_cls, Line.cls_pow, isRelAmple_pos_iff hn]
  rel_quasiCompact h := h.pic.quasiCompact
  rel_separated h := h.pic.separated
  rel_mul_generated h g := isRelAmple_cls.mp (h.pic.add_free (free_cls.mpr g))
  rel_mul h h' := isRelAmple_cls.mp (h.pic.add h'.pic)
  rel_of_comp h s := (h.pic.of_comp s).line
  relAmple h s := (IsRelAmple.of_ample h.pic s).line
  rel_of_local hz h := by
    refine (isRelAmple_of_local hz ?_).line
    intro q
    obtain ⟨_, _, hj, hq, ha⟩ := h q
    exact ⟨_, _, hj, hq, ha.pic⟩
  rel_mul_pull h N := isRelAmple_cls.mp (h.pic.add_pull N.cls)
  rel_eventually_line h _ _ M := by
    simp only [← isRelAmple_cls, Line.cls_mul, Line.cls_pow]
    exact h.pic.perturb M.cls
  rel_eventually_ample h a := by
    simp only [← isAmple_cls, Line.cls_mul, Line.cls_pow]
    exact h.pic.eventually_isAmple a.pic
  rel_eventually_comp h a _ _ := by
    simp only [← isRelAmple_cls, Line.cls_mul, Line.cls_pow]
    exact h.pic.eventually_comp a.pic
  rel_pb_mul h a _ _ sq := isRelAmple_cls.mp (h.pic.product a.pic sq)
  is_quasi_affine_ample h _ := (isAmple_all h.pic _).line
  is_quasi_affine_generated h :=
    have := h.pic.qcSepScheme
    SectionExtension.generated_of_zero (sectionExtension _) h.pic.positive
  is_quasi_affine_openImm h := ⟨_, _, qa_gamma_open h⟩
  is_affine_isQuasiAffine h := isAmple_cls.mp (isAmple_affine h _)
  affine_quasiAffine h := isRelAmple_zero.mp (.of_affine h _)
  immersion_quasiAffine h q := isRelAmple_zero.mp (isRelAmple_zero_of_immersion h q)
  quasi_affine_comp a h := isRelAmple_zero.mp (by simpa only [map_zero] using h.pic.pull a.pic)
  quasi_affine_relAmple h _ := (h.pic.all _).line
  rel_pull h a := isRelAmple_cls.mp (h.pic.pull a.pic)
  pull h a := isAmple_cls.mp (h.pic.pull a.pic)
  pull_open h o q := isAmple_cls.mp (h.pic.pull_open o q)
  rel_affine_away h u s := h.pic.affine_away u s.cut.pCut
  rel_affine_of_finite h u _ := h.pic.affine_of_finite u
  avoid h _ _ f o s := by
    obtain ⟨_, hc, hsub, hv⟩ := h.pic.avoid f o s
    obtain ⟨_, _, hn, rfl⟩ := pCut_cls.mp hc
    exact ⟨_, _, hn, hv, hsub⟩

end OAI.NumberTheory.Langlands.AG
