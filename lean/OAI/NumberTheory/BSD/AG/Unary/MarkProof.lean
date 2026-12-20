module
import OAI.NumberTheory.BSD.AG.Widths.Add
public import OAI.NumberTheory.BSD.AG.Unary.MarkDefs
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Metric.Bridge
public import OAI.NumberTheory.BSD.AG.Metric.PointAPI

/-!
# Proof of unary comparison on ordinary markers
-/

set_option autoImplicit false
-- Avoid expensive failed scalar restriction searches on MarkVal.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem

namespace OAI.NumberTheory.BSD.AG
open RankCircuits RankCircuits.EC ShaFiniteness stage

private theorem basis_aux {G : Geo} {n : ℕ} {M ι : Type}
    [AddCommGroup M] [Module Kalg M] [Fintype ι]
    (b : Module.Basis ι ℂ (Sects G 1 n))
    (hb : ∀ j, Covariant (fun g => G.auto g) alg (b j).val)
    (S : M →ₗ[Kalg] (Pt → ℂ)) (hS : ∀ x, S x ∈ Sects G 1 n)
    (hi : Function.Injective S)
    (hc : ∀ x, Covariant (fun g => G.auto g) alg (S x))
    (a : ι → M) (ha : ∀ j, S (a j) = (b j).val) :
    ∃ d : Module.Basis ι Kalg M, ∀ j, S (d j) = (b j).val := by
  have transport (c : ι → Kalg) : S (∑ j, c j • a j) =
      (b.equivFun.symm (fun j => (c j : ℂ))).val := by
    rw [map_sum, Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ha]
    rfl
  have hind : LinearIndependent Kalg a := by
    refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
    have e := transport c
    rw [hc, map_zero] at e
    have h : (fun j => (c j : ℂ)) = 0 :=
      b.equivFun.symm.injective ((Subtype.ext e.symm).trans (map_zero _).symm)
    exact Subtype.ext (congrFun h j)
  have hspan : ⊤ ≤ Submodule.span Kalg (Set.range a) := by
    intro x _
    let y : Sects G 1 n := ⟨S x, hS x⟩
    have mem : ∀ j, b.equivFun y j ∈ alg := by
      rw [← covariant_iff b hb, b.equivFun.symm_apply_apply]
      exact hc x
    let c : ι → Kalg := fun j => ⟨_, mem j⟩
    have eq : ∑ j, c j • a j = x := hi <|
      (transport c).trans (congrArg Subtype.val (b.equivFun.symm_apply_apply y))
    rw [← eq]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  exact ⟨Module.Basis.mk hind hspan, by simpa⟩

section Core

private theorem in_sq (i : Axis) (n : ℕ) : (n • i.sq).In {i} :=
  (FMat.In.sq (Finset.mem_singleton_self i)).smul _

variable {E : Geo} {i : Axis} {n : ℕ}

private theorem realized_eq' [GradeAPI] [EncodeAPI] :
    realized (uLine E Kalg i n) = sections E false (n • i.sq) := by
  rw [← realized_line E (i.rawWidth.nsmul n) (in_sq ..), line_axis_nsmul, uLine]

private theorem enc [EncodeAPI] {r}
    (hr : (uLine E Kalg i n).Section r) :
    toS E i n (encode (uLine E Kalg i n) r) = stage.toSF E Kalg i r := by
  rw [toS_eq, decode_encode hr]

variable [Curve.ToSFAPI]

private theorem mem (s : MarkVal) :
    toS E i n s ∈ Sects (i.color.geo E) 1 n := by
  rw [toS_eq]
  exact toSF_mem (decode_section _ _)

private theorem cov (s : MarkVal) :
    Covariant (fun g => (i.color.geo E).auto g) alg (toS E i n s) :=
  (toSF_cov alg (mem s)).mpr ⟨_, decode_section _ _, (toS_eq ..).symm⟩

variable [GradeAPI] [EncodeAPI]

private theorem inj {s t}
    (hs : s ∈ sections E false (n • i.sq))
    (ht : t ∈ sections E false (n • i.sq)) :
    toS E i n s = toS E i n t → s = t := by
  rw [← realized_eq'] at hs ht
  rw [toS_eq, toS_eq]
  intro h
  have h' := toSF_inj (algebraMap Kalg ℂ).injective (decode_section _ _) (decode_section _ _) h
  rw [← encode_decode hs, ← encode_decode ht, h']

private theorem inv {f} (hf : f ∈ Sects (i.color.geo E) 1 n)
    (hc : Covariant (fun g => (i.color.geo E).auto g) alg f) :
    toS E i n (ofS E i n f) = f := by
  obtain ⟨r,hr,rfl⟩ := (toSF_cov alg hf).mp hc
  refine toS_ofS_of_eq E i n ?_ (enc hr)
  rw [← realized_eq']
  exact encode_mem hr

public theorem toSAPI [Curve.ThetaAPI] : ToSAPI where
  realized_uLine _ _ _ := realized_eq'
  toS_mem _ _ _ := mem
  toS_cov _ _ _ := cov
  toS_encode := enc
  toS_markZ E i := by
    rw [toS_eq, uLine, one_smul, ← encode_markZ E false (Finset.mem_singleton_self i),
      decode_encode (Curve.section_pull_Z _)]
    exact (toSF_coordBase E Kalg i ((Hom.snd _ _).val (Curve.Z _))).trans (Curve.toSF_Z ..)
  toS_markX E i := by
    rw [toS_eq, uLine, ← encode_markX E false (Finset.mem_singleton_self i),
      decode_encode (Curve.section_pull_X _)]
    exact (toSF_coordBase E Kalg i ((Hom.snd _ _).val (Curve.X _))).trans (Curve.toSF_X ..)
  toS_markY E i := by
    rw [toS_eq, uLine, ← encode_markY E false (Finset.mem_singleton_self i),
      decode_encode (Curve.section_pull_Y _)]
    exact (toSF_coordBase E Kalg i ((Hom.snd _ _).val (Curve.Y _))).trans (Curve.toSF_Y ..)
  toS_one E i := by rw [toS_eq, uLine, zero_smul, decode_one, map_one]
  toS_mul hs ht := by
    rw [← realized_eq'] at hs ht
    rw [toS_eq, toS_eq, toS_eq, uLine, add_smul, decode_mul hs ht, map_mul]
  toS_pow hs k := by
    rw [← realized_eq'] at hs
    rw [toS_eq, toS_eq, uLine, mul_smul, decode_pow hs, map_pow]
  toS_inj := inj
  toS_ofS := inv
  ofS_toS hs := inj (ofS_mem ..) hs (inv (mem _) (cov _))
  basis {E i n _ _} b hb :=
    basis_aux b hb (toS E i n ∘ₗ (sections E false (n • i.sq)).subtype)
      (fun x => mem _) (fun x y e => Subtype.ext (inj x.prop y.prop e)) (fun x => cov _)
      (fun j => ⟨_, ofS_mem E i n (b j).val⟩) (fun j => inv (b j).prop (hb j))

end Core

section SupNorm

variable [MetricAPI] [Curve.PtAPI]

public theorem stage.supS_toSF (E : Geo) (A : Type) [CommRing A] [Algebra A ℂ]
    (i : Axis) (n : ℕ) (w : World) (r : Val (stage E A false {i})) :
    supS (i.color.geo E) n w (toSF E A i r) =
      sNorm (uLine E A i n) (algebraMap A ℂ) w r := by
  let G := i.color.geo E
  let e := algebraMap A ℂ
  let f (P : Pt) := axis E A i (R := .of ℂ) (e, Curve.ofPt G P)
  unfold supS sNorm
  refine Function.Surjective.iSup_congr (fun P => (f P).2) ?_ ?_
  · intro x
    let p : stage E A false {i} (.of ℂ) := (e, x)
    refine ⟨Curve.toPt G (coord E A false {i} i p), ?_⟩
    dsimp only [f]
    rw [Curve.ofPt_toPt]
    change (((axis ..).comp (coordBase ..)) p).2 = x
    rw [axis_comp_coordBase_singleton]
    rfl
  · intro P
    change fee _ _ r (f P) = _
    rw [fee, uLine, metric_nsmul (.theta_coord i), metric_theta_coord, feeS,
      one_smul, toSF_apply]
    dsimp only [f, G]
    rw [coord_axis, Curve.toPt_ofPt]

public theorem toSSupAPI [GradeAPI] [SupOrdBridge] : ToSSupAPI where
  supS_toS E i n w s := by
    rw [supOrd_eq_decode_line E (i.rawWidth.nsmul n) (in_sq ..), line_axis_nsmul,
      toS_eq, stage.supS_toSF, uLine]

end SupNorm
end OAI.NumberTheory.BSD.AG
