module

public import OAI.NumberTheory.Langlands.ED.EP.Powers
public import OAI.NumberTheory.Langlands.ED.TowerLimit
public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI
import OAI.NumberTheory.Langlands.AG.InvSystem.Integral
import OAI.NumberTheory.Langlands.AG.ChartFin
import OAI.NumberTheory.Langlands.AG.FpqcDesc
import OAI.NumberTheory.Langlands.AG.QC.TensorHom
import OAI.NumberTheory.Langlands.AG.BundTensor
import Mathlib.LinearAlgebra.Countable

/-! # Geometry of the inverse limit -/

namespace OAI.NumberTheory.Langlands.ED

open _root_.CategoryTheory AG Space QC

variable [Curve] [OriginData] [CurveLaw] (d : Type) [Fintype d]

public lemma EP.qcSep : QcSepScheme (EP d) :=
  QcSepScheme.of_base (EP.proper d).finiteType.locallyFiniteType.representable
    (EP.proper d).finiteType.quasiCompact (EP.proper d).separated

namespace TE

public lemma transition {n m : Level} (a : n ≤ m) : FiniteMap ((system d).map a) :=
  EP.finite_mul _ _ (Nat.cast_ne_zero.mpr (Level.div_pos a).ne')

public lemma integral (i : Level) : IntegralMap (proj i (d := d)) :=
  isLimit.integralMap i (fun a => (transition d a).integralMap)

public lemma qcSep : QcSepScheme (TE d) :=
  have : QcSepScheme ((system d).obj 1) := EP.qcSep d
  (integral d 1).affine.qcSepScheme

public lemma universallyClosed : UniversallyClosed (toPt (TE d)) :=
  (integral d 1).universallyClosed.comp (EP.proper d).universallyClosed

public lemma isAffineLimit : (system d).IsAffineLimit proj where
  toIsLimit := isLimit
  stage _ :=
    have := EP.qcSep d
    show QcqsScheme (EP d) from
    { compact := inferInstance
      quasiSeparated := QcSepScheme.separated.quasiSeparated }
  transition a := (transition d a).affine

section
variable [AffineLimitLaw]

public lemma constants : Function.Surjective (algebraMap K0 (unit (TE d)).Sec) := by
  intro s
  let h := isAffineLimit d
  obtain ⟨j, a, t, rfl⟩ := h.law.lift_sec (i := 1) (M := unit _) s
  obtain ⟨c, hc⟩ := EP.constants d t
  refine ⟨c, ?_⟩
  have e : t = ((algebraMap K0 (unit ((system d).obj 1)).Sec) c).pull ((system d).map a) :=
    hc.symm
  rw [e, Sec.res_pull]
  rfl

@[expose] public def projection (j : Level) : TE d ⟶ EP d := proj j

/-- Descend a section of a line. -/
public lemma descend (L : Line (TE d)) (s : L.sheaf.Sec) :
    ∃ (j : Level) (M : Line (EP d)) (t : M.sheaf.Sec)
      (e : L.sheaf ≅ (pull (projection d j)).obj M.sheaf),
      s.map e.hom = t.pull (projection d j) := by
  let h := isAffineLimit d
  obtain ⟨i, M, hm, ⟨e⟩⟩ := h.law.lift_bundle_rank L.isLine
  obtain ⟨j, a, t, ht⟩ := h.law.lift_sec (s.map e.inv)
  let g := pullEq (h.comm a) M
  refine ⟨j, ⟨_, hm.pull ((system d).map a)⟩, t, e.symm ≪≫ g.symm, ?_⟩
  rw [Sec.res_eq] at ht
  exact (congrArg (Sec.map g.inv) ht.symm).trans (Sec.map_inv_hom ..)

/-- Vanishing criterion for sections of lines. -/
public lemma section_zero (L : Line (TE d)) (s : L.sheaf.Sec)
    (Z : Set (TE d (baseAlg K0)))
    (hz : ∀ i : Level, Dense (ratPt '' ((projection d i).app '' Z)))
    (hs : ∀ z ∈ Z, s.eval z = 0) : s = 0 := by
  obtain ⟨j, M, t, e, w⟩ := descend d L s
  have : t = 0 := M.zero_of_dense_zeroSet t (EP.reduced d) ((hz j).mono (by
    rintro _ ⟨_, ⟨z, h, rfl⟩, rfl⟩
    apply Sec.mem_zeroSet
    change (t.pull _).eval z = 0
    rw [← w, Sec.eval_map, hs z h, Hom.app_zero]))
  apply (Sec.bijective_map e.hom).1
  simp [w, this]

end

private lemma countable_stage (M : QC (EP d)) (hm : M.IsBundle) : Countable M.Sec := by
  have := EP.qcSep d
  obtain ⟨n, c, h⟩ := Chart.fin_cover (EP d)
  have hc : ZarJoint (fun i => (c i).ι) := ZarJoint.of_open (fun i => (c i).openImm)
    (by simpa only [Chart.range_ptMap] using h)
  have (i : Fin n) : Countable (M.obj (c i).x) := by
    obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
      ((EP.proper d).finiteType.locallyFiniteType.ft_chart_rat (c i).isChart)
    have : Countable (MvPolynomial (Fin n) K0) :=
      (MvPolynomial.basisMonomials (Fin n) K0).repr.injective.countable
    have : Countable (c i).A := hf.countable
    have : Module.Finite (c i).A (M.obj (c i).x) := (hm _).1
    exact Finsupp.Countable.of_moduleFinite (R := (c i).A)
  refine Function.Injective.countable (f := fun s i => s.eval (c i).x) ?_
  intro s t he
  refine hc.fpqc.sec_ext fun i => Sec.ext fun _ φ => ?_
  change s.eval ((EP d).map φ (c i).x) = t.eval ((EP d).map φ (c i).x)
  rw [← s.naturality φ rfl, ← t.naturality φ rfl, show s.eval (c i).x = _ from congrFun he i]

variable [AffineLimitLaw]

public lemma countable_sec {M : QC (TE d)} (hm : M.IsBundle) : Countable M.Sec := by
  let h := isAffineLimit d
  obtain ⟨i, N, hn, ⟨e⟩⟩ := h.law.lift_bundle hm
  let B (j : Set.Ici i) := ((pull ((system d).map j.property)).obj N).Sec
  have (j : Set.Ici i) : Countable (B j) := countable_stage d _ (hn.pull _)
  have : Countable ((pull (proj i)).obj N).Sec :=
    Function.Surjective.countable (f := fun p : Σ j, B j =>
      Sec.res (proj p.1.val) (h.comm p.1.property) p.2) (fun s => by
        obtain ⟨j, a, t, rfl⟩ := h.law.lift_sec s
        exact ⟨⟨⟨j, a⟩, t⟩, rfl⟩)
  exact (Sec.equivOfIso e).surjective.countable

public lemma countable_hom {M N : QC (TE d)} (hm : M.IsBundle) (hn : N.IsBundle) :
    Countable (M ⟶ N) := by
  let E : Bund _ := ⟨M, hm⟩
  have := countable_sec d (hn.homObj E)
  exact (((tensorLid E.obj).symm.homCongr (Iso.refl N)).trans
    ((curryEquiv _ E N).trans (Sec.ofHomEquiv _).toEquiv)).injective.countable

end TE

end OAI.NumberTheory.Langlands.ED
