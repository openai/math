module

public import OAI.AlgebraicGeometry.ZilberPink.AG.QLocal
public import OAI.AlgebraicGeometry.ZilberPink.AG.Line

/-!
# Evaluating raw functions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Filter

variable {X Y : Type} [Var X] [Var Y] {x : X}

def rawVal (x : X) : (model X).X.Raw →+* ℂ :=
  (points X x).val.eval

lemma Morph.rawVal_map {f : X → Y} (h : Morph f) (x : X) (s : (model Y).X.Raw) :
    rawVal x (h.arrow.hom.rawMap s) = rawVal (f x) s := by
  rw [rawVal,rawVal,← Scheme.pt.eval_pt, ← h.arrow_points]
  rfl

lemma morph_rawVal {s : (model X).X.Raw}
    (h : ∀ x, (model X).X.RegAt x s) :
    Morph (fun x => rawVal x s) := by
  have k : (model X).X.RegOn (⊤ : (model X).X.Opens) s := fun x _ => h x
  exact (morph_valΓ k.sectionOf).congr fun x => by
    rw [valΓ, ← Scheme.pt.evalOs_germOs_top]
    exact congrArg (points X x).val.evalOs (k.germOs_sectionOf _ _)

lemma morphAt_rawVal {s : (model X).X.Raw} (h : (model X).X.RegAt (supp x) s) :
    MorphAt (fun x => rawVal x s) x := by
  let V := {x | (model X).X.RegAt x s}
  have hV : IsOpen V := isOpen_iff_mem_nhds.mpr (fun _ k => Scheme.RegAt.eventually k)
  let t := supp ⁻¹' V
  have ht : ZO t := ⟨_,hV,rfl⟩
  have : Fact (ZLC t) := ⟨ht.zlc⟩
  apply MorphAt.mk ht h
  refine (morph_rawVal ?_).congr (fun y => morph_val.rawVal_map y s)
  intro y
  apply Scheme.RegAt.map
  have e : range (morph_val (s := t)).arrow.hom = V := by
    rw [← sch_range, Subtype.range_val]
    exact sch_preimage_supp (constr_open hV)
  exact e.subset (mem_range_self y)

lemma rawVal_ne_zero (x : X) (s) : rawVal x s ≠ 0 ↔ IsUnit (s (supp x)) := by
  rw [rawVal,Scheme.pt.eval_def, ← isUnit_iff_ne_zero,isUnit_map_iff]
  rfl

lemma tendsto_supp : Tendsto supp (znhds x) (𝓝 (supp x)) :=
  @Continuous.tendsto _ _ (zar X) _ _ continuous_induced_dom _

variable [QForm X]

def qrawVal (x : X) : (qmodel X).X.Raw →+* ℂ :=
  (qpoints X x).val.eval

lemma qrawVal_ne_zero (x : X) (s) : qrawVal x s ≠ 0 ↔ IsUnit (s (qsupp x)) := by
  rw [qrawVal, Scheme.pt.eval_def, ← isUnit_iff_ne_zero,isUnit_map_iff]
  rfl

lemma tendsto_qsupp : Tendsto qsupp (qnhds x) (𝓝 (qsupp x)) :=
  @Continuous.tendsto _ _ (qzar X) _ _ continuous_induced_dom _

lemma qrawVal_eq (x : X) (s) : qrawVal x s = rawVal x ((qcart X).hom.rawMap s) :=
  Scheme.pt.eval_pt ..

lemma qmorphAt_qrawVal {s : (qmodel X).X.Raw} (h : (qmodel X).X.RegAt (qsupp x) s) :
    QMorphAt (fun x => qrawVal x s) x := by
  filter_upwards [tendsto_qsupp.eventually h.eventually] with y hy
  constructor
  · rw [qsupp_eq] at hy
    simp only [qrawVal_eq]
    exact morphAt_rawVal (Scheme.RegAt.map _ _ hy)
  · intro σ
    rw [qconj_complex,qrawVal,qrawVal,qpoints_qconj,Scheme.pt.eval_map]
    rfl

end OAI.AlgebraicGeometry.ZilberPink.AG
