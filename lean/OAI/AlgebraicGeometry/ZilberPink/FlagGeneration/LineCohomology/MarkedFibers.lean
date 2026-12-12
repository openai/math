module

import Mathlib.Analysis.Normed.Module.Connected
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FiberTopology
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Slicing the marked family

Restriction of a covering. With Mathlib covering API and
OAI.NumberTheory.Transcendence Hall markings.
-/
open Set _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
variable {P : Plain E ι} (T : P.Strip)

lemma slice (p : P.H.Pt) (s : Set T.total.H.Mark)
    (base : ∀ x ∈ s, T.base.pt (T.total.H.loc x) = p)
    (stable : ∀ {V : Set ℂ} [PreconnectedSpace V] (g : C(V,T.total.H.Mark)),
      (∀ z, T.base.pt (T.total.H.loc (g z)) = p) →
      ∀ z w, g z ∈ s → g w ∈ s) :
    IsCoveringMapOn (fun x : s => T.total.H.loc x T.z) {z | T.Good p z} := by
  intro z hz
  obtain ⟨disc,U,hU,o,-,e,loc⟩ := T.total.H.covering (T.make p z hz)
  have oz := T.isOpenEmbedding_pair.isOpenMap U o
  have oz' := oz.preimage (continuous_const (y := p) |>.prodMk continuous_id)
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp oz' z
    ⟨_,hU,Prod.ext (T.make_base ..) (T.make_z ..)⟩
  let V := Metric.ball z r
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp
    (convex_ball z r).isPreconnected
  choose m hm cp using fun w : V => sub w.prop
  have mb (w : V) : T.base.pt (m w) = p := congrArg Prod.fst (cp w)
  have mz (w : V) : m w T.z = w := congrArg Prod.snd (cp w)
  let t (w : V) : U := ⟨m w,hm w⟩
  have cm : Continuous m := T.isOpenEmbedding_pair.isInducing.continuous_iff.mpr
    ((continuous_const.prodMk continuous_subtype_val).congr (fun w => (cp w).symm))
  have ct : Continuous t := cm.subtype_mk _
  let a w i := e.symm (t w,i)
  have av w i : T.total.H.loc (a w i) = m w := by
    rw [← loc]; unfold a; rw [e.apply_symm_apply]
  let I := {i | ∀ w, (a w i).val ∈ s}
  let f (x : s) := T.total.H.loc x T.z
  have cf : Continuous f :=
    ((Sol.continuous_apply _).comp T.total.H.loc.continuous).comp continuous_subtype_val
  let b (x : f ⁻¹' V) : V := ⟨f x,x.prop⟩
  have bx (x : f ⁻¹' V) : T.total.H.loc x.val = m (b x) :=
    T.ext_pt ((base _ x.val.prop).trans (mb _).symm) (mz (b x)).symm
  let ax (x : f ⁻¹' V) : T.total.H.loc ⁻¹' U :=
    ⟨x.val,show T.total.H.loc x.val ∈ U by rw [bx]; exact hm _⟩
  let j (x : f ⁻¹' V) := (e (ax x)).2
  have ej x : a (b x) (j x) = ax x :=
    e.symm_apply_eq.mpr (Prod.ext (Subtype.ext ((bx x).symm.trans (loc (ax x)).symm)) rfl)
  have hj x : j x ∈ I := by
    let g : C(V,T.total.H.Mark) :=
      ⟨_, continuous_subtype_val.comp (e.symm.continuous.comp
        (ct.prodMk (continuous_const (y := j x))))⟩
    intro w
    apply stable g _ (b x) w
    · change (a (b x) (j x)).val ∈ s
      rw [ej]; exact x.val.prop
    · intro v; change T.base.pt (T.total.H.loc (a v (j x))) = p
      rw [av,mb]
  let d (v : V × I) : s := ⟨a v.1 v.2,v.2.prop _⟩
  have fd (v) : f (d v) = v.1 := by
    change T.total.H.loc (a v.1 v.2) T.z = _
    rw [av,mz]
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I)
  exact ⟨inferInstance,V,Metric.mem_ball_self hr,Metric.isOpen_ball,
    Metric.isOpen_ball.preimage cf,
    { toFun := fun x => (b x,⟨j x,hj x⟩)
      invFun := fun v => ⟨d v,show f (d v) ∈ V by rw [fd]; exact v.1.prop⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (by have u := congrArg Subtype.val (ej x); exact u))
      right_inv := fun v => Prod.ext (Subtype.ext (fd v)) (Subtype.ext
        (congrArg Prod.snd (e.apply_symm_apply (t v.1,v.2.val))))
      continuous_toFun := by unfold b j ax; fun_prop
      continuous_invFun := by unfold d a; fun_prop }, fun _ => rfl⟩
