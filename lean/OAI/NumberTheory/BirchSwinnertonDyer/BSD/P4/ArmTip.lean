module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Stencil

/-!
# Temporary interval-star gauges

Use an index set where the endpoint parameter (pole for sections, or
place and depths for bands) ranges universally. Give this the basic budget
for the size augmented by log-volume of the parameters. Then:

* there are layouts in light windows, recognizing the cells locally;
* all tests for strict gauges (at light budgets increasing size)
  are covered by this family.

Thus choose gauges by the general cell tint lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Log Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory

variable {I J : Type} {C : Context} {u : I → ℝ} {s : I → Set ℝ} {D : I → Dart}

namespace WX.WireBox.Stable
variable {W : WX C} {x : W.WireBox} (h : x.Stable)
include h

lemma holdingE (a : W.Cap) : (x.boxE a).Holding := by
  intro _ r
  have g := (h (W.substep r)).blank
  rw [Step.box,boxE_tray]
  exact g

lemma holdingB (v : W.Plc) (k l : W.Depth) : (x.boxB v k l).Holding := by
  intro _ r
  let t := W.substep r
  have m := (Box.Same.match_iff ..).mp ((t.match_wireBox x).boxB v k l)
  exact ((h t).band ..).blank.same m.symm.toSame

end WX.WireBox.Stable

namespace Dart

namespace Display

variable {X : I → TreeWireData} (h : Display C u X)
include h

lemma tintableE {a : I → Pole (Place ℚ)} (ma : PoleCtrl u a)
    (ha : ∀ i, (X i).High (a i)) :
    TCell.Tintable C (.basic u) (fun i => (X i).cellE (a i))
      (fun i => (X i).support) := by
  refine TCell.Tintable.locally (h.test id (Lin.refl u) ?_)
  intro V r W range support x st y
  let a' : W.Cap := ⟨a ∘ r,(ma.comp r).mono W.b.v_lin⟩
  exact WX.Box.Recognizes.tintable
    ⟨st.valid.soundE ((y.high a').mpr fun _ => ha _),
      fun i => (h.valid (r i)).high _ (ha _),
      y.support,fun i => y.addrE i a',support⟩ range

lemma tintableB {v : I → Place ℚ} {a b : I → ℝ}
    (mv : ExpLin u (Place.sizeR ∘ v)) (ma : ExpLin u a) (mb : ExpLin u b) :
    TCell.Tintable C (.basic u) (fun i => (X i).cellB (v i) (a i) (b i))
      (fun i => (X i).support) := by
  refine TCell.Tintable.locally (h.test id (Lin.refl u) ?_)
  intro V r W range support x st y
  let v' : W.Plc := ⟨v ∘ r,(mv.comp r).mono W.b.v_lin⟩
  let a' : W.Depth := ⟨a ∘ r,(ma.comp r).mono W.b.v_lin⟩
  let b' : W.Depth := ⟨b ∘ r,(mb.comp r).mono W.b.v_lin⟩
  exact WX.Box.Recognizes.tintable
    ⟨st.valid.band v' a' b',fun i => (h.valid (r i)).band ..,
      y.support,fun i => y.addrB i v' a' b',support⟩ range

omit h in
private lemma linLe_basic {v : J → ℝ} {b : Budget J} (light : b.Light) (p : Lin b.u v) :
    (Budget.basic v).LinLe b := light.linLe_iff.mpr (by
  simp_rw [show (Budget.basic v).u = (fun i => 1 + |v i|) from funext (Budget.basic_u _)]
  exact (Lin.const ..).add p.abs)

/-- Existence of temporary gauges good on every light test. -/
theorem exists_coated : ∃ wire : I → TreeWire C,
    (∀ i, (wire i).toTreeWireData = X i) ∧ Coated u wire := by
  classical

  -- Sections: universal high pole.
  let M := Σ i, {a // (X i).High a}
  let a (j : M) := j.2.val
  let uM := bulk (u ∘ Sigma.fst) (height Place.sizeR ∘ a)
  obtain ⟨g,tE⟩ := tintableE (h.reindex _ (Lin.refl uM).unbulk)
    ((Lin.refl uM).unbulk_right : PoleCtrl uM a) (fun j => j.2.property)

  -- Bands: universal place and depths.
  let N := I × Place ℚ × ℝ × ℝ
  let v (j : N) := j.2.1
  let x (j : N) := j.2.2.1
  let y (j : N) := j.2.2.2
  let uN := bulk (bulk (bulk (u ∘ Prod.fst) (Place.sizeR ∘ v)) x) y
  have z := Lin.refl uN
  obtain ⟨g',tB⟩ := tintableB (h.reindex _ z.unbulk.unbulk.unbulk)
    z.unbulk.unbulk.unbulk_right z.unbulk.unbulk_right z.unbulk_right

  let wire (i) : TreeWire C :=
    ⟨X i,
      fun a => if ha : (X i).High a then g ⟨i,a,ha⟩ else Gauge.id _,
      fun v x y => g' (i,v,x,y)⟩
  have ge (j : M) : (wire j.1).basisE (a j) = g j :=
    dite_eq_left j.2.property
  have valid (i) : (wire i).Valid := by
    refine ⟨h.valid i, ?_, fun v x y => (tB.valid (i,v,x,y)).basis⟩
    intro a ha
    rw [show (wire i).basisE a = _ from ge ⟨i,a,ha⟩]
    exact (tE.valid _).basis
  have e : Dress.Tint (.basic uM) (fun j => (wire j.1).dressE (a j)) := by
    unfold TreeWire.dressE
    simp_rw [Gauge.mask_eq _ (valid _),ge]
    exact tE
  have f : Dress.Tint (.basic uN) (fun j => (wire j.1).dressB (v j) (x j) (y j)) := by
    unfold TreeWire.dressB
    simp_rw [Gauge.mask_eq _ (valid _)]
    exact tB

  refine ⟨wire,fun _ => rfl,h,valid,?_⟩
  intro W _ r light lin st c
  constructor
  · intro t ht
    exact e.strict (fun i => ⟨r i,t i,(c.high t).mp ht i⟩)
      (linLe_basic light (lin.bulk (show PoleCtrl _ t from t.2)))
      (WX.WireBox.Stable.holdingE st t) (c.capturesE _ ht)
  · intro v a b
    exact f.strict (fun i => (r i,v i,a i,b i))
      (linLe_basic light (((lin.bulk v.ctrl).bulk a.2).bulk b.2))
      (WX.WireBox.Stable.holdingB st v a b) (c.capturesB ..)

end Display
end Dart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
