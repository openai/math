module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Carrier

/-!
# Sharp presentations in light tests

A *displayed* family of wire data has locally (after finite partition)
a sharp presentation stable under steps of windows. Sharp: axis range
exactly footprint, support exactly spread.

Sizes here are in linear units; also allow linear testing
(reindexing at larger size). Budgets always light.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart

open Log Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory

variable {I J : Type} {C : Context} {u : I → ℝ} {s : I → Set ℝ} {D : I → Dart}

/-- Adjoin an endpoint parameter to size via its log-volume. -/
abbrev bulk (u f : I → ℝ) (i : I) : ℝ :=
  max |u i| |ell (f i)|

variable {w f : I → ℝ}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Lin.unbulk (h : Lin w (bulk u f)) : Lin w u :=
  h.of_le' fun _ => le_max_left ..

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Lin.unbulk_right (h : Lin w (bulk u f)) : ExpLin w f :=
  h.of_le' fun _ => le_max_right ..

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Lin.bulk (h : Lin w u) (hf : ExpLin w f) : Lin w (bulk u f) :=
  h.abs.max hf.ell.abs

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Poly.bulk (h : Poly w u) (hf : Moderate w f) : Poly w (bulk u f) :=
  h.abs.max hf.ell.abs

/-- Locally stable sharp presentations of valid wire data. -/
structure Display (C : Context) (u : I → ℝ) (X : I → TreeWireData) : Prop where
  valid (i) : (X i).Valid C
  test {J : Type} {v : J → ℝ} {P : ∀ {K : Type}, (K → J) → Prop}
    (r : J → I) (lin : Lin v (u ∘ r))
    (go : ∀ (V : WX C) (p : V.α → J), let W := V.pull id (.basic (v ∘ p))
      (∀ i, W.range i = (X (r (p i))).support) →
      (∀ i, W.support i = C.model.spread (X (r (p i))).support) →
      ∀ x : W.WireBox, x.Stable → x.Shows (X ∘ r ∘ p) → P p) :
    Locally P

variable {X : I → TreeWireData}

lemma Display.reindex (h : Display C u X) (r : J → I) {v : J → ℝ}
    (lin : Lin v (u ∘ r)) :
    Display C v (X ∘ r) :=
  ⟨fun _ => h.valid _,fun p l g => h.test (r ∘ p) (l.trans (lin.comp p)) g⟩

lemma display_show {W : WX C} {x : W.WireBox} {X : W.α → TreeWireData}
    (h : x.Shows X) (st : x.Stable) (val : ∀ i, (X i).Valid C)
    (range : ∀ i, W.range i = (X i).support)
    (support : ∀ i, W.support i = C.model.spread (X i).support) :
    Display C W.b.u X := by
  refine ⟨val,?_⟩
  intro J v P r lin go
  refine Locally.all ?_
  intro K _ p
  let b := Budget.basic (v ∘ p)
  let t := W.pullStep (r ∘ p) b ((Budget.light_basic _).linLe_iff.mpr
    (b.v_lin.trans (lin.comp p)))
  exact go (W.pull (r ∘ p) b) p (fun _ => range _) (fun _ => support _)
    _ (st.step (t.match_wireBox x)) (h.step t)

/-- Displayed; gauges strictly good at light tests. -/
structure Coated (u : I → ℝ) (X : I → TreeWire C) : Prop where
  display : Display C u (fun i => (X i).toTreeWireData)
  valid (i) : (X i).Valid
  strict {W : WX C} {x : W.WireBox} (r : W.α → I)
    (light : W.b.Light) (lin : Lin W.b.u (u ∘ r))
    (st : x.Stable) (h : x.Records (X ∘ r)) : h.Strict

namespace Coated

variable {Y : I → TreeWire C} (h : Coated u Y)
include h

lemma reindex (r : J → I) {v : J → ℝ} (lin : Lin v (u ∘ r)) :
    Coated v (Y ∘ r) :=
  ⟨h.display.reindex r lin, fun _ => h.valid _,
    fun p l c => h.strict (r ∘ p) l (c.trans (lin.comp p))⟩

lemma «local» {P : ∀ {J : Type}, (J → I) → Prop}
    (go : ∀ (V : WX C) (r : V.α → I), let W := V.pull id (.basic (u ∘ r))
      (∀ i, W.range i = (Y (r i)).support) →
      (∀ i, W.support i = C.model.spread (Y (r i)).support) →
      ∀ x : W.WireBox, ∀ p : x.Records (Y ∘ r), p.Strict → P r) :
    Locally P := by
  refine h.display.test id (Lin.refl u) ?_
  intro V r W rg s x st showY
  exact go V r rg s x ⟨showY,st.valid,fun _ => h.valid _⟩
    (h.strict (W:=W) (x:=x) r (Budget.light_basic _) W.b.v_lin st _)

end Coated

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart
