module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Carrier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DartsValid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Display.LoadCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Compact.CompactTame

/-!
# Existence of armed carriers

Compact darts are displayed. Hence the temporary gauge and frame
selection theorem applies.
-/

@[expose] public section
noncomputable section

/-!
## Local availability of layouts of interval stars

Use the precise windows of `OAI/NumberTheory/BirchSwinnertonDyer/BSD/RibbonLocal.lean`. Here Pose-local means after
partitioning the parameter index into finitely many sets. We use
basic budgets *at the given size u* (`Budget.basic u`; its `.u` may differ,
but is comparable), so all windows are light.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart

open Log Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory

variable {I J : Type} {C : Context} {u : I → ℝ} {s : I → Set ℝ} {D : I → Dart}

variable {P : ∀ {J : Type}, (J → I) → Prop}

abbrev Compact (C : Context) (D : I → Dart) : Prop :=
  BoundedCard (fun i => (D i).Y.axes C)

/-- Pose-local sharp windows for one interval-star family. -/
theorem Compact.local (k : Compact C D) (h : Ctrl C u D)
    (go : ∀ (V : WX C) (r : V.α → I), let W := V.pull id (.basic (u ∘ r))
      ∀ [Nonempty W.α],
      (∀ i, W.range i = (D (r i)).Y.axes C) →
      (∀ i, W.support i = C.model.spread ((D (r i)).Y.axes C)) →
      ∀ p q, W.Darts p q (D ∘ r) → P r) :
    Locally P := by
  let hc := h.reindex id (Budget.basic u).v_lin
  refine Ribbon.local_pose₂ k (fun i => (h.valid i).Y.subset) (b := .basic u) hc.X hc.Y
    (.inl (Budget.light_basic _)) (.inl (Budget.light_basic _))
    (fun i => (h.valid i).trim.live _) (fun _ => le_rfl) ?_
  intro V r W ne range support p q x y
  exact @go V r ne range support p q ⟨x, y, fun _ => h.valid _, h.gap.reindex r W.b.v_lin⟩

lemma Compact.reindex (k : Compact C D) (r : J → I) : Compact C (D ∘ r) := k.pull r

variable {wire : I → TreeWire C}

lemma Tipped.compact (h : Tipped u s D wire) : Compact C D :=
  h.bounded.mono h.within

lemma Tipped.records (h : Tipped u s D wire)
    {W : WX C} {p q : W.Pose} {r : W.α → I}
    (x : W.Darts p q (D ∘ r)) :
    x.wireBox.Records (wire ∘ r) where
  toShows := by simpa only [Function.comp_apply, h.data] using x.shows
  valid := x.wireBox_valid
  wires _ := h.valid _

/-!
## Exists
-/

private lemma Compact.display (k : Compact C D) (h : Ctrl C u D) :
    Display C u (fun i => (D i).data C) where
  valid i := (h.valid i).data
  test r lin go := by
    refine (k.reindex r).local (h.reindex r lin) ?_
    intro V p W _ rg support _ _ x
    exact go V p rg support x.wireBox x.stable x.shows

lemma exists_armed_impl (b : Ribbon.Basecamp s)
    (ctrl : Ctrl C u D) (sub : ∀ i, (D i).Y.axes C ⊆ s i) :
    ∃ c : Carrier C I, Armed u s D c := by
  have k : Compact C D := b.mono sub
  obtain ⟨c, data, g, f⟩ := (k.display ctrl).exists_fine
    ctrl.ceil.moderate ctrl.floor.moderate sub
  refine ⟨c, ⟨ctrl, b, sub, data, g.valid, ?_⟩, f⟩
  intro W _ _ _ r light lin x e
  exact g.strict r light lin x.stable e

/-!
## Armedness of primal ribbons

Here we use the *global* gauges and frame already chosen for ribbons.
-/

lemma Armed.one_impl {X : I → Ribbon} (b : Ribbon.Basecamp s)
    (hx : Ribbon.Camp C u s X) :
    Armed u s (fun i => .one (X i)) (Carrier.one C X) where
  ctrl := .one hx.toCtrl
  bounded := b
  within := hx.within
  data i := (data_one _ _).symm
  valid i := (hx.valid i).wire
  strict {W} _ _ _ _ light _ h _ := by
    have a := (WX.Darts.one h.X).matchWire (WX.Step.refl W) h
    rw [WX.Darts.wireBox_one h.X] at a
    exact (h.X.strict light).same a
  fine := ⟨Ribbon.Compact.frame_tame (b.mono hx.within) hx.toCtrl,
    fun i => (hx.valid i).frame_over.mono (C.inBlock_mono (hx.within i))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart
