module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Exists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PromoSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Lifted

/-!
# Line bond

Single-axis interval split: exact sequence on jointly high sections;
choose splittings once and for all (within each basecamp family)
using the same method as for frames.
-/

@[expose] public section
noncomputable section

/-!
## Linear travel testing

To check full map tameness plus support, test the action on high
sections with enough extra fee, on linear families.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart

open Log Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory

variable {I J : Type} {C : Context} {u : I → ℝ} {s : I → Set ℝ} {D : I → Dart}

open Ribbon.Basecamp

lemma travels_of_test {X Y : Caster C I} {f : ∀ i, X.wide i ⟶ Y.wide i}
    (hx : Fine u s X) (hy : Fine u s Y)
    {g : I → Pole (Place ℚ)} (mg : PoleCtrl u g)
    (fits : ∀ i, (f i).Fits (Fee.shift (g i)))
    (test : ∀ {J : Type} {w : J → ℝ} (r : J → I),
      Lin w (u ∘ r) →
      ∀ {a b}, PoleCtrl w a → PoleCtrl w b →
      (∀ j, a j + g (r j) ≤ b j) →
      ∀ (ha : ∀ j, (X.wide (r j)).High (a j))
        (hb : ∀ j, (Y.wide (r j)).High (b j))
        (ab : ∀ j, (f (r j)).Allows (a j) (b j)),
      Promo C (.basic w) (s ∘ r)
        (fun j => (f (r j)).onE (ha j) (hb j) (ab j))) :
    Travels C u s f (fun i => Fee.shift (g i)) := by
  refine ⟨?_, ?_, fits⟩
  · intro J w r l
    refine MapTest.of_tests ((hx.tame.reindex r).mono l) ((hy.tame.reindex r).mono l) ?_
    intro a ma ha
    let v := Classical.arbitrary (Place ℚ)
    have m₀ : SmallPole Place.sizeR u g := ExpLin.moderate mg
    let b (j) := raiseTo (Y.wide (r j)).ceil (a j + g (r j)) v
    have mb : SmallPole Place.sizeR w b :=
      (ma.add ((m₀.comp r).mono l)).raiseTo (hy.tame.obj r l).ceil (.const ..)
    have pay : ∀ j, a j + g (r j) ≤ b j := fun _ => (raiseTo_bump ..).le
    refine ⟨b, mb, fun _ => raiseTo_deg .., fun j =>
      (fits _).allows (by rw [Fee.shift_pay]; exact pay j), ?_⟩
    let H := height Place.sizeR
    have e := Lin.refl (bulk (bulk (u ∘ r) (H ∘ a)) (H ∘ b))
    exact (test r e.unbulk.unbulk e.unbulk.unbulk_right e.unbulk_right pay ha _ _).basic_map.mono
      ((l.bulk ma).bulk mb)
  · intro i
    refine Hom.Over.of_onE (hx.over i) (hy.over i) ?_
    intro a ha
    obtain ⟨b, hb, p⟩ := (Y.wide i).exists_high_ge (a + g i)
    have ab := (fits i).allows (a := a) (b := b) (by rw [Fee.shift_pay]; exact p)
    exact ⟨b, hb, ab, (test (w := 0) (fun _ : Unit => i) (.const ..)
      (.const _ a) (.const _ b) (fun _ => p) (fun _ => ha) (fun _ => hb) (fun _ => ab)).over ()⟩

namespace Armed

variable {E G : I → Dart} {c d k : Carrier C I}
variable (h : Armed u s D c) (h' : Armed u s E d) (h'' : Armed u s G k)

/-!
## Joint posing of interval stars

Intersect the basecamp block with the allowable axes.
On a finite partition, use that precise window and fix poses of
three given darts (can coincide), plus a marked axis.
-/

include h

lemma axes : ∀ i, (D i).X.axes C ⊆ s i ∩ C.model.axes :=
  fun i => Set.subset_inter
    (((h.ctrl.valid i).trim.live _).trans (h.within i)) (h.ctrl.valid i).X.subset

lemma mark_root : ∀ i, (D i).X.star.root ∈ s i ∩ C.model.axes :=
  fun i => h.axes i ((D i).X.root_live _)

lemma mark_leaf {x : I → ℝ} (hx : ∀ i, x i ∈ (D i).X.leaves) :
    ∀ i, x i ∈ s i ∩ C.model.axes :=
  fun i => h.axes i ((D i).X.face_live _ (((D i).X.mem_leaves).mp (hx i)).1)

private lemma locally_darts {W : WX C} (r : W.α → I) (light : W.b.Light)
    (lin : Lin W.b.u (u ∘ r))
    (rg : W.range = fun i => s (r i) ∩ C.model.axes) :
    Locally (fun t => ∃ p q, (W.subwindow t).Darts p q (D ∘ r ∘ t)) := by
  have g := h.ctrl.reindex r lin
  have X : W.Sample (fun i => (D (r i)).X) :=
    ⟨g.X, .inl light, fun _ => by rw [rg]; exact h.axes _⟩
  have Y : W.Sample (fun i => (D (r i)).Y) :=
    ⟨g.Y, .inl light, fun _ => by
      rw [rg]; exact Set.subset_inter (h.within _) (h.ctrl.valid _).Y.subset⟩
  refine (X.local_pose.and Y.local_pose).mono ?_
  rintro J _ t ⟨⟨p, x⟩, q, y⟩
  exact ⟨p, q, x, y, fun _ => h.ctrl.valid _, g.gap.reindex t (Lin.refl _)⟩

lemma sharp (V : WX C) (r : V.α → I) :
    let W := V.pull _root_.id (.basic (u ∘ r))
    ∀ [Nonempty W.α] {p q} (x : W.Darts p q (D ∘ r)),
      (h.toTipped.records (W := W) x).Strict := by
  intro W _ _ _ x
  exact h.strict (W := W) r (Budget.light_basic _) W.b.v_lin x _

include h' h'' in

lemma together {x : I → ℝ} {P : ∀ {J : Type}, (J → I) → Prop}
    (mark : ∀ i, x i ∈ s i ∩ C.model.axes)
    (go : ∀ (V : WX C) (r : V.α → I), let W := V.pull _root_.id (.basic (u ∘ r))
      ∀ [Nonempty W.α],
      (∀ i, W.support i = C.model.spread (s (r i) ∩ C.model.axes)) →
      ∀ a, (∀ i, W.k i a = x (r i)) →
      ∀ p q p' q' p'' q'',
      W.Darts p q (D ∘ r) → W.Darts p' q' (E ∘ r) → W.Darts p'' q'' (G ∘ r) → P r) :
    Locally P := by
  have b : Ribbon.Basecamp (fun i => s i ∩ C.model.axes) :=
    h.bounded.mono (fun _ => Set.inter_subset_left)
  refine WX.local_block b (fun _ => Set.inter_subset_right) (.basic u) ?_
  intro V r W _ rg sup
  have l : W.b.Light := Budget.light_basic _
  have m := W.b.v_lin
  have post := W.local_axis (x ∘ r) (fun i => by rw [rg]; exact mark _)
  have poses := (h.locally_darts (W := W) r l m rg).and
    ((h'.locally_darts (W := W) r l m rg).and (h''.locally_darts (W := W) r l m rg))
  refine (post.and poses).mono ?_
  rintro J ne t ⟨⟨a, e⟩, ⟨_, _, d⟩, ⟨_, _, d'⟩, _, _, d''⟩
  exact @go (W.subwindow t) (r ∘ t) ne (fun _ => sup _) a e _ _ _ _ _ _ d d' d''

/-!
## Estimates and support for dart restrictions

Joint posing gives lifted arrows. Strictness gives estimates.
-/

include h'

lemma promo_arrow (r : ∀ i, (D i).Rel (E i)) {a b}
    (ma : PoleCtrl u a) (mb : PoleCtrl u b)
    (pay : ∀ i, a i ≤ b i)
    (ha : ∀ i, (c.wide i).High (a i))
    (hb : ∀ i, (d.wide i).High (b i))
    (ab : ∀ i, (c.arrow d i).Allows (a i) (b i)) :
    Promo C (.basic u) s (fun i => (c.arrow d i).onE (ha i) (hb i) (ab i)) := by
  refine Promo.locally (h.together h' h h.mark_root ?_)
  intro V t W _ S _ _ _ _ _ _ _ _ x y _
  let A : W.Cap := ⟨a ∘ t, (ma.comp t).mono W.b.v_lin⟩
  let B : W.Cap := ⟨b ∘ t, (mb.comp t).mono W.b.v_lin⟩
  have px := h.toTipped.records x
  have py := h'.toTipped.records y
  have U := (px.high A).mpr fun _ => ha _
  have T := (py.high B).mpr fun _ => hb _
  exact ((px.lifts_onE py (x.refines y fun _ => r _) U T (fun _ => pay _)).promo
    ((h.sharp V t x).strictE A U) ((h'.sharp V t y).strictE B T) S).enlarge
      (fun _ => Set.inter_subset_left)

lemma travels_impl (r : ∀ i, (D i).Rel (E i)) :
    Travels C u s (c.arrow d) := by
  simp_rw [← Fee.shift_zero]
  refine travels_of_test h.fine h'.fine (.const ..)
    (fun i => by rw [Fee.shift_zero]; exact h.fits h' (r i)) ?_
  intro J w t lin _ _ ma mb pay
  exact (h.reindex t lin).promo_arrow (h'.reindex t lin) (fun _ => r _) ma mb (by simpa using pay)

/-!
## Bond
-/

variable {x : I → ℝ} (l : ∀ i, Line (x i) (D i) (E i) (G i))
include h'' l

lemma line_splits {a} (ma : PoleCtrl u a)
    (hc : ∀ i, (c.wide i).High (a i))
    (hd : ∀ i, (d.wide i).High (a i))
    (hk : ∀ i, (k.wide i).High (a i)) :
    PromoSplits C (.basic u) s
      (fun i => (c.arrow d i).onE (hc i) (hd i) ((h.fits h' (l i).rel₁).refl _))
      (fun i => (d.arrow k i).onE (hd i) (hk i) ((h'.fits h'' (l i).rel₂).refl _)) := by
  refine PromoSplits.locally (h.together h' h'' (h''.mark_leaf (fun i => (l i).leaf)) ?_)
  intro V t W _ S axis mark _ _ _ _ _ _ m n p
  let A : W.Cap := ⟨a ∘ t, (ma.comp t).mono W.b.v_lin⟩
  have seg := m.segment n p axis (fun i => by rw [mark]; exact l _)
  have M := h.toTipped.records m
  have N := h'.toTipped.records n
  have P := h''.toTipped.records p
  have aM := (M.high A).mpr fun _ => hc _
  have aN := (N.high A).mpr fun _ => hd _
  have aP := (P.high A).mpr fun _ => hk _
  exact (PromoSplits.vp S
    ((h.sharp V t m).strictE A aM) ((h'.sharp V t n).strictE A aN) ((h''.sharp V t p).strictE A aP)
    (M.splits_segmentE N P seg aM aN aP)).enlarge (fun _ => Set.inter_subset_left)

lemma bond_impl :
    Nonempty (Bond C u s (c.arrow d) (d.arrow k)) := by
  -- Universal high pole.
  let ceil (i) := max (c.wide i).ceil (max (d.wide i).ceil (k.wide i).ceil)
  have cc (i) : (c.wide i).ceil ≤ ceil i := le_max_left ..
  have cd (i) : (d.wide i).ceil ≤ ceil i := le_max_of_le_right (le_max_left ..)
  have ck (i) : (k.wide i).ceil ≤ ceil i := le_max_of_le_right (le_max_right ..)
  let M := Σ i, {a : Pole (Place ℚ) // ceil i ≤ deg a}
  let a (j : M) := j.2.val
  let v := bulk (u ∘ Sigma.fst) (height Place.sizeR ∘ a)
  have e := (Lin.refl v).unbulk
  obtain ⟨p, g⟩ := (h.reindex _ e).line_splits (h'.reindex _ e) (h''.reindex _ e)
    (x := x ∘ Sigma.fst) (fun _ => l _) ((Lin.refl v).unbulk_right : PoleCtrl v a)
    (fun j => (cc _).trans j.2.property) (fun j => (cd _).trans j.2.property)
    (fun j => (ck _).trans j.2.property)
  let ses (i) : ESES (c.arrow d i) (d.arrow k i) :=
    ⟨h.fits h' (l i).rel₁, h'.fits h'' (l i).rel₂, ceil i, cc i, cd i, ck i,
      fun ha => p ⟨i, _, ha⟩⟩
  refine ⟨ses, fun _ => rfl, ?_, fun i _ ha => g.over ⟨i, _, ha⟩⟩
  intro J w r poly
  exact ⟨(h.fine.tame.obj r poly).ceil.max
      ((h'.fine.tame.obj r poly).ceil.max (h''.fine.tame.obj r poly).ceil),
    fun ma ha => g.tame_test (fun j => ⟨r j, _, ha j⟩) (poly.bulk ma)⟩

end Armed

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart
