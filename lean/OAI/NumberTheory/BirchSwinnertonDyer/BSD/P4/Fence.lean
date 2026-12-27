module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Saddle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ArmFerry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Bond
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.ArmGlide

/-!
# Guarded comparison on interval stars

Use jointly posed windows locally. Pointwise the strict map between
the two kernels is returnable with the specified guard as fee, by
the ferry computation. Furthermore, testing with any linear family
of caps, the same computation in windows lifts that inverse,
yielding estimates and support.
-/

@[expose] public section
noncomputable section

/-!
## Fenced interval stars have ferry comparison

Suppose X trims to L,R at one leaf, both trim there to M, with
X+M=L+R on seams. Let d=(X,R), e=(L,M) be the interval stars.
Pose X,L the same. Then d,e have:

* identical cuts (marked one is q=X−R=L−M),
* difference in slot twist given by p=R−M=X−L.

Thus if the parallel edges q,p have guard g at root,
multiplication by p admits division with cost g.
This is precisely a ferry.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX.Darts

open P2 SharedCat LegTwist

variable {C : Context} {W : WX C} {X L R M : W.α → Ribbon} {x : W.α → ℝ}
variable {p q p' q' : W.Pose}
variable (d : W.Darts p q (fun i => Ribbon.segDart (X i) (R i) (x i)))

include d
variable {a : W.I} (mark : ∀ i, W.k i a = x i)
include mark
variable (e : W.Darts p q' (fun i => Ribbon.segDart (L i) (M i) (x i)))

lemma ferry_fenced [Nonempty W.α] (g : W.Cap)
    (f : ∀ i, (X i).Fenced (L i) (R i) (M i) (x i) (g i)) :
    d.wireBox.Ferry e.wireBox g := by
  obtain ⟨t, p, s, _, r, h⟩ := d.saddle_fenced mark e g f
  exact ⟨t, p, s, r ▸ h.slides⟩

end BSD.P4.WX.Darts

/-!
## Fence
-/

namespace BSD.P4.Dart.Armed

open Log Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory

variable {I J : Type} {C : Context} {u : I → ℝ} {s : I → Set ℝ} {D : I → Dart}

open Ribbon.Basecamp

variable {c d : Carrier C I}
variable {X L R M : I → Ribbon}
    {x : I → ℝ} {g : I → Wide.Pole (Place ℚ)}
    (h : Armed u s (fun i => Ribbon.segDart (X i) (R i) (x i)) c)
    (h' : Armed u s (fun i => Ribbon.segDart (L i) (M i) (x i)) d)
    (f : ∀ i, Ribbon.Fenced (X i) (L i) (R i) (M i) (x i) (g i))
    (ctrl : Wide.PoleCtrl u g)
include h h' f ctrl

private lemma fork {P : ∀ {J : Type}, (J → I) → Prop}
    (go : ∀ (V : WX C) (r : V.α → I),
      let W := V.pull _root_.id (.basic (u ∘ r))
      let G : W.Cap := ⟨g ∘ r, (ctrl.comp r).mono W.b.v_lin⟩
      (∀ i, W.support i = C.model.spread (s (r i) ∩ C.model.axes)) →
      ∀ (m n : W.WireBox) (a : m.Records (c.wire ∘ r)) (b : n.Records (d.wire ∘ r)),
        a.Strict → b.Strict →
        m.Refines n → 0 ≤ G → m.Ferry n G → P r) :
    Locally P := by
  refine h.together h' h (h.mark_leaf fun i => (f i).leaf) ?_
  intro V r W _ S axis mark _ _ _ _ _ _ j k₀ _
  have k := WX.Darts.re_pose (W := W) (X := X ∘ r) (R := R ∘ r) (L := L ∘ r) (M := M ∘ r) (x := x ∘ r)
    j k₀ (fun _ => (f _).toForking)
  exact go V r S _ _ (h.toTipped.records j) (h'.toTipped.records k)
    (h.sharp V r j) (h'.sharp V r k)
    (j.refines k (fun _ => (f _).rel_dart)) (fun _ => (f _).nonneg)
    (WX.Darts.ferry_fenced (W := W) (X := X ∘ r) (R := R ∘ r) (x := x ∘ r) j mark k _ (fun _ => f _))

lemma returnable (i : I) : Returnable (c.arrow d i) (g i) := by
  have p : Locally (fun r => ∀ j, Returnable (c.arrow d (r j)) (g (r j))) :=
    h.fork h' f ctrl (by
      intro _ _ _ _ _ _ _ a b _ _ r n ferry i
      exact a.returnable b r n ferry i)
  obtain ⟨_, _, _, e⟩ := p.on_fibers
  exact e _ ⟨i, rfl⟩

private lemma test_inverse
    (ret : ∀ i, Returnable (c.arrow d i) (g i))
    {a b} (ma : PoleCtrl u a) (mb : PoleCtrl u b) (pay : ∀ i, a i + g i ≤ b i)
    (ha : ∀ i, (d.wide i).High (a i))
    (hb : ∀ i, (c.wide i).High (b i))
    (ab : ∀ i, (ret i).inverse.Allows (a i) (b i)) :
    Promo C (.basic u) s (fun i => (ret i).inverse.onE (ha i) (hb i) (ab i)) := by
  refine Promo.locally (h.fork h' f ctrl ?_)
  intro V t W G S _ _ j k sj sk r n ferry
  let A : W.Cap := ⟨a ∘ t, (ma.comp t).mono W.b.v_lin⟩
  let B : W.Cap := ⟨b ∘ t, (mb.comp t).mono W.b.v_lin⟩
  have K := (k.high A).mpr fun _ => ha _
  have J := (j.high B).mpr fun _ => hb _
  obtain ⟨_, lift⟩ := j.lifts_inverse k r n ferry K J
    (fun _ => pay _) (fun _ => ret _) (fun _ => ab _)
  exact (lift.promo (sk.strictE A K) (sj.strictE B J) S).enlarge (fun _ => Set.inter_subset_left)

theorem fence_impl :
    ∃ z : ∀ i, d.wide i ⟶ c.wide i,
      (∀ i, c.arrow d i ≫ z i = 𝟙 _) ∧
      (∀ i, z i ≫ c.arrow d i = 𝟙 _) ∧
      Travels C u s z (fun i => Wide.Fee.shift (g i)) := by
  have ret := h.returnable h' f ctrl
  refine ⟨fun i => (ret i).inverse, fun i => (ret i).left, fun i => (ret i).right,
    travels_of_test h'.fine h.fine ctrl (fun i => (ret i).inverse_fits) ?_⟩
  intro J w t lin
  exact test_inverse (X := X ∘ t) (L := L ∘ t) (R := R ∘ t) (M := M ∘ t) (x := x ∘ t) (g := g ∘ t)
    (h.reindex t lin) (h'.reindex t lin) (fun _ => f _) ((ctrl.comp t).mono lin) (fun _ => ret _)

end BSD.P4.Dart.Armed

end OAI.NumberTheory.BirchSwinnertonDyer
