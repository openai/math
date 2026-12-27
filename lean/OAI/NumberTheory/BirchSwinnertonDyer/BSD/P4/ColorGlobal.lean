module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Halve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PromoPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Mark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Color
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish

/-!
# Color split on bands

For ribbons split in two colors at a leaf. If contact between the two
halves has a guard apart from a given place, band restriction at this place
is an isomorphism onto the biproduct. In compact families actual projections
and inclusions have Promo (estimates and supports).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits Log P2

variable {C : Context}

/-- Dressed band restriction. For ribbons with Restrict this computes
the action of ribbon restriction on Wide bands (`Restrict.res_app`). -/
abbrev Ribbon.paintBand (C : Context) (X Y : Ribbon) (v : Place ℚ) (k l : ℝ) :
    ((X.wide C).band v).B k l ⟶ ((Y.wide C).band v).B k l :=
  ((X.wire C).dressB v k l).res ((Y.wire C).dressB v k l)

private lemma shrink_pose {W : WX C} {p : W.Pose} {X Y : W.α → Ribbon}
    (hx : p.Lays X) (cy : Ribbon.Ctrl C W.b.u Y)
    (h : ∀ i, (X i).Shrink (Y i)) : p.Lays Y :=
  ⟨⟨cy, hx.weight.imp_right fun k i => by rw [← (h i).coeff, k],
    fun i => ((h i).live _).ge.trans (hx.axes i)⟩,
    fun i => (hx.root i).trans (h i).root,
    fun i => (hx.leaves i).trans (h i).leaves⟩

private lemma in_layout {W : WX C} [Nonempty W.α] {p : W.Pose} {X Y Z : W.α → Ribbon}
    {s : W.α → Set ℝ}
    (e : ∀ i, W.support i = C.model.spread (s i))
    (hx : p.Lays X) (cy : Ribbon.Ctrl C W.b.u Y) (cz : Ribbon.Ctrl C W.b.u Z)
    (a : W.I) (g : W.P) (v : W.Plc) (k l : W.Depth)
    (h : ∀ i, (X i).Halves (Y i) (Z i) (W.k i a) (g i) (v i)) :
    PromoPair C W.b s
      (fun i => Ribbon.paintBand C (X i) (Y i) (v i) (k i) (l i))
      (fun i => Ribbon.paintBand C (X i) (Z i) (v i) (k i) (l i)) :=
  let hy := shrink_pose hx cy (fun i => (h i).left)
  let hz := shrink_pose hx cz (fun i => (h i).right)
  ((hx.records.capturesB _ _ _).lifts_res (hy.records.capturesB ..)
      ((hx.shrink_refines hy (fun i => (h i).left)).boxB v k l)).promo_pair
    ((hx.records.capturesB ..).lifts_res (hz.records.capturesB ..)
      ((hx.shrink_refines hz (fun i => (h i).right)).boxB v k l))
    (hx.strictB ..) (hy.strictB ..) (hz.strictB ..) e
    (hx.halves_isIso hy hz (hx.leaf (fun i => (h i).leaf)) g v h k l)

theorem Ribbon.promo_halves {I : Type} {X Y Z : I → Ribbon}
    {b : Budget I} {s : I → Set ℝ}
    (cx : Ribbon.Ctrl C b.u X) (cy : Ribbon.Ctrl C b.u Y) (cz : Ribbon.Ctrl C b.u Z)
    (w : b.Light ∨ ∀ i, (X i).coeff.length = 0)
    (bd : BoundedCard s) (xs : ∀ i, (X i).axes C ⊆ s i) (sa : ∀ i, s i ⊆ C.model.axes)
    (a : I → ℝ) (g : P2.Ctrl b.u Pole) (v : Places b.u) (k l : P2.Ctrl b.u ℝ)
    (h : ∀ i, (X i).Halves (Y i) (Z i) (a i) (g i) (v i)) :
    PromoPair C b s
      (fun i => Ribbon.paintBand C (X i) (Y i) (v i) (k i) (l i))
      (fun i => Ribbon.paintBand C (X i) (Z i) (v i) (k i) (l i)) := by
  refine PromoPair.locally (WX.local_block bd sa b ?_)
  intro V r W _ ran sup
  have sx : W.Sample (X ∘ r) :=
    ⟨cx.comp _, w.imp (fun e => e.reindex (r := r) (.refl _)) (fun f _ => f _),
      fun i => by rw [ran]; exact xs _⟩
  refine (sx.local_pose.and (WX.local_axis (W := W) (a ∘ r)
    (fun i => sx.face i ((X _).mem_leaves.mp (h _).leaf).1))).mono ?_
  rintro J _ t ⟨⟨p,hx⟩,i,ei⟩
  have : Nonempty (W.subwindow t).α := ‹Nonempty J›
  have e := Bound.Lin.refl (b.u ∘ r ∘ t)
  exact in_layout (s := s ∘ r ∘ t) (fun _ => sup _) hx (cy.comp (r ∘ t)) (cz.comp (r ∘ t)) i
    (P2.Ctrl.reindex (r ∘ t) e g) (v.reindex (r ∘ t) e)
    (P2.Ctrl.reindex (r ∘ t) e k) (P2.Ctrl.reindex (r ∘ t) e l)
    (fun j => (ei j).symm ▸ h _)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem Ribbon.Halves.isIso {X Y Z : Ribbon} {a : ℝ} {g : Pole} {v : Place ℚ}
    (h : X.Halves Y Z a g v) (hx : X.Valid C) (hy : Y.Valid C) (hz : Z.Valid C) (k l : ℝ) :
    IsIso (biprod.lift (Ribbon.paintBand C X Y v k l) (Ribbon.paintBand C X Z v k l)) :=
  (promo_halves (b := .basic (fun _ : Unit => 0))
    (.const _ hx) (.const _ hy) (.const _ hz) (.inl (Budget.light_basic _))
    hx.compact (fun _ => le_rfl) (fun _ => hx.subset) (fun _ => a)
    (.const _ g) (.const _ v) (.const _ k) (.const _ l) (fun _ => h)).isIso ()

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
