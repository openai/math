module

public import OAI.NumberTheory.BSD.C04.Packet.TensorSpec
import OAI.NumberTheory.BSD.C04.Packet.Iso
import OAI.NumberTheory.BSD.C03.Nary
import OAI.NumberTheory.BSD.C03.Place.Cylinder
import OAI.NumberTheory.BSD.Cat.Grid.NCut
import OAI.NumberTheory.BSD.C03.Sat
import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.C14.Dual.Rect

/-!
# Tensor extension of packet panels

Binary tensor law first; n-ary by splitting off the active coordinate.
Generic spread follows from rectangle laws in the dual orientation.
Local spread uses the specialization cylinder law and preservation
of intersections under cylinders in the special fiber.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.LocalPanel.Tensor
open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
  {G : Type} {a : ℝ}

section box
variable {B E : A.Bundle} {y : G → ℝ → B.DCut} (h : LocalPanel V B a y)
  (D : A.Bundle)
  (R : Rect B.DCut D.DCut E.DCut)

include h

private theorem ofBox (hgood : ∀ X : B.DCut, B.DGood X → E.DGood (R.box X ⊤))
    (hcyl : ∀ (p : pr) (t : ℝ),
      ∃ f : SupBotHom ((V.place p).R t B).DCut ((V.place p).R t E).DCut,
        f ⊤ = ⊤ ∧ ∀ X : B.DCut,
          f (toDual ((V.place p).spec t B (ofDual X))) =
            toDual ((V.place p).spec t E (ofDual (R.box X ⊤)))) :
    LocalPanel V E a (fun (g : G) d => R.box (y g d) ⊤) where
  pos := h.pos
  mono g _ _ hle := R.box_mono (h.mono g hle) le_rfl
  good g d := hgood _ (h.good g d)
  law s d := by
    simp_rw [R.box_top_right]
    rw [← show _ = s.sup (fun g => R.left (y g (d g))) from
        map_finset_sup R.left s (fun g => y g (d g)),
      R.len_left, h.law]
    have hr : E.rank = len (⊤ : B.DCut) * len (⊤ : D.DCut) :=
      DCut.len_top.symm.trans R.len_top
    rw [hr, mul_right_comm, DCut.len_top (X := B.fiber)]
    rfl
  spread p t ht s d hs := by
    obtain ⟨f,htop,hf⟩ := hcyl p t
    have h := congrArg f (h.spread p ht s d hs)
    rw [map_finset_sup, htop] at h
    simpa only [Function.comp_def, hf] using h

private theorem stableBox (k : LocalPanel V E a (fun (g : G) d => R.box (y g d) ⊤))
    {X : B.DCut} (hX : h.panel.Stable X) (Y : D.DCut) :
    k.panel.Stable (R.box X Y) := by
  intro s d hs
  let f : SupBotHom B.DCut E.DCut :=
    ⟨⟨fun U => R.box U Y, fun _ _ => R.box_sup_left ..⟩, R.box_bot_left _⟩
  have h := congrArg f (hX s d hs)
  rw [map_finset_sup] at h
  refine Eq.trans (Finset.sup_congr rfl (fun g _ => ?_)) h
  change _ ⊓ R.box (y g (d g)) ⊤ = _
  rw [← R.box_inf, inf_top_eq]
  rfl

end box

private abbrev rect (B D : A.Bundle) : Rect B.DCut D.DCut (B ⊗ᵦ D).DCut :=
  (B.fiber.rect D.fiber).dual

private theorem swap_box {B D : A.Bundle} (X : B.DCut) (Y : D.DCut) :
    (AC.Bundle.braid B D).fiber.hom.dcomap (X ⊗ᵈ Y) = (Y ⊗ᵈ X) :=
  congrArg toDual (map_braid_cross (ofDual X) (ofDual Y))

private theorem good_box (B D : A.Bundle) (X : B.DCut) (hX : B.DGood X) :
    (B ⊗ᵦ D).DGood ((rect B D).box X ⊤) := by
  obtain ⟨U,h⟩ := B.good_iff.mp hX
  refine (B ⊗ᵦ D).good_iff.mpr ⟨U.cross ⊥, ?_⟩
  change B.link.relCut U (ofDual X) at h
  exact h.cross D.link.rel_bot

private theorem spec_box (v : A.Place) (t : ℝ) (B D : A.Bundle) :
    ∃ f : SupBotHom (v.R t B).DCut (v.R t (B ⊗ᵦ D)).DCut,
      f ⊤ = ⊤ ∧ ∀ X : B.DCut,
        f (toDual (v.spec t B (ofDual X))) =
          toDual (v.spec t (B ⊗ᵦ D) (ofDual ((rect B D).box X ⊤))) := by
  refine ⟨⟨⟨fun U => toDual (v.cyl t B D (ofDual U)), v.cyl_inf t B D⟩,
    v.cyl_top ..⟩, v.cyl_bot .., fun X => ?_⟩
  rw [Rect.box_top_right]
  have h := v.spec_cyl t B D (ofDual X)
  rw [tensRight_cut] at h
  exact h.symm

section binary

variable {B : A.Bundle} {y : G → ℝ → B.DCut}
  (h : LocalPanel V B a y) (D : A.Bundle)
include h

private theorem left :
    LocalPanel V (B ⊗ᵦ D) a (fun g t => y g t ⊗ᵈ ⊤) :=
  ofBox h D (rect B D) (good_box B D) (fun _ t => spec_box _ t B D)

private theorem right :
    LocalPanel V (D ⊗ᵦ B) a (fun g t => ⊤ ⊗ᵈ y g t) :=
  (left h D).iso' (AC.Bundle.braid B D) fun _ _ => swap_box _ _

private theorem left_stable {X : B.DCut} (hX : h.panel.Stable X) (Y : D.DCut) :
    (left h D).panel.Stable (X ⊗ᵈ Y) :=
  stableBox h D (rect B D) (left h D) hX Y

private theorem right_stable {X : B.DCut} (hX : h.panel.Stable X) (Y : D.DCut) :
    (right h D).panel.Stable (Y ⊗ᵈ X) :=
  stableBox h D (rect D B).swap (right h D) hX Y

end binary

section nary

variable {ι : Type} [Finite ι] (B : ι → A.Bundle) (i : ι)

private abbrev rest :=
  AC.Bundle.tensor (fun j : {j : ι // j ≠ i} => B j)

private abbrev cylinder (X : (B i).DCut) : (AC.Bundle.tensor B).DCut :=
  toDual (Obj.cyl (fun j => (B j).fiber) i (ofDual X))

private def peel : B i ⊗ᵦ rest B i ≅ᵦ AC.Bundle.tensor B :=
  (AC.Bundle.tensorSplit i B).symm

private lemma peel_eq {X : (B i).DCut} {Y : (rest B i).DCut}
    {j : ι} {Z : (B j).DCut}
    (h : (Obj.tensorSplit i (fun k => (B k).fiber)).hom.map
      (Obj.cyl (fun k => (B k).fiber) j (ofDual Z)) = (ofDual X).cross (ofDual Y)) :
    (peel B i).fiber.hom.dcomap (X ⊗ᵈ Y) = cylinder B j Z :=
  congrArg toDual ((congrArg _ h.symm).trans ((Obj.tensorSplit i _).symm_hom_map _))

private lemma peel_self (X : (B i).DCut) :
    (peel B i).fiber.hom.dcomap (X ⊗ᵈ ⊤) = cylinder B i X := by
  classical
  apply peel_eq
  rw [Obj.cyl_def, map_tensorSplit_tensor_update, Cut.tensor_top,
    ofDual_top, Cut.cross_bot]

private lemma peel_diff (j : ι) (hne : i ≠ j) (Y : (B j).DCut) :
    ∃ Y' : (rest B i).DCut, (peel B i).fiber.hom.dcomap (⊤ ⊗ᵈ Y') = cylinder B j Y := by
  classical
  refine ⟨toDual (Cut.tensor (fun k : {k // k ≠ i} =>
    Function.update (fun l => (⊤ : (B l).Cut)) j (ofDual Y) k.val)), peel_eq B i ?_⟩
  rw [Obj.cyl_def, map_tensorSplit_tensor, Function.update_of_ne hne, ofDual_top,
    Cut.bot_cross]
  rfl

variable {y : G → ℝ → (B i).DCut} (h : LocalPanel V (B i) a y)
include h

private theorem cyl :
    LocalPanel V (AC.Bundle.tensor B) a (fun g t => cylinder B i (y g t)) :=
  (left h _).iso' (peel B i) (fun _ _ => peel_self B i _)

private theorem cyl_stable_ne {j : ι} (hne : i ≠ j) (Y : (B j).DCut) :
    (cyl B i h).panel.Stable (cylinder B j Y) := by
  have ht : h.panel.Stable ⊤ := by
    intro s d hd
    simpa only [top_inf_eq] using h.panel.span hd.ge
  obtain ⟨Y', hY⟩ := peel_diff B i j hne Y
  rw [← hY]
  exact (left h _).stable_iso _ (peel B i) (fun _ _ => peel_self B i _)
    (left_stable h _ ht Y')

end nary

public theorem api : TensorAPI where
  left := left
  right := right
  left_stable := left_stable
  right_stable := right_stable
  cyl B i _ _ := cyl B i
  cyl_stable_ne B i _ _ _ h hn := cyl_stable_ne B i h hn

end OAI.NumberTheory.BSD.LocalPanel.Tensor
