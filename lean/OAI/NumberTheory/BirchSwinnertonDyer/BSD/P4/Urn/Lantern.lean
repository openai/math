module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn.Blend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn.KilnGlue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lens
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn.Lamp.Beacon

/-!
# Marker criteria

To lift arrows or comparisons, suffices to lift at all short markers
(on one axis).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Realization} [R.World] {α β I J K : Type} [Finite I] [LinearOrder I]
    [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
    {b : Budget α} {A : α → AxBlock ℝ I} {w : α → Wrd I}

variable {m n : Letter → ℝ} {κ : Type*} [Finite κ]

lemma Pure.paints_of_beacon {v : α → Wrd I}
    {u : Urn R b A w} {t : Urn R b A v}
    (hu : u.Pure m) (ht : t.Pure n)
    (x : I) {c} (hc : Lin b.u c)
    (hw : Slate c (hu.ctrl.tab m x))
    (hv : Slate c (ht.ctrl.tab n x))
    {g : BrushAll ∅ w v}
    (h : ∀ s : Cut (Ctrl b.u ℝ), Slate c s.val →
      u.Paints t (Panel.safe_beacon x s) g) :
    u.Paints t Panel.safe_nil g := by
  exact hu.sturdy.paints_of_beacon ht.sturdy x hc hw hv h

section mixed

variable {c : Budget β} {B : β → AxBlock ℝ J}
variable {r : β → α} {le : (b.comp r).LinLe c} {e : I ↪ J}
    {h : ∀ i, (A (r i)).Sub e (B i)}
    {u : Urn R b A w} {t : Urn R c B (fun i => (w (r i)).reaxis e)}

lemma Grows.after_pulls
    {d : Budget β} {l : (b.comp r).LinLe d} {k : d.LinLe c}
    {u' : Urn R d (A ∘ r) (w ∘ r)}
    (p : u.Pulls r l u') (g : u'.Grows id k e h t) :
    u.Grows r (l.trans k) e h t := by
  exact Lamp.after_pulls p g

lemma Grows.of_pulls {u' : Urn R (b.comp r) (A ∘ r) (w ∘ r)}
    (p : u.Pulls r .rfl u') (g : u'.Grows id le e h t) :
    u.Grows r le e h t :=
  Grows.after_pulls (l := .rfl) (k := le) p g

lemma Pure.pulls_of_grows {v : Urn R c (A ∘ r) (w ∘ r)}
    (hv : v.Pure m)
    (g : ∀ t, Urn.Pure t m → u.Grows r le (Function.Embedding.refl I)
      (fun i => .refl (A (r i))) t) :
    u.Pulls r le v := by
  exact Lamp.pulls_of_grows hv g

end mixed

section grow
variable {c : Budget α} {B : α → AxBlock ℝ J}
variable {le : b.LinLe c} {e : I ↪ J} {h : ∀ i, (A i).Sub e (B i)}
    {u : Urn R b A w} {t : Urn R c B (fun i => (w i).reaxis e)}

variable (hu : u.Pure m) (ht : t.Pure m)
include hu ht

lemma Grows.of_wires
    (g : ∀ x, ((u.scan.rig x).push (growSquare id le.le _)).LIso
      (t.scan.rig (growTw R id le e x)) ((growPort R id le e h w).land x _ rfl)) :
    u.Grows id le e h t := by
  exact Lamp.grows_wires hu ht g

lemma Grows.of_patch (col : α → κ)
    (g : ∀ j, ∃ u' t', u.Pulls (fiberIn col j) .rfl u' ∧
      t.Pulls (fiberIn col j) .rfl t' ∧
      u'.Grows id (le.comp (fiberIn col j)) e (fun i => h i.val) t') :
    u.Grows id le e h t := by
  exact Lamp.grows_patch hu ht col g

lemma Grows.of_beacon (x : I) {a} (ha : Lin b.u a)
    (hw : Slate a (hu.ctrl.tab m x))
    (g : ∀ s : Cut (Ctrl b.u ℝ), Slate a s.val →
      u.GrowsAt id le e h t (Panel.safe_beacon x s)
        (Panel.safe_beacon (e x) (s.onIndex id le.lin))) :
    u.Grows id le e h t := by
  exact Lamp.grows_beacon hu ht x ha hw g

end grow

section blend
variable {B : α → AxBlock ℝ J} {C : α → AxBlock ℝ K} {v : α → Wrd J}
variable {e : I ↪ K} {f : J ↪ K}
    {h : ∀ i, (A i).Sub e (C i)} {k : ∀ i, (B i).Sub f (C i)}
    {hd : ∀ i, Disjoint (A i).s (B i).s}
    {u : Urn R b A w} {t : Urn R b B v}
    {z : Urn R b C (fun i => (w i).reaxis e * (v i).reaxis f)}

variable (hu : u.Pure m) (ht : t.Pure m) (hz : z.Pure m)
include hu ht hz

lemma Blends.of_wires
    (g : ∀ x y, ((u.scan.rig x).tensor (tensorSquare _) (t.scan.rig y)).LIso
      (z.scan.rig (joinTw R b e f x y))
      ((stackPort R b e f h k hd w v).land x y _ rfl)) :
    u.Blends t e f h k hd z := by
  exact Lamp.blends_wires hu ht hz g

lemma Blends.of_patch (col : α → κ)
    (g : ∀ j, ∃ u' t' z', u.Pulls (fiberIn col j) .rfl u' ∧
      t.Pulls (fiberIn col j) .rfl t' ∧ z.Pulls (fiberIn col j) .rfl z' ∧
      u'.Blends t' e f (fun i => h i.val) (fun i => k i.val) (fun i => hd i.val) z') :
    u.Blends t e f h k hd z := by
  exact Lamp.blends_patch hu ht hz col g

lemma Blends.of_beacon_left (x : I) {a} (ha : Lin b.u a)
    (hw : Slate a (hu.ctrl.tab m x))
    (g : ∀ s : Cut (Ctrl b.u ℝ), Slate a s.val →
      u.BlendsAt t e f h k hd z (Panel.safe_beacon x s) Panel.safe_nil
        (Panel.safe_beacon (e x) s)) :
    u.Blends t e f h k hd z := by
  exact Lamp.blends_beacon_left hu ht hz x ha hw g

lemma Blends.of_beacon_right (x : J) {a} (ha : Lin b.u a)
    (hv : Slate a (ht.ctrl.tab m x))
    (g : ∀ s : Cut (Ctrl b.u ℝ), Slate a s.val →
      u.BlendsAt t e f h k hd z Panel.safe_nil (Panel.safe_beacon x s)
        (Panel.safe_beacon (f x) s)) :
    u.Blends t e f h k hd z := by
  exact Lamp.blends_beacon_right hu ht hz x ha hv g

end blend
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn
