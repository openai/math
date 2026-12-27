module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Scene
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Abelian.CommSq


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Short

variable {C : Type*} [Category* C]

/-- Two compatible kernel sequences with one surjection give pushout. -/
theorem push_of_ses [Abelian C] {D B M L E : C} {r : D ⟶ M} {s : D ⟶ B} {i : M ⟶ L} {p : B ⟶ L}
    {b : B ⟶ E} {l : L ⟶ E}
    (sq : r ≫ i = s ≫ p) (h : IsSES s b) (h' : ExactPair i l) (hi : Mono i)
    (comp : p ≫ l = b) :
    IsPushout r s i p := by
  have hpb : IsPullback r s i p := by
    have := h.mono
    refine .mk' sq (fun _ _ _ _ => (cancel_mono s).mp) ?_
    intro X a d had
    have hz : d ≫ b = 0 := by
      rw [← comp, ← Category.assoc, ← had, Category.assoc, h'.zero, comp_zero]
    refine ⟨h.lift d hz, ?_, h.lift_f _ _⟩
    rw [← cancel_mono i, Category.assoc, sq, h.lift_f_assoc, had]
  let u := IsPushout.of_hasPushout r s
  let j := u.desc i p sq
  have jl : pushout.inl r s ≫ j = i := u.inl_desc ..
  have jr : pushout.inr r s ≫ j = p := u.inr_desc ..
  have : Mono j := u.mono_of_isPullback_of_mono hpb j jl jr
  have := h.epi
  have : Epi l := epi_of_epi_fac comp
  have : Epi j := by
    refine Preadditive.epi_of_cancel_zero j ?_
    intro X f hf
    have hz : i ≫ f = 0 := by rw [← jl, Category.assoc, hf, comp_zero]
    have g : p ≫ f = 0 := by rw [← jr, Category.assoc, hf, comp_zero]
    obtain ⟨f, rfl⟩ : ∃ f', l ≫ f' = f := ⟨_, h'.g_desc f hz⟩
    rw [← Category.assoc, comp] at g
    have hf : f = 0 := by rw [← cancel_epi b, g, comp_zero]
    rw [hf, comp_zero]
  have : IsIso j := isIso_of_mono_of_epi j
  exact u.of_iso (.refl _) (.refl _) (.refl _) (asIso j)
    (by simp) (by simp) (by simpa) (by simpa)

/-- Data for the core pushout extension. The typical objects:
* `D` residual wire (at input +`P−S`)
* `B` wire (at input +`P`)
* `M` `P`-marker slot on `D`
* `L` `S+P` slot on `B`
Here `S` is the edge and `P` is the return marker.
-/
structure FrameBack (D B M L : C) where
  read : D ⟶ M
  inc : D ⟶ B
  tail : M ⟶ L
  viewL : B ⟶ L
  sq : IsPushout read inc tail viewL
  pull : M ⟶ D
  retract : read ≫ pull = 𝟙 _

namespace FrameBack
variable {D B M L : C}
variable (f : FrameBack D B M L)

attribute [reassoc] retract

/-- Extension off the sum edge, uniquely reading the reel. -/
def back : L ⟶ B :=
  f.sq.desc (f.pull ≫ f.inc) (𝟙 _) (by rw [f.retract_assoc]; simp)

@[reassoc]
lemma left : f.tail ≫ f.back = f.pull ≫ f.inc := f.sq.inl_desc ..

@[reassoc]
lemma right : f.viewL ≫ f.back = 𝟙 _ := f.sq.inr_desc ..

/-- Compatibility with maps (shortening, edge restriction, etc.). -/
lemma computes {Z : C} (l : L ⟶ Z) (b : B ⟶ Z)
    (hl : f.tail ≫ l = f.pull ≫ f.inc ≫ b)
    (hb : f.viewL ≫ l = b) :
    f.back ≫ b = l :=
  f.sq.hom_ext (by rw [hl, f.left_assoc]) (by rw [hb, f.right_assoc])

variable {s : Scene C} (m : Lens s M) (l : Lens s L) (b : Lens s B)

/-- The same pushout on the detector marker (`X`). The residual-wire
side is not necessarily lifted; instead there is a further read to the
desired output lens (joint marker). We use readability of the reel side
and that the input on shades falls into that side. -/
structure Marked (i : s.Test) where
  D' : s.S i
  B' : s.S i
  pD : (s.scan i).obj D ⟶ D'
  pB : (s.scan i).obj B ⟶ B'
  [detect : Epi pD]
  read : D' ⟶ m.shade i
  inc : D' ⟶ B'
  tail : m.shade i ⟶ l.shade i
  viewL : B' ⟶ l.shade i
  sq : IsPushout read inc tail viewL
  later : B' ⟶ b.shade i
  read_comm : pD ≫ read = (s.scan i).map f.read ≫ m.read i
  inc_comm : pD ≫ inc = (s.scan i).map f.inc ≫ pB
  tail_comm : m.Covers l f.tail tail
  view_comm : pB ≫ viewL = (s.scan i).map f.viewL ≫ l.read i
  later_comm : pB ≫ later = b.read i

attribute [instance] Marked.detect
attribute [reassoc] Marked.read_comm Marked.inc_comm Marked.view_comm

variable {m l b f} {U : C}

lemma Marked.desc {i} (g : f.Marked m l b i) {h : m.shade i ⟶ b.shade i}
    (hh : m.Covers b (f.pull ≫ f.inc) h) :
    ∃ k : l.shade i ⟶ b.shade i, l.Covers b f.back k ∧ g.tail ≫ k = h := by
  have w : g.read ≫ h = g.inc ≫ g.later := by
    rw [← cancel_epi g.pD, g.read_comm_assoc, g.inc_comm_assoc,
      hh.comm, g.later_comm, ← Functor.map_comp_assoc, f.retract_assoc]
  let k := g.sq.desc h g.later w
  have ka : g.tail ≫ k = h := g.sq.inl_desc ..
  have kb : g.viewL ≫ k = g.later := g.sq.inr_desc ..
  refine ⟨k, (f.sq.map (s.scan i)).hom_ext ?_ ?_, ka⟩
  · rw [← g.tail_comm.comm_assoc, ka, hh.comm, ← Functor.map_comp_assoc, f.left]
  · rw [← g.view_comm_assoc, kb, g.later_comm, ← Functor.map_comp_assoc,
      f.right, (s.scan i).map_id, Category.id_comp]

/-- A guarded input, on the marker. -/
def Enters {i} (g : f.Marked m l b i)
    (u : Lens s U) (z : U ⟶ L) : Prop :=
  ∃ v, (u.rig i).Lift (m.rig i) v ∧ u.Covers l z (v ≫ g.tail)

lemma enters_of_guard {i} (g : f.Marked m l b i)
    (u : Lens s U) (z : U ⟶ L)
    {X : s.S i} (test : l.shade i ⟶ X)
    (test_ex : ExactPair g.tail test)
    (split : (m.rig i).LSM (l.rig i) g.tail)
    (z' : u.shade i ⟶ l.shade i)
    (lift : (u.rig i).Lift (l.rig i) z')
    (cov : u.Covers l z z')
    (guard : z' ≫ test = 0) :
    Enters g u z := by
  have := split.split
  obtain ⟨v, rfl⟩ : ∃ v, v ≫ g.tail = z' := ⟨_, test_ex.lift_f _ guard⟩
  exact ⟨v, split.lift_of_comp lift, cov⟩

lemma readable (u : Lens s U) (z : U ⟶ L)
    (pull : m.Reads b (f.pull ≫ f.inc))
    (ent : ∀ i, ∃ g : f.Marked m l b i, Enters g u z) :
    u.Reads b (z ≫ f.back) := by
  intro i
  obtain ⟨g, v, hv, cv⟩ := ent i
  obtain ⟨h, hh, ch⟩ := pull i
  refine ⟨_, hv.comp hh, ?_⟩
  obtain ⟨k, ck, rfl⟩ := g.desc ch
  rw [← Category.assoc]
  exact cv.comp ck

end FrameBack

end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
