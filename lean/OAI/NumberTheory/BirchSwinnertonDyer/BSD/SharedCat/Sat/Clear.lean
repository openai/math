module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Denominator accounting on saturated arrows

Composition calculus for comparisons after clearing denominators by
increasing the output grade. Only uses the Sat API and ordinary-QSlot API.

* `f.Clears a p`: an earlier-output representative `a` becomes `f` after
  increasing by `p`.
* `f.Refines g p`: every component of `f` clears to `g`.
* `Slides G d p`: pins can transfer by `d` on `G`; i.e., some degree-`d`
  self-map refines identity after clearing `p`.

Two costs always **add**, no monicity assumed; this matters on further
quotienting (pinning, completing) or taking realizations. When the
denominator is regular, representatives are unique.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.SharedCat.Sat

open scoped Cut

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {F G H : T ⥤ C} {x y z d d' e e' : T} {p q : Cut T}
variable {f : Sat F G d} {f' : Sat F G d'} {g : Sat G H e} {g' : Sat G H e'}

/-- Agreement after clearing a denominator. -/
structure Clears (f : Sat F G d) (a : F.obj x ⟶ G.obj y) (p : Cut T) : Prop where
  le : x + d ≤ y + p
  eq : a ≫ G.map (homOfLE (le_add_of_nonneg_right p.2)) = f.app x (y + p) le

attribute [reassoc] Clears.eq

namespace Clears

variable {a a' : F.obj x ⟶ G.obj y} {b : G.obj y ⟶ H.obj z}

theorem own (f : Sat F G d) (h : x + d ≤ y) (p : Cut T) :
    f.Clears (f.app x y h) p :=
  ⟨h.trans (le_add_of_nonneg_right p.2), f.post ..⟩

@[reassoc]
theorem post_eq (ha : f.Clears a p) (i : y ⟶ z) (hi : y + p ≤ z) :
    a ≫ G.map i = f.app x z (ha.le.trans hi) := by
  rw [← f.post ha.le (homOfLE hi), ← ha.eq_assoc, ← G.map_comp]
  rfl

theorem mono (ha : f.Clears a p) (h : p ≤ q) : f.Clears a q :=
  ⟨ha.le.trans (add_le_add_right (show (p : T) ≤ _ from h) _), ha.post_eq _ (add_le_add_right (show (p : T) ≤ _ from h) _)⟩

theorem pre (ha : f.Clears a p) (i : z ⟶ x) :
    f.Clears (F.map i ≫ a) p :=
  ⟨(add_le_add_left i.le _).trans ha.le, by rw [Category.assoc, ha.eq, f.pre]⟩

theorem post (ha : f.Clears a p) (i : y ⟶ z) :
    f.Clears (a ≫ G.map i) p :=
  ⟨ha.le.trans (add_le_add_left i.le _), by
    rw [Category.assoc, ← G.map_comp, ha.post_eq _ (add_le_add_left i.le _)]⟩

theorem unique_same (ha : f.Clears a p) (ha' : f.Clears a' p)
    (hp : QSlot.Reg G p) : a = a' := by
  have i : y ≤ y + p := le_add_of_nonneg_right p.2
  have := hp.mono_map (homOfLE i) le_rfl
  rw [← cancel_mono (G.map (homOfLE i)), ha.eq, ha'.eq]

theorem unique (ha : f.Clears a p) (ha' : f.Clears a' q)
    (hp : QSlot.Reg G p) (hq : QSlot.Reg G q) : a = a' :=
  (ha.mono le_self_add).unique_same (ha'.mono le_add_self) (hp.add hq)

theorem exact (ha : f.Clears a p) (h : x + d ≤ y)
    (hp : QSlot.Reg G p) : a = f.app x y h :=
  ha.unique_same (own ..) hp

theorem comp (ha : f.Clears a p) (hb : g.Clears b q) :
    (f.comp g).Clears (a ≫ b) (p+q) := by
  have h1 : y + p + e ≤ z + ((p + q : Cut T) : T) := by
    simpa [add_assoc, add_comm (p : T)] using add_le_add_left hb.le p.val
  have h2 : z + q ≤ z + ((p + q : Cut T) : T) :=
    add_le_add_right (le_add_of_nonneg_left p.2) _
  use by rw [← add_assoc]; exact (add_le_add_left ha.le e).trans h1
  rw [Category.assoc, hb.post_eq _ h2, f.comp_app g ha.le h1, ← ha.eq_assoc, g.pre]

theorem map {D : Type*} [Category* D] (ha : f.Clears a p) (K : C ⥤ D) :
    (f.map K).Clears (K.map a) p :=
  ⟨ha.le, (K.map_comp ..).symm.trans (congrArg K.map ha.eq)⟩

end Clears

/-- `f` refines `g` at all components (after denominator `p`). -/
def Refines (f : Sat F G d) (g : Sat F G e) (p : Cut T) : Prop :=
  ∀ x y h, g.Clears (f.app x y h) p

theorem Clears.trans {a : F.obj x ⟶ G.obj y} (ha : f.Clears a p)
    (hb : f.Refines f' q) : f'.Clears a (p+q) := by
  have h : y + p + q = y + ((p + q : Cut T) : T) := add_assoc ..
  use (hb x _ ha.le).le.trans h.le
  rw [← (hb x _ ha.le).post_eq (homOfLE _) h.le, ← ha.eq_assoc, ← G.map_comp]
  · rfl
  · exact (le_add_of_nonneg_right q.2).trans h.le

namespace Refines

theorem le (hf : f.Refines f' p) : d' ≤ d + p := by
  simpa using (hf 0 _ le_rfl).le

theorem mono (hf : f.Refines f' p) (h : p ≤ q) : f.Refines f' q :=
  fun x y e => (hf x y e).mono h

theorem refl (f : Sat F G d) (p : Cut T) : f.Refines f p :=
  fun _ _ _ => Clears.own ..

theorem trans {d''} {f'' : Sat F G d''} (hf : f.Refines f' p) (hf' : f'.Refines f'' q) :
    f.Refines f'' (p+q) :=
  fun x y h => (hf x y h).trans hf'

theorem comp (hf : f.Refines f' p) (hg : g.Refines g' q) :
    (f.comp g).Refines (f'.comp g') (p+q) :=
  fun x y _ => (hf x _ le_rfl).comp (hg _ y _)

theorem map {D : Type*} [Category* D] (hf : f.Refines f' p) (K : C ⥤ D) :
    (f.map K).Refines (f'.map K) p :=
  fun x y h => (hf x y h).map K

theorem relax (hf : f.Refines f' p) {d₂} (h : d ≤ d₂) : (f.relax h).Refines f' p :=
  fun _ _ _ => hf _ _ _

theorem from_relax {d₂} (h : d' ≤ d₂) (hf : f.Refines (f'.relax h) p) :
    f.Refines f' p :=
  fun x y e => ⟨(add_le_add_right h x).trans (hf x y e).le, (hf x y e).eq⟩

theorem ctor (h : d' ≤ d+p)
    (eq : f.relax (le_add_of_nonneg_right p.2) = f'.relax h) : f.Refines f' p := by
  intro x y hy
  refine ⟨(add_le_add_right h _).trans (by
    rw [← add_assoc]; exact add_le_add_left hy _), ?_⟩
  rw [f.post]
  exact congrArg (fun g => g.app x (y + p) (by
    rw [← add_assoc]; exact add_le_add_left hy _)) eq

theorem eq_relax (hf : f.Refines f' p) :
    f.relax (le_add_of_nonneg_right p.2) = f'.relax hf.le := by
  ext x y h
  rw [relax_app, relax_app, ← f.post le_rfl (homOfLE _)]
  · exact (hf x _ le_rfl).post_eq _ (by rw [add_assoc]; exact h)
  · exact (add_le_add_right (le_add_of_nonneg_right p.2) _).trans h

theorem unique {f₂ : Sat F G d} (hf : f.Refines f' p) (hf₂ : f₂.Refines f' q)
    (hp : QSlot.Reg G p) (hq : QSlot.Reg G q) : f = f₂ := by
  ext x y h
  exact (hf _ _ h).unique (hf₂ _ _ h) hp hq

theorem qslot [HasZeroMorphisms C] [HasCokernels C]
    (hf : f.Refines f' p) (ps : List (Cut T)) :
    (f.qslot ps).Refines (f'.qslot ps) p := by
  refine ctor hf.le ?_
  rw [← relax_qslot, ← relax_qslot, hf.eq_relax]

end Refines

/-- Pins slide on `F` by degree `d` with denominator `p`. -/
def Slides (F : T ⥤ C) (d : T) (p : Cut T) : Prop :=
  ∃ f : Sat F F d, f.Refines (.id F) p

namespace Slides

def sat (h : Slides F d p) : Sat F F d := h.choose

theorem refines (h : Slides F d p) : h.sat.Refines (.id F) p := h.choose_spec

theorem le (h : Slides F d p) : 0 ≤ d + p := h.refines.le

theorem mono (h : Slides F d p) (hp : p ≤ q) : Slides F d q :=
  ⟨_, h.refines.mono hp⟩

theorem relax (h : Slides F d p) (hd : d ≤ e) : Slides F e p :=
  ⟨_, h.refines.relax hd⟩

theorem nonneg (F : T ⥤ C) (hd : 0 ≤ d) (p : Cut T) : Slides F d p :=
  ⟨_, (Refines.refl (.id F) p).relax hd⟩

/-- The slide action on a homogeneous map. -/
def slide (h : Slides G e p) (f : Sat F G d) : Sat F G (d+e) :=
  f.comp h.sat

theorem slide_refines (h : Slides G e p) (f : Sat F G d) :
    (h.slide f).Refines f p := by
  intro x y hxy
  rw [slide, comp_app']
  have r : x + d + e ≤ y := by rwa [add_assoc]
  have hy : x + d ≤ y + p := by
    simpa only [add_zero] using (h.refines _ _ r).le
  exact ⟨hy, by rw [Category.assoc, (h.refines _ _ r).eq, id_app, f.post]⟩

theorem add (h : Slides F d p) (g : Slides F e q) : Slides F (d+e) (p+q) := by
  rw [add_comm p q]
  exact ⟨_, (g.slide_refines _).trans h.refines⟩

theorem map {D : Type*} [Category* D] (h : Slides F d p) (K : C ⥤ D) :
    Slides (F ⋙ K) d p :=
  ⟨_, h.refines.map K⟩

theorem qslot [HasZeroMorphisms C] [HasCokernels C] (h : Slides F d p) (ps : List (Cut T)) :
    Slides (QSlot F ps) d p := by
  have := h.refines.qslot ps
  rw [id_qslot] at this
  exact ⟨_, this⟩

end Slides

/-- If every component admits a denominator-`p` representative, the
representatives define a Sat. Requires regularity to identify them. -/
theorem exists_refines (hp : QSlot.Reg G p)
    (h : ∀ (x y : T), x + d' ≤ y → ∃ a : F.obj x ⟶ G.obj y, f.Clears a p) :
    ∃ f' : Sat F G d', f'.Refines f p := by
  choose a ha using h
  refine ⟨{ app := a, pre := ?_, post := ?_ }, ha⟩
  · exact fun i r => ((ha _ _ r).pre i).unique_same (ha ..) hp
  · exact fun r i => ((ha _ _ r).post i).unique_same (ha ..) hp

namespace Slides

variable [Abelian C]

open QSlot

private theorem passes (hq : Killed (QSlot F [p]) q) (hp : Reg F p)
    (i : y ⟶ z) (hi : y + p = z) (j : x ⟶ z) (hj : x + q ≤ z) :
    ∃ a, a ≫ F.map i = F.map j := by
  have : y = z - p := (eq_sub_iff_add_eq.mpr hi)
  subst y
  have := hp.mono_map i hi.ge
  have hz : F.map j ≫ cokernel.π (F.map i) = 0 := by
    obtain ⟨u, hu⟩ := (π_isProjection F [p] z).factors (cokernel.π (F.map i)) (by
      intro r hr
      rw [List.mem_singleton.mp hr]
      exact cokernel.condition (F.map i))
    rw [← hu, (π F [p]).naturality_assoc, hq.eq_zero j hj, zero_comp, comp_zero]
  exact ⟨_, Abelian.monoLift_comp (F.map i) (F.map j) hz⟩

/-- If the positive cost `q` vanishes modulo the regular denominator
`p`, one may transfer by cost difference `q−p`. -/
theorem of_killed (hp : Reg F p) (hq : Killed (QSlot F [p]) q) :
    Slides F ((q : T) - p) p := by
  apply exists_refines hp
  intro x y h
  rw [← add_sub_assoc, sub_le_iff_le_add] at h
  have i : y ≤ y + p := le_add_of_nonneg_right p.2
  have j : x ≤ y + p := (le_add_of_nonneg_right q.2).trans h
  obtain ⟨a, ha⟩ := passes hq hp (homOfLE i) rfl (homOfLE j) h
  exact ⟨a, ⟨by simpa using j, ha⟩⟩

end Slides
end BSD.SharedCat.Sat

end OAI.NumberTheory.BirchSwinnertonDyer
