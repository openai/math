module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Badge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Precision.Stable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Basic

/-!
# Spell at the crown

A criterion to recognize arrows on soft prefixes: compatible with
an operation on stationary slots acting at the two crowns
(full overrides at both ends).
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6.Epoch
open P3.Stars Cable

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
variable {b : Bgt I} {c : Bgt J} {r : J → I}
variable {k : I → Docking}
namespace Roster
variable {X Y Z : e.Roster hs b k}
variable {d t d' t' d'' t'' : Rise b.u}
variable {z z' : (hs.wx b.u).T}

variable (X Y)

/-- Crown twist. -/
abbrev crown (d t : Rise b.u) := X.hat d t Finset.univ

abbrev pin (g : X.Gate d t) :
    X.E g Finset.univ_nonempty ⟶ X.y.cut d :=
  X.ready.pin g

/-- Exact compatibility with a crown component. -/
structure InkSpell {X Y : e.Roster hs b k} (g : X.Gate d t) (g' : Y.Gate d' t')
    (f : Sat X.film Y.film z)
    (a : X.y.cut d ⟶ Y.y.cut d') : Prop where
  paid : X.crown d t + z ≤ Y.crown d' t'
  square : X.pin g ≫ a =
    (X.badge g Finset.univ_nonempty).send (Y.badge g' Finset.univ_nonempty)
      (f.Γ.app _ _ paid) ≫ Y.pin g'


variable (p : Spend b)

abbrev hem (d : Rise b.u) := (p.atZone e s).obj X.y d

abbrev softPin (g : X.Gate d t) :
    X.softE p.rail g Finset.univ_nonempty ⟶ X.hem p d :=
  (p.atZone e s).embed.map (X.pin g)

abbrev softInc (g : X.Gate d t) (g' : X.Gate d' t')
    {m m' : Finset Bool} (hm : m.Nonempty) (hm' : m'.Nonempty)
    (l : X.hat d t m ≤ X.hat d' t' m') :
    X.softE p.rail g hm ⟶ X.softE p.rail g' hm' :=
  (p.atZone e s).embed.map (X.ready.inc (g.pole hm) (g'.pole hm') (X.hat_le.mp l))

lemma softTwine (g : X.Gate d t) :
    Twine
      (X.softInc p g g (Finset.singleton_nonempty false) Finset.univ_nonempty
        (X.hat_mono le_rfl le_rfl (Finset.subset_univ _)))
      (X.softInc p g g (Finset.singleton_nonempty true) Finset.univ_nonempty
        (X.hat_mono le_rfl le_rfl (Finset.subset_univ _)))
      (X.softPin p g) :=
  (X.ready.twine g).map _

abbrev Op (z) := Sat (X.scrim p.rail) (Y.scrim p.rail) z

variable {X Y}

/-- Soft compatibility with a crown component. -/
structure Spell (g : X.Gate d t) (g' : Y.Gate d' t')
    (f : X.Op Y p z) (a : X.hem p d ⟶ Y.hem p d') : Prop where
  paid : X.crown d t + z ≤ Y.crown d' t'
  square : X.softPin p g ≫ a =
    (X.softBadge p.rail g Finset.univ_nonempty).send (Y.softBadge p.rail g' Finset.univ_nonempty)
      (f.Γ.app _ _ paid) ≫ Y.softPin p g'


variable {g : X.Gate d t} {g' : Y.Gate d' t'} {g'' : Z.Gate d'' t''}


lemma InkSpell.soft {f : Sat X.slot Y.slot z} {a}
    (h : InkSpell g g' ((hs.ink b.u).push f) a) :
    Spell p g g' ((p.rail.paint hs).push f) ((p.atZone e s).embed.map a) := by
  refine ⟨h.paid, ?_⟩
  rw [softPin, softPin, ← (p.atZone e s).embed.map_comp, h.square, Functor.map_comp,
    X.softBadge_send Y]
  rfl


lemma Spell.id (g : X.Gate d t) (g' : X.Gate d' t')
    (hd : d' ≤ d) (ht : t ≤ t') :
    Spell p g g' (Sat.id _) ((p.atZone e s).π X.y d d') := by
  have l := X.hat_mono hd ht (Finset.subset_univ Finset.univ)
  refine ⟨(add_zero _).le.trans l, ?_⟩
  rw [Sat.Γ_id, Sat.id_app, X.softBadge_inc]
  exact (Functor.map_comp _ _ _).symm.trans
    ((congrArg _ (X.ready.pin_shift g g' hd ht)).trans (Functor.map_comp _ _ _))


variable {p} {f : X.Op Y p z} {a a' : X.hem p d ⟶ Y.hem p d'}

lemma Spell.unique (h : Spell p g g' f a) (h' : Spell p g g' f a') :
    a = a' := by
  rw [← cancel_epi (X.softPin p g), h.square, h'.square]

lemma Spell.comp {f' : Y.Op Z p z'} {a'}
    (h : Spell p g g' f a) (h' : Spell p g' g'' f' a') :
    Spell p g g'' (f.comp f') (a ≫ a') := by
  refine ⟨?_, ?_⟩
  · rw [← add_assoc]
    exact (add_le_add_left h.paid _).trans h'.paid
  · rw [Sat.Γ_comp, Sat.comp_app _ _ h.paid h'.paid,
      ← Category.assoc, h.square, Category.assoc, h'.square,
      ← Category.assoc, ← RepBy.send_comp]


lemma Spell.relax (h : Spell p g g' f a) (l : z ≤ z')
    (u : X.crown d t + z' ≤ Y.crown d' t') :
    Spell p g g' (f.relax l) a :=
  ⟨u, by rw [Sat.Γ_relax, Sat.relax_app]; exact h.square⟩

lemma Spell.of_relax {l : z ≤ z'} (h : Spell p g g' (f.relax l) a) :
    Spell p g g' f a :=
  ⟨(add_le_add_right l _).trans h.paid, by rw [h.square, Sat.Γ_relax, Sat.relax_app]⟩

lemma Spell.sub {f' : X.Op Y p z} (h : Spell p g g' f a) (h' : Spell p g g' f' a') :
    Spell p g g' (f-f') (a-a') :=
  ⟨h.paid, by rw [Preadditive.comp_sub, h.square, h'.square,
      Sat.Γ_sub, Sat.sub_app, RepBy.send_sub, Preadditive.sub_comp]⟩

lemma Spell.zero (p : Spend b) (g : X.Gate d t) (g' : Y.Gate d' t')
    (u : X.crown d t + z ≤ Y.crown d' t') :
    Spell p g g' (0 : X.Op Y p z) 0 :=
  ⟨u, by simp⟩


lemma Spell.pre (h : Spell p g g' f a) (g0 : X.Gate d'' t'')
    (hd : d ≤ d'') (ht : t'' ≤ t) :
    Spell p g0 g' f ((p.atZone e s).π X.y d'' d ≫ a) := by
  have v := (Spell.id p g0 g hd ht).comp h
  rw [Sat.id_comp] at v
  exact v.of_relax

lemma Spell.post (h : Spell p g g' f a) (g0 : Y.Gate d'' t'')
    (hd : d'' ≤ d') (ht : t' ≤ t'') :
    Spell p g g0 f (a ≫ (p.atZone e s).π Y.y d' d'') := by
  have v := h.comp (Spell.id p g' g0 hd ht)
  rw [Sat.comp_id] at v
  exact v.of_relax

lemma Spell.lift (h : Spell p g g' f a) (ht : t' ≤ t'') :
    Spell p g (g'.rise ht) f a := by
  have v := h.post (g'.rise ht) le_rfl ht
  rwa [Precision.π_self, Category.comp_id] at v

lemma Spell.lower (h : Spell p g g' f a) (g0 : X.Gate d t'') (ht : t'' ≤ t) :
    Spell p g0 g' f a := by
  have v := h.pre g0 le_rfl ht
  rwa [Precision.π_self, Category.id_comp] at v


lemma Gate.directed (g : X.Gate d t) (g' : X.Gate d t') :
    ∃ t'', t'' ≤ t ∧ t'' ≤ t' ∧ X.Gate d t'' := by
  refine ⟨⟨fun i => min (t i) (t' i), ?_⟩, fun i => min_le_left .., fun i => min_le_right ..,
    ⟨fun i => ?_⟩⟩
  · simp only [Nat.cast_min]
    exact t.bound.min t'.bound
  · change e.station.Gate _ _ (min _ _)
    rcases min_choice (t i) (t' i) with h|h <;> rw [h]
    exacts [g.valid i, g'.valid i]

lemma Spell.uniq {u v} {k : X.Gate d u} {l : Y.Gate d' v}
    (h : Spell p g g' f a) (h' : Spell p k l f a') : a = a' := by
  obtain ⟨w, hw, hw', m⟩ := g.directed k
  exact ((h.lower m hw).lift (le_sup_left (b := v))).unique
    ((h'.lower m hw').lift le_sup_right)


variable (p)

/-- Stable prescription at a crown. -/
structure Stencil (g : X.Gate d t) (g' : Y.Gate d' t')
    (f : X.Op Y p z) (F : X.y ⟶ Y.y) : Prop where
  stable : (p.atZone e s).Stable d d' F
  spell : Spell p g g' f ((p.atZone e s).cut d d' F stable.ok)

namespace Stencil

lemma id (g : X.Gate d t) (g' : X.Gate d' t')
    (hd : d' ≤ d) (ht : t ≤ t') :
    Stencil p g g' (Sat.id _) (𝟙 _) :=
  ⟨Precision.stable_id _ hd, Spell.id p g g' hd ht⟩

lemma zero (g : X.Gate d t) (g' : Y.Gate d' t') (u : X.crown d t + z ≤ Y.crown d' t') :
    Stencil p g g' (0 : X.Op Y p z) 0 :=
  ⟨Precision.stable_zero _, by rw [Precision.cut_zero]; exact Spell.zero p g g' u⟩

variable {p} {F : X.y ⟶ Y.y}

lemma comp {f' : Y.Op Z p z'} {F'}
    (h : Stencil p g g' f F) (h' : Stencil p g' g'' f' F') :
    Stencil p g g'' (f.comp f') (F ≫ F') := by
  refine ⟨h.stable.comp h'.stable, ?_⟩
  rw [h'.stable.cut_comp h.stable.ok]
  exact h.spell.comp h'.spell

lemma relax (h : Stencil p g g' f F) (l : z ≤ z')
    (u : X.crown d t + z' ≤ Y.crown d' t') :
    Stencil p g g' (f.relax l) F :=
  ⟨h.stable, h.spell.relax l u⟩

lemma of_relax {l : z ≤ z'} (h : Stencil p g g' (f.relax l) F) :
    Stencil p g g' f F :=
  ⟨h.stable, h.spell.of_relax⟩

lemma sub {f' : X.Op Y p z} {F'} (h : Stencil p g g' f F) (h' : Stencil p g g' f' F') :
    Stencil p g g' (f-f') (F-F') := by
  refine ⟨h.stable.sub h'.stable, ?_⟩
  rw [Precision.cut_sub _ h.stable.ok h'.stable.ok]
  exact h.spell.sub h'.spell

lemma pre (h : Stencil p g g' f F) (g0 : X.Gate d'' t'')
    (hd : d ≤ d'') (ht : t'' ≤ t) : Stencil p g0 g' f F := by
  refine ⟨h.stable.mono hd le_rfl, ?_⟩
  rw [← h.stable.stable d'']
  exact h.spell.pre g0 hd ht

lemma post (h : Stencil p g g' f F) (g0 : Y.Gate d'' t'')
    (hd : d'' ≤ d') (ht : t' ≤ t'') : Stencil p g g0 f F := by
  refine ⟨h.stable.mono le_rfl hd, ?_⟩
  rw [← Precision.cut_π _ _ (show d''.level ≤ d'.level from hd)]
  exact h.spell.post g0 hd ht

lemma lift (h : Stencil p g g' f F) (ht : t' ≤ t'') :
    Stencil p g (g'.rise ht) f F :=
  h.post _ le_rfl ht

end Stencil

end Roster
end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
