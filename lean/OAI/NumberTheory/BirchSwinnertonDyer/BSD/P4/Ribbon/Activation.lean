module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.StrictEq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonDawn

/-!
# Band activation at critical width

The restriction to a star after forgetting some critical-width leaves
is an isomorphism on bands. Moreover our gauges make this an actual
coordinate equality. In this file:

* `Valid.activation`, `Valid.activation_eq`: restriction after `keep`.
* `Restrict.activation_eq`: critical insertions (also allows varying
  dummy data).
* `Valid.ghost_link`, `Valid.ghost_eq`: the ghost-to-original arrow,
  a composite of activation and reset, also gives coordinate equality.
* `Valid.mirror_link`, `Valid.mirror_eq`: likewise from the mirror
  (canonical rectangle) to the original.
* `Link.strictEq`: the general equality criterion.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon

variable {X Y Z : Ribbon} {C : Context}

lemma Valid.mirror_link (hx : X.Valid C) (v : Place ℚ) :
    Link C (X.mirror v) X :=
  ((Restrict.pane _).link (hx.mirror v) (hx.adjust v.spare)).trans
    ((Reset.adjust _ _).symm.link (hx.adjust v.spare) hx)

lemma Valid.mirror_eq (hx : X.Valid C) (v : Place ℚ) :
    ((res C (X.mirror v) X).localMap v).StrictEq := by
  exact (luminous C).equality hx v

lemma Link.band_comp (h : Link C X Y) (j : Link C Y Z) (v : Place ℚ) :
    (res C X Y).localMap v ≫ (res C Y Z).localMap v = (res C X Z).localMap v := by
  rw [← Wide.Hom.localMap_comp,h.comp j]


lemma Link.strictEq (h : Link C X Y) (v : Place ℚ) (e : X.mirror v = Y.mirror v) :
    ((res C X Y).localMap v).StrictEq := by
  apply (h.src.mirror_eq v).cancel
  rw [(h.src.mirror_link v).band_comp h,e]
  exact h.tgt.mirror_eq v

lemma Valid.ghost_link (hx : X.Valid C) (v : Place ℚ) (s) :
    Link C (X.ghost v s) X :=
  ((Restrict.keep ..).link (hx.ghost v s) (hx.patch ..)).trans
    ((Reset.patch ..).symm.link (hx.patch ..) hx)

lemma Valid.ghost_eq (hx : X.Valid C) (v : Place ℚ) (s) :
    ((res C (X.ghost v s) X).localMap v).StrictEq :=
  (hx.ghost_link ..).strictEq v (X.mirror_ghost v s)

lemma Valid.ghost_iso (hx : X.Valid C) (v : Place ℚ) (s) :
    ((res C (X.ghost v s) X).localMap v).StrictIso :=
  (hx.ghost_eq v s).strictIso

lemma Valid.activation_eq (hx : X.Valid C) (s : Set ℝ)
    (h : ∀ i ∈ X.leaves, i ∉ s → X.width i = (X.star.spoke i).mass) (v) :
    ((res C (X.keep s) X).localMap v).StrictEq :=
  by
    have e : X.ghost v s = X.keep s := by rw [ghost,X.patch_self _ h]
    rw [← e]
    exact hx.ghost_eq v s

lemma Valid.activation (hx : X.Valid C) (s : Set ℝ)
    (h : ∀ i ∈ X.leaves, i ∉ s → X.width i = (X.star.spoke i).mass) (v) :
    ((res C (X.keep s) X).localMap v).StrictIso :=
  (hx.activation_eq s h v).strictIso


lemma Restrict.activation_eq (h : Restrict X Y) (hx : X.Valid C) (hy : Y.Valid C)
    (hb : X.base = Y.base)
    (old : ∀ i ∈ X.leaves, X.star.spoke i = Y.star.spoke i)
    (fresh : ∀ i ∈ Y.leaves, i ∉ X.leaves → Y.width i = (Y.star.spoke i).mass)
    (v) :
    ((res C X Y).localMap v).StrictEq :=
  (h.link hx hy).strictEq v (h.mirror v hb old fresh)

lemma Reset.spare_eq {v : Place ℚ} (h : Reset X Y v.spare)
    (hx : X.Valid C) (hy : Y.Valid C) :
    ((res C X Y).localMap v).StrictEq :=
  (h.link hx hy).strictEq v (h.mirror v)


/-- Transport along ghosts. This formulation works also for the
removal operation (not a restriction profile). -/
lemma ghost_same (hx : X.Valid C) (hy : Y.Valid C) (v : Place ℚ) (s t)
    {f : (X.ghost v s).wide C ⟶ (Y.ghost v t).wide C} {g : X.wide C ⟶ Y.wide C}
    (e : f ≫ res C _ Y = res C _ X ≫ g) :
    (f.localMap v).Same (g.localMap v) :=
  (hx.ghost_eq v s).square (hy.ghost_eq v t)
    (congrArg (fun k => k.localMap v) e)

lemma Link.ghost_same (h : Link C X Y) (v : Place ℚ) (s t)
    (j : Link C (X.ghost v s) (Y.ghost v t)) :
    ((res C (X.ghost v s) (Y.ghost v t)).localMap v).Same
      ((res C X Y).localMap v) :=
  Ribbon.ghost_same h.src h.tgt v s t
    (j.comm (h.tgt.ghost_link v t) (h.src.ghost_link v s) h)

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
