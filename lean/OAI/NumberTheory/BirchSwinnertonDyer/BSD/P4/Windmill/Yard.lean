module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Wing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Hull

/-!
# From wings to smaller shallow quotients

The wing lattice at any cutoff rationalizes to the band there,
hence also canonically to the band at cutoff zero.

Suppose at a working cutoff r we have *another* shallow quotient on
the p-local stage whose kernel is sandwiched between depth stages.
This will be the quotient used for filling.

Then it's also a quotient of the arithmetic band. More precisely we
get:

* a retraction between the ambient spaces;
* the kernel is killed by further shortening the depth;
* for the raw working lattices at r this is an integral retraction;
* the projection formula works also on the stage at a later cutoff t,
  allowing application to blocks which move from r to t.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 60000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill

open _root_.CategoryTheory CategoryTheory Category Limits Subobject Preadditive
open SharedCat Frac P2 Shore Soundings Landing

variable {R : Realization} {X : Shore R} {p : Nat.Primes}
  (m : X.Mobile p) {r t b a : ℝ} {Y : R.sat.RAb}

local notation "P" => some (p.val)

open Depth Log
private lemma hull_fall (A : Raw R.A) : Hull P (fall p A) := by
  unfold fall
  have h : Hull P ((R.evalLat.obj A).unitι p) := hull_ι P ((R.evalLat.obj A).unit p)
  exact h.pre _ (by infer_instance)

private lemma hull_plummet : Hull P (plummet p X r b) :=
  (hull_fall (clove X p r 0 b)).post
    (asIso ((toAdic R p).map (X.drift r p 0 b)))

lemma wing_ext (loc : IsLocal P Y) (hb : 0 ≤ b) {f g : spoolEnd p X b ⟶ Y}
    (w : wing m r hb ≫ f = wing m r hb ≫ g) : f = g := by
  have := (land_ses m r hb).epi
  exact hull_plummet.ext loc ((cancel_epi (land m r hb)).mp (by rwa [← assoc, ← assoc]))


private lemma route_factor (hb : 0 ≤ b) (loc : IsLocal P Y)
    {f : (coastU m r 0 : R.sat.RAb) ⟶ Y}
    (h : ofLE _ _ (m.anti hb r 0) ≫ f = 0) :
    ∃ g, wing m r hb ≫ g = f := by
  refine ⟨hull_plummet.desc loc ((land_ses m r hb).desc f h), ?_⟩
  rw [wing, assoc, hull_plummet.comp_desc, IsSES.g_desc]

abbrev shorten (p : Nat.Primes) (X : Shore R) (hab : a ≤ b) :
    spoolEnd p X b ⟶ spoolEnd p X a :=
  (toAdic R p).map ((X.band p).tr (le_refl 0) hab)

/-- Wing at depth b to some shallow quotient. -/
structure Yard (ha : 0 ≤ a) (hab : a ≤ b) (L : Subobject Y)
    (f : (coastU m r 0 : R.sat.RAb) ⟶ Y)
    (g : (coastU m t 0 : R.sat.RAb) ⟶ Y) where
  ρ : Retract Y (spoolEnd p X b)
  start : wing m r (ha.trans hab) ≫ ρ.r = f
  later : wing m t (ha.trans hab) ≫ ρ.r = g
  cut : ρ.r ≫ ρ.i ≫ shorten p X hab = shorten p X hab
  down : MapsTo ρ.r (imageSubobject (wing m r (ha.trans hab))) L
  up : MapsTo ρ.i L (imageSubobject (wing m r (ha.trans hab)))


private lemma vanish (ha : 0 ≤ a)
    {u : (coastU m r 0 : R.sat.RAb) ⟶ _}
    (h : (coastU m r a).Factors (u ≫ (coastU m r 0).arrow)) :
    u ≫ wing m r ha = 0 := by
  have e : (coastU m r a).factorThru _ h ≫ ofLE _ _ (m.anti ha r 0) = u := by
    rw [← cancel_mono (coastU m r 0).arrow, assoc, ofLE_arrow, factorThru_arrow]
  rw [← e, assoc, (wing_exact m r ha).zero, comp_zero]

lemma local_spool (X : Shore R) (p : Nat.Primes) (d : ℝ) :
    IsLocal (some p.val) (spoolEnd p X d) := (hull_plummet (r := 0)).loc


theorem yard (ha : 0 ≤ a) (hab : a ≤ b) {L : Subobject Y}
    {f : (coastU m r 0 : R.sat.RAb) ⟶ Y}
    {g : (coastU m t 0 : R.sat.RAb) ⟶ Y}
    (h : Hull P L.arrow)
    (im : imageSubobject f ≤ L)
    (split : ∃ s, s ≫ f = L.arrow)
    (support : ∀ u : (coastU m r 0 : R.sat.RAb) ⟶ _, u ≫ f = 0 →
      (coastU m r a).Factors (u ≫ (coastU m r 0).arrow))
    (rt : r ≤ t)
    (inc : ofLE _ _ ((m.slot 0).mono rt 0) ≫ g = f)
    (high : ofLE _ _ (m.anti (ha.trans hab) t 0) ≫ g = 0) :
    Nonempty (Yard m ha hab L f g) := by
  have hb := ha.trans hab
  obtain ⟨v,later⟩ := route_factor m hb h.loc high
  have start : wing m r hb ≫ v = f := by rw [← wing_up m rt, assoc, later, inc]
  obtain ⟨s,sec⟩ := split
  obtain ⟨i,up⟩ : ∃ i, L.arrow ≫ i = s ≫ wing m r hb :=
    ⟨_,h.comp_desc (local_spool X p b) _⟩
  have ret : i ≫ v = 𝟙 _ := h.ext h.loc (by rw [← assoc, up, assoc, start, sec, comp_id])
  refine ⟨⟨⟨i,v,ret⟩,start,later,?_,?_,?_⟩⟩
  · obtain ⟨q,eq⟩ : ∃ q, q ≫ L.arrow = f :=
      ⟨_,L.factorThru_arrow _ (image_le_iff.mp im)⟩
    have e := vanish m ha (support (q ≫ s - 𝟙 _) (by rw [sub_comp, assoc, sec, eq, id_comp, sub_self]))
    rw [sub_comp, id_comp, assoc, sub_eq_zero] at e
    have w : wing m r hb ≫ shorten p X hab = wing m r ha := by
      rw [shorten, wing_tr m le_rfl hab hb ha, ofLE_refl, id_comp]
    dsimp only
    apply wing_ext (r := r) m (local_spool X p a) hb
    rw [← assoc, start, ← eq, assoc, ← assoc L.arrow, up, assoc, w, e]
  · dsimp only
    rw [MapsTo, ← image_comp, start]
    exact im
  · dsimp only
    change imageSubobject (L.arrow ≫ i) ≤ _
    rw [up, image_comp]
    exact push_le_image ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill
