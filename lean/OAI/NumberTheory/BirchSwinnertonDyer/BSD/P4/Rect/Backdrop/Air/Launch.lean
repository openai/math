module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Pitch

/-!

# Launching flights

At a fresh pool, steer on changing packet or coefficient by operating
on prototypes in horizontal coordinates. We prove formulas on tone
(reading rows native to the packet), characterizing these arrows
independently of that pool.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air
open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} {D E : Backdrop C} {Y Z : Primary}
variable {p q : Packet} {P : Pool C} {l : Nat.Primes} {j : ℕ}

/-- The arrow characterized by a commuting square. -/
def via {X U V W : Raw C.R.AQ} (e : X ≅ U) (d : W ≅ V) (g : U ⟶ V) :=
  e.hom ≫ g ≫ d.inv

lemma via_hom {X U V W : Raw C.R.AQ} (e : X ≅ U) (d : W ≅ V) (g : U ⟶ V) :
    via e d g ≫ d.hom = e.hom ≫ g := by simp [via]

/-- Slot restriction (makes sense under backdrop comparison and
contact), viewed as a link. -/
def breeze (D : Backdrop C) (p : Packet) (E : Backdrop C) (q : Packet) :
    (D.stalk p).Links (E.stalk q) :=
  fun j => (payQ C).map ((D.baseFloor j p).res (E.baseFloor j q))

lemma breeze_eq (b : D ≤ E) (h : Contact j p q) :
    breeze D p E q j = plumb b h.spanway := rfl

lemma breeze_pair (b : D ≤ E) (Y : Primary) (h : Contact Y.height p q)
    (hp : Here C p.face) (hq : Here C q.face)
    (ep : Free P (D.foot p.face)) (eq : Free P (E.foot q.face))
    (le : j ≤ Y.height) (u) :
    ((D.stalk p).link _ P Y (breeze D p E q)).toFinite l ≫ (E.stalk q).row P Y l j u =
      (D.stalk p).row P Y l j u ≫ (plumb b (h.weaken le).spanway).toFinite l := by
  have z : FreshZone P (D.foot p.face ∪ E.foot q.face) :=
    ⟨Set.union_subset (D.foot_axes hp) (E.foot_axes hq),
      Set.disjoint_union_right.mpr ⟨ep,eq⟩⟩
  rw [← breeze_eq b (h.weaken le)]
  refine z.link_row ((D.alive hp).mono Set.subset_union_left)
      ((E.alive hq).mono Set.subset_union_right) (breeze D p E q)
      (fun k _ lk => plumb_over b (h.weaken lk).spanway hq) ?_ _
  intro k m lk
  exact (plumb_plumb b (h.weaken lk).spanway (le_refl E) (.lower q m) hq).trans
    (plumb_plumb (le_refl D) (.lower p m) b (h.weaken le).spanway hq).symm

lemma fresh_pair {D E : Backdrop C} (hp : Here C p.face) (hq : Here C q.face) :
    ∃ P : Pool C, Free P (D.foot p.face) ∧ Free P (E.foot q.face) ∧
      P.active ⊆ C.halo (D.foot p.face ∪ E.foot q.face) :=
  (C.exists_pool_halo (Set.union_subset (D.foot_axes hp) (E.foot_axes hq))
    ((D.foot_nonempty p).mono Set.subset_union_left)
    ((D.foot_finite _).union (E.foot_finite _))).imp fun _ ⟨a,d⟩ =>
      ⟨d.mono_right Set.subset_union_left,d.mono_right Set.subset_union_right,a⟩

lemma via_toFinite {X U V W : Raw C.R.AQ} (e : X ≅ U) (d : W ≅ V) (g : U ⟶ V)
    {T} (r : V.toFinite l ⟶ T) :
    (via e d g).toFinite l ≫ d.hom.toFinite l ≫ r =
    e.hom.toFinite l ≫ g.toFinite l ≫ r := by
  unfold Proj.Hom.toFinite
  rw [← Category.assoc, ← Functor.map_comp,via_hom,Functor.map_comp,Category.assoc]

/-- Flight on change of packet exists, specified by its action on tones. -/
lemma soaring (b : D ≤ E) (Y : Primary) (h : Contact Y.height p q) :
    ∃ f : D.K Y p ⟶ E.K Y q,
      ∀ (hp : Here C p.face) (hq : Here C q.face) {l j}, 0 < j →
        ∀ le : j ≤ Y.height, ∀ {u}, Y.Silent l (j-1) u →
        f.toFinite l ≫ E.tone Y hq l j u =
        D.tone Y hp l j u ≫ (plumb b (h.weaken le).spanway).toFinite l := by
  by_cases hq : Here C q.face
  · have hp := here_of_spanway h.spanway hq
    obtain ⟨P,ep,eq,_⟩ := fresh_pair (D := D) (E := E) hp hq
    refine ⟨via (D.tether Y hp ep) (E.tether Y hq eq)
      ((D.stalk p).link _ P Y (breeze D p E q)), ?_⟩
    intro _ _ l j pos le u hu
    rw [← E.tether_row Y hq eq pos hu,via_toFinite,
      breeze_pair b Y h hp hq ep eq le, D.tether_row_assoc Y hp ep pos hu]
  · exact ⟨0,fun _ h => (hq h).elim⟩

lemma sending (D : Backdrop C) (g : Y ⟶ Z) (p : Packet) :
    ∃ f : D.K Y p ⟶ D.K Z p,
      ∀ (hp : Here C p.face) {l j}, 0 < j →
        ∀ {u}, Z.Silent l (j-1) u →
        f.toFinite l ≫ D.tone Z hp l j u =
        D.tone Y hp l j ((Primary.dRMap l g).dualMap u) := by
  by_cases hp : Here C p.face
  · have e := D.reference_free p
    refine ⟨via (D.tether Y hp e) (D.tether Z hp e)
      ((D.stalk p).hand _ g), ?_⟩
    intro _ l j pos u hu
    rw [← D.tether_row Z hp e pos hu,via_toFinite,
      (D.fresh hp e).hand_row (D.alive hp) g pos hu]
    exact D.tether_row Y hp e pos (hu.comp g)
  · exact ⟨0,fun h => (hp h).elim⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air
