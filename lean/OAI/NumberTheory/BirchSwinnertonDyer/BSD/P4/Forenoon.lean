module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day.TestRow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice.Chord.StripChord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.More

/-!
# Unary operator on D in finite coordinates

`Bell.strike` acts on D in jet-D coordinates row by row by `enact`
(the operator on the scalar bead).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Sense
open _root_.CategoryTheory CategoryTheory P2 P3 Patch SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p Unit)
variable (w : Wrd Unit) (hw : w.axes ⊆ {()})
variable {ps : List (Cut (STw p Unit))} (m : S.Moored ps ())
variable {e : Pole} (f : R.OSat S.dir e)

lemma wind_white (i) :
    ((S.wind w f).qslot ps).append ((S.white w none hw m).π i) =
    ((S.wind 1 f).qslot ps).prepend ((S.white w none hw m).π i) := by
  let u := (S.eta w).strip () (S.unary_basis _ _ hw)
  exact (S.wind_eta w f).white_π (S.wind_sky 1 f) u u
    (m.live _) (m.live _) (m.live _) (m.live _) i

lemma wind_brume (a) :
    ((S.wind 1 f).qslot ps).append (S.brume 1 m a) =
    ((S.wind 1 f).qslot ps).prepend (S.brume 1 m a) :=
  ((S.wind_sky 1 f).slot () (m.live _) (m.live _) _).symm

lemma wind_waft {x y} (h : x + STw.path p e ≤ y) (u) :
    ((S.wind w f).qslot ps).Γ.app x y h ≫ (Γmap (S.waft w none hw m u)).app y =
    (Γmap (S.waft w none hw m u)).app x ≫ ((S.wind 1 f).qslot ps).Γ.app x y h := by
  rw [waft_apply, Γmap_app_sum, Γmap_app_sum, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Γmap_comp, NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc,
    Sat.across h (S.wind_white w hw m f i), Category.assoc, Category.assoc]
  exact _ ≫= Sat.across h (S.wind_brume m f (u i))

end BSD.P4.Sense

namespace BSD.P4.Bead
open _root_.CategoryTheory CategoryTheory P2 P3 Log Proj.Hom SharedCat Common.Hodge

variable {C : Context} {B : Bead C} {V : Primary} {P Q : Width}

abbrev upper (B : Bead C) (V : Primary) := plus V B.hi

variable {m : B.Move} (h : B.Bell (B.upper V) m P Q) (k : B.Bell 1 m P Q) {τ : ℕ}

namespace Day
variable (d : B.Day)

section
variable (V)

abbrev ping (τ u) :=
  d.watch.waft (B.upper V) none (by simp [upper, plus]) (d.moored τ) u

abbrev pingZero (τ u) :=
  (d.beadView (B.upper V) τ).peer (d.beadView 1 τ) ((Γmap (d.ping V τ u)).app d.zero)

abbrev pingTop (P τ u) :=
  (d.bandView (B.upper V) P τ).peer (d.bandView 1 P τ) ((Γmap (d.ping V τ u)).app (d.date P))

end

lemma ping_raise (hp : B.top (B.upper V) ≤ P) (hq : B.roofS ≤ P) (τ u) :
    d.pingZero V τ u ≫ d.red.map (B.raise hq τ) =
    d.red.map (B.raiseW (B.upper V) hp τ) ≫ d.pingTop V P τ u :=
  Viewer.peer_go _ _ _ _ (d.ping V τ u)
    (d.peer_rise (B.upper V) (B.reaches hp) τ)
    (d.peer_rise 1 (B.reaches hp) τ)

lemma ping_turn (ht : Small τ) (u) :
    d.pingTop V P τ u ≫ d.red.map (k.spin ht) =
    d.red.map (h.spin ht) ≫ d.pingTop V Q τ u :=
  Viewer.peer_square _ _ _ _ (h.peer_spin d ht) (k.peer_spin d ht)
    (d.watch.wind_waft (B.upper V) (by simp [upper, plus]) (d.moored τ)
      h.f (d.due h.feeLe) u).symm

lemma ping_strike (ht : Small τ) (u) :
    d.pingZero V τ u ≫ d.red.map (B.raise k.dom τ ≫ k.spin ht) =
    d.red.map (B.raiseW (B.upper V) h.dom τ ≫ h.spin ht) ≫ d.pingTop V Q τ u := by
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    ← Category.assoc, d.ping_raise h.dom k.dom, Category.assoc, Category.assoc,
    d.ping_turn h k]

end Day

variable (B V) (ht : Small τ) (p : Nat.Primes)

abbrev enactD (m : B.Move) (τ : ℕ) : (B.D V τ).rational ⟶ (B.D V τ).rational :=
  B.enactW (B.upper V) m τ

include ht

lemma rowRep_enactD (hf : B.Fit m) (v : Module.Dual ℚ_[p] (V.dR p)) {u}
    (hu : Vapor.RepRow V B.lo B.hi τ B.hi v u) :
    (B.jetD V p τ).row v ≫ (B.enact m τ).toFinite p =
    (B.enactD V m τ).toFinite p ≫ (B.jetD V p τ).row v := by
  let X := B.top (B.upper V) ⊔ B.top 1
  obtain ⟨_,h,k⟩ := ((Bell.eventually hf (show _ ≤ X from le_sup_left)).and
    (Bell.eventually hf (show _ ≤ X from le_sup_right))).exists
  rw [enactD, h.enactW_eq ht, ← k.strike_unit ht]
  have f := h.strike_raise ht
  have g := k.strike_raise ht
  rw [← rational_comp] at f g
  refine Realization.TestF.coupled _ _ _ _ _ (B.raise k.cod τ) f g _ _ (fun n => ?_)
  let d : B.Day := ⟨p,n⟩
  have t := d.test_jetD τ V v u hu
  exact ⟨_, _, _, t, t, d.ping_strike h k ht u, d.ping_raise h.cod k.cod τ u⟩

lemma enactD_row (hf : B.Fit m) (v : Module.Dual ℚ_[p] (V.dR p)) :
    (B.enactD V m τ).toFinite p ≫ (B.jetD V p τ).row v =
    (B.jetD V p τ).row v ≫ (B.enact m τ).toFinite p := by
  obtain ⟨n,u,hu⟩ := (Vapor.eventually_repRow V B.lo B.hi τ B.hi v).exists
  have e := (B.rowRep_enactD V ht p hf _ hu).symm
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Columns.row_smul, Nat.cast_smul_eq_nsmul,
    Preadditive.comp_nsmul, Preadditive.nsmul_comp] at e
  exact Realization.ncancel (pow_pos p.property.pos n) e

lemma col_enactD (hf : B.Fit m) (v : V.dR p) :
    (B.jetD V p τ).col v ≫ (B.enactD V m τ).toFinite p =
    (B.enact m τ).toFinite p ≫ (B.jetD V p τ).col v := by
  refine (B.jetD V p τ).row_ext (fun u => ?_)
  rw [Category.assoc, B.enactD_row V ht p hf, ← Category.assoc, Columns.col_row,
    Category.assoc, Columns.col_row, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id]

end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
