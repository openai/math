module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Flex
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Cable
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.Price.Rank
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.SquareMiss
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Half

/-!
# Flexible transfer along the objectwise ladders
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch


open _root_.CategoryTheory LatticeModifications Sweep ArithmeticGeometry.Langlands.Slot UpperHalfPlane

/-! A variant of `Sweep.Rung`. Here we have no lifting assumption on
the evaluation functors Γ: in particular we don't transport the whole
Flex predicate, just deduce advance at the foot from Flex at the top.
For this it's enough that the seeds upstairs and downstairs agree
objectwise and the one upstairs is seeded.

Track and launch proofs copied from `../../LatticeModifications/Sweep/Rung`. -/


variable {G : Grid} {X X' Y Y' : RatSlot} {n : ℕ}

/-- A relation of slots only at the gap prices and evaluation slot. -/
structure Foot (G : Grid) (X X' : RatSlot) where
  active : X.Act ⥤ X'.Act
  coef : X.Coef ⥤ X'.Coef
  disp (n : ℕ) : (X.P (G.gap n)).Display (X'.P (G.gap n)) active
  showCoef : X.Q.Display X'.Q coef

namespace Foot

variable (x : Foot G X X')

abbrev port (x : Foot G X X') (p : Port X') : Port X :=
  p.pull x.active

lemma base : (X.P I).Display (X'.P I) x.active := x.disp 0

lemma track {p : Port X'} {k : ℤ} {e h : ℝ} {v : X.Act} :
    OnTrack G (x.port p) n k e h v ↔ OnTrack G p n k e h (x.active.obj v) := by
  constructor
  · intro t
    exact ⟨t.e_nonneg,t.h_nonneg,t.covers,
      (x.base.mass _).le.trans t.mass_le,
      (display_tail x.base ..).le.trans t.tail,
      (display_tail (x.disp _) ..).le.trans t.gap_tail⟩
  · intro t
    exact ⟨t.e_nonneg,t.h_nonneg,t.covers,
      (x.base.mass _).ge.trans t.mass_le,
      (display_tail x.base ..).ge.trans t.tail,
      (display_tail (x.disp _) ..).ge.trans t.gap_tail⟩


variable (z : Foot G Y Y')
  {p : Port X'} {q : Port Y'} {C D η : ℝ}
  {S : X.Act ⥤ Y.Act} {S' : X'.Act ⥤ Y'.Act}

lemma launch {err err'}
    (l : Launch G n q C D S' err')
    (s : ∀ v, Nonempty (z.active.obj (S.obj v) ≅ S'.obj (x.active.obj v)))
    (e : ∀ f v, err' f (x.active.obj v) = err f v) :
    Launch G n (z.port q) C D S err := by
  intro v a ha h f lo hi
  have t := l _ ha ⟨x.base.ge_iff.mpr h.1, x.base.low h.2⟩ lo hi
  rw [e, x.base.mass] at t
  exact z.track.mpr (t.iso (s v).some.symm)


variable {L : X.Coef ⥤ Y.Act} {L' : X'.Coef ⥤ Y'.Act}
  {β : (X.Γ (G.label n) ⋙ L) ⟶ S} {β' : (X'.Γ (G.label n) ⋙ L') ⟶ S'}

lemma sends_obj {C D : TriCat.{0}} {P : Price C} {Q : Price D}
    {F F' : C ⥤ D} {d} (h : P.Sends Q F' d)
    (iso : ∀ v, Nonempty (F.obj v ≅ F'.obj v)) :
    P.Sends Q F d where
  ge _ _ w := by
    intro p hp
    exact Q.high_iso (h.ge w hp) (iso _).some.symm
  low _ _ w := Q.low_iso (h.low w) (iso _).some.symm

lemma advance {y}
    (fl : Flex G n p q C D η β' y)
    (whole : X.Q.IsIntegral)
    (eval : TriCat.Exact (Y'.Γ y)) (germ : Seeded L' y)
    (ex : TriCat.Exact L)
    (seed : ∀ M, Nonempty (z.active.obj (L.obj M) ≅ L'.obj (x.coef.obj M)))
    (sq : ∀ v, IsoArrow (z.active.map (β.app v)) (β'.app (x.active.obj v))) :
    Advance G n (x.port p) (z.port q) C D η β := by
  intro k e h v t M u hu B b tri
  rw [← x.showCoef.mass M, z.track]
  let a := L.map u ≫ β.app v
  obtain ⟨_, j, _⟩ := sq v
  let i := (seed M).some
  have rel : z.active.map a ≫ j.hom =
      i.hom ≫ (i.inv ≫ z.active.map a ≫ j.hom) := by simp
  have ar : IsoArrow _ _ := ⟨i,j,rel⟩
  have target := (z.base.exact tri).of_iso i j (Iso.refl _) rel
    (show z.active.map b ≫ (Iso.refl _).hom =
      j.hom ≫ (j.inv ≫ z.active.map b) by simp)
  refine fl (x.track.mp t)
    ⟨x.showCoef.ge_iff.mpr hu.pure.1,x.showCoef.low hu.pure.2⟩ target ?_
  rw [← (ar.map _).missed, ← ((sq v).map _).missed]
  unfold a
  rw [z.active.map_comp, (Y'.Γ y).map_comp]
  have clean : X.Q.Sends Y'.Q (L ⋙ z.active ⋙ Y'.Γ y) 0 := by
    have s := x.showCoef.sends.trans (germ.2 y le_rfl)
    rw [zero_add] at s
    exact sends_obj s fun V => ⟨(Y'.Γ y).mapIso (seed V).some⟩
  have hit := hu.map whole (ex.comp (z.base.exact.comp eval)) clean
  exact (congrArg (_ - ·) (Y'.Q.rk_comp_epi hit.epi
    ((Y'.Γ y).map (z.active.map (β.app v))))).le

lemma seed_gap (j : ℕ) {δ}
    (s : X'.Q.Sends (Y'.P (G.gap j)) L' δ)
    (seed : ∀ M, Nonempty (z.active.obj (L.obj M) ≅ L'.obj (x.coef.obj M))) :
    X.Q.Sends (Y.P (G.gap j)) L δ := by
  have s' := x.showCoef.sends.trans s
  rw [zero_add] at s'
  have a : X.Q.Sends (Y'.P (G.gap j)) (L ⋙ z.active) δ := sends_obj s' seed
  exact ⟨fun _ _ h => (z.disp _).ge_iff.mp (a.ge h),
    fun _ _ h => (z.disp _).low_iff.mp (a.low h)⟩

lemma bounded
    (b : ∀ w, (Y'.P I).mass (L'.obj w) ≤ D * X'.Q.mass w)
    (seed : ∀ M, Nonempty (z.active.obj (L.obj M) ≅ L'.obj (x.coef.obj M))) :
    ∀ w, (Y.P I).mass (L.obj w) ≤ D * X.Q.mass w := by
  intro w
  rw [← z.base.mass, ← x.showCoef.mass, (Y'.P I).mass_iso (seed w).some]
  exact b _

end Foot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
