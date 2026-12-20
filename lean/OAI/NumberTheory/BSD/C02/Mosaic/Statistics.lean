module

public import OAI.NumberTheory.BSD.C02.Mosaic.Tiles

/-!
# Transporting operations and measurements from rows to mixed shapes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

open Shape

namespace Tiles
variable {F : Frame}

/-- Row operations which respect stack and ctrl lift to all shapes. -/
structure Map (S T : Tiles F) where
  rowMap (a) : (S.row a).Hom (T.row a)
  ctrl {a b} {I : Slots} (u : I → Atom.Move a b) (p : S.row a I) :
    (rowMap b).app _ (S.ctrl u p) = T.ctrl u ((rowMap a).app _ p)

/-- Measurements which respect stack and ctrl lift to all shapes. -/
structure Measure (S : Tiles F) (R : Type*) [AddCommMonoid R] where
  rowVal (a) : (S.row a).Measure R
  ctrl {a b} {I : Slots} (u : I → Atom.Move a b) (p : S.row a I) :
    (rowVal b).val _ (S.ctrl u p) = (rowVal a).val _ p

variable {S T : Tiles F} {x y : Shape F} {a : Atom F} {I : Slots}

namespace Map
variable (f : S.Map T)

def onRows (C : Chart x) (p : S.View C) : T.View C :=
  fun i => (f.rowMap _).app _ (p i)

def app (p : S.Pt x) : T.Pt x :=
  ⟨f.onRows _ p.view⟩

theorem group {C D : Chart x} (G : C.Group D) (u : S.View C) :
    f.onRows D (S.group G u) = T.group G (f.onRows C u) := by
  funext i
  simp only [onRows, Tiles.group, Stack.Hom.cat, f.ctrl]

theorem join (C : Chart x) (u : S.View C) :
    f.app (S.join C u) = T.join C (f.onRows C u) := congrArg Pt.mk (f.group C.group u)

theorem pair (p : S.Pt x) (q : S.Pt y) :
    f.app (S.pair p q) = T.pair (f.app p) (f.app q) := by
  rw [Tiles.pair, Tiles.pair, f.join]
  congr 1
  funext i
  cases i <;> rfl

theorem move {e : Inc x y} (he : e.Onto) (p : S.Pt x) :
    f.app (S.move he p) = T.move he (f.app p) := by
  rw [Tiles.move, f.join]; rfl

theorem single (p : S.row a I) :
    f.app (S.single p) = T.single ((f.rowMap a).app I p) := f.join _ _

end Map

namespace Measure

variable {R : Type*} [AddCommMonoid R] (m : S.Measure R)

def val (p : S.Pt x) : R := ∑ i, (m.rowVal _).val _ (p.view i)

section

variable [IsAddTorsionFree R]

theorem group {C D : Chart x} (G : C.Group D) (u : S.View C) :
    ∑ i, (m.rowVal _).val _ (S.group G u i) = ∑ i, (m.rowVal _).val _ (u i) := by
  simp only [Tiles.group, Stack.Measure.cat, m.ctrl]
  exact G.sum (fun i => (m.rowVal _).val _ (u i))

theorem join (C : Chart x) (u : S.View C) :
    m.val (S.join C u) = ∑ i, (m.rowVal _).val _ (u i) := m.group C.group u

theorem pair (p : S.Pt x) (q : S.Pt y) :
    m.val (S.pair p q) = m.val p + m.val q := by
  rw [Tiles.pair, m.join]
  erw [Fintype.sum_sum_type]
  rfl

theorem move {e : Inc x y} (he : e.Onto) (p : S.Pt x) :
    m.val (S.move he p) = m.val p := m.join _ _

theorem single (p : S.row a I) :
    m.val (S.single p) = (m.rowVal a).val I p := by
  rw [Tiles.single, m.join]
  change ∑ _ : Unit, (m.rowVal a).val I p = _
  simp

end
end Measure

open HeckeWeil.AR

class Volume (S : Tiles F) where
  vol : S.Measure ℝ
  mono {a' : Atom F} {I' : Slots} : StrictMono ((vol.rowVal a').val I')
  valuation {a' : Atom F} {I' : Slots} (p q : S.row a' I') :
    (vol.rowVal a').val _ (p ⊓ q) + (vol.rowVal a').val _ (p ⊔ q) =
    (vol.rowVal a').val _ p + (vol.rowVal a').val _ q

variable (S) [S.Volume]

def rateRow (p : S.row a I) : ℝ := (Volume.vol.rowVal a).val _ p

theorem rateRow_strict : StrictMono (S.rateRow (a:=a) (I:=I)) := Volume.mono

instance : ValLat (S.Pt x) where
  len p := Volume.vol.val p
  len_mono := by
    intro p q h
    exact Finset.sum_le_sum fun i _ => S.rateRow_strict.monotone ((Pt.le_def ..).mp h i)
  len_val p q := by
    change ∑ i, S.rateRow (p.view i ⊓ q.view i) + ∑ i, S.rateRow (p.view i ⊔ q.view i) =
      ∑ i, S.rateRow (p.view i) + ∑ i, S.rateRow (q.view i)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Volume.valuation _ _

theorem len_view (p : S.Pt x) : len p = ∑ i, S.rateRow (p.view i) := rfl

instance : Strict (S.Pt x) where
  strictMono_len := by
    intro p q h
    have le := (Pt.le_def ..).mp h.le
    have : ¬ ∀ i, q.view i ≤ p.view i := (Pt.le_def ..).not.mp h.not_ge
    obtain ⟨i, hi⟩ := not_forall.mp this
    rw [S.len_view,S.len_view]
    exact Finset.sum_lt_sum (fun j _ => S.rateRow_strict.monotone (le j))
      ⟨i, Finset.mem_univ _, S.rateRow_strict (lt_of_le_not_ge (le i) hi)⟩

theorem len_join (C : Chart x) (u : S.View C) :
    len (S.join C u) = ∑ i, S.rateRow (u i) := Volume.vol.join ..

@[simp] theorem len_pair (p : S.Pt x) (q : S.Pt y) :
    len (S.pair p q) = len p + len q := Volume.vol.pair ..

@[simp] theorem len_move {e : Inc x y} (he : e.Onto) (p : S.Pt x) :
    len (S.move he p) = len p := Volume.vol.move ..

theorem len_single (p : S.row a I) :
    len (S.single p) = S.rateRow p := Volume.vol.single ..

/-- Rank normalization for the generic (bounded) setting. -/
class Standard (S : Tiles F) [S.Bounds] [S.Volume] : Prop where
  bot (a' : Atom F) (I' : Slots) : S.rateRow (a:=a') (I:=I') ⊥ = 0
  top (a' : Atom F) (I' : Slots) : S.rateRow (a:=a') (I:=I') ⊤ = (array I' a').mass

variable [S.Bounds] [S.Standard]

theorem len_bot : len (⊥ : S.Pt x) = 0 := by
  rw [S.len_view]
  exact Finset.sum_eq_zero fun _ _ => Standard.bot ..

theorem len_top : len (⊤ : S.Pt x) = x.mass := by
  rw [S.len_view]
  exact Eq.trans (Finset.sum_congr rfl (fun _ _ => Standard.top ..))
    (Chart.base x).cover.mass

end Tiles
end OAI.NumberTheory.BSD.C02.Mosaic
