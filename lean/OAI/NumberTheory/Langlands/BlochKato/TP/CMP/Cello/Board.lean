module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CellEuler
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Pack

/-!
# Finite boards of modules on faces
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open DC Function
open scoped ENNReal Classical

structure Tab (D : Deck) where
  face : Finset ℕ
  ok : Live D.base face

variable {E : Point} {D : Deck}

lemma Tab.sub (I : Tab D) : I.face ⊆ D.base := I.ok.2

instance : Preorder (Tab D) :=
  Preorder.lift (fun i => OrderDual.toDual i.face)

lemma Tab.inc {i j : Tab D} (l : j ≤ i) : i.face ⊆ j.face := l

abbrev Board (E : Point) (D : Deck) := Sys E.R (Tab D)

abbrev Deck.strip (D : Deck) : Strip (Tab D) ℕ where
  live := Live D.base
  area s h := ⟨s,h⟩
  mid := (Plan.full D.base).scene.mid
  anti _ _ h := h

namespace Board

abbrev total (X : Board E D) := (X.cell D.strip).total

variable {X Y Z : Board E D}

abbrev map (f : X.Hom Y) := (f.cell D.strip).total

def Exact (f : X.Hom Y) (g : Y.Hom Z) :=
  ∀ i, SES (f.app i) (g.app i)

lemma Exact.short {f : X.Hom Y} {g : Y.Hom Z} (s : Exact f g) :
    Short (map f) (map g) :=
  Sys.cell_total_short f g (fun _ _ => s _)

lemma same (f : X.Hom Y) (hb : ∀ i, Bijective (f.app i)) : (map f).Quasi :=
  f.cell_total_quasi (fun _ _ => hb _)

lemma total_far (X : Board E D) (n : ℤ)
    (h : ∀ i : Tab D, n = i.face.card → Subsingleton (X.val i)) :
    X.total.Van n := by
  refine van_of _ _ (fun x => ?_)
  funext s hs
  rw [Sys.cell_p]
  split
  · exact (h ⟨s,hs.down⟩ ‹_›).elim ..
  rfl

lemma far (X : Board E D) (n : ℤ) (h : n < 1 ∨ D.n < n) : X.total.Van n := by
  apply total_far
  rintro i rfl
  have : i.face.card ≤ D.n := Finset.card_le_card i.sub
  have := Finset.card_pos.mpr i.ok.1
  omega

lemma trivial (hv : ∀ i, Subsingleton (X.val i)) (n) :
    X.total.Van n := X.total_far n fun i _ => hv i

/-- Finite length by face. -/
def Dry (X : Board E D) := ∀ i, E.length (X.val i) ≠ ⊤

private def faces (D : Deck) := D.base.powerset.filter (Live D.base)
private lemma mem {s} : s ∈ faces D ↔ Live D.base s := by
  simp only [faces, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨h.2,h⟩⟩

private lemma off (X : Board E D) (s) (hs : s ∉ faces D) (n) :
    ((X.cell D.strip).full s).Van n := by
  refine van_of _ _ (fun _ => ?_)
  funext h
  exact (hs (mem.mpr h.down)).elim

private def term (X : Board E D) (s : Finset ℕ) := ((X.cell D.strip).full s).euler

private lemma term_eq (X : Board E D) (i : Tab D) :
    term X i.face = (E.length (X.val i)).toReal := by
  rw [term, Cell.full_euler _ _ i.ok]
  simpa using euler_single 0 (X.val i)

private lemma Dry.raw (d : Dry X) :
    X.total.EulerFinite ∧
      X.total.euler = ∑ s ∈ faces D, (alt s.card:ℝ) * term X s := by
  apply Cell.euler_total _ _ (off X)
  intro s hs
  let i : Tab D := ⟨s,mem.mp hs⟩
  rw [Cell.full_eulerFinite _ _ i.ok]
  exact (eulerFinite_single _ _).mpr (d i)

lemma Dry.finite (d : Dry X) : X.total.EulerFinite := d.raw.1

lemma bill {ι : Type*} (t : Finset ι) (b : ι → Board E D)
    (d : ∀ i ∈ t, (b i).Dry)
    (h : ∀ j, E.length (X.val j) = ∑ i ∈ t, E.length ((b i).val j)) :
    X.Dry ∧ X.total.euler = ∑ i ∈ t, (b i).total.euler := by
  have dx : X.Dry := by
    intro j
    rw [h]
    exact ENNReal.sum_ne_top.mpr fun i hi => d i hi j
  refine ⟨dx,?_⟩
  rw [dx.raw.2, Finset.sum_congr rfl (fun i hi => (d i hi).raw.2), Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  let j : Tab D := ⟨s,mem.mp hs⟩
  rw [← Finset.mul_sum]
  congr 1
  change term X j.face = ∑ i ∈ t, term (b i) j.face
  simp only [term_eq,h]
  exact ENNReal.toReal_sum (fun i hi => d i hi j)

lemma cost (M : ℝ≥0∞) (h : ∀ i, E.length (X.val i) ≤ M) (n) :
    X.total.betti n ≤ 2^D.n * M := by
  refine (Cell.betti_total _ _ (faces D) (fun s hs => off X s hs _)).trans ?_
  calc
    _ ≤ ∑ _s ∈ faces D, M := by
      refine Finset.sum_le_sum fun s hs => ?_
      let i : Tab D := ⟨s,mem.mp hs⟩
      rw [Cell.full_betti _ _ i.ok]
      change (single 0 (X.val i)).betti _ ≤ M
      obtain eq|ne := eq_or_ne (n-s.card) 0
      · rw [eq,betti_single]; exact h i
      · rw [betti_zero (single_van _ _ _ ne)]
        exact bot_le
    _ = ((faces D).card:ℝ≥0∞) * M := by simp
    _ ≤ _ := by
      gcongr
      have : (faces D).card ≤ 2 ^ D.n := by
        rw [Deck.n, ← Finset.card_powerset]
        exact Finset.card_filter_le ..
      exact_mod_cast this

variable {f : X.Hom Y} {g : Y.Hom Z}

lemma Exact.mid (s : Exact f g) (x : X.Dry) (z : Z.Dry) : Y.Dry := by
  intro i
  rw [(s i).length]
  exact ENNReal.add_ne_top.mpr ⟨x i,z i⟩

lemma Exact.left (s : Exact f g) (y : Y.Dry) : X.Dry := by
  intro i
  have := y i
  rw [(s i).length] at this
  exact (ENNReal.add_ne_top.mp this).1

lemma map_comp (f : X.Hom Y) (g : Y.Hom Z) (x) :
    (map (g.comp f)).f x = (map g).f ((map f).f x) := by
  funext s h
  simp only [map, Sys.Hom.cell_total]
  rfl

lemma map_id (x : X.total) :
    (map (Sys.Hom.id X)).f x = x := by
  funext s h
  simp only [map, Sys.Hom.cell_total]
  rfl

lemma map_surj (f : X.Hom Y) (h : ∀ i, Surjective (f.app i)) :
    Surjective (map f).f :=
  f.cell_total_surjective (fun _ _ => h _)

end Board

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
