module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Docket
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Proud
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk

/-!
Extracting track factorizations from a walk.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

variable {I : Type} {S : Theme I} {U : UFrame I}

variable {K : Ac.{0}} [Tensor K] {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {A : S.Patch} {F g : Face} {i j : S.Pad U}

theorem docket_station (h : x.Ground β p s A g F) {d a m}
    (u : ((A.sector U g F).zone β).Station d a m) :
    docket A β F d m :=
  ⟨(h.era.under u.toLayout).mono u.pal.2,u.works⟩

theorem board_fits (h : x.Ground β p s A g F) (u : A.Fits β g F i) :
    Board (docket A β F) i :=
  docket_station h u

variable [Serre.Available.{0}] {D : Depot K}
variable [Theme.GrowLaw] (l : D.BasicLaw) (h : x.Ground β p s A g F)
include h l

private theorem link_tile {m} (t : ((A.sector U g F).zone β).Tile i j m) :
    Link D x (docket A β F) g i j (D.walk x A g F i j) where
  src := board_fits h t.src
  dst := board_fits h t.tgt
  sub := t.pal
  step := t.step
  fresh := t.ne
  visible := h.ne
  inside := t.src.pal.1
  through :=
    let v := h.step l t
    ⟨m, docket_station h t.station, v.left.aug, v.right.aug, v.iso, v.eq⟩

/-- Walk authentic through just two tiles. -/
theorem via_walk (hi : A.Fits β g F i) (hj : A.Fits β g F j)
    (inc : i.pal ⊆ j.pal) (le : i.tempo ≤ j.tempo) :
    Via D x (docket A β F) g i j (D.walk x A g F i j) := by
  let v := h.tracks l
  obtain ⟨_,_,_,t,u⟩ := v.valid.valid.via_hybrid hi hj le hi.pal le_rfl inc
    (k := i.name + j.name + 1) (by omega) (by omega)
  refine ⟨_,_,_,?_,?_, link_tile l h t,link_tile l h u,
    (v.comp hi t.tgt hj t.step.1 u.step.1).symm⟩ <;> rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
