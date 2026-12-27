module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Geography
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Menu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Spine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Opens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.History.Chronicle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Embed

/-!
# Geography of a Basin
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

set_option autoImplicit false
open _root_.CategoryTheory CategoryTheory Common P3 P3.Spec
open BSDSpec Laurent SAC Ports

abbrev sky (B : Basin) : Sky (alphabet B.toContext) where
  w := weights
  b := B.R.b
  width := B.width
  pos := B.R.b_pos
  axes := B.model.axes
  axis := B.axis
  live := B.live
  spine := spine B
  field _ h d := signal (B.R.field (sheet B.toContext h d).rect)
  wires _ h := rig B.toContext h
  wire h d := embed (sheet B.toContext h d)

variable (B : Basin) (I : Finset ℝ) (live : ↑I ⊆ B.model.axes)

abbrev lookout := (sky B).look I live

lemma sheet_base :
    sheet B.toContext live (lookout B I live).base = Raw.Sheet.base B.toContext := by
  ext i : 1
  change sheet _ _ _ i = B.R.ref
  by_cases h : i ∈ I
  · refine (sheet_hit _ _ _ ⟨i,h⟩).trans ?_
    change poles (B.R.b • H) = _
    rw [map_smul, poles_H]
  · exact sheet_miss _ _ _ h

lemma sky_reference :
    (sky B).reference = signal (B.R.field P2.Box.base) := by
  let h : (↑(∅ : Finset ℝ) : Set ℝ) ⊆ B.model.axes := by simp
  change signal (B.R.field (sheet B.toContext h _).rect) = _
  rw [sheet_base, Raw.Sheet.base_rect]

variable (S : Finset Nat.Primes)

open Classical in
abbrev scene : Scene menu S where
  W := world S
  fintype := Fintype.ofFinite _
  arch := ⟨.infinite ratInf,trivial⟩
  arch_j _ := rfl
  reflect := ArchSector.reflect
  reflect_eq g x hx := by
    obtain rfl : x = iQbar := qbarComplex.injective (hx.trans qbarComplex_iQbar.symm)
    unfold ArchSector.reflect
    simp_rw [gaussChar_eq_one, mem_gaussSub]

abbrev scene_opens : (scene S).W.V ≃ opens S :=
  Equiv.subtypeEquiv (Equiv.refl _) fun _ => mem_opens.symm

lemma scene_range (v : (scene S).W.V) (p : Nat.Primes) :
    (scene S).range v p ↔ v.val = .finite p := by
  change SAC.Padic p.val (base (here v).val) ↔ _
  rw [base_here_rat]
  generalize v.val = u
  cases u with
  | finite q =>
    have h := at_finite q
    simp only [Rat.cast_id] at h
    constructor
    · intro hp
      exact congrArg (BSD.Place.finite (K := ℚ)) (Subtype.ext (h.unique hp))
    · rintro ⟨⟩
      exact h
  | infinite w =>
    have h := at_infinite w
    simp only [Rat.cast_id] at h
    exact ⟨fun hp => (hp.not_arch h).elim, nofun⟩

abbrev book : Chronicle (lookout B I live).rig (scene S).W :=
  History.chronicle S live

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
