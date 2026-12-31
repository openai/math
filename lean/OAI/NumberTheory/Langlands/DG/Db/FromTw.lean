module

public import OAI.NumberTheory.Langlands.DG.Db.Base
public import OAI.NumberTheory.Langlands.DG.Hull
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri

/-! Derive complex input from the Tw universal property. -/

namespace OAI.NumberTheory.Langlands.DG.Db

open _root_.CategoryTheory

attribute [local instance] linearA

private lemma shift_retract {C : DGCat.{0}} [Stable C] {X Y : C.Obj}
    (n) (r : Retract X Y) :
    Nonempty (Retract (C.triCat.shift X n) (C.triCat.shift Y n)) :=
  ⟨(Retract.ofIso (C.shift X n).tri_iso.some.symm).trans <|
    (r.map (C.shiftF n).h).trans (Retract.ofIso (C.shift Y n).tri_iso.some)⟩

section
variable (A : Ac.{0}) [QLinear A]
local notation "B" => lin A
local notation "Cx" => cpx A
local notation "J" => tw.ι (lin A)

private lemma orth (q : (J).QFF) (X) {n : ℤ} (hn : n ≠ 0) :
    Derived.Orth (C := (Cx).triCat) (cpx.ι A) ((Cx).triCat.shift ((cpx.ι A).obj X) n) := by
  intro Y
  let x := (lin.ι A).obj X
  let y := (lin.ι A).obj Y
  change ∀ f : (J).obj y ⟶ (Cx).triCat.shift ((J).obj x) n, f = 0
  intro f
  obtain ⟨z, rfl⟩ := (DGCat.Shift.targetTri Cx ((J).obj y) ((J).obj x) n).surjective f
  obtain ⟨z, rfl⟩ := (q y x n).surjective z
  have hz : z = 0 := by
    obtain ⟨z, rfl⟩ := ((B).hom y x).π_surjective n z
    have : z = 0 := by
      apply Subtype.ext
      by_contra h
      exact hn (z.2.1.unique (lin.deg ..) h)
    rw [this, map_zero]
  simp [hz]

private lemma ff (q : (J).QFF) :
    Derived.StrictFF (C := (Cx).triCat) (cpx.ι A) := by
  have := q.full
  have := q.faithful
  let i := lin.ι A ⋙ (J).h
  constructor
  · intro X Y f g e
    exact i.map_injective (a₁ := f.cat) (a₂ := g.cat) e
  · exact fun f => i.map_surjective f

end

public lemma fromTw
    (gen : ∀ B : DGCat.{0}, (tw B).Generates (tw.ι B).obj)
    (qff : ∀ B : DGCat.{0}, (tw.ι B).QFF)
    (pre : ∀ (B D : DGCat.{0}) [Stable D], ((tw.ι B).enh.pre D).TrivFib) :
    Base where
  complexes A _ := {
    toStrictFF := ff A (qff _)
    orth := orth A (qff _)
    generates := fun _ s t => gen (lin A) s t
    retract := shift_retract (C := cpx A)
  }
  control A _ D _ := by
    change Control (cpx A) D (lin.ι A ⋙ (tw.ι _).h)
    rw [← Strict.enh_h]
    exact (lin.control ..).comp _ (pre (lin A) D).2.1
  extend {A} _ {D} _ f _ n := by
    obtain ⟨G, h⟩ := lin.enhance f n
    obtain ⟨F, rfl⟩ := (pre (lin A) D).obj_surjective G
    change lin.ι A ⋙ (F.comp _).h = f at h
    rw [DGCat.Obj.comp_h, Strict.enh_h] at h
    exact ⟨F, h⟩

end OAI.NumberTheory.Langlands.DG.Db
