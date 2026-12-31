module

public import OAI.NumberTheory.Langlands.BUP.Issue
public import OAI.NumberTheory.Langlands.BUP.Tempo

/-! # Eventual invariance -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BUP
open DG Filter CategoryTheory

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}}
  [∀ i, Stable (C i)] (K : BUP U C)

/-- Leniency: validity and insensitivity to negligible changes. -/
structure Lenient : Prop where
  valid : K.Valid
  thin : K.Thin
  bulk_iso {x y} : (∀ᶠ i in U.f, Nonempty (x i ≅ y i)) → K.Bulk x → K.Bulk y

variable {K} {G : Graph} {x y : ∀ i, G.Rep (C i).Obj} {X Y : G.Rep K.cat.Obj}

theorem Issues.repBulk (a : K.Issues x X) (v : K.Lenient) : K.RepBulk x := by
  obtain ⟨w,g,-⟩ := a
  intro c
  exact v.bulk_iso (.of_forall fun i => ⟨Graph.Rep.isoAt (g i).some c⟩) (w.obj c).2

theorem RepBulk.glimmers (a : K.RepBulk x) (v : K.Lenient)
    (g : Glimmers U.f x y) : K.RepBulk y :=
  fun c => v.bulk_iso ((g.some.iso c).mono fun _ _ => ⟨asIso (g.some.app _ c)⟩) (a c)

theorem Issues.change (a : K.Issues x X) (v : K.Lenient)
    (g : Glimmers U.f x y) : K.Issues y X :=
  let b := ((a.repBulk v).glimmers v g).issues
  b.iso (fun _ => ⟨.refl _⟩) (b.glimmers a v.valid v.thin g.symm)

theorem Issues.unique (a : K.Issues x X) (b : K.Issues x Y)
    (v : K.Lenient) : Nonempty (X ≅ Y) :=
  a.glimmers b v.valid v.thin .refl

theorem MatchesNow.lenient [Law] [U.CI] {P : Prices C} (m : K.MatchesNow P) :
    K.Lenient where
  valid := m.valid
  thin := m.thin
  bulk_iso e x := by
    obtain ⟨⟨a,b,h⟩,k,g⟩ := m.bulk.mp x
    refine m.bulk.mpr ⟨⟨a,b,?_⟩,k,?_⟩
    · filter_upwards [h,e] with i bi ei
      exact ⟨(P i).high_iso bi.1 ei.some, (P i).low_iso bi.2 ei.some⟩
    · filter_upwards [g,e] with i gi ei
      exact le_trans (le_of_eq ((P i).mass_iso ei.some).symm) gi

end OAI.NumberTheory.Langlands.BUP
