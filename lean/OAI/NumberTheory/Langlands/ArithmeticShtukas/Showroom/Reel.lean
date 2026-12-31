module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Reindex

/-! # Passive films -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

open scoped Ac
open Filter Topology Low Display

variable [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] [Brew] [Blend]
  {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D}
  {U : UFrame I} {W : UFrame J} {P : Pod B D} {L : Slide S a} {R : Stage B}

variable {d : ℝ} {X : (U.Spool fun _ => B)}

abbrev Reel (D : DiskChart) (R : Stage B) (d : ℝ) (X : (U.Spool fun _ => B)) :=
  Raw R (fun i : I × D.Pt => passT B U i.1) d X

abbrev ReelLicense (D : DiskChart) (R : Stage B) (d : ℝ) :=
  ∀ (X : B.N), (D.Pt → R.Cut d X) → ℝ → Prop

def Approved (m : ReelLicense D R d) (f : Reel D R d X) : Prop :=
  ∃ ε : I → ℝ, Tendsto ε U.f (𝓝 0) ∧
    ∀ᶠ i in U.f, m (passT B U i X) (fun z => f (i,z)) (ε i)

lemma Approved.reindex {m : ReelLicense D R d} {f : Reel D R d X}
    (h : Approved m f) (r : W.Reindex U) :
    Approved m (X := (r.brook _).F X) (fun j => f (r j.1,j.2)) := by
  obtain ⟨ε,hε,h⟩ := h
  exact ⟨_,hε.comp r.tendsto,r.tendsto.eventually h⟩

namespace Theater

structure Saturated (T : Theater L R) (h : L.Valid P)
    (hd : 0 < d) (m : ReelLicense D R d) : Prop where
  of_cut {I : Type} {U : UFrame I} [U.CI] {X} {u : (T.scene U).act.Cut d X}
    (hu : (T.scene U).act.door.On hd u) :
    ∃ f, Approved m f ∧ (T.scene U).double.stitch f = u
  on {I : Type} {U : UFrame I} [U.CI] {X} {f : Reel D R d (U := U) X}
    (hf : Approved m f) :
    (T.scene U).act.door.On hd ((T.scene U).double.stitch f)
  ep {I : Type} {U : UFrame I} [U.CI] {X} {f : Reel D R d (U := U) X}
    (hf : Approved m f) (z : a.Ends I) :
    ((T.scene U).ep (h.holds U) z).wash hd ((T.scene U).double.stitch f) =
      (T.scene U).single.stitch (fun i => f (i,z i))

end Theater
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
