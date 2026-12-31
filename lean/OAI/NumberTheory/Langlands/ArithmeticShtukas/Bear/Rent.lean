module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Issue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.RentalLaw.Rental
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Two
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Facts

/-! Rental issuance. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

open Salaire Stereo Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable {x : Years K S} {U : UFrame I} {c : Seal.Mode} {F : Face} {m : S.Records}
variable {p : x.Buttons} {s : ℕ → ℕ}

open Hold Cache
variable {M : Type} [GeneralizedBooleanAlgebra M] {t : Twin} {σ : Tide.Strait t} {r : Recipe U (x.lamp m) M}

omit [Serre.Available] in
private theorem resized (a : Tide.Ready U p s t m) {L : x.Layouts} (v : ∀ᶠ i in U.f, (L i).Valid) :
    Tide.Ready (x := x.resize L) U p s t m := by
  obtain ⟨d,ax,ay,az⟩ := a.age
  exact ⟨a.good,⟨d, ax.resize _ v, ay.resize _ v, az.resize _ v⟩,
    a.left,a.right,a.fluid,a.wide,a.onTokens,a.split⟩

section

local notation "G" => Payee.bare x U m F Seal.Mode.direct

private theorem waves (s : Staffed x U m F) (a : (G).Seed) (q : (G).Packet)
    (h : F.White (((G).grain a).width + q.val.tag.width)) :
    ∃ i l, Wave x U m F ((G).plate a q).box (((G).grain a).width + q.val.tag.width) i l := by
  rw [← Payee.width_eq] at *
  exact ⟨_,_,(G).wave s h⟩

variable [Guild] [Salaire.Law]
private theorem issues {k : Gear x U m F}
    (h : Shifts k r σ.Wide) (Ω : M) (a : (G).Seed) :
    ∃ (R : Row M (G).C.Obj) (i : R.src ≅ (G).gen.obj (k.load (G) a)),
    ∀ (q : (G).Packet), F.White (((G).grain a).width + q.val.tag.width) →
      σ.Wide (k.watch.width (((G).grain a).width + q.val.tag.width)) →
      ∀ f, k.route (G) a q = mealMap U (x.lamp m) f →
      Stand.Earns x U m F r Ω R (k.load (G) a) i.hom q
        (k.watch.width (((G).grain a).width + q.val.tag.width)) (k.joint (G) a q) f := by
  simp only [← Payee.width_eq]
  exact h.issue Ω a

end

variable [Guild] [Salaire.Law]
section

variable [Bonanza]
variable {h : Perch x U t.fx t.fy m} (k : h.Listed p s σ r)
  {l} (lm : h.Moon l) (Ω : M) (v : h.seed)
include k lm

omit k [Guild] [Salaire.Law] [Bonanza] in
private theorem sat : h.hedgeY.Grown (l.root _) :=
  ⟨lm.1,lm.2,1,.of_forall fun i => ((x.machine m).bench i).rank_unit.le⟩

private theorem rentsY (j : h.tX.Packet)
    (hot : (h.cart σ r Ω l).HotX v j) :
    ∃ R, Nonempty ((h.cart σ r Ω l).LeaseY v j R) := by
  have ax := resized k.toReady k.valid.layout.xok
  have ay := resized k.toReady k.valid.layout.yok
  obtain ⟨_,_,w⟩ := waves ax.estate.left (⟨_,v.grown⟩,0) j hot.1.1
  have shifts := right_two (x := h.ey) (r := r) ay k.sound k.live k.bountyY ay.estate hot.1 w
  obtain ⟨R,i,c⟩ := issues shifts Ω (⟨_,sat lm⟩,0)
  exact ⟨R,⟨Gear.grown ay.estate w (sat lm), i,
    fun q hq => c q hq.1.1 (across ay.estate.graft hot.1 hq.1) _ rfl⟩⟩

private theorem rentsX (q : h.tY.Packet)
    (hot : (h.cart σ r Ω l).HotY q) :
    ∃ R, Nonempty ((h.cart σ r Ω l).LeaseX v q R) := by
  have ax := resized k.toReady k.valid.layout.xok
  have ay := resized k.toReady k.valid.layout.yok
  obtain ⟨_,_,w⟩ := waves ay.estate.right (⟨_,sat lm⟩,0) q hot.1.1
  have e : Estate h.ex U m t.fy t.fx t.face :=
    ⟨ax.estate.right,ax.estate.left,ax.estate.total,ax.estate.graft.symm,ax.estate.solo⟩
  have shifts := left_two (x := h.ex) (r := r) ax k.sound k.live k.bountyX e hot.1 w
  obtain ⟨R,i,c⟩ := issues shifts Ω (⟨_,v.grown⟩,0)
  exact ⟨R,⟨Gear.grown e w v.grown, i,
    fun j hj => c j hj.1.1 (across ax.estate.graft hj.1 hot.1) _ rfl⟩⟩

end

omit [Serre.Available] in
theorem rents (lot : ∀ [Serre.Available.{0}], Bonanza) : RentalLaw where
  rented k lm Ω := by
    have := lot
    exact ⟨rentsY k lm Ω, rentsX k lm Ω⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
