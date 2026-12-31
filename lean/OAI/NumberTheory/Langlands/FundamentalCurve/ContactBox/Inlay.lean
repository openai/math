module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Blaze
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage.Annex

/-!
# Chip augmentation of raw stage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open scoped Ac

variable {I C : Type} [Finite I] [Finite C]

variable {D : Type} [Finite D]

namespace Line

open Ctx

variable {Color : Type} {σ : Color → Cartridge} (d : I → Color) (w : Shape I) (v : Magazine C) (q : Magazine D)
    (g : C ↪ D) (h : ∀ c, q.label (g c) = v.label c)

local notation "a" => (Line.mk (σ := σ) w v d)
local notation "b" => (Line.mk (σ := σ) w q d)

def addChip : (a).ctx.Emb (b).ctx :=
  (a).broad b (.refl _) g (fun _ => rfl) h (fun _ => rfl)

lemma addChip_duo {i j : I} (ne : i ≠ j) :
    ((a).duo ne).trans (addChip d w v q g h) = (b).duo ne := by
  apply Emb.ext
  rintro (_|_)
  · exact (a).broad_coords b (.refl _) g (fun _ => rfl) h (fun _ => rfl) (.inl i)
  · exact (a).broad_coords b (.refl _) g (fun _ => rfl) h (fun _ => rfl) (.inl j)

lemma addChip_sub {x : Ctx Cartridge} {f : x.Emb (b).ctx}
    (s : (b).Holds f Set.univ (Set.range g)) :
    (addChip d w v q g h).Sub f := by
  intro p
  obtain ⟨i,rfl⟩ := (a).coords.surjective p
  erw [addChip,broad_coords]
  cases i with
  | inl i => exact s.lanes i trivial ()
  | inr c => exact s.cars _ ⟨c,rfl⟩ ()

end Line
namespace Reel

variable {R : Ac.{0}} [Tensor R] {S : WireSys R} [S.Independent]
    {K : Type} [TopologicalSpace K] [MeasurableSpace K] [Group K] [BorelSpace K]
    [IsTopologicalGroup K] {e : Reel S K} (he : e.Valid)
    (d : I → e.Color) (w : Shape I) (v : Magazine C) (q : Magazine D)
    (g : C ↪ D) (h : ∀ c, q.label (g c) = v.label c)

local notation "a" => (Line.mk (σ := e.σ) w v d)
local notation "b" => (Line.mk (σ := e.σ) w q d)
local notation "W" => Reel.W e

def annex : (e.raw a).Annex (e.raw b) g where
  map := by
    let f := revMap (put W S.ten (Line.addChip (σ := e.σ) d w v q g h))
    exact f
  rank x := tint_wire (S := S) W (Line.addChip (σ := e.σ) d w v q g h) (he.room b) x
  lit k := congrArg rev (e.broad_cut a b (.refl _) g (fun _ => rfl) h (fun _ => rfl) k)
  free x y hy := by
    obtain ⟨_,_,p,u,t⟩ := (b).split Set.univ (Set.range g)
    rw [Set.compl_univ] at t
    rw [inf_comm,mul_comm]
    obtain ⟨_,rfl⟩ := e.raw_held b t hy
    exact (tint_indep W p (he.room b)
      (put_sub _ _ (Line.addChip_sub d w v q g h u) x) ⟨_,rfl⟩).trans
      (congrArg (· * _) (tint_wire (S := S) W (Line.addChip (σ := e.σ) d w v q g h) (he.room b) x))

end Reel
namespace Shoot

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)


variable [L.unary.Independent] (d : I → Sector m.μ) (w : Shape I) (v : Magazine C) (q : Magazine D)
    (g : C ↪ D) (h : ∀ c, q.label (g c) = v.label c)

local notation "a" => (Line.mk (σ := Sector.rate) w v d)
local notation "b" => (Line.mk (σ := Sector.rate) w q d)

set_option backward.isDefEq.respectTransparency.types false in
lemma annex_blaze {i j : I} (ne : i ≠ j) (F) :
    (Reel.annex m.valid d w v q g h).map (m.blaze a ne F) = m.blaze b ne F := by
  rw [blaze,blaze,← Line.addChip_duo d w v q g h ne,put_trans]
  rfl

end Shoot
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
