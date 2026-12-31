module

public import OAI.NumberTheory.Langlands.ThroughBlend
import OAI.NumberTheory.Langlands.UFrame.Potion

/-!
# Existence of blends

Pour the pointwise map on raw sequences, using `Potion`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac

open Cloud Filter

variable [Serre.Available.{0}] [Brew]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (r : V.Reindex U) (P : I → Cloud) (Q : J → Cloud)
variable (e : ∀ j, Emb (P (r j)) (Q j))

local notation "F" => r.mixF P Q e

private def stream : U.Potion P (V.brew Q) F where
  raw X Y f := V.bmat Q (F X) (F Y) fun j => (e j).mat (f (r j))
  wire X Y u := by
    rw [← bmat_wire]
    exact V.bmat_congr Q _ _ _ _ fun j => (e j).mat_wire _
  seq X Y Z f g := by
    rw [← bmat_seq]
    exact V.bmat_congr Q _ _ _ _ fun j => (e j).mat_seq _ _
  add X Y f g := by
    rw [← bmat_add]
    exact V.bmat_congr Q _ _ _ _ fun j => (e j).mat_add _ _
  tendsto X Y f d := by
    have h := V.tendsto_crk_bmat Q (F X) (F Y) (fun j => (e j).mat (f (r j))) d
    have g (j) : (Q j).W.crk d ((e j).mat (f (r j))) =
        (P (r j)).W.crk d (f (r j)) := (e j).mat_rk _ _
    rw [← r.map_eq, tendsto_map'_iff]
    exact h.congr' (Eventually.of_forall g)
  wr X Y f Z := by
    rw [← bmat_wr, ← bmat_wire _ _ _ _ ((F).mul Y Z).hom,
      ← bmat_wire _ _ _ _ ((F).mul X Z).hom, ← bmat_seq, ← bmat_seq]
    exact V.bmat_congr Q _ _ _ _ fun j => (e j).wr_square _ _

end OAI.NumberTheory.Langlands.UFrame

namespace OAI.NumberTheory.Langlands

/-- Raw-sequence blend principle. -/
public theorem blend_theorem [Serre.Available.{0}] [Brew] : Blend where
  exists_mix r P Q e :=
    let p := UFrame.stream r P Q e
    ⟨p.emb.over, fun X Y f => p.mat X Y f⟩

end OAI.NumberTheory.Langlands
