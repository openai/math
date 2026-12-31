module

public import OAI.NumberTheory.Langlands.ConnectorSplitting
public import OAI.NumberTheory.Langlands.WirePlaceLabel

/-!
# Amplification and edge reversal

Placing a cocycle on a larger context doesn't change the splitting problem:
there is a natural connector to the original.

We also get edge reversal from the triangle test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C}
  {G : Type*} [MeasurableSpace G] [Group G] [MeasurableMul₂ G]

section Place
variable {α : Type*} {X X' Y Y' Z Z' : Ctx α}

namespace WireSys
open Meter

variable (L : α → C)

theorem Triangle.place
    {p : S.Label (X.eval L ⊗ₒ Y.eval L) G}
    {q : S.Label (Y.eval L ⊗ₒ Z.eval L) G}
    {r : S.Label (X.eval L ⊗ₒ Z.eval L) G}
    (e : X.Emb X') (f : Y.Emb Y') (g : Z.Emb Z')
    (h : S.Triangle _ _ _ p q r) :
    S.Triangle _ _ _ (p.place (e.pair f) L) (q.place (f.pair g) L)
      (r.place (e.pair g) L) := by
  rw [Triangle, ← place_cyl12 L p e f g, ← place_lcyl L q (f.pair g) e,
    ← place_cyl13 L r e g f]
  exact HasMul.push h _

variable {p : S.Label (X.eval L ⊗ₒ X.eval L) G}

theorem IsCocycle.place (e : X.Emb X') (hX : 0 < S.mass (X'.eval L))
    (h : S.IsCocycle _ p) :
    S.IsCocycle _ (p.place (e.pair e) L) :=
  ⟨hX, h.triangle.place L e e e⟩

theorem IsCocycle.connects_place (e : X.Emb X') (h : S.IsCocycle _ p) :
    S.Connects _ _ p (p.place (e.pair e) L) (p.place (.pair (.refl _) e) L) := by
  constructor
  · have ht := h.triangle.place L (.refl _) (.refl _) e
    have he : Ctx.Emb.pair (.refl X) (.refl X) = .refl _ :=
      Ctx.Emb.ext (by rintro (_|_) <;> rfl)
    rw [he, place_refl] at ht
    exact ht
  · exact h.triangle.place L (.refl _) e e

end WireSys

variable [MeasurableInv G] [StandardBorelSpace G] [S.Independent]
  (L : α → C) {p : S.Label (X.eval L ⊗ₒ X.eval L) G}

theorem Meter.place_cross [S.Complete]
    (u : S.Label (X.eval L) G) (v : S.Label (Y.eval L) G)
    (e : X.Emb X') (f : Y.Emb Y') :
    (u.cross v).place (e.pair f) L = (u.place e L).cross (v.place f L) := by
  conv_rhs => rw [cross, ← place_cyl L u e f, ← place_lcyl L v f e]
  exact u.push_cross v _

theorem WireSys.Splits.place [S.Complete] {u : S.Label (X.eval L) G}
    (e : X.Emb X') (h : S.Splits _ p u) :
    S.Splits _ (p.place (e.pair e) L) (u.place e L) :=
  h.symm ▸ u.place_cross L u e e

theorem WireSys.IsCocycle.canSplit_place [S.Attained]
    (e : X.Emb X') (hX : 0 < S.mass (X'.eval L)) (h : S.IsCocycle _ p) :
    S.CanSplit _ (p.place (e.pair e) L) ↔ S.CanSplit _ p :=
  ⟨fun hr ↦ (h.connects_place L e).canSplit hr hX,
    fun ⟨_, hu⟩ ↦ ⟨_, hu.place L e⟩⟩

end Place

namespace WireSys
open Meter Ctx
variable [MeasurableInv G]

private theorem swap23 {α : Type*} (X Y Z : Ctx α) (L : α → C)
    {p : S.Label (X.eval L ⊗ₒ Y.eval L) G}
    {q : S.Label (Y.eval L ⊗ₒ Z.eval L) G}
    {r : S.Label (X.eval L ⊗ₒ Z.eval L) G}
    (h : S.Triangle _ _ _ p q r) :
    S.Triangle _ _ _ r (q.iso (tBraid ..))⁻¹ p := by
  let s := (Iso.braid Y Z).emb
  let t := Ctx.Emb.pair (.refl X) s
  have hp : (p.cyl12 (Z.eval L)).place t L = p.cyl13 _ := by
    rw [← place_12 L, ← place_13 L, place_place]
    exact congrArg (fun e : (X.pair Y).Emb _ ↦ p.place e L) (Ctx.Emb.ext (by rintro (_|_) <;> rfl))
  have hr : (r.cyl13 (Y.eval L)).place t L = r.cyl12 _ := by
    rw [← place_13 L, ← place_12 L, place_place]
    exact congrArg (fun e : (X.pair Z).Emb _ ↦ r.place e L) (Ctx.Emb.ext (by rintro (_|_) <;> rfl))
  have hq : (q.lcyl (X.eval L)).place t L = (q.iso (tBraid ..)).lcyl _ := by
    rw [← place_braid L]
    exact place_lcyl ..
  have hh : HasMul (p.cyl13 (Z.eval L)) ((q.iso (tBraid ..)).lcyl _) (r.cyl12 _) := by
    rw [← hp, ← hq, ← hr]
    exact HasMul.push h _
  rw [Triangle, lcyl, push_inv]
  exact hh.inv_right

variable {X Y Z : C}

theorem Triangle.swap_right {p : S.Label (X ⊗ₒ Y) G}
    {q : S.Label (Y ⊗ₒ Z) G} {r : S.Label (X ⊗ₒ Z) G}
    (h : S.Triangle X Y Z p q r) :
    S.Triangle X Z Y r (q.iso (tBraid ..))⁻¹ p :=
  swap23 (.leaf X) (.leaf Y) (.leaf Z) id h

theorem IsCocycle.reversal {p : S.Label (X ⊗ₒ X) G} (h : S.IsCocycle X p) :
    p.iso (tBraid ..) = p⁻¹ := by
  rw [← inv_inj, inv_inv]
  exact push_injective (f := S.rankLCyl X) h.pos
    (HasMul.cancel_left h.triangle.swap_right h.triangle)

end WireSys
end OAI.NumberTheory.Langlands
