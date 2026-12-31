module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Step.Grow

/-! # Transition matrices underlying two-row differential -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Step

open CategoryTheory Canvas

variable {K : Type} [Field K] {X : Spc} {u : X ⟶ spec K}
  {P : Family X} (z : (Gm X).Cocycle P) {i j p : ℕ}

def face (α : Δ (i+1) (j+1)) : cell u P p i →+ cell u P p j :=
  ((canvas (spot p) u P).map α).f p

lemma δ_formula (x : cell u P p i) :
    δ x = ∑ t ∈ Finset.range (i+2), sgn t • face (.δ _ t) x :=
  ((canvas (spot p) u P).row p).alt_apply _ _

def ratio (z : (Gm X).Cocycle P) (α : Δ (i+1) (j+1)) (w : P.Word (j+1)) : Gm.Section (P.meet w) :=
  z.val (P.meetSlice w 0) (P.meetSlice w (α 0))

def spur (z : (Gm X).Cocycle P) (α : Δ (i+1) (j+1)) : cell u P 1 j :=
  fun w => dye _ (spot_le 1) (ratio z α w)

def cross (z : (Gm X).Cocycle P) (α : Δ (i+1) (j+1))
    (y : cell u P p i) : cell u P (p+1) j :=
  ((raise u P p).pair (j+1)).cup (Nat.add_comm 1 p) (spur z α) (face α y)

lemma spur_δ :
    spur (u:=u) z (.δ (i+1) 0) =
      face (.front (by omega)) (pigment u (spot_le 1) z) := by
  rw [Δ.δ_skip]
  exact (funext fun w =>
    (z.map (dyeHom u (spot_le 1))).map_cochain (Δ.front (by omega)) w).symm

lemma cross_δ (y : cell u P p i) :
    cross z (.δ (i+1) 0) y = θ u z y := by
  rw [θ, CoCx.Pair.formula,cross,spur_δ,Δ.δ_zero]
  rfl

lemma spur_zero (α : Δ (i+1) (j+1)) (h : α 0 = 0) : spur (u:=u) z α = 0 := by
  funext w
  have e := (z.map (dyeHom u (spot_le 1))).cocycle
    (P.meetSlice w 0) (P.meetSlice w (α 0)) (P.meetSlice w (α 0))
  rw [h] at e
  unfold spur ratio
  rw [h]
  exact add_eq_left.mp e

lemma cross_next (y : cell u P p i) (t : ℕ) :
    cross z (.δ (i+1) (t+1)) y = 0 := by
  rw [cross,spur_zero,map_zero,AddMonoidHom.zero_apply]
  rw [Δ.δ_take,Δ.take_zero]

def turn (z : (Gm X).Cocycle P) (α : Δ (i+1) (j+1))
    (x : doubleCell u P p i) : doubleCell u P p j :=
  (face α x.1 + cross z α x.2, face α x.2)

lemma diff_formula (x : doubleCell u P p i) :
    diff u z x = ∑ t ∈ Finset.range (i+2), sgn t • turn z (.δ _ t) x := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    change δ x.1 + θ u z x.2 = ∑ t ∈ Finset.range (i+2), sgn t •
      (face (.δ _ t) x.1 + cross z (.δ _ t) x.2)
    simp only [smul_add, Finset.sum_add_distrib]
    apply congrArg₂ _ (δ_formula _)
    rw [Finset.sum_range_succ',cross_δ,sgn_zero,one_smul]
    simp [cross_next]
  · rw [Prod.snd_sum]
    exact δ_formula _

lemma read_cross (α : Δ (i+1) (j+1)) (y : cell u P p i)
    (w : P.Word (j+1)) {A : Type} [CommRing A] (a : spec A ⟶ P.meet w) :
    read (I:=spot (p+1)) (i:=p+1) (P.base w ≫ u) a (cross z α y w) =
      Forms.dlog _ (Gm.test a (ratio z α w)).toMul *
        read (I:=spot p) (i:=p) (P.base w ≫ u) a (face α y w) := by
  have t := read_product (spots (Nat.add_comm 1 p))
    (P.base w ≫ u) a (Nat.add_comm 1 p) (dye _ (spot_le 1) (ratio z α w)) (face α y w)
    (show p+1 < p+2 by omega)
  rw [read_dye _ _ _ _ (show 1 < 2 by decide)] at t
  exact t

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Step
