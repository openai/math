module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BKTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DTensor

/-!
# Pairings on de Rham periods
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair

open Hodge Module

variable {p : Nat.Primes} (K : Base p) {V W : CRep ℚ_[p] (GalAbs K)}
  [Module.Finite ℚ_[p] V] {n : ℤ} (P : Pair V W (tateQ K p n))

/-- Scalar value pairing two periods (coefficient of the model Tate basis). -/
def per : Periods p V →ₗ[BDR p] Periods p W →ₗ[BDR p] BDR p :=
  (Periods.map₂ p P.map).compr₂ (Periods.eval p LinearMap.id)

lemma per_def (x y) :
    P.per K x y = Periods.map₂ p P.map x y LinearMap.id := by rfl

lemma per_pure_left (x : V) (y : Periods p W) :
    P.per K (Periods.pure p V x) y = y (P.map x) := by
  rw [per_def, Periods.map₂_pure_left, Periods.map_apply, LinearMap.id_comp]

lemma per_pure_right (x : Periods p V) (y : W) :
    P.per K x (Periods.pure p W y) = x (P.map.flip y) := by
  rw [per_def, Periods.map₂_pure_right, Periods.map_apply, LinearMap.id_comp]

lemma per_gal (x : Periods p V) (y : Periods p W) (g : GalAbs K) :
    P.per K (Periods.gal K V g x) (Periods.gal K W g y) =
      tateChar K p ℚ_[p] n g • K.iota g • P.per K x y := by
  rw [per_def, per_def, Periods.map₂_gal P.map P.comm, Periods.gal_tate]

lemma per_fil {i j : ℤ} {x y}
    (hx : x ∈ Periods.fil p V i) (hy : y ∈ Periods.fil p W j) :
    P.per K x y ∈ BDR.fil p (i+j) := by
  rw [per_def]
  exact Periods.map₂_mem_fil P.map hx hy _

/-- Pairing on de Rham periods (value in K by multiplying by t^n). -/
def dr : DR K V →ₗ[K] DR K W →ₗ[K] K :=
  (D.map₂ .dr K P.map P.comm).compr₂ (DR.tate K n).toLinearMap

lemma dr_def (x y) :
    P.dr K x y = DR.tate K n (D.map₂ .dr K P.map P.comm x y) := by rfl

lemma algebraMap_dr (x y) :
    algebraMap _ _ (P.dr K x y) = P.per K x.val y.val * BDR.t p ^ n := by
  refine (D.algebraMap_tate .dr K n (D.map₂ .dr K P.map P.comm x y)).trans ?_
  rw [D.val_map₂, per_def]

lemma per_dr (x : DR K V) (y : DR K W) :
    P.per K x.val y.val = algebraMap _ _ (P.dr K x y) * BDR.t p ^ (-n) := by
  rw [algebraMap_dr, mul_assoc, ← zpow_add₀ (BDR.t_ne_zero p), add_neg_cancel,
    zpow_zero, mul_one]

lemma dr_fil {i j : ℤ} {x y}
    (hx : x ∈ DR.fil K V i) (hy : y ∈ DR.fil K W j) (h : -n < i+j) :
    P.dr K x y = 0 := by
  rw [dr_def, LinearEquiv.map_eq_zero_iff]
  exact ((DR.tate_mem_fil ..).mp (DR.map₂_fil P.map P.comm hx hy)).resolve_left h.not_ge

lemma dr_zero (P : Pair V W (tateQ K p 1)) {x y}
    (hx : x ∈ DR.fil K V 0) (hy : y ∈ DR.fil K W 0) : P.dr K x y = 0 :=
  P.dr_fil K hx hy (by decide)

lemma eq_zero_of_dr (hV : IsDR K V) (hp : Function.Surjective P.map)
    (y : DR K W) (hy : ∀ x, P.dr K x y = 0) : y = 0 := by
  ext l
  obtain ⟨x,rfl⟩ := hp l
  rw [← per_pure_left]
  change _ = 0
  refine D.span_induction _ (hV.spans x) ?_ ?_
  · intro a b ha hb
    rw [_root_.map_add, LinearMap.add_apply, ha, hb, add_zero]
  · intro c _ z
    rw [map_smul, LinearMap.smul_apply, per_dr, hy, map_zero, zero_mul, smul_zero]

variable [Module.Finite ℚ_[p] W]

lemma per_flip (x y) : P.flip.per K y x = P.per K x y := by
  induction x using Periods.induction with
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb]
  | term => rw [map_smul, map_smul, LinearMap.smul_apply, per_pure_left, per_pure_right]; rfl

lemma dr_flip (x y) : P.flip.dr K y x = P.dr K x y := by
  apply (algebraMap K (BDR p)).injective
  rw [algebraMap_dr, algebraMap_dr, per_flip]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair
