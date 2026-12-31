module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Step.Cell
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Stair
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas.Color

/-! # Basic operations in the stair calculation -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Step

open CategoryTheory Canvas

variable {K : Type} [Field K] {X : Spc} (u : X ⟶ spec K) (P : Family X)

def start := (((forms full K).pull u).pre P 1).f 0

def seed : K →+ cell u P 0 0 :=
  let h : K →+ ((forms full K).val u).X 0 :=
    .mk' (fun t => constant t u) (fun _ _ => read_ext _ fun _ _ _ _ => by
      rw [read_constant,map_add,map_add,map_add,read_constant,read_constant])
  (((zip u P (spot_le 0)).bix.col 0).f 0).comp ((start u P).comp h)

lemma read_seed (t) (w : P.Word 1) {A : Type} [CommRing A] (p : spec A ⟶ P.meet w) :
    read (I:=spot 0) (i:=0) (P.base w ≫ u) p (seed u P t w) =
      Forms.C _ (AffCoeff.ring (p ≫ P.base w ≫ u) t) :=
  (read_down (spot_le 0) _ _
    (((forms full K).r u (P.base w)).f 0 (constant t u)) (by change 0<1; decide)).trans
    ((read_r _ _ _ _).trans (read_constant ..))

def startMap :=
  (zip u P (spot_le 0)).total.comp (((forms full K).pull u).aug P)

lemma startMap_seed (t) :
    (startMap u P).f 0 (constant t u) = put rfl (seed u P t) := by
  change (zip u P (spot_le 0)).total.f 0
    ((((forms full K).pull u).aug P).f 0 (constant t u)) = _
  rw [Coeff.aug_f]
  exact (zip u P (spot_le 0)).bix.total_single ..

lemma δ_seed (t) : δ (seed u P t) = 0 := by
  apply (closed rfl _).mp
  rw [← startMap_seed,Cx.Hom.comm]
  exact (congrArg _ (d_constant t u)).trans (map_zero _)

lemma zip_start (t) :
    (zip u P (spot_le 0)).total.H 0
      ((((forms full K).pull u).aug P).H 0 (((forms full K).val u).cls _ (d_constant t u))) =
    (panel u P 0).total.cls _ ((closed rfl _).mpr (δ_seed u P t)) := by
  refine (DFunLike.congr_fun (Cx.Hom.comp_H (i:=0)
    (((forms full K).pull u).aug P) (zip u P (spot_le 0)).total).symm
      (((forms full K).val u).cls _ (d_constant t u))).trans ?_
  exact ((startMap u P).H_cls _ (d_constant t u)).trans (Cx.cls_congr _ (startMap_seed u P t))

lemma mark_seed (d : Studio P) (t) :
    lower (spot_le 0) (Over.mk u) 0 (t • unit _) = mark d rfl _ (δ_seed u P t) := by
  let x := ((forms full K).val u).cls _ (d_constant t u)
  have h : paint u full d.cover 0 ((((forms full K).pull u).aug P).H 0 x) =
      t • unit _ :=
    (((forms full K).pull u).fromCech_aug d.cover 0 x).trans (cst_H t (Over.mk u)).symm
  erw [← h,lower_paint,mark]
  have z := congrArg (paint u (spot 0) d.cover 0) (zip_start u P t)
  exact z

def raise (p) := times u P (spots (Nat.add_comm 1 p))

variable {P} (z : (Gm X).Cocycle P)

def θ (z : (Gm X).Cocycle P) {p i} :
    cell u P p i →+ cell u P (p+1) (i+1) :=
  ((raise u P p).bix.col (Nat.add_comm 1 i)).cup (Nat.add_comm 1 p)
    (pigment u (spot_le 1) z)

variable {p i n : ℕ}

lemma δ_θ (x : cell u P p i) : δ (θ u z x) = -(θ u z (δ x)) := by
  apply ((raise u P p).bix.d_cup (Nat.add_comm 1 i) (Nat.add_comm 1 p) _ x).trans
  rw [h_pigment,map_zero,AddMonoidHom.zero_apply,zero_add,
    show sgn 1 = -1 by rfl,neg_smul,one_smul]
  rfl

lemma closed_θ {x : cell u P p i} (hx : δ x = 0) :
    δ (θ u z x) = 0 := by rw [δ_θ,hx,map_zero,neg_zero]

def up (d : Studio P) (z : (Gm X).Cocycle P) (p n) :
    H (spot p) (Over.mk u) n →ₗ[K] H (spot (p+1)) (Over.mk u) (n+2) :=
  cup (spots (Nat.add_comm 1 p)) _ (Nat.add_comm 2 n)
    (swatch u (spot_le 1) z d.cover)

lemma up_mark (d : Studio P) (e : i+p=n) (x : cell u P p i) (hx : δ x = 0) :
    up u d z p n (mark d e x hx) = sgn i • mark d (by omega) _ (closed_θ u z hx) := by
  unfold up mark swatch
  rw [cup_paint, Cx.Pair.H_cls, ← map_zsmul, ← Cx.cls_zsmul]
  refine congrArg (paint u _ d.cover (n+2)) ?_
  refine Cx.cls_congr _ ?_
  exact ((raise u P p).bix.total_single (Nat.add_comm 2 n) (show 1+1=2 from rfl)
    e (Nat.add_comm 1 i) (Nat.add_comm 1 p) _ x).trans (by rw [one_mul]; rfl)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Step
