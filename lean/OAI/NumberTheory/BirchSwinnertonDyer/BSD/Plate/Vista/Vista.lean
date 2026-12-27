module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Vista.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalAlt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
# Galois action at a Vista

`B.ga D A g` acts on Betti cohomology of diagram D.
`B.act X A g` acts on Betti cohomology of X (singleton diagram).
Here B specifies embeddings, A any GalTag ring.

Defined as Galois comparison (`galAt`) from `B.inc` to `B.inc ∘ g`.
For any turn t lifting g we may equivalently use the comparison
over ℂ from id to t.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Vista

open CategoryTheory Filter
open scoped _root_.Topology

variable {k l : Type} [Field k] [Field l]
variable (B : Vista k) {C : Vista l}
variable (D : Dia (QP k)) {E L : Dia (QP k)}
variable (X : QP k) {Y : QP k}

abbrev move (g : GalAbs k) := B.inc.comp g.toAlgHom.toRingHom

lemma move_comp (g) : (B.move g).comp (algebraMap k _) = B.emb :=
  RingHom.ext fun x => (congrArg B.inc (g.commutes x)).trans (B.inc_algebraMap x)

variable (A : Type) [CommRing A] [GalTag A]

/-- Galois action on Betti cohomology of a diagram. -/
def ga (g : GalAbs k) : ((D.pt B.emb).B A).Hom ((D.pt B.emb).B A) :=
  D.galAt A (algebraMap k _) B.inc (B.move g) B.comp (B.move_comp g)

/-- Galois action on Betti cohomology. -/
def act (g : GalAbs k) : (X.B B.emb A).Hom (X.B B.emb A) :=
  B.ga (.of X) A g

lemma ga_turn (t : B.Turn) :
    B.ga D A t.res = D.galAt A B.emb (.id ℂ) t.ring rfl t.comp_emb := by
  let r := algebraMap k (AlgebraicClosure k)
  have h : t.ring.comp (B.inc.comp r) = B.emb := by rw [B.comp, t.comp_emb]
  have e : B.move t.res = t.ring.comp B.inc := RingHom.ext t.inc_res
  refine Eq.trans ?_ (Dia.galAt_congr _ (B.inc.comp r) (.id ℂ) t.ring B.comp h _ B.comp rfl rfl)
  rw [Dia.galAt_extend]
  exact Dia.galAt_congr _ _ _ _ _ _ _ rfl rfl e

lemma ga_linear (g) : (B.ga D A g).Linear A :=
  Dia.galAt_linear _ _ _ _ B.comp (B.move_comp g) A

lemma ga_smul (g) (a : A) (x) : B.ga D A g (a • x) = a • B.ga D A g x :=
  B.ga_linear D A g a x

lemma ga_one (x) : B.ga D A 1 x = x :=
  Dia.galAt_self ..

lemma ga_mul (g h) (x) :
    B.ga D A (g * h) x = B.ga D A g (B.ga D A h x) := by
  let r := algebraMap k (AlgebraicClosure k)
  have e : B.ga D A g =
      D.galAt A r (B.move h) (B.move (g * h)) (B.move_comp _) (B.move_comp _) := by
    refine Eq.trans ?_ (D.galAt_extend r A h.toAlgHom.toRingHom B.inc (B.move g)
      (B.move_comp h) (B.move_comp (g * h)))
    exact Dia.galAt_congr _ _ _ _ _ _ _ (RingHom.ext h.commutes).symm rfl rfl
  rw [e]
  exact (Dia.galAt_galAt ..).symm

lemma ga_bijective (g) : Function.Bijective (B.ga D A g) :=
  Dia.galAt_bijective ..

lemma ga_bc (s : C.Step k) (g : GalAbs l) :
    C.ga (D.bc s.map) A g = s.src.ga D A (s.res g) := by
  obtain ⟨t, rfl⟩ := Turn.surjective_res (B := C) g
  rw [ga_turn, ← s.unturn_res, ga_turn]
  exact Dia.galAt_bc ..

lemma ga_qq (D : Dia (QP ℚ)) (g : GalAbs ℚ) :
    qq.ga D A g = D.gact (algebraMap ℚ Qbar) A g :=
  Dia.galAt_eq_gact _ _ _ (show _ = _ from Subsingleton.elim ..)

lemma ga_naturality {D : Dia (QP k)} {n : ℤ} (f : D.Hom E n) (g) (x) :
    B.ga D A g ((f.pt B.emb).B A x) = (f.pt B.emb).B A (B.ga E A g x) :=
  Dia.galAt_naturality ..

lemma ga_ptPair {D : Dia (QP k)} (p : Theory.PairRule D E L) (g) (x y) :
    B.ga L A g (p.ptPair B.emb A x y) =
    p.ptPair B.emb A (B.ga D A g x) (B.ga E A g y) :=
  Dia.galAt_ptPair ..

open Sing

lemma act_turn (t : B.Turn) :
    B.act X A t.res = X.galAt A B.emb (.id ℂ) t.ring rfl t.comp_emb :=
  B.ga_turn (.of X) A t

lemma act_linear (g) : (B.act X A g).Linear A :=
  QP.galAt_linear _ _ _ _ B.comp (B.move_comp g) A

lemma act_smul (g) (a : A) (x) : B.act X A g (a • x) = a • B.act X A g x :=
  B.act_linear X A g a x

lemma act_one (x) : B.act X A 1 x = x :=
  QP.galAt_self ..

lemma act_mul (g h) (x) :
    B.act X A (g * h) x = B.act X A g (B.act X A h x) :=
  B.ga_mul (.of X) A g h x

lemma act_bijective (g) : Function.Bijective (B.act X A g) :=
  QP.galAt_bijective ..

lemma act_bc (s : C.Step k) (g : GalAbs l) :
    C.act (X.bc s.map) A g = s.src.act X A (s.res g) :=
  ga_bc (.of X) A s g

lemma act_qq (X : QP ℚ) (g : GalAbs ℚ) :
    qq.act X A g = X.gact (algebraMap ℚ Qbar) A g :=
  ga_qq A (.of X) g

lemma act_B {X : QP k} (f : X ⟶ Y) (g) (x) :
    B.act X A g (f.B B.emb A x) = f.B B.emb A (B.act Y A g x) :=
  QP.galAt_B ..

lemma act_bCup (g) (x y) :
    B.act X A g (bCup _ A x y) = bCup _ A (B.act X A g x) (B.act X A g y) :=
  QP.galAt_bCup ..

lemma act_bCnst (g) (a : A) : B.act X A g (bCnst _ A a) = bCnst _ A a :=
  QP.galAt_bCnst ..

variable {A}

lemma extB_ga {A' : Type} [CommRing A'] [GalTag A'] (f : A →+* A') (g) (x) :
    (D.pt B.emb).extB f (B.ga D A g x) =
    B.ga D A' g ((D.pt B.emb).extB f x) :=
  Dia.extB_galAt ..

lemma bCoeff_act {A' : Type} [CommRing A'] [GalTag A'] (f : A →+* A') (g) (x) :
    bCoeff _ f.toAddMonoidHom (B.act X A g x) =
    B.act X A' g (bCoeff _ f.toAddMonoidHom x) :=
  QP.bCoeff_galAt ..

section
variable (A : Type) [CommRing A] [Finite A]

lemma lc_ga : IsLocallyConstant (B.ga D A) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h (x) : ∀ᶠ g' in 𝓝 g, B.move g' x = B.move g x :=
    ((lc_res x).eventually_eq g).mono fun _ h => congrArg B.inc h
  filter_upwards [D.eventually_galAt_self _ _ (B.move_comp g) A B.move h] with g' W
  ext x
  exact ((D.galAt_galAt _ _ _ _ B.comp (B.move_comp g) (B.move_comp g') _ x).symm.trans
    (W _ _))

lemma lc_act : IsLocallyConstant (B.act X A) :=
  B.lc_ga (.of X) A

variable {A} {A' : Type} [CommRing A'] [Finite A']

lemma coeff_ga (f : A →+ A') (g) (x) :
    (D.pt B.emb).coeff f (B.ga D A g x) =
    B.ga D A' g ((D.pt B.emb).coeff f x) :=
  Dia.coeff_galAt ..

lemma bCoeff_act_fin (f : A →+ A') (g) (x) :
    bCoeff _ f (B.act X A g x) =
    B.act X A' g (bCoeff _ f x) :=
  QP.bCoeff_galAt_fin ..

end

open Common
open scoped Analytic

variable {B X}

lemma bAtPt_act_turn (t : B.Turn) (x : B.pt X) (z : X.B B.emb A) :
    bAtPt (t.on X x) (B.act X A t.res z) = bAtPt x z := by
  erw [act_turn, Turn.«on», X.bAtPt_galAt, X.space.map_id]
  rfl

lemma bAtPt_act_turn_inv (t : B.Turn) (x : B.pt X) (z : X.B B.emb A) :
    bAtPt x (B.act X A t.res z) = bAtPt (t⁻¹.on X x) z := by
  simpa using bAtPt_act_turn t (t⁻¹.on X x) z

private lemma detect_joined {x y : B.pt X}
    (h : ∀ z : X.B B.emb (ZMod 2), bAtPt x z = bAtPt y z) : Joined x y := by
  classical
  obtain ⟨z, _, q⟩ := exists_bAtPt (fun i => if Joined x i then (1 : ZMod 2) else 0)
    (by intro i j ij; rw [show Joined x i ↔ Joined x j from
      ⟨fun xi => xi.trans ij, fun xj => xj.trans ij.symm⟩])
  by_contra e
  simpa [q, Joined.refl, e] using h z

lemma Turn.joined (t : B.Turn) {x y : B.pt X} (h : Joined x y) :
    Joined (t.on X x) (t.on X y) := by
  apply detect_joined
  intro z
  obtain ⟨z, rfl⟩ := (B.act_bijective _ _ t.res).surjective z
  rw [bAtPt_act_turn, bAtPt_act_turn]
  exact bAtPt_eq h z

lemma joined_inv_on_of_act_eq {t s : B.Turn}
    (e : B.act X (ZMod 2) t.res = B.act X (ZMod 2) s.res)
    (x : B.pt X) : Joined (t⁻¹.on X x) (s⁻¹.on X x) := by
  apply detect_joined
  intro z
  rw [← bAtPt_act_turn_inv, ← bAtPt_act_turn_inv, e]

lemma joined_on_of_res_eq {t s : B.Turn} (e : t.res = s.res) (x : B.pt X) :
    Joined (t.on X x) (s.on X x) := by
  simpa using joined_inv_on_of_act_eq (t := t⁻¹) (s := s⁻¹) (by simp [e]) x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Vista
