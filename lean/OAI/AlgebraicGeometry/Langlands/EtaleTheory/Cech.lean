module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Family
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.Pi
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AW

/-! # Čech complexes -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function

variable {S : Site} {X Y Z : Spc}

lemma Psh.res_bijective (F : Psh X) {u : Y ⟶ X} {v : Z ⟶ X}
    (f : Z ⟶ Y) [IsIso f] (e : f ≫ u = v) : Bijective (F.res f e) := by
  have d : inv f ≫ v = u := by rw [← e]; simp
  refine bijective_iff_has_inverse.mpr ⟨F.res (inv f) d, fun x => ?_, fun x => ?_⟩
  · rw [F.res_res, F.res_congr (IsIso.inv_hom_id f) (d := rfl), F.res_id]
  · rw [F.res_res, F.res_congr (IsIso.hom_inv_id f) (d := rfl), F.res_id]

lemma Coeff.res_bijective (A : Coeff X) {u : Y ⟶ X} {v : Z ⟶ X}
    (f : Z ⟶ Y) [IsIso f] (e : f ≫ u = v) (i) : Bijective ((A.res f e).f i) :=
  (A.term i).res_bijective f e

namespace Coeff

variable (A : Coeff X) (P : Family X)

/-- Augmented semicosimplicial complex. Cardinality grading; incl. empty word. -/
@[instance_reducible]
def cech : CoCx where
  c n := Cx.pi (fun w : P.Word n => A.val (P.base w))
  map α := Cx.Pi.lift (fun w => (A.r _ (P.face w α)).comp (Cx.Pi.eval
    (A := fun v => A.val (P.base v)) (fun k => w (α k))))
  map_id _ _ x := funext fun w => A.r_id _ _ (x w)
  map_comp β α j x := funext fun w =>
    (A.r_r _ (P.face _ α) (P.face w β) j (x _)).symm

lemma cech_map {m n} (α : Δ m n) (j x) (w) : ((A.cech P).map α).f j x w =
    (A.r _ (P.face w α)).f j (x (fun k => w (α k))) := rfl

/-- Coaugmentation. -/
def pre (n : ℕ) : A.Ob.Hom ((A.cech P).c n) :=
  Cx.Pi.lift fun w => A.ρ (P.base w)

lemma map_pre {m n} (α : Δ m n) (i x) :
    ((A.cech P).map α).f i ((A.pre P m).f i x) = (A.pre P n).f i x :=
  funext fun w => A.r_ρ _ (P.face w α) i x

lemma pre_zero (i) : Bijective ((A.pre P 0).f i) := by
  let w : P.Word 0 := Fin.elim0
  have h : Bijective ((A.ρ (P.base w)).f i) :=
    A.res_bijective _ (u := 𝟙 X) rfl i
  refine ⟨fun _ _ e => h.1 (congrFun e w), fun y => ?_⟩
  obtain ⟨x,hx⟩ := h.2 (y w)
  exact ⟨x, funext fun v => by rw [Subsingleton.elim v w]; exact hx⟩

/-- Augmentation to the Čech total complex. -/
def aug : A.Ob.Hom (A.cech P).total :=
  (A.cech P).aug.comp (A.pre P 0)

lemma aug_f (i x) : (A.aug P).f i x =
    (A.cech P).bix.single (Nat.zero_add i) ((A.pre P 1).f i x) := by
  rw [← A.map_pre P (.empty 1)]
  rfl

lemma proj_aug (i x) :
    (A.cech P).bix.proj.f i ((A.aug P).f i x) = (A.pre P 1).f i x := by
  rw [aug_f]
  exact Bix.coord_single_same ..

/-- Descent for a family. -/
def Desc : Prop := (A.aug P).QI

lemma desc_of_row (h : ∀ j, ((A.cech P).row j).aug.QI) : A.Desc P :=
  ((A.cech P).aug_qi h).comp ((A.pre P 0).qi_of_bijective (A.pre_zero P))

/-- Descent for all pullbacks and covers. -/
def Descent (S : Site) : Prop :=
  ∀ ⦃Y : Spc⦄ (u : Y ⟶ X) ⦃P : Family Y⦄, P.Cover S → (A.pull u).Desc P

variable {A} {B C : Coeff X}

lemma Descent.pull (h : A.Descent S) (u : Y ⟶ X) : (A.pull u).Descent S :=
  fun _ v => h (v ≫ u)

def Hom.cech (f : A.Hom B) : (A.cech P).Hom (B.cech P) where
  hom _ := Cx.Pi.map fun w => f.app (P.base w)
  comm α j x := funext fun w => f.natural _ (P.face w α) j (x _)

def Pair.cech (p : A.Pair B C) : (A.cech P).Pair (B.cech P) (C.cech P) where
  pair _ := Cx.Pi.pair fun w => p.app (P.base w)
  natural α _ _ _ e x y := funext fun w => p.natural _ (P.face w α) e (x _) (y _)

lemma Hom.cech_pre (f : A.Hom B) (n i x) :
    ((f.cech P).hom n).f i ((A.pre P n).f i x) = (B.pre P n).f i (f.atX.f i x) :=
  funext fun w => (f.natural (𝟙 X) (P.base w) i x).symm

lemma Hom.cech_aug (f : A.Hom B) (i x) :
    (f.cech P).total.f i ((A.aug P).f i x) = (B.aug P).f i (f.atX.f i x) := by
  simp only [aug, Cx.Hom.comp_f, AddMonoidHom.comp_apply]
  rw [CoCx.Hom.total_aug, cech_pre]

lemma Pair.cech_pre (p : A.Pair B C) (n) :
    p.atX.Comm ((p.cech P).pair n) (A.pre P n) (B.pre P n) (C.pre P n) :=
  fun _ _ _ e x y => funext fun w => p.natural (𝟙 X) (P.base w) e x y

lemma Pair.cech_aug (p : A.Pair B C) :
    p.atX.Comm (p.cech P).total (A.aug P) (B.aug P) (C.aug P) := by
  intro i j k e x y
  simp only [aug, Cx.Hom.comp_f, AddMonoidHom.comp_apply]
  rw [p.cech_pre P 0 e, (p.cech P).total_aug e]

lemma Hom.cech_qi (f : A.Hom B)
    (h : ∀ n (w : P.Word (n+1)), (f.app (P.base w)).QI) :
    (f.cech P).total.QI :=
  (f.cech P).total_qi (fun n => Cx.Pi.qi _ (h n))

lemma Pair.Comm.cech {A' B' C' : Coeff X}
    {p : A.Pair B C} {p' : A'.Pair B' C'}
    {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'} (hc : p.Comm p' f g h) :
    (p.cech P).total.Comm (p'.cech P).total
      (f.cech P).total (g.cech P).total (h.cech P).total :=
  (p.cech P).total_comm _ _ _ _
    (fun _ _ _ _ e x y => funext fun w => hc (P.base w) e (x w) (y w))

variable (A) {P} {Q : Family Y} {u : Y ⟶ X}

/-- Pullback along a map of families. -/
def refine (g : Q.Hom P u) : (A.cech P).Hom ((A.pull u).cech Q) where
  hom _ := Cx.Pi.lift fun w => (A.r _ (g.meet w)).comp (Cx.Pi.eval
    (A := fun v => A.val (P.base v)) (fun j => g.index (w j)))
  comm α i x := funext fun w =>
    (A.r_r _ (g.meet _) (Q.face w α) i (x _)).trans
      (A.r_r _ (P.face _ α) (g.meet w) i (x _)).symm

lemma refine_pre (g : Q.Hom P u) (n i x) :
    ((A.refine g).hom n).f i ((A.pre P n).f i x) =
    ((A.pull u).pre Q n).f i ((A.ρ u).f i x) :=
  funext fun w =>
    (A.r_ρ _ (g.meet w) i x).trans (A.r_ρ u (Q.base w) i x).symm

lemma refine_aug (g : Q.Hom P u) (i x) :
    (A.refine g).total.f i ((A.aug P).f i x) =
    ((A.pull u).aug Q).f i ((A.ρ u).f i x) := by
  simp only [aug, Cx.Hom.comp_f, AddMonoidHom.comp_apply]
  rw [CoCx.Hom.total_aug, refine_pre]

variable {A}

lemma Pair.refine (p : A.Pair B C) (g : Q.Hom P u) :
    (p.cech P).total.Comm ((p.pull u).cech Q).total (A.refine g).total
      (B.refine g).total (C.refine g).total :=
  (p.cech P).total_comm _ _ _ _ (fun _ _ _ _ e x y => funext fun w =>
    p.natural _ (g.meet w) e (x _) (y _))

lemma Desc.injects {n : ℕ} (h : A.Desc P)
    (hv : ∀ i j, i+1+j=n → ∀ w : P.Word (i+2), Subsingleton ((A.val (P.base w)).H j))
    {x : A.Ob.H n} (hx : ∀ k, (A.ρ (P.u k)).H n x = 0) : x = 0 := by
  apply (h n).1
  rw [map_zero]
  apply Bix.proj_injective
  · intro i j e
    exact ⟨fun _ _ => (Cx.Pi.H_bijective j).1 (funext fun w => (hv i j e w).allEq ..)⟩
  · rw [map_zero]
    apply (Cx.Pi.H_bijective n).1
    rw [map_zero]
    funext w
    let a := A.res (P.π w 0) (P.over w 0)
    let b := (Cx.Pi.eval (A := fun w => A.val (P.base w)) w).comp (A.cech P).bix.proj
    have hc (i x) : b.f i ((A.aug P).f i x) = a.f i ((A.ρ _).f i x) := by
      rw [show b.f i _ = (A.cech P).bix.proj.f i ((A.aug P).f i x) w by rfl, proj_aug]
      exact (A.res_ρ _ (P.over w 0) i x).symm
    have e := Cx.comm_H hc n x
    simp only [hx, map_zero, b, Cx.Hom.comp_H, AddMonoidHom.comp_apply] at e
    exact e

end Coeff

/-- Čech cochains of a presheaf (including augmentation). -/
@[instance_reducible]
def Psh.cech (F : Psh X) (P : Family X) : CoAb :=
  (F.one.cech P).row 0

lemma Coeff.cech_row (A : Coeff X) (P : Family X) (j) :
    (A.cech P).row j = (A.term j).cech P := rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
