module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatPoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel

/-!
# Action on vectors

Vectors with their twists as in [`PMatPoint`](P2/PMatPoint.lean).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open CategoryTheory Limits Filter P2 SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

variable [HasVectors C] [HasVectors D] [HasVectors E]

namespace SharedCat.Sat

omit [LinearOrder I]

variable {X Y Z : Sh I T C} {d e : T}

def pt (f : Sat X Y d) (x : Pt X) : Pt Y :=
  ⟨x.deg + d, x.val.ap (f.Γ.app x.deg _ le_rfl)⟩

@[simp] lemma deg_pt (f : Sat X Y d) (x : Pt X) : (f.pt x).deg = x.deg + d := rfl

theorem pt_le_iff (f : Sat X Y d) {x : Pt X} {y : Pt Y} :
    f.pt x ≤ y ↔ ∃ h : x.deg + d ≤ y.deg,
      x.val.ap (f.Γ.app x.deg y.deg h) = y.val := by
  change (∃ h : x.deg + d ≤ y.deg,
    (x.val.ap (f.Γ.app x.deg _ le_rfl)).ap ((P2.Γ Y).map (homOfLE h)) = y.val) ↔ _
  simp only [← Vec.ap_comp, f.Γ.post]

theorem pt_mono (f : Sat X Y d) : Monotone f.pt := by
  intro x y h
  rw [f.pt_le_iff]
  refine ⟨add_le_add_left (Pt.deg_mono h) _, ?_⟩
  change x.val.ap (f.Γ.app x.deg (y.deg + d) _) = y.val.ap (f.Γ.app y.deg _ le_rfl)
  rw [← Pt.val_ap_of_le h, ← Vec.ap_comp, f.Γ.pre]

@[simp] theorem pt_id (x : Pt X) : (Sat.id X).pt x = x :=
  Pt.eq_of_le (by simp [pt_le_iff]) (add_zero _)

lemma pt_relax (f : Sat X Y d) (h : d ≤ e) (x : Pt X) :
    f.pt x ≤ (f.relax h).pt x :=
  f.pt_le_iff.mpr ⟨add_le_add_right h _, rfl⟩


@[simp] theorem pt_comp (f : Sat X Y d) (g : Sat Y Z e) (x : Pt X) :
    (f.comp g).pt x = g.pt (f.pt x) := by
  apply Pt.eq_of_le _ (add_assoc x.deg d e).symm
  rw [pt_le_iff]
  refine ⟨(add_assoc x.deg d e).ge, ?_⟩
  change x.val.ap ((f.comp g).Γ.app x.deg (x.deg + d + e) _) =
    (x.val.ap (f.Γ.app x.deg _ le_rfl)).ap (g.Γ.app _ _ le_rfl)
  rw [Γ_comp, comp_app', Vec.ap_comp]

@[simp] theorem pt_append (f : Sat X Y d) (g : Y ⟶ Z) (x : Pt X) :
    (f.append g).pt x = (f.pt x).ap g := by simp [pt, Pt.ap]

@[simp] theorem pt_prepend (f : Sat Y Z d) (g : X ⟶ Y) (x : Pt X) :
    (f.prepend g).pt x = f.pt (x.ap g) := by simp [pt, Pt.ap]

@[simp] theorem pt_ofNat (f : X ⟶ Y) (x : Pt X) :
    (Sat.ofNat f).pt x = x.ap f := by simp [ofNat]

@[simp] theorem ap_nat (f : Sat X Y 0) (x : Pt X) :
    x.ap f.nat = f.pt x := by rw [← pt_ofNat, ofNat_nat]

end SharedCat.Sat

variable {X X' : Sh I T C} {Y Y' : Sh J U D} {Z : Sh K V E}

namespace P2.Txn

variable {F : C ⥤ D} [Vec.Push F] {τ σ : TMap T U}
variable (S : Txn F τ X Y)

def vec {d} (v : Vec ((Γ X).obj d)) : Vec ((Γ Y).obj (τ d)) :=
  (Vec.push F v).ap (S.app d).hom

def pt (x : Pt X) : Pt Y :=
  ⟨τ x.deg, S.vec x.val⟩

@[simp] lemma deg_pt (x : Pt X) : (S.pt x).deg = τ x.deg := rfl
lemma val_pt (x : Pt X) : (S.pt x).val = S.vec x.val := rfl

theorem pt_mono : Monotone S.pt := by
  intro x y h
  refine ⟨τ.monotone (Pt.deg_mono h), ?_⟩
  change ((Vec.push F x.val).ap (S.app x.deg).hom).ap
      ((Γ Y).map (homOfLE (τ.monotone (Pt.deg_mono h)))) =
    (Vec.push F y.val).ap (S.app y.deg).hom
  rw [← Vec.ap_comp, ← S.naturality (Pt.deg_mono h), Vec.ap_comp, Vec.push_ap, Pt.val_ap_of_le h]

theorem pt_id (x : Pt X) :
    letI := Vec.pushId C
    (Txn.id X).pt x = x := by
  let := Vec.pushId C
  simp [pt, vec, Vec.push_id]

set_option backward.isDefEq.respectTransparency false in
theorem pt_trans {G : D ⥤ E} [Vec.Push G] {ρ : TMap U V}
    (R : Txn G ρ Y Z) (x : Pt X) :
    letI := Vec.pushComp F G
    (S.trans R).pt x = R.pt (S.pt x) := by
  let := Vec.pushComp F G
  simp [pt, vec, Vec.push_comp]

variable {S} {d : T} {e : U}

theorem Rel.pt {R : Txn F σ X' Y'} {f : Sat X X' d} {g : Sat Y Y' e}
    (h : S.Rel R f g) (x : Pt X) :
    g.pt (S.pt x) ≤ R.pt (f.pt x) := by
  rw [g.pt_le_iff]
  refine ⟨h.fee le_rfl, ?_⟩
  change ((Vec.push F x.val).ap (S.app x.deg).hom).ap
      (g.Γ.app (τ x.deg) (σ (x.deg + d)) (h.fee le_rfl)) =
    (Vec.push F (x.val.ap (f.Γ.app x.deg _ le_rfl))).ap (R.app (x.deg + d)).hom
  rw [← Vec.ap_comp, ← h.comm, Vec.ap_comp, Vec.push_ap]

theorem NatRel.pt {R : Txn F τ X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : S.NatRel R f g) (x : Pt X) :
    (S.pt x).ap g = R.pt (x.ap f) :=
  Pt.eq_of_le (by simpa using h.ofNat.pt x) rfl

end P2.Txn

namespace P2.Stack

variable {μ : BiAdd C D E} [Vec.Prod μ] {τ : TMap₂ T U V}
variable (S : Stack μ τ X Y Z)

def vec {d e} (v : Vec ((Γ X).obj d)) (w : Vec ((Γ Y).obj e)) :
    Vec ((Γ Z).obj (τ d e)) :=
  (Vec.prod μ v w).ap (S.app d e).hom

def pt (x : Pt X) (y : Pt Y) : Pt Z :=
  ⟨τ x.deg y.deg, S.vec x.val y.val⟩

@[simp] lemma deg_pt (x y) : (S.pt x y).deg = τ x.deg y.deg := rfl
lemma val_pt (x y) : (S.pt x y).val = S.vec x.val y.val := rfl

theorem pt_mono {x x' : Pt X} {y y' : Pt Y} (h : x ≤ x') (k : y ≤ y') :
    S.pt x y ≤ S.pt x' y' := by
  have a := Pt.deg_mono h
  have b := Pt.deg_mono k
  refine ⟨τ.monotone a b, ?_⟩
  change ((Vec.prod μ x.val y.val).ap (S.app x.deg y.deg).hom).ap
      ((Γ Z).map (homOfLE (τ.monotone a b))) =
    (Vec.prod μ x'.val y'.val).ap (S.app x'.deg y'.deg).hom
  rw [← Vec.ap_comp, ← S.naturality a b, Vec.ap_comp, Vec.prod_ap,
    Pt.val_ap_of_le h, Pt.val_ap_of_le k]

@[simp] theorem pt_flip (y x) : S.flip.pt y x = S.pt x y := rfl

end P2.Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
