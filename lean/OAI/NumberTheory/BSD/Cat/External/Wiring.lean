module
public import OAI.NumberTheory.BSD.Cat.External.Tensor
public import OAI.NumberTheory.BSD.Cat.Ultra.Wiring

/-!
# External wiring isomorphisms

Mirrors `OAI.NumberTheory.BSD.Cat.Nary` (apart from `Fin`-indexed `pack`). All project to
finite/limit wiring operations definitionally (and via simp set `extproj`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.External
open BSD.Cat

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
  [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal]
variable {α : Type*} {t u : Form α}
variable {ρ : Type*} [Finite ρ] {κ : Type*} [Finite κ]
variable {β : ρ → Type*} [∀ i, Finite (β i)] {n : ℕ}

@[implicit_reducible] def realize (X : α → P.External) (t : Form α) :
    P.External :=
  ⟨fun i => Obj.realize (fun j => (X j).fin i) t,
   Obj.realize (fun j => (X j).lim) t,
   without_expected_type Link.form (fun j => (X j).link) t⟩

@[simp, extproj] theorem realize_fin (X : α → P.External) (t : Form α) (i : ι) :
    (realize X t).fin i = Obj.realize (fun j => (X j).fin i) t := rfl
@[simp, extproj] theorem realize_lim (X : α → P.External) (t : Form α) :
    (realize X t).lim = Obj.realize (fun j => (X j).lim) t := rfl

@[implicit_reducible] def realizePath (X : α → P.External) (p : Form.Path t u) :
    realize X t ≅ₓ realize X u :=
  ⟨fun i => Obj.realizePath (fun j => (X j).fin i) p,
   Obj.realizePath (fun j => (X j).lim) p,
   without_expected_type Link.rel_realizePath (fun j => (X j).link) p⟩

@[simp, extproj] theorem realizePath_fin (X : α → P.External) (p : Form.Path t u) (i : ι) :
    (realizePath X p).fin i = Obj.realizePath (fun j => (X j).fin i) p := rfl
@[simp, extproj] theorem realizePath_lim (X : α → P.External) (p : Form.Path t u) :
    (realizePath X p).lim = Obj.realizePath (fun j => (X j).lim) p := rfl

@[implicit_reducible] def rewire (X : α → P.External) (t u : Form α) (h : t.bag = u.bag) :
    realize X t ≅ₓ realize X u :=
  ⟨fun i => Obj.rewire (fun j => (X j).fin i) t u h,
   Obj.rewire (fun j => (X j).lim) t u h,
   without_expected_type Link.rel_rewire (fun j => (X j).link) t u h⟩

@[simp, extproj] theorem rewire_fin (X : α → P.External) (t u : Form α) (h : t.bag = u.bag) (i : ι) :
    (rewire X t u h).fin i = Obj.rewire (fun j => (X j).fin i) t u h := rfl
@[simp, extproj] theorem rewire_lim (X : α → P.External) (t u : Form α) (h : t.bag = u.bag) :
    (rewire X t u h).lim = Obj.rewire (fun j => (X j).lim) t u h := rfl

@[implicit_reducible] def tensorEquiv (e : ρ ≃ κ) (X : κ → P.External) :
    tensor (fun i : ρ => X (e i)) ≅ₓ tensor X :=
  ⟨fun i => Obj.tensorEquiv e (fun j => (X j).fin i),
   Obj.tensorEquiv e (fun j => (X j).lim),
   without_expected_type Link.rel_tensorEquiv e (fun j => (X j).link)⟩

@[simp, extproj] theorem tensorEquiv_fin (e : ρ ≃ κ) (X : κ → P.External) (i : ι) :
    (tensorEquiv e X).fin i = Obj.tensorEquiv e (fun j => (X j).fin i) := rfl
@[simp, extproj] theorem tensorEquiv_lim (e : ρ ≃ κ) (X : κ → P.External) :
    (tensorEquiv e X).lim = Obj.tensorEquiv e (fun j => (X j).lim) := rfl

@[implicit_reducible] def tensorEmpty [IsEmpty ρ] (X : ρ → P.External) :
    tensor X ≅ₓ P.unit :=
  ⟨fun i => Obj.tensorEmpty (fun j => (X j).fin i),
   Obj.tensorEmpty (fun j => (X j).lim),
   without_expected_type Link.rel_tensorEmpty (fun j => (X j).link)⟩

@[simp, extproj] theorem tensorEmpty_fin [IsEmpty ρ] (X : ρ → P.External) (i : ι) :
    (tensorEmpty X).fin i = Obj.tensorEmpty (fun j => (X j).fin i) := rfl
@[simp, extproj] theorem tensorEmpty_lim [IsEmpty ρ] (X : ρ → P.External) :
    (tensorEmpty X).lim = Obj.tensorEmpty (fun j => (X j).lim) := rfl

@[implicit_reducible] def tensorOne [Unique ρ] (X : ρ → P.External) :
    tensor X ≅ₓ X default :=
  ⟨fun i => Obj.tensorOne (fun j => (X j).fin i),
   Obj.tensorOne (fun j => (X j).lim),
   without_expected_type Link.rel_tensorOne (fun j => (X j).link)⟩

@[simp, extproj] theorem tensorOne_fin [Unique ρ] (X : ρ → P.External) (i : ι) :
    (tensorOne X).fin i = Obj.tensorOne (fun j => (X j).fin i) := rfl
@[simp, extproj] theorem tensorOne_lim [Unique ρ] (X : ρ → P.External) :
    (tensorOne X).lim = Obj.tensorOne (fun j => (X j).lim) := rfl

section
variable (P ρ)

@[implicit_reducible] def tensorUnit :
    tensor (fun _ : ρ => P.unit) ≅ₓ P.unit :=
  ⟨fun i => Obj.tensorUnit (C i) ρ,
   Obj.tensorUnit D ρ,
   without_expected_type Link.rel_tensorUnit P ρ⟩

@[simp, extproj] theorem tensorUnit_fin (i : ι) :
    (tensorUnit P ρ).fin i = Obj.tensorUnit (C i) ρ := rfl
@[simp, extproj] theorem tensorUnit_lim :
    (tensorUnit P ρ).lim = Obj.tensorUnit D ρ := rfl

end

@[implicit_reducible] def tensorSum (X : ρ ⊕ κ → P.External) :
    tensor X ≅ₓ tensor (fun i : ρ => X (.inl i)) ⊗ₓ tensor (fun j : κ => X (.inr j)) :=
  ⟨fun i => Obj.tensorSum (fun j => (X j).fin i),
   Obj.tensorSum (fun j => (X j).lim),
   without_expected_type Link.rel_tensorSum (fun j => (X j).link)⟩

@[simp, extproj] theorem tensorSum_fin (X : ρ ⊕ κ → P.External) (i : ι) :
    (tensorSum X).fin i = Obj.tensorSum (fun j => (X j).fin i) := rfl
@[simp, extproj] theorem tensorSum_lim (X : ρ ⊕ κ → P.External) :
    (tensorSum X).lim = Obj.tensorSum (fun j => (X j).lim) := rfl

@[implicit_reducible] def tensorProd (X : ρ × κ → P.External) :
    tensor X ≅ₓ tensor (fun i : ρ => tensor (fun j : κ => X (i,j))) :=
  ⟨fun i => Obj.tensorProd (fun j => (X j).fin i),
   Obj.tensorProd (fun j => (X j).lim),
   without_expected_type Link.rel_tensorProd (fun j => (X j).link)⟩

@[simp, extproj] theorem tensorProd_fin (X : ρ × κ → P.External) (i : ι) :
    (tensorProd X).fin i = Obj.tensorProd (fun j => (X j).fin i) := rfl
@[simp, extproj] theorem tensorProd_lim (X : ρ × κ → P.External) :
    (tensorProd X).lim = Obj.tensorProd (fun j => (X j).lim) := rfl

@[implicit_reducible] def tensorSigma (X : Sigma β → P.External) :
    tensor X ≅ₓ tensor (fun i : ρ => tensor (fun j : β i => X ⟨i,j⟩)) :=
  ⟨fun i => Obj.tensorSigma (fun j => (X j).fin i),
   Obj.tensorSigma (fun j => (X j).lim),
   without_expected_type Link.rel_tensorSigma (fun j => (X j).link)⟩

@[simp, extproj] theorem tensorSigma_fin (X : Sigma β → P.External) (i : ι) :
    (tensorSigma X).fin i = Obj.tensorSigma (fun j => (X j).fin i) := rfl
@[simp, extproj] theorem tensorSigma_lim (X : Sigma β → P.External) :
    (tensorSigma X).lim = Obj.tensorSigma (fun j => (X j).lim) := rfl

@[implicit_reducible] def tensorTens (X Y : ρ → P.External) :
    tensor (fun i : ρ => X i ⊗ₓ Y i) ≅ₓ tensor X ⊗ₓ tensor Y :=
  ⟨fun i => Obj.tensorTens (fun j => (X j).fin i) (fun j => (Y j).fin i),
   Obj.tensorTens (fun j => (X j).lim) (fun j => (Y j).lim),
   without_expected_type Link.rel_tensorTens (fun j => (X j).link) (fun j => (Y j).link)⟩

@[simp, extproj] theorem tensorTens_fin (X Y : ρ → P.External) (i : ι) :
    (tensorTens X Y).fin i = Obj.tensorTens (fun j => (X j).fin i) (fun j => (Y j).fin i) := rfl
@[simp, extproj] theorem tensorTens_lim (X Y : ρ → P.External) :
    (tensorTens X Y).lim = Obj.tensorTens (fun j => (X j).lim) (fun j => (Y j).lim) := rfl

@[implicit_reducible] def tensorOption (X : Option ρ → P.External) :
    tensor X ≅ₓ X none ⊗ₓ tensor (fun i : ρ => X (some i)) :=
  ⟨fun i => Obj.tensorOption (fun j => (X j).fin i),
   Obj.tensorOption (fun j => (X j).lim),
   without_expected_type Link.rel_tensorOption (fun j => (X j).link)⟩

@[simp, extproj] theorem tensorOption_fin (X : Option ρ → P.External) (i : ι) :
    (tensorOption X).fin i = Obj.tensorOption (fun j => (X j).fin i) := rfl
@[simp, extproj] theorem tensorOption_lim (X : Option ρ → P.External) :
    (tensorOption X).lim = Obj.tensorOption (fun j => (X j).lim) := rfl

@[implicit_reducible] def tensorBool (X : Bool → P.External) :
    tensor X ≅ₓ X false ⊗ₓ X true :=
  ⟨fun i => Obj.tensorBool (fun j => (X j).fin i),
   Obj.tensorBool (fun j => (X j).lim),
   without_expected_type Link.rel_tensorBool (fun j => (X j).link)⟩

@[simp, extproj] theorem tensorBool_fin (X : Bool → P.External) (i : ι) :
    (tensorBool X).fin i = Obj.tensorBool (fun j => (X j).fin i) := rfl
@[simp, extproj] theorem tensorBool_lim (X : Bool → P.External) :
    (tensorBool X).lim = Obj.tensorBool (fun j => (X j).lim) := rfl

@[implicit_reducible] def tensorFinTwo (X : Fin 2 → P.External) :
    tensor X ≅ₓ X 0 ⊗ₓ X 1 :=
  ⟨fun i => Obj.tensorFinTwo (fun j => (X j).fin i),
   Obj.tensorFinTwo (fun j => (X j).lim),
   without_expected_type Link.rel_tensorFinTwo (fun j => (X j).link)⟩

@[simp, extproj] theorem tensorFinTwo_fin (X : Fin 2 → P.External) (i : ι) :
    (tensorFinTwo X).fin i = Obj.tensorFinTwo (fun j => (X j).fin i) := rfl
@[simp, extproj] theorem tensorFinTwo_lim (X : Fin 2 → P.External) :
    (tensorFinTwo X).lim = Obj.tensorFinTwo (fun j => (X j).lim) := rfl

@[implicit_reducible] def tensorFinSucc (X : Fin (n+1) → P.External) :
    tensor X ≅ₓ X 0 ⊗ₓ tensor (fun i : Fin n => X i.succ) :=
  ⟨fun i => Obj.tensorFinSucc (fun j => (X j).fin i),
   Obj.tensorFinSucc (fun j => (X j).lim),
   without_expected_type Link.rel_tensorFinSucc (fun j => (X j).link)⟩

@[simp, extproj] theorem tensorFinSucc_fin (X : Fin (n+1) → P.External) (i : ι) :
    (tensorFinSucc X).fin i = Obj.tensorFinSucc (fun j => (X j).fin i) := rfl
@[simp, extproj] theorem tensorFinSucc_lim (X : Fin (n+1) → P.External) :
    (tensorFinSucc X).lim = Obj.tensorFinSucc (fun j => (X j).lim) := rfl

@[implicit_reducible] def tensorSplit (i₀ : ρ) (X : ρ → P.External) :
    tensor X ≅ₓ X i₀ ⊗ₓ tensor (fun i : {i // i ≠ i₀} => X i.val) :=
  ⟨fun i => Obj.tensorSplit i₀ (fun j => (X j).fin i),
   Obj.tensorSplit i₀ (fun j => (X j).lim),
   without_expected_type Link.rel_tensorSplit i₀ (fun j => (X j).link)⟩

@[simp, extproj] theorem tensorSplit_fin (i₀ : ρ) (X : ρ → P.External) (i : ι) :
    (tensorSplit i₀ X).fin i = Obj.tensorSplit i₀ (fun j => (X j).fin i) := rfl
@[simp, extproj] theorem tensorSplit_lim (i₀ : ρ) (X : ρ → P.External) :
    (tensorSplit i₀ X).lim = Obj.tensorSplit i₀ (fun j => (X j).lim) := rfl

@[implicit_reducible] def tensorSubtype (p : ρ → Prop) (X : ρ → P.External) :
    tensor X ≅ₓ tensor (fun i : {i // p i} => X i.val) ⊗ₓ tensor (fun i : {i // ¬p i} => X i.val) :=
  ⟨fun i => Obj.tensorSubtype p (fun j => (X j).fin i),
   Obj.tensorSubtype p (fun j => (X j).lim),
   without_expected_type Link.rel_tensorSubtype p (fun j => (X j).link)⟩

@[simp, extproj] theorem tensorSubtype_fin (p : ρ → Prop) (X : ρ → P.External) (i : ι) :
    (tensorSubtype p X).fin i = Obj.tensorSubtype p (fun j => (X j).fin i) := rfl
@[simp, extproj] theorem tensorSubtype_lim (p : ρ → Prop) (X : ρ → P.External) :
    (tensorSubtype p X).lim = Obj.tensorSubtype p (fun j => (X j).lim) := rfl

variable {X : ρ → P.External} {Y : κ → P.External}

@[implicit_reducible] def Hom.tensorEquiv (e : ρ ≃ κ) (f : ∀ i, X i ⟶ₓ Y (e i)) :
    External.tensor X ⟶ₓ External.tensor Y :=
  ⟨fun i => Obj.Hom.tensorEquiv e (X := fun j => (X j).fin i) (Y := fun j => (Y j).fin i) (fun j => (f j).fin i),
   Obj.Hom.tensorEquiv e (X := fun j => (X j).lim) (Y := fun j => (Y j).lim) (fun j => (f j).lim),
   without_expected_type Link.rel_tensorEquiv_hom e (l := fun j => (Y j).link) (fun j => (f j).link)⟩

@[simp, extproj] theorem Hom.tensorEquiv_fin (e : ρ ≃ κ) (f : ∀ i, X i ⟶ₓ Y (e i)) (i : ι) :
    (Hom.tensorEquiv (Y := Y) e f).fin i =
      Obj.Hom.tensorEquiv e (X := fun j => (X j).fin i) (Y := fun j => (Y j).fin i) (fun j => (f j).fin i) := rfl
@[simp, extproj] theorem Hom.tensorEquiv_lim (e : ρ ≃ κ) (f : ∀ i, X i ⟶ₓ Y (e i)) :
    (Hom.tensorEquiv (Y := Y) e f).lim =
      Obj.Hom.tensorEquiv e (X := fun j => (X j).lim) (Y := fun j => (Y j).lim) (fun j => (f j).lim) := rfl

@[implicit_reducible] def Iso.tensorEquiv (e : ρ ≃ κ) (f : ∀ i, X i ≅ₓ Y (e i)) :
    External.tensor X ≅ₓ External.tensor Y :=
  ⟨fun i => Obj.Iso.tensorEquiv e (X := fun j => (X j).fin i) (Y := fun j => (Y j).fin i) (fun j => (f j).fin i),
   Obj.Iso.tensorEquiv e (X := fun j => (X j).lim) (Y := fun j => (Y j).lim) (fun j => (f j).lim),
   without_expected_type Link.rel_tensorEquiv_iso e (l := fun j => (Y j).link) (fun j => (f j).link)⟩

@[simp, extproj] theorem Iso.tensorEquiv_fin (e : ρ ≃ κ) (f : ∀ i, X i ≅ₓ Y (e i)) (i : ι) :
    (Iso.tensorEquiv (Y := Y) e f).fin i =
      Obj.Iso.tensorEquiv e (X := fun j => (X j).fin i) (Y := fun j => (Y j).fin i) (fun j => (f j).fin i) := rfl
@[simp, extproj] theorem Iso.tensorEquiv_lim (e : ρ ≃ κ) (f : ∀ i, X i ≅ₓ Y (e i)) :
    (Iso.tensorEquiv (Y := Y) e f).lim =
      Obj.Iso.tensorEquiv e (X := fun j => (X j).lim) (Y := fun j => (Y j).lim) (fun j => (f j).lim) := rfl

theorem Iso.tensorEquiv_hom (e : ρ ≃ κ) (f : ∀ i, X i ≅ₓ Y (e i)) :
    (Iso.tensorEquiv e f).hom = Hom.tensorEquiv e (fun i => (f i).hom) := rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.External
