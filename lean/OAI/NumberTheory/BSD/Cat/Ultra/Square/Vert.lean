module

public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Basic
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Monoidal
public import OAI.NumberTheory.BSD.Cat.SquareTensor

/-!
Vertical composition of transport squares.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
open Obj

variable {ι : Type*} {κ : Type*} {α : Type*}
variable {C : ι → Stage} {D : κ → Stage} {E : α → Stage}
variable {C' D' E' : Stage}
variable {ρ : κ → ι} {ρ' : α → κ}
variable {L : ∀ j, AddFun (C (ρ j)) (D j)}
variable {L' : ∀ k, AddFun (D (ρ' k)) (E k)}
variable {R : AddFun C' D'} {R' : AddFun D' E'}
variable {T : Transport C C'} {M : Transport D D'} {B : Transport E E'}
variable (σ : Square ρ L R T M) (τ : Square ρ' L' R' M B)

def vert : Square (fun k => ρ (ρ' k)) (fun k => (L' k).comp (L (ρ' k))) (R'.comp R) T B where
  adm h := τ.adm (σ.adm h)
  app h := (R'.mapIso (σ.app h)).trans (τ.app _)
  naturality h k f := by
    have s : Sq _ _ _ _ := ⟨σ.naturality h k f⟩
    exact ((s.map R').vert ⟨τ.naturality _ _ _⟩).w

variable {σ τ}
variable {X : ∀ i, (C i).Obj} {x : C'.Obj} {Y : ∀ j, (D j).Obj} {y : D'.Obj}
variable {Z : ∀ k, (E k).Obj} {z : E'.Obj}
variable {t : T.Link X x} {m : M.Link Y y} {b : B.Link Z z}
variable {l : ∀ j, (L j).Link (X (ρ j)) (Y j)} {r : R.Link x y}
variable {l' : ∀ k, (L' k).Link (Y (ρ' k)) (Z k)} {r' : R'.Link y z}

theorem Compat.vert (h : σ.Compat l r t m) (k : τ.Compat l' r' m b) :
    (σ.vert τ).Compat (fun i => (l' i).comp (l (ρ' i))) (r'.comp r) t b := by
  constructor
  change b.iso.hom ∘ₒ B.map (τ.adm (σ.adm t.adm)) b.adm
      (fun i => (l' i).iso.hom ∘ₒ (L' i).map (l (ρ' i)).iso.hom) ∘ₒ
      (τ.app _).hom ∘ₒ R'.map (σ.app _).hom =
    (r'.iso.hom ∘ₒ R'.map r.iso.hom) ∘ₒ R'.map (R.map t.iso.hom)
  rw [B.map_comp _ (τ.adm m.adm), Hom.assoc]
  have s : Sq _ _ _ _ := ⟨τ.naturality (σ.adm t.adm) m.adm (fun j => (l j).iso.hom)⟩
  rw [← s.w_assoc]
  rw [← R'.map_comp]
  rw [← Hom.assoc _ (τ.app _).hom, ← Hom.assoc b.iso.hom]
  rw [k.comm, Hom.assoc, ← R'.map_comp, h.comm, R'.map_comp, Hom.assoc]

theorem compat_vert_iff (h : σ.Compat l r t m) :
    (σ.vert τ).Compat (fun i => (l' i).comp (l (ρ' i))) (r'.comp r) t b ↔
      τ.Compat l' r' m b := by
  refine ⟨fun k => ?_, h.vert⟩
  rw [k.bottom_unique (h.vert (τ.compat_bottom l' r' m))]
  exact τ.compat_bottom ..

variable {p : ∀ k, ((L' k).comp (L (ρ' k))).Link (X (ρ (ρ' k))) (Z k)}
variable {q : (R'.comp R).Link x z}

theorem compat_vert_iff_factor (h : σ.Compat l r t m) :
    (σ.vert τ).Compat p q t b ↔
      τ.Compat (fun k => (p k).factor (l (ρ' k))) (q.factor r) m b := by
  rw [← compat_vert_iff h]
  simp only [AddFun.Link.factor_comp]

variable [∀ i, (C i).Tensor] [∀ j, (D j).Tensor] [∀ k, (E k).Tensor]
variable [C'.Tensor] [D'.Tensor] [E'.Tensor]
variable [∀ j, (L j).Monoidal] [∀ k, (L' k).Monoidal] [R.Monoidal] [R'.Monoidal]
variable [T.Monoidal] [M.Monoidal] [B.Monoidal]

theorem IsMonoidal.vert (h : σ.IsMonoidal) (k : τ.IsMonoidal) :
    (σ.vert τ).IsMonoidal where
  unit := h.unit.vert k.unit
  tens {X X' x x' _ _ _ _ p q t _ p' q' t' _} v v' := by
    have w := σ.compat_bottom (fun j => (L j).root _) (R.root _) t
    have w' := σ.compat_bottom (fun j => (L j).root _) (R.root _) t'
    have e := (h.tens w w').vert (k.tens ((compat_vert_iff_factor w).mp v)
      ((compat_vert_iff_factor w').mp v'))
    simp only [AddFun.Link.tens_comp, AddFun.Link.factor_comp] at e
    exact e

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
