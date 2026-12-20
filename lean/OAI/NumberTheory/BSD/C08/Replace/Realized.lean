module

public import OAI.NumberTheory.BSD.C08.Replace.Setting
public import OAI.NumberTheory.BSD.C08.Replace.Covers
public import OAI.NumberTheory.BSD.C08.Replace.Escape
public import OAI.NumberTheory.BSD.C08.Replace.MObj
public import OAI.NumberTheory.BSD.C08.Pose.Tensor
import OAI.NumberTheory.BSD.Cat.TensPiBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
open Obj

variable {I : Type*} {C : I → Stage} {D : Stage}
variable [∀ i, (C i).Tensor] [D.Tensor]
variable {P : Transport C D} [P.Monoidal]
variable {X Y Z : ∀ i, (C i).Obj} {x y z : D.Obj}
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

theorem rel_tensProd :
    (l.tens (m.prod n)).relIso ((l.tens m).prod (l.tens n))
      (fun i => tensProd (X i) (Y i) (Z i)) (tensProd x y z) :=
  (l.rel_id.tens (m.rel_fst n)).prod (l.rel_id.tens (m.rel_snd n))

theorem rel_prodTens :
    ((l.prod m).tens n).relIso ((l.tens n).prod (m.tens n))
      (fun i => prodTens (X i) (Y i) (Z i)) (prodTens x y z) :=
  ((l.rel_fst m).tens n.rel_id).prod ((l.rel_snd m).tens n.rel_id)

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link

open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD

variable {A A' : AC} [A.Tensor] [A'.Tensor]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {G : PhaseGroup}
variable {I : Type} {u : Ultrafilter I}

variable {R : Rot V G} {R' : Rot V' G} {S : AC.Strong A A'}
variable {T : AC.Transport u (fun _ => A) A'}
variable (K : ReSetting R R' S T)

open AC
variable (x : MObj R) (B : Box) (k : SlotKey G) (w : ℝ) (c : I → ℝ)
variable {C D X' Y : I → A.Bundle} {j y : A'.G.Obj}
variable (ℓ : ∀ i, x.bag B k (w + c i) ⊗ᵦ C i ≅ᵦ D i)
variable (P' : ∀ i, (C i).Pose (X' i)) (Q : ∀ i, (D i).Pose (Y i))
variable (l : T.G.Link (fun i => (X' i).fiber) j)
variable (m : T.G.Link (fun i => (Y i).fiber) y)
variable (e : S.G.obj (x.bag B k w).fiber ⊗ₒ j ≅ₒ y)

/-- Bag transport using the common escaping prime sequence. -/
def MObj.flight (u : Ultrafilter I) (i : I) :
    x.bag B k w ⊗ᵦ C i ⟶ᵦ D i :=
  (ℓ i).hom ∘ᵦ (x.masks.bagRad B k).leap (V.escaping u i) w (c i) ⊗ₕᵦ (C i).id

namespace ReSetting

def Realized : Prop :=
  Obj.Pose.Covers
    (fun i => ((Bundle.Pose.full (x.bag B k w)).tens (P' i)).fiber)
    (fun i => (Q i).fiber)
    (fun i => (x.flight B k w c ℓ u i).fiber)
    ((K.fiber _).tens l) m e

variable {K x B k w c ℓ P' Q l m e}

theorem Realized.covers (h : K.Realized x B k w c ℓ P' Q l m e) :
    Obj.Pose.Covers
      (fun i => ((Bundle.Pose.full (x.bag B k w)).tens (P' i)).fiber)
      (fun i => (Q i).fiber)
      (fun i => (x.flight B k w c ℓ u i).fiber)
      ((K.fiber _).tens l) m e := h

namespace Realized

variable (h : K.Realized x B k w c ℓ P' Q l m e)
include h

theorem unique {e'} (h' : K.Realized x B k w c ℓ P' Q l m e') : e = e' :=
  h.covers.unique h'.covers

variable {j' y' : A'.G.Obj}

theorem relink
    {l' : T.G.Link (fun i => (X' i).fiber) j'}
    {m' : T.G.Link (fun i => (Y i).fiber) y'}
    {e' : S.G.obj (x.bag B k w).fiber ⊗ₒ j' ≅ₒ y'}
    {a b} (r : l.relIso l' (fun _ => .refl _) a)
    (s : m.relIso m' (fun _ => .refl _) b)
    (eq : e'.hom ∘ₒ Obj.id _ ⊗ₕ a.hom = b.hom ∘ₒ e.hom) :
    K.Realized x B k w c ℓ P' Q l' m' e' :=
  h.covers.relink (((K.fiber _).rel_refl.tens r).congr (fun _ => Obj.Iso.refl_tens_refl ..))
    s (DFunLike.congr_fun eq)

theorem relink_right
    {m' : T.G.Link (fun i => (Y i).fiber) y'}
    {b} (s : m.relIso m' (fun _ => .refl _) b) :
    K.Realized x B k w c ℓ P' Q l m' (e.trans b) :=
  h.covers.relink (Stage.Transport.Link.rel_refl _) s (fun _ => rfl)

theorem refl_right :
    K.Realized x B k w c ℓ P' Q l (m.relink e.symm) (.refl _) :=
  h.covers.refl_right

theorem prod {C₂ D₂ X₂ Y₂ : I → A.Bundle}
    {ℓ₂ : ∀ i, x.bag B k (w + c i) ⊗ᵦ C₂ i ≅ᵦ D₂ i}
    {P₂ : ∀ i, (C₂ i).Pose (X₂ i)} {Q₂ : ∀ i, (D₂ i).Pose (Y₂ i)}
    {l₂ : T.G.Link (fun i => (X₂ i).fiber) j'}
    {m₂ : T.G.Link (fun i => (Y₂ i).fiber) y'}
    {e₂} (h₂ : K.Realized x B k w c ℓ₂ P₂ Q₂ l₂ m₂ e₂) :
    K.Realized x B k w c (fun i => (Bundle.tensProd _ _ _).trans ((ℓ i).prod (ℓ₂ i)))
      (fun i => (P' i).prod (P₂ i)) (fun i => (Q i).prod (Q₂ i))
      (l.prod l₂) (m.prod m₂) ((Obj.tensProd _ _ _).trans (e.prod e₂)) := by
  let F := (Bundle.Pose.full (x.bag B k w)).fiber
  refine (h.covers.prod h₂.covers).change (fun _ => Obj.tensProd _ _ _) (fun _ => .refl _)
    ((K.fiber _).rel_tensProd _ _) (m.prod m₂).rel_refl
    (fun i => (Obj.Pose.DescIso.tensProd F (P' i).fiber (P₂ i).fiber).coin_iff)
    (fun _ _ _ => Iff.rfl) ?_ (fun _ => rfl)
  intro i a
  let g := ((x.masks.bagRad B k).leap (V.escaping u i) w (c i)).fiber
  exact congrArg ((ℓ i).fiber.prod (ℓ₂ i).fiber)
    ((Obj.tensProd_sq g (C i).fiber.id (C₂ i).fiber.id).w_apply a).symm

end Realized

/-- Naturality in bags and widths (without extra ambient identifications). -/
theorem Realized.square
    {Q : ∀ i, (x.bag B k (w+c i) ⊗ᵦ C i).Pose (Y i)}
    {x' : MObj R} {B' k' w'} {Y' : I → A.Bundle} {y' : A'.G.Obj}
    {Q' : ∀ i, (x'.bag B' k' (w'+c i) ⊗ᵦ C i).Pose (Y' i)}
    {m' : T.G.Link (fun i => (Y' i).fiber) y'} {e'}
    (h : K.Realized x B k w c (fun _ => .refl _) P' Q l m e)
    (h' : K.Realized x' B' k' w' c (fun _ => .refl _) P' Q' l m' e')
    (f : x.bag B k w ⟶ᵦ x'.bag B' k' w')
    (g : ∀ i, x.bag B k (w+c i) ⟶ᵦ x'.bag B' k' (w'+c i))
    (sq : ∀ i p, g i ∘ᵦ (x.masks.bagRad B k).leap p w (c i) =
      (x'.masks.bagRad B' k').leap p w' (c i) ∘ᵦ f)
    {r : ∀ i, Y i ⟶ᵦ Y' i} {b : y ⟶ₒ y'}
    (d : ∀ i, (Q i).Desc (Q' i) (g i ⊗ₕᵦ (C i).id) (r i))
    (rel : m.relHom m' (fun i => (r i).fiber) b) :
    b ∘ₒ e.hom = e'.hom ∘ₒ S.G.map f.fiber ⊗ₕ j.id := by
  refine h.covers.natural h'.covers (fun i => (f ⊗ₕᵦ (C i).id).fiber)
    (fun i => (g i ⊗ₕᵦ (C i).id).fiber) ((K.rel_map f.fiber).tens l.rel_id)
    rel (fun i => ?_) (fun i => (d i).fiber) (fun i => ?_)
  · exact ((Bundle.Pose.Desc.full f).tens (.id (P' i))).fiber
  · let p := V.escaping u i
    have e : g i ⊗ₕᵦ (C i).id ∘ᵦ (x.masks.bagRad B k).leap p w (c i) ⊗ₕᵦ (C i).id =
        (x'.masks.bagRad B' k').leap p w' (c i) ⊗ₕᵦ (C i).id ∘ᵦ f ⊗ₕᵦ (C i).id := by
      rw [← Bundle.Hom.tens_comp, ← Bundle.Hom.tens_comp, sq]
    exact congrArg Bundle.Hom.fiber e

theorem Realized.proj
    {Z : I → A.Bundle} {z : A'.G.Obj}
    {Q₀ : ∀ i, (x.bag B .full (w+c i) ⊗ᵦ C i).Pose (Z i)}
    {n : T.G.Link (fun i => (Z i).fiber) z} {e₀}
    {Q : ∀ i, (x.bag B k (w+c i) ⊗ᵦ C i).Pose (Y i)}
    (h : K.Realized x B k w c (fun _ => .refl _) P' Q l m e)
    (h₀ : K.Realized x B .full w c (fun _ => .refl _) P' Q₀ l n e₀)
    (hk : x.masks.BagLaw V B k)
    {f : ∀ i, Z i ⟶ᵦ Y i} {b : z ⟶ₒ y}
    (d : ∀ i, (Q₀ i).Desc (Q i) (x.masks.bagProj B k (w+c i) ⊗ₕᵦ (C i).id) (f i))
    (rel : n.relHom m (fun i => (f i).fiber) b) :
    b ∘ₒ e₀.hom = e.hom ∘ₒ S.G.map (x.masks.bagProj B k w).fiber ⊗ₕ j.id := by
  refine h₀.square h _ _ (fun i p => ?_) d rel
  unfold BDiag.leap
  split
  · exact hk.bagProj_rad ..
  · simp

end ReSetting
end OAI.NumberTheory.BSD
