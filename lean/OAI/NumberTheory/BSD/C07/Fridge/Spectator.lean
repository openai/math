module

public import OAI.NumberTheory.BSD.C03.TensorMaps
public import OAI.NumberTheory.BSD.Cat.Nary
import OAI.NumberTheory.BSD.Cat.NaryLink

/-!
# Spectators for finite fridges

On freezing trial axes at fixed widths and tensoring in the corresponding
auxiliary fuels, the frozen system is amplified by the spectator. This
is a fixed normalization bundle tensored with fuels indexed by frozen
axes.

When thawing one trial, peel the corresponding fuel to the right.
The square of peelings commutes up to exchange of fuels.

We use coherence for n-ary tensor products with distinct tags (isolated
as a hypothesis).
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.C07

open ShaFiniteness Stage Cat AC

variable {A : AC} [A.Tensor] {α : Type}

@[expose] def spectator (N : A.Bundle) (F : α → A.Bundle) (I : Finset α) : A.Bundle :=
  N ⊗ᵦ Bundle.tensor (fun i : I => F i)

namespace Spectator

/-- The admissible spectator transitions: `I = J ⊔ {i}` disjoint. -/
@[expose] def Step (I J : Finset α) (i : α) : Prop :=
  I.val = J.val + {i}

theorem step_erase [DecidableEq α] {I : Finset α} {i} (h : i ∈ I) :
    Step I (I.erase i) i := by
  unfold Step
  rw [add_comm]
  exact (Multiset.cons_erase (show i ∈ I.val from h)).symm

/-- General coherence input. -/
@[expose] def Coherence : Prop :=
  ∀ (C : Stage) [C.Tensor] (β : Type) (V : β → C.Obj) (t u : Form β),
    t.bag.Nodup →
    ∀ (p q : Form.Path t u), Obj.realizePath V p = Obj.realizePath V q

/- The label 'none' is reserved for a carried-along bundle Z. -/
private abbrev Tag (α : Type) := Option (Option α)
private def tag (i : α) : Tag α := some (some i)

private def sp (I : Finset α) : Form (Tag α) :=
  .tens (.var (some none)) (.tensor (fun i : I => .var (tag i)))

private theorem bag_sp (I : Finset α) :
    (sp I).bag = {some none} + I.val.map tag := by
  simp only [sp, Form.bag_tens, Form.bag_var, Form.bag_tensor]
  congr 1
  rw [← Finset.attach_eq_univ, Finset.sum_attach I (fun i => ({tag i} : Multiset _))]
  induction I using Finset.cons_induction with
  | empty => simp
  | cons i I h ih => simp [ih]

private abbrev plus (I : Finset α) := Form.tens (.var none) (sp I)

private theorem plus_nodup (I : Finset α) : (plus I).bag.Nodup := by
  rw [plus, Form.bag_tens, Form.bag_var, bag_sp]
  have : (I.val.map tag).Nodup := I.nodup.map (by simp [Function.Injective, tag])
  simpa [Multiset.singleton_add, tag] using this

variable {I J : Finset α} {i : α}

private def pp (h : Step I J i) : Form.Path (sp I) (.tens (sp J) (.var (tag i))) :=
  Form.path _ _ (by rw [Form.bag_tens, Form.bag_var, bag_sp, bag_sp, h]; simp)

private def ep (h : Step I J i) : Form.Path (plus I) (.tens (plus J) (.var (tag i))) :=
  .trans (.tens (.refl _) (pp h)) (.symm (.assoc ..))

variable (N : A.Bundle) (F : α → A.Bundle)

private def val (Z : A.Bundle) : Tag α → A.C.Obj
  | none => Z.obj
  | some none => N.obj
  | some (some k) => (F k).obj

/-- Peel one frozen factor. -/
def peel (h : Step I J i) :
    spectator N F I ≅ᵦ spectator N F J ⊗ᵦ F i :=
  Bundle.ofIso _ _ (Obj.realizePath (val N F N) (pp h))

/-- Edge map on a bundle. -/
@[expose] def edge (Z : A.Bundle) (h : Step I J i) :
    Z ⊗ᵦ spectator N F I ≅ᵦ (Z ⊗ᵦ spectator N F J) ⊗ᵦ F i :=
  ((Bundle.Iso.refl Z).tens (peel N F h)).trans (Bundle.assoc _ _ _).symm

open Obj
variable (Z : A.Bundle)

/-- The peeling isomorphism does not depend on the dummy tag. -/
private theorem peel_obj (h : Step I J i) :
    (peel N F h).obj = realizePath (val N F Z) (pp h) := by
  let f : ∀ k, val N F N k ⟶ₒ val N F Z k
    | none => 0
    | some none => N.obj.id
    | some (some k) => (F k).obj.id
  have e := (realizePath_sq (pp h) f).w
  have hsp (I) : Hom.realize f (sp I) = (spectator N F I).obj.id := by
    change N.obj.id ⊗ₕ Hom.tensor (fun i : I => (F i).obj.id) = _
    rw [tensor_id, id_tens_id]
    rfl
  have ht : Hom.realize f (.tens (sp J) (.var (tag i))) =
      (spectator N F J ⊗ᵦ F i).obj.id := by
    change Hom.realize f (sp J) ⊗ₕ (F i).obj.id = _
    rw [hsp]
    exact id_tens_id (spectator N F J).obj (F i).obj
  rw [hsp, ht] at e
  ext x
  exact DFunLike.congr_fun e.symm x

private theorem rp_trans {s t u : Form (Tag α)} (p : s.Path t) (q : t.Path u) :
    realizePath (val N F Z) (p.trans q) =
      (realizePath (val N F Z) p).trans (realizePath (val N F Z) q) := rfl

private theorem rp_tens {s t u v : Form (Tag α)} (p : s.Path t) (q : u.Path v) :
    realizePath (val N F Z) (p.tens q) =
      (realizePath (val N F Z) p).tens (realizePath (val N F Z) q) := rfl

private theorem edge_obj (h : Step I J i) :
    (edge N F Z h).obj = realizePath (val N F Z) (ep h) := by
  rw [edge, Bundle.Iso.trans_obj, Bundle.Iso.tens_obj, peel_obj N F Z]
  unfold ep
  rw [rp_trans, rp_tens, realizePath_symm]
  rfl

variable {K L : Finset α} {j : α}

private def chain (h : Step I J i) (k : Step J L j) :
    Form.Path (plus I) (.tens (plus L) (.tens (.var (tag j)) (.var (tag i)))) :=
  ((ep h).trans ((ep k).tens (.refl _))).trans (.assoc ..)

@[expose] def two (h : Step I J i) (k : Step J L j) :
    Z ⊗ᵦ spectator N F I ≅ᵦ (Z ⊗ᵦ spectator N F L) ⊗ᵦ F j ⊗ᵦ F i :=
  ((edge N F Z h).trans ((edge N F Z k).tens (.refl _))).trans (Bundle.assoc ..)

private theorem two_obj (h : Step I J i) (k : Step J L j) :
    (two N F Z h k).obj = realizePath (val N F Z) (chain h k) := by
  unfold two chain
  rw [Bundle.Iso.trans_obj, Bundle.Iso.trans_obj, Bundle.Iso.tens_obj, edge_obj, edge_obj]
  rw [rp_trans, rp_trans, rp_tens]
  rfl

theorem exchange (coh : Coherence)
    (h : Step I J i) (k : Step J L j)
    (f : Step I K j) (g : Step K L i) :
    two N F Z h k =
      (two N F Z f g).trans ((Bundle.Iso.refl _).tens (Bundle.braid ..)) := by
  apply Bundle.Iso.ext
  rw [Bundle.Iso.trans_obj, two_obj, two_obj]
  rw [coh A.C _ (val N F Z) _ _ (plus_nodup I) (chain h k)
      ((chain f g).trans (.tens (.refl _) (.braid ..))),
    rp_trans, rp_tens]
  rfl

end Spectator
end OAI.NumberTheory.BSD.C07
