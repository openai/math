module

import Mathlib.Tactic.Abel

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Push
public import OAI.NumberTheory.Langlands.BlochKato.TP.Flip

/-!
# Feed and read residue samples through a second cut
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC

variable {R : Type} [Ring R]

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {K L M : Set D} {d f r a b : D}

theorem Waive.high (w : F.Waive K r) (de : d ≤ f) (fd : f ≤ d+r) (i) :
    Bijective ((F.up K de).H i) :=
  (F.up K de).quasi_of_bijective (w.bij_of de fd) i

namespace Bounce

variable (h : F.Bounce K L d (d+a) f) (p : F.Div K L M a b) (w : F.Waive M r)

omit [IsOrderedAddMonoid D] in
theorem pre (d b r : D) : d-r+b+r ≤ d+b := by rw [add_right_comm, sub_add_cancel]

theorem inc (d b : D) (w : F.Waive M r) : d-r+b ≤ d+b :=
  add_le_add_left (sub_le_self d w.nonneg) _

def launch (h : F.Bounce K L d (d+a) f) (p : F.Div K L M a b) (w : F.Waive M r) :
    F.W f →ₗ[R] (F.slot M (d-r+b)).H 0 :=
  (LinearEquiv.ofBijective _ (w.high (inc d b w) (by rw [add_right_comm, sub_add_cancel]) 0)).symm.toLinearMap
    ∘ₗ (p.push d).H 0 ∘ₗ h.pol.toLinearMap

theorem up_launch (x) :
    (F.up M (inc d b w)).H 0 (h.launch p w x) = (p.push d).H 0 (h.pol x) :=
  (LinearEquiv.ofBijective _ (w.high (inc d b w) (by rw [add_right_comm, sub_add_cancel]) 0)).apply_symm_apply _

theorem pop_launch
    (g : F.Op F M r) (v : F.Op F L 0)
    (ext : F.Op F (insert (b+b) K) r)
    (m : ext.restrict p.doubleM = g) (l : v.pay w.nonneg = ext.restrict p.doubleL)
    (x) :
    F.delta K M d (d+b) 0 1 ((g.map (pre d b r)).H 0 (h.launch p w x)) =
      h.jump (F.selfRead v f x) := by
  rw [← h.delta_pol, pol_op, ← p.delta_push (by rfl)]
  congr 1
  apply (w.high (le_add_of_nonneg_right w.nonneg) le_rfl _).1
  rw [← square_H (g.map_up (inc d b w) _ _ le_rfl), h.up_launch]
  have d1 : d+a+(b-a) ≤ d+b := le_of_eq (by abel)
  have d2 : d+a+r+(b-a) ≤ d+b+r := le_of_eq (by abel)
  unfold Div.push
  rw [← square_H (p.up d1 d2 (le_add_of_nonneg_right w.nonneg) _), ← m,
    ← square_H (p.op p ext d1 d2 le_rfl le_rfl), ← l, Op.pay_map]
  rw [Op.diag, ← LinearMap.comp_apply ((F.up L _).H 0), ← Hom.comp_H, Op.post]

end Bounce

namespace Covers

variable (c : F.Covers M L) (w : F.Waive L r) (h : Bijective (F.castH L d))

def scan (c : F.Covers M L) (w : F.Waive L r) (h : Bijective (F.castH L d)) :
    (F.slot M (d+r)).H 0 →ₗ[R] F.W d :=
  (LinearEquiv.ofBijective _ h).symm.toLinearMap ∘ₗ
    (LinearEquiv.ofBijective _ (w.high (le_add_of_nonneg_right w.nonneg) le_rfl 0)).symm.toLinearMap
    ∘ₗ (c.map (d+r)).H 0

theorem scan_op (g : F.Op F M r) (v : F.Op F L 0)
    (eq : v.pay w.nonneg = g.restrict c) (x) :
    c.scan w h ((g.map le_rfl).H 0 (F.castH M d x)) =
      F.selfRead v d x := by
  have xeq : (c.map d).H 0 (F.castH M d x) = F.castH L d x := rfl
  let e := LinearEquiv.ofBijective _
    (w.high (le_add_of_nonneg_right w.nonneg : d ≤ d+r) le_rfl 0)
  change (LinearEquiv.ofBijective _ h).symm (e.symm ((c.map _).H 0 _)) = _
  rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_eq]
  change _ = (F.up L _).H 0 (F.castH L d _)
  rw [castH_selfRead h, ← square_H (g.restrict_map_apply c c le_rfl), xeq, ← eq, Op.pay_map,
    Op.diag, ← LinearMap.comp_apply ((F.up L _).H 0), ← Hom.comp_H, Op.post]

end Covers

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
