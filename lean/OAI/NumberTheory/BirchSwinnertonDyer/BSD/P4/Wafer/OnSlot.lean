module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Damps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSh
public import OAI.NumberTheory.BirchSwinnertonDyer.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sound

/-!
Guard on larger slot damps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C I T : Type*} [Category* C] [Abelian C]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {a b c d : T} {p g : Cut T} {ps : List (Cut T)}

lemma damps_cohom {R : ChDiagram T C} (guard : IsGuard R (p :: ps) g)
    (x : a + p.val = b) (y : c + p.val = d) (pay : b + g.val ≤ d)
    (f : a ⟶ b) (f' : c ⟶ d) (u : a ⟶ c) (v : b ⟶ d) (i : ℤ) :
    let F := cohom (KSlot R ps) i
    Damps (F.map f) (F.map f') (F.map u) (F.map v) := by
  have xa : a = b - p.val := eq_sub_of_add_eq x
  have yc : c = d - p.val := eq_sub_of_add_eq y
  clear x y; subst a; subst c
  obtain ⟨h⟩ := HCuts.cons R p ps
  refine ⟨⟨_, _, (h.les b).exact₁' _ _ (sub_add_cancel ..), ?_⟩,
    _, _, (h.les d).exact₂ i, ?_⟩
  · rw [← (h.ladder u v).comm₃', guard.map_eq_zero pay, zero_comp]
  · rw [(h.π i).naturality, guard.map_eq_zero pay, comp_zero]

lemma damps_sections [Finite I] [LinearOrder I] {X : Sh I T C}
    (reg : QSlot.Regular X ps) (guard : IsGuard (RΓ X) (p :: ps) g)
    (x : a + p.val = b) (y : c + p.val = d) (pay : b + g.val ≤ d)
    (f : a ⟶ b) (f' : c ⟶ d) (u : a ⟶ c) (v : b ⟶ d) :
    let F := Γ (QSlot X ps)
    Damps (F.map f) (F.map f') (F.map u) (F.map v) :=
  (damps_cohom guard x y pay f f' u v 0).iso (reg.slot_rel.homologyIso 0 ≪≫ ΓzeroIso _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer
