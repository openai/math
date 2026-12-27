module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin.Stereo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SingleChart

/-! # Pinning both axes makes sections local on a single chart -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Track QSlot Refinement Common.Hodge
open scoped Cut RootOrder

variable {p : Nat.Primes}


section
variable {I : Type} [Finite I]
    {C : Type*} [Category* C] [Abelian C]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {X : Sh I T C}

def Pass {x y z : C} (f : x ⟶ y) (g : y ⟶ z) : Prop :=
  ∀ {a : C} [Projective a] (s : a ⟶ y), s ≫ g = 0 → ∃ t, t ≫ f = s

theorem pass_exact {x y z : C} {f : x ⟶ y} {g : y ⟶ z} (h : ExactPair f g) : Pass f g :=
  fun s k => ⟨_, h.exact.liftFromProjective_comp s k⟩

theorem pass_sections {x y z : Chart I ⥤ C} {f : x ⟶ y} {g : y ⟶ z}
    (h : ExactPair f g)
    (c) (hx : IsIso (limit.π x c)) (hy : IsIso (limit.π y c)) :
    Pass (limMap f) (limMap g) := by
  intro a _ s k
  obtain ⟨t,ht⟩ := pass_exact (h.app c) (s ≫ limit.π y c) (by
    rw [Category.assoc, ← limMap_π, ← Category.assoc, k, zero_comp])
  refine ⟨t ≫ inv (limit.π x c), ?_⟩
  rw [← cancel_mono (limit.π y c), Category.assoc, limMap_π, Category.assoc,
    IsIso.inv_hom_id_assoc, ht]

theorem Pass.of_post {x y z z' : C} {f : x ⟶ y} {g : y ⟶ z} {g' : y ⟶ z'}
    (h : Pass f g') (k : z ⟶ z') (w : g ≫ k = g') : Pass f g :=
  fun s e => h s (by rw [← w, ← Category.assoc, e, zero_comp])

variable (X) {ps qs : List (Cut T)}

omit [Finite I] in
theorem pass_restrict {q} (a : Restr X ps qs) (b : Restr X qs (q::ps)) :
    res X ps qs a ≫ res X qs (q::ps) b = π (QSlot X ps) [q] := by
  rw [← cancel_epi (π X ps), ← Category.assoc, π_res, π_res, π_cons,π_cons]
  exact congrArg (_ ≫ ·) (Category.id_comp _).symm

theorem pass_go {q} (a : Restr X ps qs) (b : Restr X qs (q::ps))
    (c) (hw : ∀ d, IsIso (Γπ (QSlot X ps) d c)) (d) :
    Pass (inc (Γ (QSlot X ps)) q d) (go X a d) := by
  refine Pass.of_post (pass_sections (exact_π_app (QSlot X ps) q d) c (hw _) (hw _)) (go X b d) ?_
  exact NatTrans.congr_app ((Γmap_comp ..).symm.trans
    (congrArg Γmap (pass_restrict X a b))) d

omit [Finite I] [Abelian C] in
private theorem two (x y : Cut T) (h : ∀ d, IsIso (inc X x d)) (k : ∀ d, IsIso (inc X y d))
    {d e} (i : d ⟶ e) (eq : d + (x.val + y.val) = e) :
    IsIso (X.map i) := by
  have : d = e - y.val - x.val := by rw [← eq]; abel
  subst d
  rw [show X.map i = inc X x _ ≫ inc X y e from
    ((X.map_comp _ _).symm.trans (congrArg _ (Subsingleton.elim _ _))).symm]
  infer_instance

end

local notation "J" => Option Unit
local notation "r" => Atlas.rays J Seam (atlas Pole)

private def infinity : Chart J :=
  ⟨fun _ => ⟨{false}, by simp⟩⟩

private theorem charges (w : Cut ℝ) :
    (r).bump infinity w.val =
      (unaryCut none (dry w.val)).val + (unaryCut (some ()) (dry w.val)).val := by
  have e (j : J) : (infinity j).toFinset = {false} := by
    ext b
    simp [infinity]
  rw [RayData.bump_eq]
  simp only [Fintype.sum_option,e,Finset.sum_singleton,Fintype.sum_unique]
  have wd : (dry w.val).val = w.val • Pole.atBase (.infinite default) := congrArg
    (· • Pole.atBase (.infinite default)) (max_eq_left w.property)
  rw [coe_unaryCut, coe_unaryCut,wd]
  rfl

variable (R : Realization) [R.World] (p : Nat.Primes) (n : ℕ)
    (B : AxBlock ℝ J) (b : ℝ)
local notation "W" => R.framem (p.val^n)
local notation "X" => wall R p n B

attribute [local irreducible] QSlot

theorem box_regular : Regular X (Box R p b) := by
  rw [Box,W₂, seat_wet, wet_window]
  exact ((W).frame B).regular_contact ((W).isSheaf B) (.unary (by simp) _ _)

private theorem clear_chart (D) : IsIso (Γπ (chamber R p n B b) D infinity) := by
  have hs := (W).isSheaf B
  have k (w : ℝ) (i : J) : ∀ d, IsIso (inc (chamber R p n B b) (unaryCut i (dry w)) d) := by
    obtain ⟨a,ha⟩ : ∃ a, unaryCut i (wet p a) ∈ Box R p b := by
      rw [Box,W₂,seat_wet,wet_window]
      cases i with
      | none => exact ⟨R.b,by simp⟩
      | some j => exact ⟨b,List.mem_cons_self⟩
    exact (box_regular R p n B b).iso_of_mem hs ha
      (@((W).frame B).cr i _ _ ((local_wet p a).apart (away_dry p w)))
  refine chart_all (hs.qslot _) D infinity fun w =>
    two _ _ _ (k w.val none) (k w.val (some ())) _ ?_
  change _ = D + (r).bump infinity w.val
  rw [charges]

abbrev edge (E : Cut Seam) : Cut (Root Unit) :=
  seamCut (some ()) none E

theorem pass_box (E : Cut Seam) (D) :
    Pass (inc (Γ (chamber R p n B b)) (edge E) D)
      (go X (finish R p n B b E) D) :=
  pass_go X _ (killed_of_subset _ (by simp [Third,Box,triple,W₂,edge]))
    infinity (clear_chart R p n B b) D

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin
