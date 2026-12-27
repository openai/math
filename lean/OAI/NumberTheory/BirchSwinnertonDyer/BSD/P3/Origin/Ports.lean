module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin.Micro

/-!
# Twists and slots used in testing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Track QSlot Refinement Common.Hodge
open scoped Cut RootOrder

variable {p : Nat.Primes}

attribute [local irreducible] QSlot

section General
variable {I : Type} [Finite I] {C : Type*} [Category* C] [Abelian C]
    {W : Type*} [AddCommGroup W] [Preorder W] [IsOrderedAddMonoid W]
    (X : Sh I W C)

abbrev gπ (ps : List (Cut W)) (d : W) : G X d ⟶ G (QSlot X ps) d :=
  (Γmap (π X ps)).app d

abbrev go {ps qs : List (Cut W)} (k : Restr X ps qs) (d : W) :
    G (QSlot X ps) d ⟶ G (QSlot X qs) d :=
  (Γmap (res X ps qs k)).app d

abbrev goSub {ps qs : List (Cut W)} (k : ps ⊆ qs) (d : W) :=
  go X (killed_of_subset X k) d

variable {ps qs os : List (Cut W)}

theorem go_π (k : Restr X ps qs) (d : W) :
    gπ X ps d ≫ go X k d = gπ X qs d :=
  NatTrans.congr_app ((Γmap_comp ..).symm.trans (congrArg Γmap (π_res X ps qs k))) d

theorem go_op (k : Restr X ps qs) (d : W) (l : Live X os ps) (a : TowerEnd X os) :
    sh d (TowerEnd.slot ps l a) ≫ go X k d =
      go X k d ≫ sh d (TowerEnd.slot qs (l.res k) a) :=
  NatTrans.congr_app ((Γmap_comp ..).symm.trans
    ((congrArg Γmap (a.res_slot _ _ l k).symm).trans (Γmap_comp ..))) d

end General


structure Room (b : ℝ) (U : Plain Unit) : Prop where
  nn : 0 ≤ b
  wide : b + b < U.width ()


private theorem unit_null {P : Type} [AddCommGroup P]
    (D : Twist Unit P Seam) : D.Null := by
  rintro ⟨⟩ ⟨⟩
  simp

theorem width_zoom (p : Nat.Primes) (U : Plain Unit) :
    (zoom p U).width = U.width :=
  congrArg Prod.fst (shape_zoom (p := p) U)

theorem width_W₀ (p : Nat.Primes) {b : ℝ} (h : 0 ≤ b) :
    (W₀ p b).val.width () = b := by
  rw [W₀,wet_window, coe_unaryCut,Twist.width_unary, _root_.ite_eq_left rfl,mass_wet _ h]

theorem width_W₁ (p : Nat.Primes) {b : ℝ} (h : 0 ≤ b) :
    (W₁ p b).val.width () = b := by
  rw [← zoom_W,zoomCut_val,width_zoom,width_W₀ _ h]

variable {b : ℝ} {U : Plain Unit}
namespace Room
variable (h : Room b U)
include h

theorem one : b < U.width () := (le_add_of_nonneg_right h.nn).trans_lt h.wide

theorem green : U.Green :=
  ⟨unit_null _, fun _ => h.nn.trans h.one.le⟩

theorem zoom_green (p) : (zoom p U).Green :=
  ⟨unit_null _, by rw [width_zoom]; exact h.green.nn⟩

theorem spare {q : Cut (Fine p Unit)} (k : q ≤ W₁ p b) :
    (zoom p U - q.val).Green := by
  refine ⟨unit_null _, fun () => ?_⟩
  rw [Twist.width_sub,width_zoom,Pi.zero_apply,Pi.sub_apply,sub_nonneg]
  refine (Twist.width_mono (show q.val ≤ _ from k) ()).trans ?_
  rw [width_W₁ p h.nn]
  exact h.one.le

end Room

variable {R : Realization} [R.World] {z : ℝ} (M : Refinement R z p p)
  (n : ℕ) (B : AxBlock (Axis z) Unit)
local notation "Y" => refined M n B

theorem gπ_ses (h : Room b U) {q} (k : q ≤ W₁ p b) :
    IsSES (inc (Γ Y) q (zoom p U)) (gπ Y [q] (zoom p U)) := by
  have hf := (M.fplus n).frame B
  exact ((hf.reg ((M.fplus n).isSheaf B) q).ses_sections
    (hf.toInertia.concentrated (h.spare k).wide))

abbrev live₁ (b : ℝ) : Live Y [window p () 1] [W₁ p b] := window_live Y _ _ _

def LiftOp (a : TowerEnd Y [window p () 1]) (b : ℝ) {D : Fine p Unit}
    (g : G Y D ⟶ G Y D) : Prop :=
  g ≫ gπ Y [W₁ p b] D =
    gπ Y [W₁ p b] D ≫ sh D (TowerEnd.slot _ (live₁ M n B b) a)

theorem lifts (a : TowerEnd Y [window p () 1]) (h : Room b U) :
    ∃ g : G Y (zoom p U) ⟶ G Y (zoom p U), LiftOp M n B a b g := by
  have : Projective (G Y (zoom p U)) := Obj.projective (fine_repr n M B (h.zoom_green p).wide)
  have := (gπ_ses M n B h le_rfl).epi
  exact Projective.factors _ _


theorem quieter {a : TowerEnd Y [window p () 1]}
    {g : G Y (zoom p U) ⟶ G Y (zoom p U)}
    (h : Room b U) (hg : LiftOp M n B a b g)
    {q} (k : q ≤ W₁ p b) {l : Live Y [window p () 1] [q]}
    (fact : ∃ s, s ≫ inc (Γ Y) q (zoom p U) = g) :
    sh (zoom p U) (TowerEnd.slot [q] l a) = 0 := by
  have hs := gπ_ses M n B h k
  have := hs.epi
  obtain ⟨s,rfl⟩ := fact
  rw [← cancel_epi (gπ Y [q] (zoom p U)), comp_zero,
      ← go_π Y (shrinkOK Y k), Category.assoc, ← go_op _ _ _ (live₁ M n B b),
      ← Category.assoc, ← hg, Category.assoc _ (gπ _ _ _), go_π, Category.assoc,
      hs.zero, comp_zero]

local notation "P" => peer M n B
local notation "Q" => poolTest R p n B.booth
local notation "QF" => panel M n B SeatMode.absolute
local notation "V" => film R p p n B.booth
local notation "S" => M.agreeTxn n B

def eye (U : Plain Unit) :
    (P).obj (G Y (zoom p U)) ⟶ (V).obj (hang R.ref U) :=
  (P).map ((S).app U).inv ≫ curtain M n B U

theorem eye_iso (u : U.Green) : IsIso (eye M n B U) := by
  have := curtain_iso M n B u
  unfold eye
  infer_instance

abbrev Matches (g : G Y (zoom p U) ⟶ G Y (zoom p U))
    (s : (V).obj (hang R.ref U) ⟶ (V).obj (hang R.ref U)) : Prop :=
  (P).map g ≫ eye M n B U = eye M n B U ≫ s

theorem transmits (u : U.Green) (g : G Y (zoom p U) ⟶ G Y (zoom p U)) :
    ∃ s, Matches M n B g s := by
  have := eye_iso M n B u
  exact ⟨inv (eye M n B U) ≫ _,(IsIso.hom_inv_id_assoc ..).symm⟩


theorem via_eye {q : Cut (Fine p Unit)} :
    imageSubobject ((Q).map ((P).map (inc (Γ Y) q (zoom p U)) ≫ eye M n B U)) =
      ((QF).K (hang R.ref U) q).fmap Tray.fold := by
  have l := sub_le_self (zoom p U) q.property
  have gap : gap l = q := Subtype.ext (sub_sub_cancel ..)
  have h := aperture_image M n B l
  rw [gap] at h
  rw [eye, ← Category.assoc, ← Functor.map_comp]
  exact h

private theorem lower {C A : Type*} [Category* C] [Category* A] [Abelian A]
    (L : C ⥤ A) {x y a : C} {e : y ⟶ a}
    {i : x ⟶ y} {g : y ⟶ y} {s : a ⟶ a}
    (iso : IsIso e) (eq : g ≫ e = e ≫ s)
    (h : imageSubobject (L.map s) ≤ imageSubobject (L.map (i ≫ e))) :
    imageSubobject (L.map g) ≤ imageSubobject (L.map i) := by
  rw [← Subobject.push_le_push_iff (L.map e), ← Subobject.image_comp,
    ← L.map_comp, eq, L.map_comp, ← Subobject.image_comp (L.map i), ← L.map_comp i]
  exact (imageSubobject_comp_le ..).trans h

theorem quiet {a : TowerEnd Y [window p () 1]}
    {g : G Y (zoom p U) ⟶ G Y (zoom p U)}
    (h : Room b U) (hg : LiftOp M n B a b g) {s} (m : Matches M n B g s)
    {q} (k : q ≤ W₁ p b) {l : Live Y [window p () 1] [q]}
    (small : imageSubobject ((Q).map s) ≤ ((QF).K (hang R.ref U) q).fmap Tray.fold) :
    sh (zoom p U) (TowerEnd.slot [q] l a) = 0 := by
  rw [← via_eye M n B] at small
  have le := lower _ (eye_iso M n B h.green) m small
  have v := fine_repr n M B (h.zoom_green p).wide
  refine quieter M n B h hg k (via_split _ _ (scan M n B) ?_ (scan_injective M n B v v) le)
  exact split_inc M n B _ (h.spare k).wide (h.zoom_green p).wide

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin
