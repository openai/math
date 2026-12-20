module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Defs
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Box
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Grid
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ops
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product

/-!
# Amplifying two factors

Grille widening and PP box products under two-factor
amplification, for the passive constraints.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR

namespace Sheet

variable {C : Sheet} [C.Tensor] {X Y X' Y' : C.Ob} {a b : C.Cut}
  (u : Fat X X') (v : Fat Y Y')

attribute [local wt] Fat.src Fat.tgt Fat.f_iso

namespace Fat

def twin : Fat (X * Y) (X' * Y') where
  W := u.W * v.W
  f := u.f * v.f ⊚ interchange X Y u.W v.W
  f_on := by wt
  f_iso := by wt

theorem twin_W : (u.twin v).W = u.W * v.W := rfl

theorem twin_f : (u.twin v).f = u.f * v.f ⊚ interchange X Y u.W v.W := rfl

variable [C.Rectangle]

def pad (a : C.Cut) := u.f.map (a * u.W.full)

theorem pad_full : u.pad X.full = X'.full := by
  rw [pad, ← Ob.full_mul, map_full u.src, u.f_iso.epi, u.tgt]

theorem pad_bound (a : C.Cut) : u.pad a ≤ X'.full := by unfold pad; wt

theorem pad_sup (a b : C.Cut) : u.pad (a ⊔ b) = u.pad a ⊔ u.pad b := by
  rw [pad, Cut.sup_mul_cut, Arr.map_sup]; rfl

theorem pad_mono : Monotone u.pad := fun a b h =>
  sup_eq_right.mp (by rw [← pad_sup, sup_eq_right.mpr h])

theorem pad_inf [C.FlatRects] (ha : a ≤ X.full) (hb : b ≤ X.full) :
    u.pad (a ⊓ b) = u.pad a ⊓ u.pad b := by
  rw [pad, FlatRects.inf_mul ha hb le_rfl, u.f_iso.mono.map_inf]; rfl

theorem pad_twin_mul (ha : a ≤ X.full) (hb : b ≤ Y.full) :
    (u.twin v).pad (a*b) = u.pad a * v.pad b := by
  rwₒ [pad, twin_f, map_comp, twin_W, Ob.full_mul, map_interchange, map_mul_cut, pad, pad]

theorem len_pad [C.Length] [C.ProductLength] (ha : a ≤ X.full) :
    len (u.pad a) = len a * u.W.rk := by
  rwₒ [pad, u.f_iso.mono.len_map, Cut.len_mul ha le_rfl, Ob.len_full]

end Fat

namespace Ob
variable [C.Rectangle]

theorem Grid.bound (h : X.Grid Y a) : a ≤ (X*Y).full := by
  induction h with
  | cross => wt
  | inf _ _ ha _ => exact inf_le_of_left_le ha

theorem Grid.twin [C.FlatRects] (h : X.Grid Y a) :
    X'.Grid Y' ((u.twin v).pad a) := by
  induction h with
  | cross ha hb =>
    rw [Fat.pad_sup, Fat.pad_twin_mul _ _ ha le_rfl, Fat.pad_twin_mul _ _ le_rfl hb,
      Fat.pad_full, Fat.pad_full]
    exact .cross (u.pad_bound _) (v.pad_bound _)
  | inf ha hb ga gb =>
    rw [Fat.pad_inf _ ha.bound hb.bound]
    exact .inf ga gb

variable [C.Length]

theorem Grille.bound (h : X.Grille Y a) : a ≤ (X*Y).full := by rw [full_mul]; exact h.le

theorem Grille.all (X Y : C.Ob) : X.Grille Y (X*Y).full := by
  rw [full_mul]
  have g : X.Grid Y (X.full * Y.full) := by
    simpa only [sup_idem] using Grid.cross (X := X) (Y := Y) le_rfl le_rfl
  exact ⟨le_rfl, fun _ h => ⟨_,g,le_rfl,lt_add_of_pos_right _ h⟩⟩

theorem Grille.meet (ha : X.Grille Y a) (hb : X.Grille Y b) :
    X.Grille Y (a ⊓ b) := by
  refine ⟨inf_le_of_left_le ha.le, fun ε he => ?_⟩
  obtain ⟨A,hA,la,ta⟩ := ha.approx _ (half_pos he)
  obtain ⟨B,hB,lb,tb⟩ := hb.approx _ (half_pos he)
  refine ⟨_, hA.inf hB, inf_le_inf la lb, ?_⟩
  have h := d1_inf_le a b A B
  rw [d1_of_le (inf_le_inf la lb), d1_of_le la, d1_of_le lb] at h
  linarith

theorem Grille.twin [C.ProductLength] [C.FlatRects] (h : X.Grille Y a) :
    X'.Grille Y' ((u.twin v).pad a) := by
  constructor
  · rw [← full_mul]
    exact Fat.pad_bound ..
  intro ε he
  let r := (u.twin v).W.rk
  have hr : 0 ≤ r := Ob.rk_nonneg _
  have hp : 0 < r+1 := by positivity
  have hδ : 0 < ε/(r+1) := by positivity
  obtain ⟨A,hA,la,ta⟩ := h.approx _ hδ
  refine ⟨_, hA.twin u v, (u.twin v).pad_mono la, ?_⟩
  rw [Fat.len_pad _ hA.bound, Fat.len_pad _ h.bound]
  change len A * r < len a * r + ε
  have le := mul_le_mul_of_nonneg_right ta.le hr
  linarith [div_mul_cancel₀ ε hp.ne']

end Ob
end Sheet

namespace C10.Term
variable {s : Kit}
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {P : Pins I} {Q : Pins J} {R : Pins K}
  {X Y X' Y' : s.N.Ob}
  (u : Fat X X') (v : Fat Y Y')

attribute [local wt] Fat.src Fat.tgt Fat.f_iso

private theorem twin_amp (U : Term s P X) :
    (U.amp Y).fat (u.twin v) = (U.fat u).amp Y' := by
  let t := u.W.id * v.f ⊚ Y.swap u.W * v.W.id
  have ht : t :ₒ Y * (u.W * v.W) ⟶ u.W * Y' := by unfold t; wt
  have et : t.Epi := by unfold t; wt
  have h : u.f * Y'.id ⊚ X.id * t = (u.twin v).f := by
    unfold t
    rwₒ [id_mul_comp, ← comp_assoc, ← mul_assoc X.id, ← Ob.id_mul, ← comp_mul_comp,
      comp_id, id_comp, Fat.twin_f, interchange, mul_assoc]
  rw [fat, Fat.twin_W, amp_amp, map_cast, fat, amp_map _ u.f_on, amp_amp, map_cast]
  rwₒ [← U.map_id_mul_amp_of_epi ht et, map_map, h]

attribute [local wt] Fat.twin_W

private theorem twin_swap (U : Term s P (Y * X)) :
    (U.map (X*Y) (Y.swap X)).fat (u.twin v) =
      (U.fat (v.twin u)).map (X'*Y') (Y'.swap X') := by
  have h :
      Y'.swap X' ⊚ (v.twin u).f =
        (u.twin v).f ⊚ Y.swap X * (u.W * v.W).id ⊚
          (Y * X).id * v.W.swap u.W := by
    rwₒ [Fat.twin_f, Fat.twin_f, ← comp_assoc, swap_nat_on v.f_on u.f_on,
      comp_assoc, interchange_swap_cols, ← comp_mul_comp, comp_id, id_comp, comp_assoc]
  rwₒ [fat, Fat.twin_W, amp_map, map_map, ← U.map_id_mul_amp_of_epi (swap_on v.W u.W)
    (by wt), fat, Fat.twin_W]
  rwₒ [map_map, map_map, h, comp_assoc]

theorem twin_box (i : PinEmb P R) (j : PinEmb Q R) (U : Term s P X) (V : Term s Q Y) :
    (box i j U V).fat (u.twin v) = box i j (U.fat u) (V.fat v) := by
  unfold box lamp
  rw [fat_inf, twin_amp, twin_swap, twin_amp, lift_fat, lift_fat]

theorem pad_extCut {a : s.N.Cut} (ha : a ≤ X.full) :
    (extCut s P X a).fat u = extCut s P X' (u.pad a) := by
  have hm : a * u.W.full ≤ (X * u.W).full := by wt
  have h : (extCut s P X a).amp u.W = extCut s P (X * u.W) (a * u.W.full) := by
    apply ext
    intro c
    rw [eval_amp, eval_extCut, eval_extCut, inf_eq_left.mpr ha, inf_eq_left.mpr hm,
      mul_assoc]
  rw [fat, h, map_extCut hm u.f_on]
  rfl
end C10.Term
end OAI.NumberTheory.BSD.RADCOM
