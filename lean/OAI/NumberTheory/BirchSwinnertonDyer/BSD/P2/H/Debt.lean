module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.PoleTensor

/-!
# Poles with depth shifts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open BSD.SharedCat

namespace BSD.P2.H

attribute [-simp] End.one_def End.mul_def

universe u
variable {A : Arith.{u}} {U V W X Y Z X' Y' Z' : A.C}

variable (m : Meter A)

namespace Meter

lemma cost_nonneg (d : Depth A) : 0 ≤ m.cost d := m.nonneg _

lemma cost_le (d : Depth A) : m.cost d ≤ d.cost :=
  (fee_mono (show m ≤ ⊤ from le_top) _).trans_eq (top_cost d)

lemma cost_mono {m n : Meter A} (h : m ≤ n) (d : Depth A) :
    m.cost d ≤ n.cost d := fee_mono h _

lemma monotone_cost : Monotone m.cost := by
  intro d e h
  exact m.index_anti (e.liftCut_down _) (by rw [d.down_unit,e.down_unit]; exact h)

lemma compl_cost (d : Depth A) : mᶜ.cost d = d.cost - m.cost d := by
  rw [← top_cost]
  rfl

@[simp] lemma cost_zero : m.cost 0 = 0 := by
  refine le_antisymm ((m.cost_le 0).trans ?_) (cost_nonneg ..)
  simp

@[simp] lemma cost_add (d e : Depth A) : m.cost (d+e) = m.cost d + m.cost e := by
  change m.index ((d+e).down _) = _
  rw [Depth.add_down, Depth.onSub, index_push_arrow m (d.liftCut_down _) (e.liftCut_down _),
    index_down, index_down, Depth.mass_down, mass_unit, one_mul, one_mul, add_comm]

lemma cost_sum {ι : Type*} (s : Finset ι) (d : ι → Depth A) :
    m.cost (∑ i ∈ s, d i) = ∑ i ∈ s, m.cost (d i) :=
  map_sum (show _ →+ _ from ⟨⟨m.cost,m.cost_zero⟩,m.cost_add⟩) d s

end Meter

namespace RHom

variable (d e s t : Depth A)

lemma shift_turn (f : RHom X Y) :
    f.shift d e ≫ᵣ (e.turn Y).hom = (d.turn X).hom ≫ᵣ f := by
  rw [shift, assoc, assoc, RIso.inv_hom, comp_one]

lemma shift_tr (f : RHom X Y) :
    f.shift d e ≫ᵣ map (e.tr Y) = map (d.tr X) ≫ᵣ f :=
  shift_turn ..

lemma shift_comp (f : RHom X Y) (g : RHom Y Z) :
    (f ≫ᵣ g).shift d t = f.shift d e ≫ᵣ g.shift e t := by
  rw [shift,shift,shift,assoc,assoc,assoc,RIso.inv_hom_assoc]

@[simp] lemma shift_zero : (0 : RHom X Y).shift d e = 0 := by simp [shift]
@[simp] lemma shift_one : (1 : RHom X X).shift d d = 1 := by
  rw [shift,one_comp,RIso.hom_inv]

lemma shift_add (f g : RHom X Y) :
    (f+g).shift d e = f.shift d e + g.shift d e := by simp [shift,add_comp,comp_add]

@[simp] lemma shift_neg (f : RHom X Y) : (-f).shift d e = -f.shift d e := by simp [shift]

lemma shift_sum {ι : Type*} (s : Finset ι) (f : ι → RHom X Y) :
    (∑ i ∈ s, f i).shift d e = ∑ i ∈ s, (f i).shift d e := by
  simp [shift,sum_comp,comp_sum]

lemma shift_self (f : RHom X Y) : f.shift d d = f.right d.obj := by
  rw [← (d.turn Y).cancel_hom, shift_turn, Depth.turn_hom, Depth.turn_hom,
    Depth.tr,Depth.tr,map_comp,map_comp,map_whiskerLeft,map_whiskerLeft]
  rw [assoc, ← rightUnitor f, ← assoc, left_comp_right,
    ← assoc (f.right d.obj), right_comp_left]

lemma debt_nonneg (f : RHom X Y) : 0 ≤ f.debt m d e := pole_nonneg ..

lemma debt_mono {m n : Meter A} (h : m ≤ n) (f : RHom X Y) :
    f.debt m d e ≤ f.debt n d e := pole_mono _ h

lemma debt_compl (f : RHom X Y) : f.debt mᶜ d e = f.debt ⊤ d e - f.debt m d e := rfl

@[simp] lemma debt_zero : (0 : RHom X Y).debt m d e = 0 := by
  rw [debt,shift_zero,pole_zero]

lemma carries_gen (f : RHom X Y) :
    Carries d e f.gen ↔ ∃ p, map p = f.shift d e := by
  refine exists_congr fun p => ?_
  rw [← (e.turn Y).cancel_hom, shift_turn, Depth.turn_hom,Depth.turn_hom,← map_comp,
    ← gen_injective.eq_iff]
  rfl

lemma debt_of_carries {d e : Depth A} (f : RHom X Y) (h : Carries d e f.gen) :
    f.debt m d e = 0 := by
  obtain ⟨p,hp⟩ := (carries_gen ..).mp h
  rw [debt, ← hp, pole_map]

lemma debt_one {d e : Depth A} (h : e ≤ d) :
    (1 : RHom X X).debt m d e = 0 :=
  debt_of_carries _ _ (.inclusion h)

variable [Bundle Y]

lemma debt_top_iff (f : RHom X Y) :
    f.debt ⊤ d e = 0 ↔ Carries d e f.gen :=
  (valid_top_iff _).trans (carries_gen ..).symm

@[simp] lemma debt_self (f : RHom X Y) :
    f.debt m d d = f.pole m := by
  rw [debt,shift_self,pole_right,d.mass_obj,mul_one]

lemma debt_comp_le [Bundle Z] (f : RHom X Y) (g : RHom Y Z) :
    (f ≫ᵣ g).debt m d t ≤ f.debt m d e + g.debt m e t := by
  rw [debt,shift_comp d e]
  exact pole_comp_le ..

lemma debt_mul_le (f g : RHom Y Y) :
    (f*g).debt m d t ≤ f.debt m e t + g.debt m d e :=
  (debt_comp_le ..).trans_eq (add_comm ..)

lemma debt_add_le (f g : RHom X Y) :
    (f+g).debt m d e ≤ f.debt m d e + g.debt m d e := by
  rw [debt,shift_add]
  exact pole_add_le ..

@[simp] lemma debt_neg (f : RHom X Y) : (-f).debt m d e = f.debt m d e := by
  rw [debt, shift_neg, pole_neg]; rfl

lemma debt_sub_le (f g : RHom X Y) :
    (f-g).debt m d e ≤ f.debt m d e + g.debt m d e := by
  simpa [sub_eq_add_neg] using debt_add_le m d e f (-g)

lemma debt_sum_le {ι : Type*} (s : Finset ι) (f : ι → RHom X Y) :
    (∑ i ∈ s, f i).debt m d e ≤ ∑ i ∈ s, (f i).debt m d e := by
  rw [debt,shift_sum]
  exact pole_sum_le ..

lemma debt_target_mono {e t : Depth A} (h : e ≤ t) (f : RHom X Y) :
    f.debt m d e ≤ f.debt m d t := by
  simpa [debt_one m h] using debt_comp_le m d t e f (1 : RHom Y Y)

lemma debt_source_anti [Bundle X] {d s : Depth A} (h : d ≤ s) (f : RHom X Y) :
    f.debt m s e ≤ f.debt m d e := by
  simpa [debt_one m h] using debt_comp_le m s d e (1 : RHom X X) f

lemma debt_square_le [Bundle W] [Bundle Y']
    {f : RHom X Y} {g : RHom W Y'} (p : RHom X W) (q : RHom Y' Y)
    (h : f = p ≫ᵣ g ≫ᵣ q) :
    f.debt m d e ≤ p.pole m + (g.debt m d e + q.pole m) := by
  rw [h,← debt_self m d p,← debt_self m e q]
  exact (debt_comp_le ..).trans (add_le_add le_rfl (debt_comp_le ..))

end RHom

namespace RIso.Valid

variable {m} (d e : Depth A) [Bundle X] [Bundle Y] {i : RIso X Y}

lemma debt_pre [Bundle Z] (h : i.Valid m) (f : RHom Y Z) :
    (i.hom ≫ᵣ f).debt m d e = f.debt m d e := by
  apply le_antisymm
  · simpa [h.hom.pole_eq] using RHom.debt_comp_le m d d e i.hom f
  · simpa [h.inv.pole_eq] using RHom.debt_comp_le m d d e i.inv (i.hom ≫ᵣ f)

lemma debt_post (h : i.Valid m) (f : RHom Z X) :
    (f ≫ᵣ i.hom).debt m d e = f.debt m d e := by
  apply le_antisymm
  · simpa [h.hom.pole_eq] using RHom.debt_comp_le m d e e f i.hom
  · simpa [h.inv.pole_eq] using RHom.debt_comp_le m d e e (f ≫ᵣ i.hom) i.inv

lemma debt_conj (h : i.Valid m) (f : RHom X X) :
    (i.conj f).debt m d e = f.debt m d e :=
  (h.symm.debt_pre ..).trans (h.debt_post ..)

lemma debt_comm [Bundle X'] [Bundle Y'] {j : RIso X' Y'}
    (hi : i.Valid m) (hj : j.Valid m) {f : RHom X X'} {g : RHom Y Y'}
    (h : f ≫ᵣ j.hom = i.hom ≫ᵣ g) :
    f.debt m d e = g.debt m d e := by
  rw [← hj.debt_post, h, hi.debt_pre]

end RIso.Valid

namespace RHom

variable (d e s t : Depth A)

lemma shift_shift (f : RHom X Y) :
    (f.shift d e).shift s t ≫ᵣ map (e.compIso t Y).hom =
      map (d.compIso s X).hom ≫ᵣ f.shift (d+s) (e+t) := by
  rw [← ((e+t).turn Y).cancel_hom, Depth.turn_hom, assoc, assoc,
    shift_tr, ← map_comp, Depth.compIso_hom_tr, map_comp, ← assoc, shift_tr, assoc,
    shift_tr, ← assoc (map (d.compIso s X).hom), ← map_comp, Depth.compIso_hom_tr,
    map_comp, assoc]

lemma shift_tensor (f : RHom X Y) (g : RHom X' Y') :
    (f.tensor g).shift d e ≫ᵣ map (α_ _ _ _).hom =
      map (α_ _ _ _).hom ≫ᵣ f.tensor (g.shift d e) := by
  rw [← ((e.turn Y').left Y).cancel_hom]
  change _ ≫ᵣ (map (e.tr Y')).left Y = _ ≫ᵣ (map (e.tr Y')).left Y
  rw [assoc, assoc, left, tensor_comp, shift_tr, comp_one, ← left, ← map_whiskerLeft,
    ← map_comp, ← Depth.tr_tensor, shift_tr, d.tr_tensor, map_comp, assoc, map_whiskerLeft,
    left, tensor_comp, one_comp]

variable [Bundle X] [Bundle Y]

lemma debt_iso_comm [Bundle X'] [Bundle Y'] (i : X ≅ X') (j : Y ≅ Y')
    {f : RHom X Y} {g : RHom X' Y'}
    (h : f ≫ᵣ map j.hom = map i.hom ≫ᵣ g) :
    f.debt m d e = g.debt m d e :=
  (RIso.Valid.map m i).debt_comm d e (.map m j) h

lemma pole_iso_comm [Bundle X'] [Bundle Y'] (i : X ≅ X') (j : Y ≅ Y')
    {f : RHom X Y} {g : RHom X' Y'}
    (h : f ≫ᵣ map j.hom = map i.hom ≫ᵣ g) :
    f.pole m = g.pole m := by
  simpa using debt_iso_comm m 0 0 i j h

lemma debt_shift (f : RHom X Y) :
    (f.shift d e).debt m s t = f.debt m (d+s) (e+t) :=
  pole_iso_comm m _ _ (f.shift_shift ..)

@[simp] lemma debt_add_self (f : RHom X Y) :
    f.debt m (d+s) (e+s) = f.debt m d e := by
  rw [← debt_shift, debt_self]
  rfl

variable [Bundle X'] [Bundle Y'] (f : RHom X Y) (g : RHom X' Y')

lemma debt_tensor_swap :
    (f.tensor g).debt m d e = (g.tensor f).debt m d e :=
  debt_iso_comm _ _ _ _ _ (braiding ..)

lemma debt_tensor_right :
    (f.tensor g).debt m d e = (f.tensor (g.shift d e)).pole m :=
  pole_iso_comm _ _ _ (shift_tensor ..)

lemma debt_tensor_left :
    (f.tensor g).debt m d e = ((f.shift d e).tensor g).pole m := by
  rw [debt_tensor_swap, debt_tensor_right]
  exact pole_iso_comm _ _ _ (braiding ..)

lemma debt_tensor :
    (f.tensor g).debt m (d+s) (e+t) = ((f.shift d e).tensor (g.shift s t)).pole m := by
  rw [add_comm d, add_comm e, ← debt_shift,
    debt_iso_comm _ _ _ _ _ (shift_tensor ..), debt_tensor_left]

lemma debt_tensor_le :
    (f.tensor g).debt m (d+s) (e+t) ≤
      f.debt m d e * g.rank + f.rank * g.debt m s t := by
  rw [debt_tensor]
  refine (pole_tensor_le ..).trans_eq ?_
  rw [rank_shift,rank_shift]
  rfl

@[simp] lemma debt_left (Z : A.C) [Bundle Z] :
    (f.left Z).debt m d e = mass Z * f.debt m d e := by
  rw [left, debt_tensor_right]
  exact pole_left ..

@[simp] lemma debt_right (Z : A.C) [Bundle Z] :
    (f.right Z).debt m d e = f.debt m d e * mass Z := by
  rw [right,debt_tensor_left]
  exact pole_right ..

end RHom

namespace Depth

variable (d : Depth A) (X : A.C) [Bundle X]

@[simp] lemma turn_inv_dom : (d.turn X).inv.dom = d.down X :=
  (d.turn X).dom_inv_of_map rfl

lemma turn_inv_pole :
    (d.turn X).inv.pole m = mass X * m.cost d := by
  rw [RHom.pole_def,turn_inv_dom,Meter.index_down]

lemma turn_valid (h : m.cost d = 0) :
    (d.turn X).Valid m :=
  ⟨.map .., by rw [RHom.Valid,turn_inv_pole,h,mul_zero]⟩

end Depth

namespace RHom

variable (d e s t : Depth A) [Bundle X]

lemma debt_one_of_le {d e : Depth A} (h : d ≤ e) :
    (1 : RHom X X).debt m d e = mass X * (m.cost e - m.cost d) := by
  rw [debt,pole_def,shift,one_comp,Depth.turn_hom,dom_map_comp,Depth.turn_inv_dom,
    mul_sub,eq_sub_iff_add_eq,← Meter.index_down,← Meter.index_down]
  have le : e.down X ≤ d.down X := by
    simpa using Depth.onSub_anti h (⊤ : Subobject X)
  conv => rhs; rw [m.index_step (e.liftCut_down X) le]
  rw [Meter.index_pull, Meter.index_pull, imageSubobject_mono (d.down X).arrow, Subobject.mk_arrow]
  rfl

variable [Bundle Y]

lemma debt_add_depth_le {s t : Depth A} (h : s ≤ t) (f : RHom X Y) :
    f.debt m (d+s) (e+t) ≤ f.debt m d e + f.rank * (m.cost t - m.cost s) := by
  have k := debt_tensor_le m d e s t f (1 : RHom (𝟙_ A.C) (𝟙_ A.C))
  rw [← right] at k
  simpa [debt_one_of_le m h] using k

lemma debt_target_le {e t : Depth A} (h : e ≤ t) (f : RHom X Y) :
    f.debt m d t ≤ f.debt m d e + f.rank * (m.cost t - m.cost e) := by
  simpa [add_comm e t] using f.debt_add_depth_le m d e h

lemma debt_source_le {d s : Depth A} (h : d ≤ s) (f : RHom X Y) :
    f.debt m d e ≤ f.debt m s e + f.rank * (m.cost s - m.cost d) := by
  simpa [add_comm s d] using f.debt_add_depth_le m s e h

lemma debt_add_target_le (f : RHom X Y) :
    f.debt m d (e+t) ≤ f.debt m d e + f.rank * m.cost t := by
  simpa using f.debt_add_depth_le m d e t.nonneg

lemma debt_add_source_le (f : RHom X Y) :
    f.debt m d e ≤ f.debt m (d+s) e + f.rank * m.cost s := by
  simpa using f.debt_add_target_le m (d+s) e s

lemma debt_le_pole (f : RHom X Y) :
    f.debt m d e ≤ f.pole m + f.rank * m.cost e := by
  refine (f.debt_source_anti m e d.nonneg).trans ?_
  simpa using f.debt_target_le m 0 e.nonneg

lemma pole_le_debt (f : RHom X Y) :
    f.pole m ≤ f.debt m d e + f.rank * m.cost d := by
  have k := f.debt_source_le m e d.nonneg
  refine le_trans ?_ (by simpa using k : f.debt m 0 e ≤ _)
  simpa using f.debt_target_mono m 0 e.nonneg

lemma debt_add_target (h : m.cost t = 0) (f : RHom X Y) :
    f.debt m d (e+t) = f.debt m d e :=
  le_antisymm (by simpa [h] using f.debt_add_target_le m d e t)
    (f.debt_target_mono _ _ (by simp))

lemma debt_add_source (h : m.cost s = 0) (f : RHom X Y) :
    f.debt m (d+s) e = f.debt m d e := by
  rw [← debt_add_target _ _ _ _ h, debt_add_self]

lemma debt_eq_pole (hd : m.cost d = 0) (he : m.cost e = 0) (f : RHom X Y) :
    f.debt m d e = f.pole m :=
  le_antisymm (by simpa [he] using f.debt_le_pole m d e)
    (by simpa [hd] using f.pole_le_debt m d e)

lemma valid_of_debt {f : RHom X Y} (hd : m.cost d = 0) (h : f.debt m d e = 0) :
    f.Valid m :=
  .of_nonpos (by simpa [hd,h] using f.pole_le_debt m d e)

lemma valid_of_carries {f : RHom X Y} (hd : m.cost d = 0)
    (h : Carries d e f.gen) :
    f.Valid m :=
  valid_of_debt m d e hd (f.debt_of_carries _ h)

omit [Bundle X] in
/-- Relative comparison through a commutative square. -/
lemma debt_change_le [Bundle X'] [Bundle Y'] (i : RIso X X') (j : RIso Y Y')
    {f : RHom X Y} {g : RHom X' Y'} (h : f ≫ᵣ j.hom = i.hom ≫ᵣ g) :
    f.debt m d e ≤ g.debt m d e + i.hom.pole m + j.inv.pole m := by
  rw [add_comm (g.debt ..),add_assoc]
  exact debt_square_le m d e i.hom j.inv (by rw [← assoc,← h]; simp)

end RHom

namespace RIso

variable [Bundle X] [Bundle Y] (d e : Depth A)

lemma debt_balance (i : RIso X Y) :
    i.hom.debt ⊤ d e - i.inv.debt ⊤ e d =
      deg X - deg Y + mass X * (e.cost - d.cost) := by
  let j := (d.turn X).trans (i.trans (e.turn Y).symm)
  have hj : i.inv.shift e d = j.inv := (RHom.assoc ..).symm
  rw [RHom.debt, RHom.debt, hj, show i.hom.shift d e = j.hom from rfl, j.pole_balance,
    deg_tensor,deg_tensor,i.mass_eq,d.mass_obj,e.mass_obj,Depth.cost,Depth.cost]
  ring

end RIso
end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
