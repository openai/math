module

public import OAI.NumberTheory.Langlands.EN.Grade
public import OAI.NumberTheory.Langlands.EN.CapAlg
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Grading along flags

`Wflag:prop:EN1-grade`, `Wv:gates:flagtheorem`.
In particular equivariance on capped states.
-/

public section

namespace OAI.NumberTheory.Langlands.ALab.Flag

open Lab EN

variable {K : LabelKit} {G : Geo K}
  {A L Q A' L' Q' : ALab K} (f : Flag A L Q) (x y : State G L.lab) {l u s : ℝ}

lemma grade_coord : grade (push f.coord x) = (f.quot x, f.ker x) := rfl

@[simp] lemma piece_apply (a : L) : f.piece a = f.p a := f.coord_fst _

lemma isQuotient : IsQuotient L f.piece := by
  intro a b c
  simp only [piece_apply, map_add, add_left_inj]

lemma push_coord_heat (s : ℝ) :
    push f.coord (heat f.piece x s) = heat (.fst ..) (push f.coord x) s :=
  push_heat_coord f.piece x s

lemma dist_sq_grades :
    dist (f.quot x) (f.quot y) ^ 2 + dist (f.ker x) (f.ker y) ^ 2 ≤ dist x y ^ 2 := by
  rw [← dist_push f.coord x y]
  exact dist_grade_sq_le ..

lemma dist_quot_le : dist (f.quot x) (f.quot y) ≤ dist x y :=
  (dist_grade_fst_le ..).trans_eq (dist_push ..)

lemma dist_ker_le : dist (f.ker x) (f.ker y) ≤ dist x y :=
  (dist_grade_snd_le ..).trans_eq (dist_push ..)

lemma lipschitz_quot : LipschitzWith 1 (f.quot (G := G)) :=
  .of_dist_le_mul fun _ _ => by rw [NNReal.coe_one, one_mul]; exact dist_quot_le ..

lemma lipschitz_ker : LipschitzWith 1 (f.ker (G := G)) :=
  .of_dist_le_mul fun _ _ => by rw [NNReal.coe_one, one_mul]; exact dist_ker_le ..

@[fun_prop] lemma continuous_quot : Continuous (f.quot (G := G)) := f.lipschitz_quot.continuous

@[fun_prop] lemma continuous_ker : Continuous (f.ker (G := G)) := f.lipschitz_ker.continuous

lemma lon_grades : lon (f.quot x) + lon (f.ker x) = lon x :=
  (lon_grade _).trans (lon_push ..)

lemma lon_quot : lon (f.quot x) = -entropy f.piece x :=
  (lon_grade_fst _).trans (congrArg Neg.neg (entropy_coord f.piece x))

@[simp] lemma quot_zero : f.quot (0 : State G _) = 0 := by rw [quot, push_zero, grade_zero]

@[simp] lemma ker_zero : f.ker (0 : State G _) = 0 := by rw [ker, push_zero, grade_zero]

lemma norm_sq_grades : dist (f.quot x) 0 ^ 2 + dist (f.ker x) 0 ^ 2 ≤ dist x 0 ^ 2 := by
  simpa using f.dist_sq_grades x 0

lemma quot_warm (t : ℝ) : f.quot (warm x t) = warm (f.quot x) t := by
  rw [quot, push_warm, grade_warm]; rfl

lemma ker_warm (t : ℝ) : f.ker (warm x t) = warm (f.ker x) t := by
  rw [ker, push_warm, grade_warm]; rfl

@[simp] lemma quot_anchor (t : ℝ) : f.quot (anchor G _ t) = anchor G _ t := by
  rw [anchor, quot_warm, quot_zero, zero_warm]

@[simp] lemma ker_anchor (t : ℝ) : f.ker (anchor G _ t) = anchor G _ t := by
  rw [anchor, ker_warm, ker_zero, zero_warm]

lemma quot_heat (hs : 0 ≤ s) : f.quot (heat f.piece x s) = warm (f.quot x) s := by
  rw [quot, push_coord_heat, grade_heat _ hs]; rfl

lemma ker_heat (hs : 0 ≤ s) : f.ker (heat f.piece x s) = f.ker x := by
  rw [ker, push_coord_heat, grade_heat _ hs]; rfl

lemma quot_dilate [IsCone G] (r : ℝ) : f.quot (dilate r x) = dilate r (f.quot x) := by
  rw [quot, push_dilate, grade_dilate]; rfl

lemma ker_dilate [IsCone G] (r : ℝ) : f.ker (dilate r x) = dilate r (f.ker x) := by
  rw [ker, push_dilate, grade_dilate]; rfl

@[simp] lemma full_ker : (full L).ker x = x := by
  rw [ker, full_coord, push_unitProd_symm, grade_tens]

@[simp] lemma bot_quot : (bot L).quot x = x := by
  rw [quot, bot_coord, push_prodUnit_symm, grade_tens]

@[simp] lemma split_quot (z : State G (Q.lab.prod A.lab)) :
    (split Q A).quot z = (grade z).1 := by rw [quot, split_coord, push_refl]

@[simp] lemma split_ker (z : State G (Q.lab.prod A.lab)) :
    (split Q A).ker z = (grade z).2 := by rw [ker, split_coord, push_refl]

section Prod

lemma push_coord_prod (g : Flag A' L' Q') (x : State G L.lab) (y : State G L'.lab) :
    push (f.prod g).coord (x ⊗ₑ y) =
      push (.shuffle ..) (push f.coord x ⊗ₑ push g.coord y) := by
  rw [← push_prod, ← push_trans]
  have he : (f.prod g).coord = (f.coord.prod g.coord).trans (.shuffle ..) :=
    Gate.ext (prod_coord_apply f g)
  rw [he]

lemma quot_prod [Split G] (g : Flag A' L' Q') (x : State G L.lab) (y : State G L'.lab) :
    (f.prod g).quot (x ⊗ₑ y) = f.quot x ⊗ₑ g.quot y := by
  rw [quot, push_coord_prod, grade_shuffle]; rfl

lemma ker_prod [Split G] (g : Flag A' L' Q') (x : State G L.lab) (y : State G L'.lab) :
    (f.prod g).ker (x ⊗ₑ y) = f.ker x ⊗ₑ g.ker y := by
  rw [ker, push_coord_prod, grade_shuffle]; rfl

end Prod

section Ready

/-- Kernel action by shifts. -/
@[expose]
def action : Shift L.lab A := (Shift.reg L).restrict f.i

@[simp] lemma action_apply (a : L) (b : A) : f.action a b = a + f.i b := rfl

/-- Enough control for coordinate equivariance. -/
structure Ready (f : Flag A L Q) (x : State G L.lab) (u : ℝ) : Prop where
  low : Low Q f.p.toMap x u
  high : High f.action x u

lemma ready_coord_iff : f.Ready x u ↔
    Low Q (.fst ..) (push f.coord x) u ∧ High ((Shift.reg A).onSnd _) (push f.coord x) u := by
  have el : (Map.fst ..).comp f.coord.toMap = f.p.toMap := Map.ext (f.coord_fst)
  have eh : ((Shift.reg A).onSnd _).pull f.coord = f.action := Shift.ext fun a b => by
    apply f.coord.injective
    simp only [Shift.pull_apply, Gate.apply_symm_apply, Shift.onSnd_apply,
      Shift.reg_apply, action_apply, coord_add_i, coord_fst]
  rw [low_push_iff, el, high_push_iff, eh]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.1,h.2⟩⟩

variable {x}

lemma low_heat (hx : Low L (.id _) x l) (hs : 0 ≤ s) :
    Low Q f.p.toMap (heat f.piece x s) (l+s) := by
  apply Low.heat_add (f := f.p.toMap) (hx.comp_hom f.p) _ _ hs
  intro a b
  rw [piece_apply, piece_apply]
  exact id

lemma high_heat (hx : High (.reg L) x u) (s : ℝ) :
    High f.action (heat f.piece x s) u := by
  apply High.heat_keep (s := f.action) (hx.restrict f.i)
  intro a c
  simp

lemma ready_heat (hx : Caps L x l u) (hs : u-l ≤ s) : f.Ready (heat f.piece x s) u :=
  ⟨(f.low_heat hx.low ((sub_nonneg.mpr hx.le).trans hs)).mono (sub_le_iff_le_add'.mp hs),
    f.high_heat hx.high s⟩

variable [Control G] (g : Flag A' L' Q')
  (e : Gate L.lab L'.lab) (eQ : Gate Q.lab Q'.lab) (eA : Gate A.lab A'.lab)
  (hp : ∀ a, g.p (e a) = eQ (f.p a))
  (hi : ∀ a : L, ∀ b : A, e (a + f.i b) = (e a : L') + g.i (eA b))
include hp hi

lemma coord_push (hx : f.Ready x u) :
    push g.coord (push e x) = push (eQ.prod eA) (push f.coord x) := by
  let d : Map Q.lab A.lab := ⟨fun q => eA.symm (-((g.coord (e (f.σ q))).2 : A')),
    eA.symm.isMap.comp
      (((g.coord.isMap.comp (e.isMap.comp f.σ.isMap)).snd_comp).neg A')⟩
  have hd (q) : eA (d q) = -((g.coord (e (f.σ q))).2 : A') := eA.apply_symm_apply _
  have hz : ∀ a b, d.comp f.p.toMap (f.action a b) = d.comp f.p.toMap a := by
    intro a b
    change d (f.p ((a : L) + f.i b)) = d (f.p a)
    rw [map_add, p_i, add_zero]
  have hm := (hx.low.comp A d).shift hx.high hz
  have he : (f.action.byMap _ hz).trans (e.trans g.coord) =
      f.coord.trans (eQ.prod eA) := Gate.ext fun a => by
    change g.coord (e ((a : L) + f.i (d (f.p a)))) = _
    obtain ⟨⟨q,b⟩,rfl⟩ := f.coord.symm.surjective a
    rw [Gate.trans_apply, Gate.apply_symm_apply]
    dsimp only [coord_symm_apply]
    rw [map_add, p_i, sec, add_zero, hi, hi, hd]
    rw [add_assoc, ← map_add, coord_add_i, hp, sec,
      add_comm (eA b : A'), add_neg_cancel_left]
    rfl
  rw [← push_trans f.coord, ← he, push_trans, hm, push_trans]

lemma grades_push (hx : Capped L x) :
    g.quot (push e x) = push eQ (f.quot x) ∧
      g.ker (push e x) = push eA (f.ker x) := by
  obtain ⟨l,t,hx⟩ := hx
  have hs : 0 ≤ t-l := sub_nonneg.mpr hx.le
  have he : ∀ a b, f.piece a = f.piece b ↔ g.piece (e a) = g.piece (e b) := by
    simp only [piece_apply, hp, eQ.injective.eq_iff, implies_true]
  have h := congrArg grade (f.coord_push g e eQ eA hp hi (f.ready_heat hx le_rfl))
  rw [push_heat _ _ _ he, grade_coord, quot_heat _ _ hs, ker_heat _ _ hs, grade_push_prod,
    grade_coord] at h
  simpa only [quot_heat _ _ hs, ker_heat _ _ hs, push_warm, Prod.mk.injEq, warm_inj] using h

end Ready

variable [Control G] {x}

lemma grades_eq (g : Flag A L Q) (hi : f.i = g.i) (hp : f.p = g.p) (hx : Capped L x) :
    f.quot x = g.quot x ∧ f.ker x = g.ker x := by
  simpa only [push_refl] using g.grades_push f (.refl _) (.refl _) (.refl _)
    (fun _ => by rw [hp]; rfl) (fun _ _ => by rw [hi]; rfl) hx

lemma _root_.OAI.NumberTheory.Langlands.EN.IsEven.grades {x : State G L.lab} (h : IsEven L x)
    (f : Flag A L Q) (hx : Capped L x) :
    IsEven Q (f.quot x) ∧ IsEven A (f.ker x) := by
  have k := f.grades_push f (negGate _) (negGate _) (negGate _)
    (fun _ => map_neg f.p _) (fun a b => by
      rw [negGate_apply, negGate_apply, negGate_apply, map_neg, neg_add]) hx
  rw [h.carries.eq] at k
  exact ⟨k.1.symm, k.2.symm⟩

end OAI.NumberTheory.Langlands.ALab.Flag
