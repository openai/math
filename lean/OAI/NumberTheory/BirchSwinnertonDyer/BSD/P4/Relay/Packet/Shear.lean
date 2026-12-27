module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet.Latch

/-!
# Old and new lanes; shear

Split the latch image as old plus new, and identify the pivot as
residual minus W. Shear by P. We verify in particular the
formula for the sheared old section in terms of d on the new
section and W times the raw old section. These identities will
identify the entire perturbation recipe with transport of d to
final coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet
open CategoryTheory Preadditive Limits
open SharedCat P3.Paired

variable {C : Type*} [Category* C] [Preadditive C] (R : Packet C) (s : Scale)
variable (n : ℤ)

/-- Last insertion from lane n (zero in negative degrees). -/
def up : R.lane n ⟶ R.lane (n+1) := (Recipe.ins n).eval R
def upLeaf : R.lane n ⟶ R.lane (n+1) := (Recipe.leaf n).eval R
def upSwap : R.lane n ⟶ R.lane (n+1) := (Recipe.swap n).eval R
def down : R.lane (n+1) ⟶ R.lane n := (Recipe.rm n).eval R

lemma up_eq : R.up n = R.upLeaf n + R.upSwap n := Fan.eval_add ..

lemma upLeaf_of (h : 0 ≤ n) : R.upLeaf n = R.leaf (Recipe.adds n h) := by
  rw [upLeaf, Recipe.leaf, _root_.dite_eq_left h, Fan.eval_leaf]

lemma down_of (h : 0 ≤ n) : R.down n = R.rm (Recipe.adds n h) := by
  rw [down, Recipe.rm, _root_.dite_eq_left h, Fan.eval_rm]

lemma upSwap_of (h : 0 ≤ n) : R.upSwap n = R.swap (Recipe.adds n h) := by
  rw [upSwap, Recipe.swap, _root_.dite_eq_left h, Fan.eval_swap]

lemma up_of (h : 0 ≤ n) : R.up n = R.ins (Recipe.adds n h) := by
  rw [up_eq, R.upLeaf_of _ h, R.upSwap_of _ h, ← R.ins_eq]

lemma fan_src_zero {n : ℤ} (h : n ≤ 0) {J} (f : Fan (initial n) J) : f.eval R = 0 := by
  rw [← Fan.unit_eval, R.unit_eq_zero h, zero_comp]

lemma fan_dst_zero {n : ℤ} (h : n ≤ 0) {J} (f : Fan J (initial n)) : f.eval R = 0 := by
  rw [← Fan.eval_unit, R.unit_eq_zero h, comp_zero]

lemma up_zero (h : n ≤ 0) : R.up n = 0 := R.fan_src_zero h _
lemma upLeaf_zero (h : n ≤ 0) : R.upLeaf n = 0 := R.fan_src_zero h _
lemma down_zero (h : n ≤ 0) : R.down n = 0 := R.fan_dst_zero h _
lemma pre_zero (h : n ≤ 0) : R.pre n = 0 := by rw [← eval_pre, R.fan_src_zero h]
lemma residual_zero (h : n ≤ 0) : R.residual n = 0 := R.fan_src_zero h _

lemma residual_eq : R.residual n = R.split.zip n.toNat (initial n) :=
  R.eval_prefixProj ..

lemma pre_next : R.pre (n+1) = R.split.zip n.toNat (initial (n+1)) := by
  rw [pre, show (n+1).toNat-1 = n.toNat by omega]

@[reassoc] lemma residual_sq : R.residual n ≫ R.residual n = R.residual n := by
  rw [residual_eq, R.split.zip_idem]

@[reassoc] lemma residual_unit :
    R.residual n ≫ R.unit (initial n) = R.residual n := Fan.eval_unit ..

@[reassoc] lemma upLeaf_down :
    R.upLeaf n ≫ R.down n = R.unit (initial n) := by
  rcases le_total 0 n with h|h
  · rw [R.upLeaf_of n h, R.down_of n h, R.retract]
  · rw [R.upLeaf_zero n h, zero_comp, R.unit_eq_zero h]

@[reassoc] lemma upLeaf_pre :
    R.upLeaf n ≫ R.pre (n+1) = R.residual n ≫ R.upLeaf n := by
  rcases le_total 0 n with h|h
  · rw [R.upLeaf_of n h, pre_next, residual_eq]
    exact (R.split.zip_natural ..).symm
  · rw [R.upLeaf_zero n h, zero_comp, comp_zero]

@[reassoc] lemma down_residual :
    R.down n ≫ R.residual n = R.pre (n+1) ≫ R.down n := by
  rcases le_total 0 n with h|h
  · rw [R.down_of n h, pre_next, residual_eq, R.zip_rm]
  · rw [R.down_zero n h, zero_comp, comp_zero]

lemma residual_next :
    R.residual (n+1) = R.pre (n+1) - R.pre (n+1) ≫ R.down n ≫ R.upLeaf n := by
  rcases le_or_gt 0 n with h|h
  · rw [R.upLeaf_of n h, R.down_of n h, pre_next, residual_eq,
      show (n+1).toNat = n.toNat+1 by omega,
      R.split.zip_succ, R.button_eq (Recipe.adds n h), comp_sub]
    rw [show R.unit _ = R.split.u _ from rfl, R.split.zip_u]
  · have hn : n+1 ≤ 0 := by omega
    rw [R.residual_zero _ hn, R.pre_zero _ hn, zero_comp, sub_zero]

@[reassoc] lemma upLeaf_residual :
    R.upLeaf n ≫ R.residual (n+1) = 0 := by
  rcases le_total 0 n with h|h
  · rw [R.upLeaf_of n h, residual_eq]
    exact R.split.ins_zip_zero (Recipe.adds n h) (by omega)
  · rw [R.upLeaf_zero n h, zero_comp]

@[reassoc] lemma residual_down :
    R.residual (n+1) ≫ R.down n = 0 := by
  rcases le_total 0 n with h|h
  · rw [R.down_of n h, residual_eq]
    exact R.zip_rm_zero (Recipe.adds n h) (by omega)
  · rw [R.down_zero n h, comp_zero]

@[reassoc] lemma residual_pre :
    R.residual n ≫ R.pre n = R.residual n := by
  obtain ⟨m,rfl⟩ : ∃ m, m+1 = n := ⟨_,sub_add_cancel ..⟩
  rw [residual_next, sub_comp, pre_idem, Category.assoc, Category.assoc,
    upLeaf_pre, down_residual_assoc, pre_idem_assoc]

@[reassoc] lemma residual_latch :
    R.residual n ≫ R.latch s n = R.residual n := by
  rw [← R.residual_pre, Category.assoc, pre_latch]

/-- The differential on latches, as an ambient morphism. -/
def hop : R.lane n ⟶ R.lane (n+1) := R.up n ≫ R.latch s (n+1)

@[reassoc] lemma hop_latch :
    R.hop s n ≫ R.latch s (n+1) = R.hop s n := by rw [hop, Category.assoc, latch_idem]

section
variable {s} (f : R.FitsRange s)
include f

@[reassoc] lemma ins_hop {I j} (e : Adds j I (initial n)) :
    R.ins e ≫ R.hop s n = 0 := by
  have hj := mem_initial.mp e.mem
  let g := Recipe.adds n (by omega)
  obtain ⟨_,g',e'⟩ := e.swap g
  rw [hop, R.up_of n (by omega), R.ins_ins_assoc e g g' e', R.ins_latch f e' (by omega), comp_zero]

@[reassoc] lemma latch_hop :
    R.latch s n ≫ R.hop s n = R.hop s n := by
  refine R.latch_universal f _ ?_ (fun e _ => R.ins_hop n f e)
  exact Fan.unit_eval_assoc R (Recipe.ins _) _

@[reassoc] lemma hop_sq : R.hop s n ≫ R.hop s (n+1) = 0 := by
  rw [hop, Category.assoc, R.latch_hop _ f]
  rcases le_total 0 n with h|h
  · rw [R.up_of n h, R.ins_hop _ f]
  · rw [R.up_zero n h, zero_comp]

end

/-! ### Coordinate identities -/

def toOld : R.lane (n+1) ⟶ R.lane n :=
  (Recipe.projOld s n).eval R

def rawOld : R.lane n ⟶ R.lane (n+1) :=
  (Recipe.secRawOld n).eval R

lemma toOld_eq : R.toOld s n = R.latch s (n+1) ≫ R.down n := Fan.eval_comp ..

lemma rawOld_eq : R.rawOld n = R.residual n ≫ R.upLeaf n := Fan.eval_comp ..

@[reassoc] lemma latch_toOld :
    R.latch s (n+1) ≫ R.toOld s n = R.toOld s n := by rw [toOld_eq, latch_idem_assoc]

@[reassoc] lemma toOld_residual :
    R.toOld s n ≫ R.residual n = R.toOld s n := by
  rw [toOld_eq, Category.assoc, down_residual, latch_pre_assoc]

@[reassoc] lemma residual_toOld :
    R.residual (n+1) ≫ R.toOld s n = 0 := by rw [toOld_eq, residual_latch_assoc, residual_down]

@[reassoc] lemma residual_rawOld :
    R.residual n ≫ R.rawOld n = R.rawOld n := by rw [rawOld_eq, residual_sq_assoc]

@[reassoc] lemma rawOld_pre :
    R.rawOld n ≫ R.pre (n+1) = R.rawOld n := by
  rw [rawOld_eq, Category.assoc, upLeaf_pre, residual_sq_assoc]

@[reassoc] lemma rawOld_latch :
    R.rawOld n ≫ R.latch s (n+1) = R.rawOld n := by
  rw [← rawOld_pre, Category.assoc, pre_latch]

@[reassoc] lemma rawOld_toOld :
    R.rawOld n ≫ R.toOld s n = R.residual n := by
  rw [toOld_eq, rawOld_latch_assoc, rawOld_eq, Category.assoc, upLeaf_down, residual_unit]

@[reassoc] lemma rawOld_residual :
    R.rawOld n ≫ R.residual (n+1) = 0 := by
  rw [rawOld_eq, Category.assoc, upLeaf_residual, comp_zero]

lemma raw_split :
    R.toOld s n ≫ R.rawOld n + R.latch s (n+1) ≫ R.residual (n+1) = R.latch s (n+1) := by
  rw [rawOld_eq, toOld_residual_assoc, toOld_eq, Category.assoc, residual_next, comp_sub,
    latch_pre, latch_pre_assoc, add_sub_cancel]

def pp : R.lane n ⟶ R.lane (n+1) := (Recipe.p s n).eval R

lemma pp_eq : R.pp s n = R.residual n ≫ R.hop s n ≫ R.residual (n+1) := by
  rw [pp, Recipe.p, Recipe.projRawNew, Fan.eval_comp, Fan.eval_comp, Fan.eval_comp,
    Category.assoc, hop, Category.assoc]
  rfl

@[reassoc] lemma residual_pp : R.residual n ≫ R.pp s n = R.pp s n := by
  rw [pp_eq, residual_sq_assoc]

@[reassoc] lemma pp_residual : R.pp s n ≫ R.residual (n+1) = R.pp s n := by
  rw [pp_eq, Category.assoc, Category.assoc, residual_sq]

@[reassoc] lemma pp_latch : R.pp s n ≫ R.latch s (n+1) = R.pp s n := by
  rw [← pp_residual, Category.assoc, residual_latch]

@[reassoc] lemma pp_toOld : R.pp s n ≫ R.toOld s n = 0 := by
  rw [← pp_residual, Category.assoc, residual_toOld, comp_zero]

def fromOld : R.lane n ⟶ R.lane (n+1) := (Recipe.secOld s n).eval R
def toNew : R.lane (n+1) ⟶ R.lane (n+1) := (Recipe.projNew s n).eval R

lemma fromOld_eq : R.fromOld s n = R.rawOld n + R.pp s n := Fan.eval_add ..

lemma toNew_eq :
    R.toNew s n = R.latch s (n+1) ≫ R.residual (n+1) - R.toOld s n ≫ R.pp s n := by
  rw [toNew, Recipe.projNew, Recipe.projRawNew, Fan.eval_sub, Fan.eval_comp, Fan.eval_comp]
  rfl

@[reassoc] lemma residual_fromOld :
    R.residual n ≫ R.fromOld s n = R.fromOld s n := by
  rw [fromOld_eq, comp_add, residual_rawOld, residual_pp]

@[reassoc] lemma fromOld_latch :
    R.fromOld s n ≫ R.latch s (n+1) = R.fromOld s n := by
  rw [fromOld_eq, add_comp, rawOld_latch, pp_latch]

@[reassoc] lemma latch_toNew :
    R.latch s (n+1) ≫ R.toNew s n = R.toNew s n := by
  rw [toNew_eq, comp_sub, latch_idem_assoc, latch_toOld_assoc]

@[reassoc] lemma toNew_residual :
    R.toNew s n ≫ R.residual (n+1) = R.toNew s n := by
  rw [toNew_eq, sub_comp, Category.assoc, Category.assoc, residual_sq, pp_residual]

@[reassoc] lemma residual_toNew :
    R.residual (n+1) ≫ R.toNew s n = R.residual (n+1) := by
  rw [toNew_eq, comp_sub, residual_latch_assoc, residual_sq, residual_toOld_assoc,
    zero_comp, sub_zero]

@[reassoc] lemma fromOld_toOld :
    R.fromOld s n ≫ R.toOld s n = R.residual n := by
  rw [fromOld_eq, add_comp, pp_toOld, rawOld_toOld, add_zero]

@[reassoc] lemma fromOld_toNew :
    R.fromOld s n ≫ R.toNew s n = 0 := by
  rw [toNew_eq, comp_sub, fromOld_latch_assoc, fromOld_toOld_assoc, residual_pp,
    fromOld_eq, add_comp, rawOld_residual, pp_residual, zero_add, sub_self]

lemma sheared_split :
    R.toOld s n ≫ R.fromOld s n + R.toNew s n ≫ R.residual (n+1) = R.latch s (n+1) := by
  rw [toNew_residual, toNew_eq, fromOld_eq, comp_add, add_assoc, add_sub_cancel, raw_split]


/-! ### Sheared differential -/

def W : R.lane n ⟶ R.lane n := (Recipe.w s n).eval R

lemma W_eq :
    R.W s n = -(R.residual n ≫ R.upSwap n ≫ R.toOld s n) := by
  rw [W, Recipe.w, Recipe.wRaw, Fan.eval_comp, Fan.eval_neg, Fan.eval_comp, comp_neg]
  rfl

@[reassoc] lemma pivot :
    R.residual n ≫ R.hop s n ≫ R.toOld s n = R.residual n - R.W s n := by
  rw [hop, Category.assoc, latch_toOld, up_eq, add_comp, comp_add,
    ← Category.assoc, ← rawOld_eq, rawOld_toOld, W_eq, sub_neg_eq_add]

lemma new_new :
    R.residual n ≫ R.hop s n ≫ R.toNew s n = R.W s n ≫ R.pp s n := by
  rw [toNew_eq, comp_sub, comp_sub, hop_latch_assoc, ← pp_eq]
  rw [pivot_assoc, sub_comp, residual_pp, sub_sub_cancel]

lemma shear :
    R.fromOld s n = R.residual n ≫ R.hop s n + R.W s n ≫ R.rawOld n := by
  have h : R.residual n ≫ R.hop s n =
      R.rawOld n - R.W s n ≫ R.rawOld n + R.pp s n := by
    rw [← R.hop_latch s n, ← R.raw_split s n, comp_add, comp_add,
      hop_latch_assoc, pivot_assoc, sub_comp, residual_rawOld, pp_eq]
  rw [h,fromOld_eq]
  abel

@[reassoc] lemma shear_hop (f : R.FitsRange s) :
    R.fromOld s n ≫ R.hop s (n+1) = R.W s n ≫ R.rawOld n ≫ R.hop s (n+1) := by
  rw [shear, add_comp, Category.assoc, R.hop_sq n f, comp_zero, zero_add, Category.assoc]

lemma eval_u :
    (Recipe.u s n).eval R = R.rawOld n ≫ R.hop s (n+1) ≫ R.toOld s (n+1) := by
  rw [Recipe.u, Fan.eval_comp, Fan.eval_comp, Category.assoc, hop, Category.assoc,
    latch_toOld]
  rfl

lemma eval_j :
    (Recipe.j s n).eval R = R.rawOld n ≫ R.hop s (n+1) ≫ R.residual (n+1+1) := by
  rw [Recipe.j, Recipe.projRawNew, Fan.eval_comp, Fan.eval_comp, Fan.eval_comp, Category.assoc,
    hop, Category.assoc]
  rfl

lemma delta_a (f : R.FitsRange s) :
    (R.delta s).a n = R.fromOld s n ≫ R.hop s (n+1) ≫ R.toOld s (n+1) := by
  change (Recipe.deltaA s n).eval R = _
  rw [Recipe.deltaA, Fan.eval_comp, eval_u, R.shear_hop_assoc s n f]
  rfl

lemma delta_b (f : R.FitsRange s) :
    (R.delta s).b n = R.fromOld s n ≫ R.hop s (n+1) ≫ R.toNew s (n+1) := by
  change (Recipe.deltaB s n).eval R = _
  rw [Recipe.deltaB, Fan.eval_comp, Fan.eval_sub, Fan.eval_comp, eval_u, eval_j,
    Category.assoc, Category.assoc, R.shear_hop_assoc s n f, toNew_eq]
  simp only [comp_sub, hop_latch_assoc]
  rfl

lemma delta_c :
    (R.delta s).c n = R.residual n ≫ R.hop s n ≫ R.toNew s n := by
  rw [new_new]
  exact Fan.eval_comp R (Recipe.w s n) (Recipe.p s n)

lemma delta_p :
    (R.delta s).p n = R.residual n ≫ R.hop s n ≫ R.toOld s n - R.residual n := by
  rw [pivot, sub_right_comm, sub_self, zero_sub]
  exact Fan.eval_neg R (Recipe.w s n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet
