module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Baseline
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CtrlScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.StdScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic

/-!
# Nominal scaling on twists of a whole zone

For placement motion we keep *all nominal twists constant as we move*.
The actual twists at each placement are obtained by scaling and translating
the nominal ones. This file sets up the geometry.

`Scale.cab` is the key case, standing for a band of placements at
each nominal row. Unbounded placements are fine, too: if you include
the log of scale in the actual size parameter, you can afford any scale.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log.Budget

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I J : Type}

lemma basic_lin (w : I → ℝ) : Lin w (basic w).u :=
  ((Lin.const _ 1).add (Lin.refl w).abs).congr fun i => (basic_u _ i).symm

lemma basic_lin_inv (w : I → ℝ) : Lin (basic w).u w := (basic w).v_lin

lemma basic_linLe_reindex {u : I → ℝ} {v : J → ℝ} {f : J → I} (h : Lin v (u ∘ f)) :
    ((basic u).comp f).LinLe (basic v) :=
  (light_basic v).linLe_iff.mpr
    ((basic v).v_lin.trans (h.trans ((basic_lin u).comp f)))

end BSD.Log.Budget

namespace BSD.P6.Motion

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound SharedCat Log

variable {I J I' J' : Type}

abbrev mag (u : I → ℝ) (t : ℝ) (i : I × Cab t) : ℝ := u i.1

@[ext]
structure Scale (u : I → ℝ) (v : J → ℝ) where
  idx : J → I
  lin : Lin v (u ∘ idx)
  place : J → Place
  cost : Lin v (fun j => (place j).cost)

namespace Scale

variable {u : I → ℝ} {v : J → ℝ}
variable (S : Scale u v)

/-- Uniform bounds also flow from nominal to actual sizes. -/
def Proper : Prop := Lin (u ∘ S.idx) v

def cab (u : I → ℝ) (t : ℝ) : Scale u (Budget.basic (mag u t)).u where
  idx := Prod.fst
  lin := Budget.basic_lin_inv (mag u t)
  place x := x.2.1
  cost := (Lin.const _ t).of_le' fun x =>
    (abs_of_nonneg x.2.1.cost_nonneg).le.trans x.2.2

lemma proper_cab (u : I → ℝ) (t : ℝ) : (cab u t).Proper :=
  Budget.basic_lin (mag u t)

@[simp] lemma idx_cab (u : I → ℝ) (t : ℝ) : (cab u t).idx = Prod.fst := rfl
@[simp] lemma place_cab (u : I → ℝ) (t : ℝ) :
    (cab u t).place = fun x => x.2.1 := rfl

lemma lin_logLen : Lin v (fun j => (S.place j).logLen) :=
  S.cost.of_le' fun j => (S.place j).abs_logLen.le

def len : Ctrl v ℝ :=
  ⟨fun j => (S.place j).len, S.lin_logLen.exp⟩

def invLen : Ctrl v ℝ :=
  ⟨fun j => (S.place j).len⁻¹, S.cost.exp.congr fun j => (S.place j).inv_len.symm⟩

@[simp] lemma len_apply (j) : S.len j = (S.place j).len := rfl
@[simp] lemma invLen_apply (j) : S.invLen j = (S.place j).len⁻¹ := rfl

lemma len_nonneg : 0 ≤ S.len := fun j => (S.place j).len_pos.le

lemma invLen_nonneg : 0 ≤ S.invLen := fun j => inv_nonneg.mpr (S.place j).len_pos.le

lemma len_le : S.len ≤ 1 := fun j => (S.place j).len_le

@[simp] lemma inv_mul : S.invLen * S.len = 1 := by
  ext j; simp [(S.place j).len_pos.ne']

@[simp] lemma mul_inv : S.len * S.invLen = 1 := mul_comm .. |>.trans S.inv_mul

section

variable {P : Type*} [AddCommGroup P] [PartialOrder P] [Module ℝ P] [IsOrderedModule ℝ P]
  [Controls P] [ControlsSMul P]

/-- Scale nominal lengths, widths, poles and seams. -/
def sc : Ctrl u P →+o Ctrl v P where
  toFun x := S.len • Ctrl.reindex S.idx S.lin x
  map_zero' := by rw [map_zero,smul_zero]
  map_add' _ _ := by rw [map_add,smul_add]
  monotone' _ _ h j := smul_le_smul_of_nonneg_left (h _) (S.place j).len_pos.le

@[simp] lemma sc_apply (x : Ctrl u P) (j : J) :
    S.sc x j = (S.place j).len • x (S.idx j) := rfl

lemma sc_eq (x : Ctrl u P) :
    S.sc x = S.len • Ctrl.reindex S.idx S.lin x := rfl

end

lemma sc_rev (x : Ctrl u Seam) : S.sc (rev x) = rev (S.sc x) :=
  Ctrl.ext (funext fun _ => (rev_smul ..).symm)

lemma sc_mass_seam (x : Ctrl u Seam) : S.sc (mass x) = mass (S.sc x) :=
  Ctrl.ext (funext fun _ => (mass_smul ..).symm)

lemma sc_mass_pole (x : Ctrl u Pole) : S.sc (mass x) = mass (S.sc x) :=
  Ctrl.ext (funext fun _ => (mass_smul ..).symm)

def geo : GeoMap (Ctrl u Pole) (Ctrl u Seam) (Ctrl v Pole) (Ctrl v Seam) where
  pole := S.sc
  seam := S.sc
  scale := S.sc
  mass_pole _ := (S.sc_mass_pole _).symm
  mass_seam _ := (S.sc_mass_seam _).symm
  rev_seam := S.sc_rev
  null_seam _ h _ := smul_mem_nulls _ (h _)
  apart_seam _ _ h _ := Seam.apart_smul_both _ _ (h _)

lemma geo_apart : S.geo.PreservesApart :=
  fun _ _ h _ => Pole.apart_smul_both _ _ (h _)

def dock (j : J) : ℝ → Dock := (S.place j).dock

variable (R : Realization) (s : Finset ℝ)

def shift : NT v s :=
  Twist.rectangle (fun a => Dock.offsetC R v (fun j => S.dock j a))

@[simp] lemma pole_shift (a) :
    (S.shift R s).pole a = Dock.offsetC R v (fun j => S.dock j a) := rfl

@[simp] lemma seam_shift : (S.shift R s).seam = 0 := rfl

@[simp] lemma width_shift : (S.shift R s).width = 0 := by
  ext a j
  simp [shift]

lemma null_shift : (S.shift R s).Null := by simp [Twist.Null]

/-- Nominal to actual twists. -/
def tau : TMap (NT u s) (NT v s) :=
  (TMap.ofHom S.geo.twistHom).shift (S.shift R s)

lemma tau_lin (x : NT u s) :
    (S.tau R s).lin x = S.len • x.reindex S.idx S.lin := rfl

lemma tau_apply (x : NT u s) :
    S.tau R s x = S.len • x.reindex S.idx S.lin + S.shift R s := rfl

variable {s}

lemma tau_zero : S.tau R s 0 = S.shift R s := by simp [tau_apply]

@[simp] lemma pole_lin (x : NT u s) (a) :
    ((S.tau R s).lin x).pole a = S.sc (x.pole a) := rfl

@[simp] lemma seam_lin (x : NT u s) (a b) :
    ((S.tau R s).lin x).seam a b = S.sc (x.seam a b) := rfl

@[simp] lemma pole_tau (x : NT u s) (a) :
    (S.tau R s x).pole a =
      S.sc (x.pole a) + Dock.offsetC R v (fun j => S.dock j a) := rfl

lemma seam_tau_eq (x : NT u s) :
    (S.tau R s x).seam = ((S.tau R s).lin x).seam :=
  add_zero _

@[simp] lemma seam_tau (x : NT u s) (a b) :
    (S.tau R s x).seam a b = S.sc (x.seam a b) := by rw [seam_tau_eq]; rfl

@[simp] lemma lin_unary (a : ↥s) (x : Ctrl u Pole) :
    (S.tau R s).lin (.unary a x) = .unary a (S.sc x) := by
  rw [tau_lin,Twist.reindex_unary,← Twist.unary_smul]
  rfl

@[simp] lemma lin_pair (a b : ↥s) (x : Ctrl u Seam) :
    (S.tau R s).lin (.pair a b x) = .pair a b (S.sc x) := by
  rw [tau_lin,Twist.reindex_pair,← Twist.pair_smul]
  rfl

@[simp] lemma lin_rectangle (x : ↥s → Ctrl u Pole) :
    (S.tau R s).lin (.rectangle x) = .rectangle (fun a => S.sc (x a)) := by
  rw [tau_lin,Twist.reindex_rectangle,← Twist.rectangle_smul]
  rfl

lemma tau_reference :
    S.tau R s (reference R u s) = baseline R v s S.dock := by
  refine Twist.ext rfl ?_
  rw [seam_tau_eq, reference, Twist.base, lin_rectangle]
  rfl

@[simp] lemma width_lin (x : NT u s) (a) :
    ((S.tau R s).lin x).width a = S.sc (x.width a) :=
  S.geo.width x a

@[simp] lemma width_tau (x : NT u s) (a) :
    (S.tau R s x).width a = S.sc (x.width a) := by
  rw [tau_apply, Twist.width_add, width_shift, add_zero]
  exact S.width_lin R x a

lemma null_tau {x : NT u s} (h : x.Null) : (S.tau R s x).Null := by
  rw [Twist.Null,seam_tau_eq]
  exact fun _ _ => S.geo.null_seam (h _ _)

lemma wideWith_tau {x : NT u s} {m} (h : x.WideWith m) :
    (S.tau R s x).WideWith (fun a => S.sc (m a)) := by
  have h' := h.map S.geo
  rw [tau_apply]
  exact h'.add_null (S.null_shift R s) (by rw [width_shift])

lemma wide_tau {x : NT u s} (h : x.Wide) : (S.tau R s x).Wide := by
  have h' := h.map S.geo
  rw [tau_apply]
  exact h'.add_null (S.null_shift R s) (by rw [width_shift])

lemma lin_extend {t : Finset ℝ} (e : ↥s ↪ ↥t) (x : NT u s) :
    (S.tau R t).lin (x.extend e) = ((S.tau R s).lin x).extend e := by
  rw [tau_lin, tau_lin, Twist.reindex_extend, Twist.extend_smul]

lemma restrict_tau {t : Finset ℝ} (h : s ⊆ t) (x : NT u t) :
    (S.tau R t x).restrict (incZone h) = S.tau R s (x.restrict (incZone h)) :=
  rfl

lemma tau_glue {t w : Finset ℝ} (h : SplitZone s t w) (x : NT u s) (y : NT u t) :
    S.tau R w (h.glue x y) = h.glue (S.tau R s x) (S.tau R t y) := by
  change (S.tau R w).lin _ + S.shift R w =
    h.glue ((S.tau R s).lin x + _) ((S.tau R t).lin y + _)
  have : h.glue (S.shift R s) (S.shift R t) = S.shift R w :=
    h.rectangle_glue (fun a => Dock.offsetC R v (fun j => S.dock j a))
  rw [SplitZone.glue_add,this,SplitZone.glue,map_add,lin_extend,lin_extend]
  rfl

lemma eval_tau (x : NT u s) (j) :
    (S.tau R s x).eval j =
      (S.place j).len • x.eval (S.idx j) +
      Twist.rectangle (fun a : ↥s => (S.dock j a).offset R) := by
  simp [tau_apply, shift]

variable {u' : I' → ℝ} {v' : J' → ℝ}

/-- Compatibility under reindexing both the nominal and actual families. -/
structure Lift (T : Scale u' v') (n : I' → I) (p : J' → J) : Prop where
  nominal : Lin u' (u ∘ n)
  actual : Lin v' (v ∘ p)
  idx (j) : S.idx (p j) = n (T.idx j)
  place (j) : S.place (p j) = T.place j

namespace Lift

variable {S} {T : Scale u' v'} {n : I' → I} {p : J' → J}
variable (h : S.Lift T n p)
include h

lemma dock (j : J') : S.dock (p j) = T.dock j := congrArg _ (h.place j)

lemma len : Ctrl.reindex p h.actual S.len = T.len := by
  ext j
  exact congrArg Place.len (h.place j)

lemma sc {P : Type*} [AddCommGroup P] [PartialOrder P] [Module ℝ P] [IsOrderedModule ℝ P]
    [Controls P] [ControlsSMul P] (x : Ctrl u P) :
    Ctrl.reindex p h.actual (S.sc x) = T.sc (Ctrl.reindex n h.nominal x) := by
  ext j
  simp [h.idx,h.place]

lemma tau (x : NT u s) :
    (S.tau R s x).reindex p h.actual = T.tau R s (x.reindex n h.nominal) := by
  apply Twist.ext_eval
  intro j
  simp [eval_tau,h.idx,h.place,h.dock]

lemma lin (x : NT u s) :
    ((S.tau R s).lin x).reindex p h.actual = (T.tau R s).lin (x.reindex n h.nominal) := by
  apply Twist.ext_eval
  intro j
  simp [tau_lin,h.idx,h.place]

omit h

lemma cabRow (n : I' → I) (hn : Lin u' (u ∘ n)) (t : ℝ) :
    (cab u t).Lift (cab u' t) n (Prod.map n id) :=
  ⟨hn, (Budget.basic_linLe_reindex (u := mag u t) (v := mag u' t) (f := Prod.map n id)
    (hn.comp Prod.fst)).lin, fun _ => rfl, fun _ => rfl⟩

end Lift

lemma Proper.cofinal {S : Scale u v} (h : S.Proper) (w : Ctrl v ℝ) :
    ∃ x : Ctrl u ℝ, w ≤ S.sc x := by
  obtain ⟨C,_,hw⟩ := ((S.invLen*w).expLin.mono h).bound
  exact ⟨⟨_, (((Lin.const u 1).add (Lin.refl u).abs).const_mul C).exp⟩, fun j =>
    (inv_mul_le_iff₀ (S.place j).len_pos).mp ((le_abs_self _).trans (hw j))⟩

end Scale
end BSD.P6.Motion

end OAI.NumberTheory.BirchSwinnertonDyer
