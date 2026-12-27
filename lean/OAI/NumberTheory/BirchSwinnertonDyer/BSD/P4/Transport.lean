module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Macro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Color
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOpAxes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Word transport (syntax)

* `Spoke.transport w i j x y`: atom moving word x from leaf i
  to word y at root j, on the edge. Pays standard charge
  on root; key uses reversed spelling, matching the letter tran macro.
* `Spoke.go`: handles also i = j (free).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 SharedCat Ribbon

variable {I J L : Type}

namespace Wrd.Match

variable {r : Letter → ℝ → ℝ → Prop} {x y : Wrd Unit}

lemma coeff_eq (h : Match r x y) : x.coeff = y.coeff := by
  rw [← x.coeff_bare, ← y.coeff_bare, h.bare_eq]

lemma isEquivariant (h : Match r x y) :
    x.coeff.IsEquivariant y.coeff (align x.ι y.ι) := by
  change x.coeff.IsEquivariant y.coeff (align x.coeff.ι y.coeff.ι)
  rw [h.coeff_eq,align_self]
  simp [Coeff.IsEquivariant]

end Wrd.Match

namespace Spoke

variable (w : Spoke) (i j : I) (x y : Wrd Unit)

def seamCut : Cut Seam := ⟨w.seam,w.seam_nonneg⟩

@[simp] lemma coe_seamCut : w.seamCut.val = w.seam := rfl

/-- Operation syntax transporting the coefficient word across a
spoke (leaf i to root j). Use with `i ≠ j`, valid spoke and
`w.Switch x y`. -/
@[simps]
def transport :
    WAtom (x.reaxis (fun _ => i)) (y.reaxis (fun _ => j)) where
  key := .edge j i (revCut w.seamCut)
  fee := [(j, Pole.uniform (w.charge x), 0)]
  mat p g := (align x.ι y.ι).castInt _ * x.coeff.act p g

open Classical in
/-- Like `transport` for i ≠ j, free change in place for i = j. -/
def go :
    WAtom (x.reaxis (fun _ => i)) (y.reaxis (fun _ => j)) :=
  if i = j then WAtom.coeff _ _ (align x.ι y.ι)
  else w.transport i j x y

@[simp] lemma go_same : w.go i i x y =
      WAtom.coeff (x.reaxis (fun _ => i)) (y.reaxis (fun _ => i)) (align x.ι y.ι) := by simp [go]

lemma go_move {i j : I} (h : i ≠ j) :
    w.go i j x y = w.transport i j x y := by simp [go,h]

variable (p : Nat.Primes) (g : I → GQ)

@[simp] lemma cost_transport :
    (w.transport i j x y).cost = LegTwist.unary j (Pole.uniform (w.charge x)) := by
  simp [WAtom.cost]

lemma cost_go (hw : i = j → w = 0) :
    (w.go i j x y).cost = LegTwist.unary j (Pole.uniform (w.charge x)) := by
  unfold go
  split
  next h => simp [hw h]
  exact w.cost_transport ..

lemma mat_transport :
    (w.transport i j x y).op.mat p g =
      (align x.ι y.ι).castInt _ * x.coeff.act p (g j / g i) := rfl

lemma mat_go :
    (w.go i j x y).op.mat p g =
      (align x.ι y.ι).castInt _ * x.coeff.act p (g j / g i) := by
  by_cases h : i = j
  · subst j
    simp
  rw [w.go_move x y h,w.mat_transport]

lemma axes_transport :
    (w.transport i j x y).axes ⊆ {i,j} := by
  simp [WAtom.axes, Set.insert_subset_iff, Set.union_subset_iff, Set.image_subset_iff]

lemma axes_go :
    (w.go i j x y).axes ⊆ {i,j} := by
  unfold go
  split
  · simp [WAtom.axes, Set.union_subset_iff, Set.image_subset_iff]
  exact w.axes_transport ..

lemma reaxis_transport (σ : I → J) :
    ((w.transport i j x y).op.reaxis σ).box =
      (w.transport (σ i) (σ j) x y).op.box :=
  WOp.atom_box_eq (WW.reaxis_reaxis ..) (WW.reaxis_reaxis ..) rfl rfl (by rfl)

lemma reaxis_go {σ : I → J} (h : Function.Injective σ) :
    ((w.go i j x y).op.reaxis σ).box = (w.go (σ i) (σ j) x y).op.box := by
  by_cases e : i = j
  · subst j
    rw [go_same,go_same]
    exact WOp.atom_box_eq (WW.reaxis_reaxis ..) (WW.reaxis_reaxis ..) rfl rfl (by rfl)
  rw [w.go_move x y e,w.go_move x y (h.ne e),reaxis_transport]

lemma transport_plus (A : Primary) (a b : ℝ) :
    w.transport i j (.ins (.plus A) () a) (.ins (.plus A) () b) =
      WAtom.tran A j i b a (revCut w.seamCut) true (Pole.uniform (w.cost A)) := by
  refine WAtom.ext rfl rfl ?_
  funext p g
  change (align A.obj.ι A.obj.ι).castInt _ * A.obj.act p g = _
  rw [align_self,Matrix.castInt_one,Matrix.one_mul]
  rfl

variable (d : WW L) (a b : L → ℝ)

lemma transport_stage :
    (w.transport i j (d.stage a) (d.stage b)).op.mat p g =
      d.coeff.act p (g j / g i) := by
  rw [mat_transport]
  unfold WW.stage
  rw [WW.coeff_act_map]
  change (align d.ι d.ι).castInt _ * _ = _
  rw [align_self,Matrix.castInt_one,Matrix.one_mul]

lemma go_stage :
    (w.go i j (d.stage a) (d.stage b)).op.mat p g =
      d.coeff.act p (g j / g i) := by
  rw [mat_go]
  exact w.transport_stage ..

end Spoke

namespace Wrd.Match

variable {r : Letter → ℝ → ℝ → Prop} {x y : Wrd Unit}
variable (w : Spoke) (i j : I) (p : Nat.Primes) (g : I → GQ)

lemma denorm_go (h : Match r x y) :
    y.coeff.act p (g j) * (align x.ι y.ι).castInt _ * x.coeff.act p (g i)⁻¹ =
      (w.go i j x y).op.mat p g := by
  rw [Spoke.mat_go, h.isEquivariant, Matrix.mul_assoc, ← map_mul, div_eq_mul_inv]

lemma norm_go (h : Match r x y) :
    y.coeff.act p (g j)⁻¹ * (w.go i j x y).op.mat p g * x.coeff.act p (g i) =
      (align x.ι y.ι).castInt _ := by
  rw [← h.denorm_go, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel,
    map_one, Matrix.one_mul, Matrix.mul_assoc]
  erw [← map_mul (x.coeff.act p) (g i)⁻¹ (g i), inv_mul_cancel, map_one, Matrix.mul_one]

end Wrd.Match

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
