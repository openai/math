module

public import OAI.Analysis.Calculus.JetBounds.BoundedUniformContinuity
public import OAI.Analysis.VectorCalculus.ScopedInstances
public import OAI.Analysis.VectorCalculus.DifferentialOperators
public import OAI.Analysis.AsymptoticField.ValuationHistory.HistorySpaces

/-!
# Smooth payloads

* `Sm m`: smooth bounded vector fields on ℝ³ with bounded derivatives of all
  orders. Use `bcNorm m`, measuring derivatives through order `m`.
* `Pkt m R`: those supported in the closed ball about zero with radius `R`
  and closed as two-forms (i.e. divergence free).
* `Breeze m`: càdlàg histories (including limits at infinity) of smooth
  fields. Demand càdlàg in every finite grade; sup norm in grade `m`.
* `PktStream m R`: histories which take packet values.

`Sm` and `Breeze` take an optional parameter specifying a linear constraint
(e.g. periodicity). `Pkt` and `PktStream` are abbreviations for these
spaces with the packet constraint.

We do not assume completeness.

The explicit `noncomputable` annotations here avoid compiler issues.
-/

open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open Set
open scoped ContDiff FastVector FastNormed

/-! ## Fields -/

/-- Optional linear constraint on smooth fields. -/
structure Sm.Mask where
  allows : (R3 → R3) → Prop
  zero : allows 0
  add {f g} : Differentiable ℝ f → Differentiable ℝ g → allows f → allows g → allows (f + g)
  smul (a : ℝ) {f} : allows f → allows (a • f)

/-- Default: no constraint. -/
def Sm.Mask.clear : Mask where
  allows _ := True
  zero := trivial
  add _ _ _ _ := trivial
  smul _ _ _ := trivial

/-- Smooth fields as a subspace of `BUC m`. -/
noncomputable def smSub (m : ℕ) (p : Sm.Mask) : Submodule ℝ (BUC m R3 R3) where
  carrier := {f | (∀ k, BoundedContDiff k (⇑f)) ∧ p.allows f}
  zero_mem' := ⟨fun _ => .const 0, p.zero⟩
  add_mem' hf hg := ⟨fun k => (hf.1 k).add (hg.1 k),
    p.add ((hf.1 1).contDiff.differentiable (by simp))
      ((hg.1 1).contDiff.differentiable (by simp)) hf.2 hg.2⟩
  smul_mem' a _ hf := ⟨fun k => (hf.1 k).const_smul a, p.smul a hf.2⟩

/-- Smooth bounded fields with all derivatives bounded;
normed through order `m`. -/
def Sm (m : ℕ) (p : Sm.Mask := .clear) : Type := smSub m p

namespace Sm

variable {m : ℕ} {p : Mask}

instance : NormedAddCommGroup (Sm m p) :=
  inferInstanceAs (NormedAddCommGroup (smSub m p))

instance : NormedSpace ℝ (Sm m p) :=
  inferInstanceAs (NormedSpace ℝ (smSub m p))

def buc : Sm m p →ₗᵢ[ℝ] BUC m R3 R3 := (smSub m p).subtypeₗᵢ

instance : FunLike (Sm m p) R3 R3 where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

variable (f g : Sm m p) (x : R3)

@[simp] theorem coe_buc : ⇑(buc f) = f := rfl

@[ext] theorem ext {f g : Sm m p} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

theorem norm_eq : ‖f‖ = bcNorm m (⇑f) := rfl

theorem bc (k : ℕ) : BoundedContDiff k (⇑f) := f.2.1 k

theorem contDiff : ContDiff ℝ ∞ f :=
  contDiff_infty.mpr fun k => (f.bc k).contDiff

theorem differentiable : Differentiable ℝ f := f.contDiff.differentiable (by decide)
theorem continuous : Continuous f := f.contDiff.continuous

theorem bound : JetBoundOn m 1 1 f univ ‖f‖ := (f.bc m).bound

theorem jet : JetBoundAt m 1 1 f x ‖f‖ := f.bound x trivial

theorem norm_apply_le : ‖f x‖ ≤ ‖f‖ := (f.jet x).norm_le

theorem norm_le_iff {c : ℝ} : ‖f‖ ≤ c ↔ JetBoundOn m 1 1 f univ c :=
  ⟨f.bound.weaken, fun h => h.sup_le univ_nonempty⟩

@[simp] theorem zero_apply : (0 : Sm m p) x = 0 := rfl
@[simp] theorem add_apply : (f + g) x = f x + g x := rfl
@[simp] theorem neg_apply : (-f) x = -f x := rfl
@[simp] theorem sub_apply : (f - g) x = f x - g x := rfl
@[simp] theorem smul_apply (a : ℝ) : (a • f) x = a • f x := rfl

theorem allowed : p.allows f := f.2.2

def mk (f : R3 → R3) (hf : ∀ k, BoundedContDiff k f) : Sm m :=
  ⟨BUC.ofBC (hf _), hf, trivial⟩

@[simp] theorem coe_mk (f hf) : ⇑(mk f hf : Sm m) = f := rfl

def const (x : R3) : Sm m :=
  mk _ fun _ => .const x

@[simp] theorem const_apply (y : R3) : (const x : Sm m) y = x := rfl

@[simp] theorem norm_const : ‖(const x : Sm m)‖ = ‖x‖ :=
  BUC.norm_const (k := m) (E := R3) x

/-- Change the grade used in the norm. -/
def atOrder (k : ℕ) (f : Sm m p) : Sm k p :=
  ⟨BUC.ofBC (f.bc _), f.2⟩

@[simp] theorem coe_atOrder (k : ℕ) : ⇑(f.atOrder k) = f := rfl
@[simp] theorem atOrder_self : f.atOrder m = f := rfl
@[simp] theorem atOrder_atOrder (k l : ℕ) : (f.atOrder k).atOrder l = f.atOrder l := rfl
@[simp] theorem zero_atOrder (k : ℕ) : (0 : Sm m p).atOrder k = 0 := rfl
@[simp] theorem add_atOrder (k : ℕ) : (f + g).atOrder k = f.atOrder k + g.atOrder k := rfl
@[simp] theorem neg_atOrder (k : ℕ) : (-f).atOrder k = -f.atOrder k := rfl
@[simp] theorem sub_atOrder (k : ℕ) : (f - g).atOrder k = f.atOrder k - g.atOrder k := rfl
@[simp] theorem smul_atOrder (a : ℝ) (k : ℕ) : (a • f).atOrder k = a • f.atOrder k := rfl

theorem norm_atOrder_le {k : ℕ} (h : k ≤ m) : ‖f.atOrder k‖ ≤ ‖f‖ :=
  (f.bc m).bcNorm_mono h (subset_refl _)

theorem norm_atOrder_mono : Monotone fun k => ‖f.atOrder k‖ :=
  fun _ _ h => (f.atOrder _).norm_atOrder_le h

set_option backward.isDefEq.respectTransparency false in
/-- Lower the grade continuously. -/
def lower {k : ℕ} (h : k ≤ m) : Sm m p →L[ℝ] Sm k p :=
  ({ toFun := atOrder k, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl } : Sm m p →ₗ[ℝ] Sm k p).mkContinuous 1 fun f => by
    simpa using f.norm_atOrder_le h

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem lower_apply {k : ℕ} (h : k ≤ m) : lower h f = f.atOrder k := rfl

def eval (x : R3) : Sm m p →L[ℝ] R3 :=
  (BUC.evalCLM ℝ x).comp buc.toContinuousLinearMap

@[simp] theorem eval_apply : eval x f = f x := rfl

/-- Impose an additional constraint. -/
def mask (p : Mask) (f : Sm m) (h : p.allows f) : Sm m p :=
  ⟨f.1, f.bc, h⟩

/-- Forget the constraint. -/
def toSm (f : Sm m p) : Sm m := ⟨f.1, f.bc, trivial⟩

def incl : Sm m p →ₗᵢ[ℝ] Sm m where
  toFun := toSm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp] theorem incl_apply : incl f = f.toSm := rfl

@[simp] theorem coe_toSm : ⇑(f.toSm) = f := rfl

@[simp] theorem norm_toSm : ‖f.toSm‖ = ‖f‖ := rfl

@[simp] theorem toSm_zero : (0 : Sm m p).toSm = 0 := rfl
@[simp] theorem toSm_add : (f + g).toSm = f.toSm + g.toSm := rfl
@[simp] theorem toSm_neg : (-f).toSm = -f.toSm := rfl
@[simp] theorem toSm_sub : (f - g).toSm = f.toSm - g.toSm := rfl
@[simp] theorem toSm_smul (a : ℝ) : (a • f).toSm = a • f.toSm := rfl

@[simp] theorem toSm_atOrder (k : ℕ) :
    (f.atOrder k).toSm = f.toSm.atOrder k := rfl

end Sm

/-- Constraint: closed as two-form and supported in a given ball. -/
noncomputable def Sm.Mask.packet (R : ℝ) : Mask where
  allows f := coordDivergence f = 0 ∧ Function.support f ⊆ Metric.closedBall 0 R
  zero := ⟨coordDivergence_op.zero, fun _ h => (h rfl).elim⟩
  add hf hg h k := ⟨by
    funext x
    rw [coordDivergence_op.add_pi (hf x) (hg x), h.1, k.1, Pi.zero_apply, add_zero],
    (Function.support_add ..).trans (union_subset h.2 k.2)⟩
  smul a f h := ⟨by rw [coordDivergence_op.const_smul_pi, h.1, smul_zero],
    (Function.support_const_smul_subset ..).trans h.2⟩

/-- Smooth solenoidal packet supported about the origin, measured in grade `m`. -/
abbrev Pkt (m : ℕ) (R : ℝ) := Sm m (.packet R)

namespace Pkt

variable {m : ℕ} {R : ℝ} (f : Pkt m R)

theorem divg_eq_zero : coordDivergence f = 0 := f.allowed.1
theorem support_subset : Function.support f ⊆ Metric.closedBall 0 R := f.allowed.2

theorem vanishes {x : R3} (h : R < ‖x‖) : f x = 0 :=
  not_not.mp fun hn => h.not_ge (by simpa using f.support_subset hn)

def mk (f : Sm m) (hd : coordDivergence f = 0) (hs : Function.support f ⊆ Metric.closedBall 0 R) :
    Pkt m R :=
  f.mask _ ⟨hd, hs⟩

@[simp] theorem mk_toSm (f hd hs) : (mk f hd hs : Pkt m R).toSm = f := rfl
@[simp] theorem coe_mk (f hd hs) : ⇑(mk f hd hs : Pkt m R) = f := rfl

end Pkt

/-! ## Histories -/

/-- Smooth-in-space histories as a subspace of cadenced histories at grade `m`. -/
noncomputable def breezeSub (m : ℕ) (p : Sm.Mask) : Submodule ℝ (Cad (Sm m)) where
  carrier := {f | (∀ k, IsCad fun t => (f t).atOrder k) ∧ ∀ t, p.allows (f t)}
  zero_mem' := ⟨fun _ => .const 0, fun _ => p.zero⟩
  add_mem' hf hg := ⟨fun k => (hf.1 k).add (hg.1 k),
    fun t => p.add (Sm.differentiable _) (Sm.differentiable _) (hf.2 t) (hg.2 t)⟩
  smul_mem' a _ hf := ⟨fun k =>
    (hf.1 k).map (g := fun x => a • x) (continuous_id.const_smul a),
    fun t => p.smul a (hf.2 t)⟩

/-- Càdlàg histories at all grades; sup norm at grade `m`.
With a mask: impose its constraint on the field at each time. Still
measure càdlàg in the ambient smooth field spaces (not requiring limit
values to obey arbitrary masks). -/
def Breeze (m : ℕ) (p : Sm.Mask := .clear) : Type := breezeSub m p

namespace Breeze

variable {m : ℕ} {p : Sm.Mask}

instance : NormedAddCommGroup (Breeze m p) :=
  inferInstanceAs (NormedAddCommGroup (breezeSub m p))

instance : NormedSpace ℝ (Breeze m p) :=
  inferInstanceAs (NormedSpace ℝ (breezeSub m p))

def cad : Breeze m p →ₗᵢ[ℝ] Cad (Sm m) := (breezeSub m p).subtypeₗᵢ

instance : FunLike (Breeze m p) ℝ (Sm m) where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

variable (f g : Breeze m p) (t : ℝ)

@[simp] theorem coe_cad : ⇑(cad f) = f := rfl

theorem isCad : IsCad f := (cad f).isCad

@[ext] theorem ext {f g : Breeze m p} (h : ∀ t, f t = g t) : f = g := DFunLike.ext _ _ h

theorem isCad_all (k : ℕ) : IsCad (fun t => (f t).atOrder k) := f.2.1 k

theorem norm_apply_le : ‖f t‖ ≤ ‖f‖ := (cad f).norm_apply_le t

theorem norm_le_iff {c : ℝ} : ‖f‖ ≤ c ↔ ∀ t, ‖f t‖ ≤ c :=
  Cad.norm_le_iff (f := cad f)

@[simp] theorem zero_apply : (0 : Breeze m p) t = 0 := rfl
@[simp] theorem add_apply : (f + g) t = f t + g t := rfl
@[simp] theorem neg_apply : (-f) t = -f t := rfl
@[simp] theorem sub_apply : (f - g) t = f t - g t := rfl
@[simp] theorem smul_apply (a : ℝ) : (a • f) t = a • f t := rfl

theorem allowed : p.allows (f t) := f.2.2 t

def mk (f : ℝ → Sm m) (hf : ∀ k, IsCad fun t => (f t).atOrder k) : Breeze m :=
  ⟨Cad.mk f (hf m), hf, fun _ => trivial⟩

@[simp] theorem coe_mk (f hf) : ⇑(mk f hf : Breeze m) = f := rfl

/-- Change the grade used in the norm. -/
def atOrder (k : ℕ) (f : Breeze m p) : Breeze k p :=
  ⟨Cad.mk _ (f.isCad_all k), f.2⟩

@[simp] theorem atOrder_apply (k : ℕ) : f.atOrder k t = (f t).atOrder k := rfl
@[simp] theorem atOrder_self : f.atOrder m = f := rfl
@[simp] theorem atOrder_atOrder (k l : ℕ) : (f.atOrder k).atOrder l = f.atOrder l := rfl
@[simp] theorem zero_atOrder (k : ℕ) : (0 : Breeze m p).atOrder k = 0 := rfl
@[simp] theorem add_atOrder (k : ℕ) : (f + g).atOrder k = f.atOrder k + g.atOrder k := rfl
@[simp] theorem neg_atOrder (k : ℕ) : (-f).atOrder k = -f.atOrder k := rfl
@[simp] theorem sub_atOrder (k : ℕ) : (f - g).atOrder k = f.atOrder k - g.atOrder k := rfl
@[simp] theorem smul_atOrder (a : ℝ) (k : ℕ) : (a • f).atOrder k = a • f.atOrder k := rfl

theorem norm_atOrder_le {k : ℕ} (h : k ≤ m) : ‖f.atOrder k‖ ≤ ‖f‖ :=
  (norm_le_iff _).mpr fun t => ((f t).norm_atOrder_le h).trans (f.norm_apply_le t)

/-- Forget the constraint. -/
def incl : Breeze m p →ₗᵢ[ℝ] Breeze m where
  toFun x := ⟨x.1, x.isCad_all, fun _ => trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

end Breeze

/-- Histories valued in packets. Norm: as for other `Breeze`s, the
sup norm at grade `m`. Evaluation gives an ambient field; use
`f.pkt t` to retrieve as a packet in its own right. -/
abbrev PktStream (m : ℕ) (R : ℝ) := Breeze m (.packet R)

namespace PktStream

variable {m : ℕ} {R : ℝ} (f : PktStream m R) (t : ℝ)

theorem divg_eq_zero : coordDivergence (f t) = 0 := (f.allowed t).1

theorem support_subset : Function.support (f t) ⊆ Metric.closedBall 0 R := (f.allowed t).2

def pkt : Pkt m R := Pkt.mk (f t) (f.divg_eq_zero t) (f.support_subset t)

@[simp] theorem toSm_pkt : (f.pkt t).toSm = f t := rfl
@[simp] theorem coe_pkt : ⇑(f.pkt t) = f t := rfl
@[simp] theorem norm_pkt : ‖f.pkt t‖ = ‖f t‖ := rfl

def mk (f : Breeze m) (hd : ∀ t, coordDivergence (f t) = 0)
    (hs : ∀ t, Function.support (f t) ⊆ Metric.closedBall 0 R) :
    PktStream m R :=
  ⟨f.1, f.isCad_all, fun t => ⟨hd t, hs t⟩⟩

@[simp] theorem coe_mk (f hd hs) : ⇑(mk f hd hs : PktStream m R) = f := rfl

end PktStream

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
