module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Tape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import Mathlib.Tactic.Module

/-!
# Normalizing the central Jet

The goal is to make metric observations constant in time (modulo terms
quadratic in spatial radius). We construct the necessary change of
coordinates, at jet level, by contracting in a class of time gauges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open ZoomCalc Ext Ext.EE.Spot Wave Wave.Lab Echo Filter
open scoped Matrix

section
variable [Zoom]

abbrev Mat := KMat 3 3

/-- Action of a change of coordinates on jet data.
* `p`: time Jacobian
* `A`: space Jacobian
(the other two Jacobian blocks vanish)
* `R`: time derivative of space Jacobian
* `H`: space Hessian of time coordinate -/
def warp (p : K) (A R H : Mat) (j : Trip) : Trip :=
  (p^2 * j.1,
   Aᵀ * j.2.1 * A,
   (p * j.1) • H + Aᵀ * j.2.1 * R + p • (Aᵀ * j.2.2 * A))

theorem warp_add (p : K) (A R H : Mat) (j k : Trip) :
    warp p A R H (j+k) = warp p A R H j + warp p A R H k := by
  simp only [warp, Prod.fst_add, Prod.snd_add, mul_add, add_smul, add_mul, smul_add]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [Prod.snd_add]
  abel

def base : Trip := (-1, (4:K) • 1, 0)

theorem base_eq : base = calm 1 0 := by
  have e : skewAxle 0 = 0 := by
    ext i j
    change Collar.spin 0 _ i = 0
    simp [Collar.spin]
  rw [calm, one_pow, e, smul_zero, base]

namespace Cusp

def sym (X : Mat) := X + Xᵀ

def lin (p : K) (X R H : Mat) : Trip :=
  (-(2 * p), (4:K) • sym X, -(sym H) + (4:K) • R)

def quad (p : K) (X R H : Mat) : Trip :=
  (-(p*p), (4:K) • (Xᵀ * X), -(p • sym H) + (4:K) • (Xᵀ * R))

theorem warp_base (p : K) (X R H : Mat) :
    warp (1+p) (1+X) R (sym H) base = base + lin p X R H + quad p X R H := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [warp, base, lin, quad, sym, Prod.fst_add, Prod.snd_add]
  · ring
  · rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.mul_smul, mul_one,
      Matrix.smul_mul, add_mul, one_mul, mul_add, mul_one]
    simp only [smul_add]
    abel
  · rw [mul_zero, zero_mul, smul_zero, add_zero, Matrix.transpose_add,
      Matrix.transpose_one, Matrix.mul_smul, mul_one, Matrix.smul_mul,
      add_mul _ _ R, one_mul, mul_neg_one, neg_smul, add_smul, one_smul]
    rw [smul_add (4:K)]
    abel

/-! ## Normalization problem -/

abbrev Paths := K → Trip

def T (u : Paths) : K → K := fun t => (u t).1
def B (u : Paths) : K → Mat := fun t => (u t).2.1
def D (u : Paths) : K → Mat := fun t => (u t).2.2
def dt {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (f : K → A) (t) := difZ f t 1

/-- Metric jet in gauge `u`. The chart has time and space components
`t + T + xᵀ D x` and `x + Bx` respectively. -/
def goal (j u : Paths) : Paths := fun t =>
  warp (1 + dt (T u) t) (1 + B u t) (dt (B u) t) (sym (D u t))
    (j (t + T u t))

def L (u : Paths) : Paths := fun t => lin (dt (T u) t) (B u t) (dt (B u) t) (D u t)

def target (j u : Paths) : Paths := fun t => base + L u t - goal j u t

theorem target_eq (j u : Paths) (t) :
    target j u t =
      -quad (dt (T u) t) (B u t) (dt (B u) t) (D u t) -
      warp (1 + dt (T u) t) (1 + B u t) (dt (B u) t) (sym (D u t))
        (j (t + T u t) - base) := by
  rw [target, goal, L]
  conv => lhs; rw [← add_sub_cancel base (j (t + T u t))]
  rw [warp_add, warp_base]
  abel

def skew (X : Mat) := X - Xᵀ

/-- Resolvent for the linearization, modulo constant shift. -/
def solve (y : Paths) : Paths := fun t =>
  ((-(2:K)⁻¹) • Bell.part (T y) t,
    (8:K)⁻¹ • (B y t + skew (Bell.part (D y) t)),
    (4:K)⁻¹ • (dt (B y) t - sym (D y t)))

def blockMean (y : Paths) : Trip :=
  (Bell.mean (T y), 0, (2:K)⁻¹ • skew (Bell.mean (D y)))

def step (j u : Paths) : Paths := solve (target j u)

def Sym (j : Paths) : Prop := ∀ t, (B j t)ᵀ = B j t

theorem sym_sym (X : Mat) : (sym X)ᵀ = sym X := by
  rw [sym, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

theorem skew_skew (X : Mat) : (skew X)ᵀ = -skew X := by
  rw [skew, Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]

theorem target_sym {j : Paths} (h : Sym j) (u : Paths) : Sym (target j u) := by
  intro t
  unfold Sym B at h
  simp only [B, target, base, L, lin, goal, warp, Prod.snd_sub, Prod.snd_add,
    Prod.fst_sub, Prod.fst_add]
  rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_smul, sym_sym, Matrix.transpose_mul,
    Matrix.transpose_mul, h, Matrix.transpose_transpose, mul_assoc]

theorem to_calm (j : Trip) (ht : j.1 < 0) (hb : j.2.1 = (4:K) • 1)
    (hd : j.2.2ᵀ = -j.2.2) :
    ∃ ℓ A, 0 < ℓ ∧ j = calm ℓ A := by
  have h := neg_pos.mpr ht
  let m := (4:K)⁻¹ • j.2.2
  have k : mᵀ = -m := by rw [Matrix.transpose_smul, hd, smul_neg]
  refine ⟨K.sqrt (-j.1), vee m, K.sqrt_pos.mpr h, ?_⟩
  rw [calm, K.sq_sqrt h.le, neg_neg, axle_vee k]
  rw [smul_inv_smul₀ (by norm_num : (4:K) ≠ 0)]
  exact Prod.ext rfl (Prod.ext hb rfl)

theorem blocked (y : Paths) (h : High 0 (Bell.mean (T y))) :
    ∃ ℓ A, 0 < ℓ ∧ base - blockMean y = calm ℓ A := by
  apply to_calm <;> simp only [base, blockMean, Prod.fst_sub, Prod.snd_sub]
  · have e := h.abs_lt ExactPrice.one.low
    rw [abs_one] at e
    exact sub_neg.mpr (abs_lt.mp e).1
  · exact sub_zero _
  · rw [zero_sub, Matrix.transpose_neg, Matrix.transpose_smul, skew_skew, smul_neg]

def skewMap : Mat →ₗ[K] Mat :=
  LinearMap.id - (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap

variable [ArcTheory] {t : K}

theorem sym_dt {y : Paths} (h : HolAt (B y) t) (s : Sym y) :
    (dt (B y) t)ᵀ = dt (B y) t := by
  have e : difZ (fun t => (B y t)ᵀ) t 1 = (dt (B y) t)ᵀ :=
    h.difZ_linear (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap _
  rw [← e, funext s]; rfl

theorem dt_B {y : Paths} (h : HolAt (B y) t) (k : HolAt (Bell.part (D y)) t) :
    dt (B (solve y)) t =
      (8:K)⁻¹ • (dt (B y) t + skew (dt (Bell.part (D y)) t)) := by
  change difZ (fun t => (8:K)⁻¹ • (B y t + skewMap (Bell.part (D y) t))) t 1 = _
  rw [(h.add (k.linear skewMap)).difZ_const_smul, h.difZ_add (k.linear skewMap),
    k.difZ_linear]
  rfl

end Cusp

private theorem lin_solve
    (t tm : K) (b b' d d₀ dm : Mat)
    (s : bᵀ = b) (s' : b'ᵀ = b') :
    Cusp.lin ((-(2:K)⁻¹) • (t - tm)) ((8:K)⁻¹ • (b + Cusp.skew d₀))
      ((8:K)⁻¹ • (b' + Cusp.skew (d-dm)))
      ((4:K)⁻¹ • (b' - Cusp.sym d)) =
      (t - tm, b, d - (2:K)⁻¹ • Cusp.skew dm) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Cusp.lin]
  · rw [smul_eq_mul]; ring
  · rw [Cusp.sym, Matrix.transpose_smul, Matrix.transpose_add, s, Cusp.skew_skew]
    module
  · rw [Cusp.sym, Matrix.transpose_smul, Matrix.transpose_sub, s', Cusp.sym_sym]
    simp only [Cusp.skew, Cusp.sym, Matrix.transpose_sub]
    module

end

/-! ## Picard -/

section
variable [Zoom]

namespace Cusp

theorem step_empty (ℓ A) : step (fun _ => calm ℓ A) 0 = 0 := by
  have h : (skewAxle A)ᵀ = -skewAxle A :=
    Matrix.ext fun i j => axle_skew A j i
  have e : target (fun _ => calm ℓ A) 0 =
      fun _ => (-1 - -(ℓ^2), 0, -((4:K) • skewAxle A)) := by
    funext t
    unfold target L goal dt T B D
    simp only [base, lin, Pi.zero_apply, Prod.fst_zero,
      Prod.snd_zero, difZ_const, add_zero, sym, Matrix.transpose_zero, mul_zero,
      neg_zero, smul_zero, calm, warp, one_pow, one_mul, Matrix.transpose_one,
      mul_one, one_smul, zero_add]
    simp
  rw [step, e]
  funext t
  unfold solve B D T
  simp only [Bell.part_const, skew, Matrix.transpose_zero, dt, difZ_const,
    sym, Matrix.transpose_neg, Matrix.transpose_smul, h, smul_neg, neg_neg,
    neg_add_cancel, sub_zero, add_zero, smul_zero]
  rfl

end Cusp
end

section
variable [Request] [Design] [Block]

namespace Cusp

def result (j : Paths) : Paths := Bell.fix (step j)

theorem result_empty (ℓ A) : result (fun _ => calm ℓ A) = 0 := by
  funext t
  let f := step (fun _ => calm ℓ A)
  have z : f 0 = 0 := step_empty ℓ A
  have c : Convs (fun n => f^[n] 0 t) ((0 : Paths) t) := by
    simp only [Function.iterate_fixed z]
    exact .const _
  exact (Classical.epsilon_spec ⟨_, c⟩).uniq c

end Cusp

variable [Loom] {P : Plan} {k v w p : ℝ}

theorem bell_at {A T : Type} [Reps A T] [Prices A] [Arcs A] {u : K → A}
    (hp : P.Valid k) (h : Bell P v u) (t) :
    HolAt u t :=
  ⟨_, by rw [disc_ray hp]; exact h.hol t⟩

namespace Cusp
variable [BellTheory] [ArcTheory]

theorem solve_eq {y : Paths}
    (hp : P.Valid k) (h : Bell P v y) (s : Sym y) (t) :
    L (solve y) t = y t - blockMean y := by
  have ht : Bell P v (T y) := h.fst
  have hb : Bell P v (B y) := h.snd.fst
  have hd : Bell P v (D y) := h.snd.snd
  have b := bell_at hp hb t
  have d : dt (Bell.part (D y)) t = D y t - Bell.mean (D y) := hd.dif_part hp t
  have e : dt (T (solve y)) t = (-(2:K)⁻¹) • (T y t - Bell.mean (T y)) := by
    rw [← ht.dif_part hp t]
    exact (bell_at hp (ht.bell_part hp) t).difZ_const_smul _ _
  rw [L, e, dt_B b (bell_at hp (hd.bell_part hp) t), d]
  have r : y t - blockMean y =
      (T y t - Bell.mean (T y), B y t, D y t - (2:K)⁻¹ • skew (Bell.mean (D y))) :=
    Prod.ext rfl (Prod.ext (sub_zero (B y t)) rfl)
  rw [r]
  exact lin_solve _ _ _ _ _ (Bell.part (D y) t) _ (s t) (sym_dt b s)

theorem goal_calm {j u : Paths}
    (hp : P.Valid k) (h : Bell P v (target j u)) (pos : 0 < v)
    (s : Sym j) (e : step j u = u) :
    ∃ ℓ A, 0 < ℓ ∧ ∀ t, goal j u t = calm ℓ A := by
  obtain ⟨ℓ, A, l, b⟩ := blocked (target j u) ((h.fst.price_mean hp).high pos)
  refine ⟨ℓ, A, l, fun t => ?_⟩
  have c : L (step j u) t = target j u t - blockMean (target j u) :=
    solve_eq hp h (target_sym s u) t
  rw [e, target] at c
  rw [← b]
  apply add_left_cancel (a := L u t)
  conv => lhs; rw [c]
  abel

end Cusp
end

/-! ## Contraction -/

section
variable [Zoom]

namespace Bench.Fee
open Cusp

variable {X V : Type} [Reps X V] {b : Bench X} {q : ℝ}
  {p : X → K} {A R H : X → Mat} {j : X → Trip}

theorem warp (hp : b.Fee 0 p) (ha : b.Fee 0 A) (hr : b.Fee 0 R)
    (hh : b.Fee 0 H) (hj : b.Fee q j) :
    b.Fee q (fun x => warp (p x) (A x) (R x) (H x) (j x)) :=
  have h := ha.transpose.unit_matMul hj.snd.fst
  .pair ((hp.unit_pow 2).unit_mul hj.fst) (.pair (h.matMul_unit ha)
    ((((hp.unit_mul hj.fst).smul_unit hh).add (h.matMul_unit hr)).add
      (hp.unit_smul ((ha.transpose.unit_matMul hj.snd.snd).matMul_unit ha))))

theorem sym (hh : b.Fee q H) :
    b.Fee q (fun x => sym (H x)) :=
  hh.add hh.transpose

theorem skew (hh : b.Fee q H) :
    b.Fee q (fun x => skew (H x)) :=
  hh.sub hh.transpose

theorem quad (hp : b.Fee q p) (ha : b.Fee q A) (hr : b.Fee q R)
    (hh : b.Fee q H) :
    b.Fee (q+q) (fun x => quad (p x) (A x) (R x) (H x)) :=
  have c : b.Fee 0 (fun _ => (4:K)) := const (.ofNat 4)
  .pair (hp.mul hp).neg (.pair (c.unit_smul (ha.transpose.matMul ha))
    ((hp.smul hh.sym).neg.add (c.unit_smul (ha.transpose.matMul hr))))

end Bench.Fee
end

variable [Request] [Design] [Block] [Loom]
  {P : Plan} {k v w p : ℝ}
  {X R : Type} [Reps X R] {F : Family X}

namespace Cusp

variable [BellTheory] [ArcTheory]

theorem rings_solve (hF : F.Valid) {y : X → Paths} (h : Rings F p y) :
    Rings F (p-2*F.k) (fun x => solve (y x)) := by
  have f := clock_fee hF h
  have g := f.mono (show p-2*F.k ≤ p by price [hF.lower])
  have z : (clock F).Fee (p-2*F.k) (fun u => solve (y u.1) u.2) :=
    .pair ((Bench.Fee.const (price_num_inv 2).neg).unit_smul (g.fst.part hF))
      (.pair ((Bench.Fee.const (price_num_inv 8)).unit_smul
        (g.snd.fst.add (g.snd.snd.part hF).skew))
        ((Bench.Fee.const (price_num_inv 4)).unit_smul
          ((f.snd.fst.dif (clock_width hF) Price.one).sub g.snd.snd.sym)))
  exact z.rings hF

variable (hF : F.Valid) (hw : 100*F.k ≤ w)
  {j : X → Paths} (hj : Rings F (w+10*F.k) (fun x t => j x t - base))
  {u : X → Paths}
include hF hw hj

theorem rings_target (hu : Rings F w u) :
    Rings F (w+10*F.k) (fun x => target (j x) (u x)) := by
  have le : w-2*F.k ≤ w := by price [hF.lower]
  have pos : 0 ≤ w-2*F.k := by price [hF.lower, hw]
  have f := clock_fee hF hu
  have fp := f.fst.dif (clock_width hF) Price.one
  have fb := f.snd.fst.mono le
  have fr := f.snd.fst.dif (clock_width hF) Price.one
  have fh := f.snd.snd.mono le
  have g := (clock_fee hF hj).move (clock_width hF) f.fst (by price [hF.lower, hw])
  have z : (clock F).Fee (w+10*F.k) (fun x => target (j x.1) (u x.1) x.2) := by
    simp only [target_eq]
    exact ((fp.quad fb fr fh).neg.mono (by price [hF.lower, hw])).sub
      ((Bench.Fee.one.add (fp.mono pos)).warp
        (Bench.Fee.ident.add (fb.mono pos)) (fr.mono pos) (fh.mono pos).sym g)
  exact z.rings hF

theorem rings_step (hu : Rings F w u) :
    Rings F (w+1) (fun x => step (j x) (u x)) :=
  (rings_solve hF (rings_target hF hw hj hu)).mono (by price [hF.lower])

end Cusp

section
variable {A T : Type} [Prices A] [Arcs A] [Reps A T] {q : ℝ}

theorem reel_bell {u : K → A} (h : Bell P w u) :
    Rings (P.reel k q) w (fun _ => u) where
  bell _ _ := h
  lifts := h.lifts.comp LiftsOn.id.snd (fun _ hx => hx.2)
  arc hp t := by rw [hp.2.2]; exact .const _

theorem tape_bell {u : K → K → A} (h : Rings (P.reel k q) w u) (t) :
    Tape w q (fun z => u z t) :=
  ⟨fun _ hz => h.price _ hz t, fun _ ha hm => h.arc ⟨ha,hm,rfl⟩ t⟩

variable [AddCommGroup A] [Module K A] [Cart A]
  [AddCommGroup T] [Module ℝ T] [RepsCart A T]

theorem reel_pair_bell {u v : K → A} (hu : Bell P w u) (hv : Bell P w v)
    (d : ∀ t, Price p (u t - v t)) :
    Rings (P.reel k (p-w)) w (fun z => v + z • (u-v)) :=
  have a : Bell P (max w p) (fun t => u t - v t) := by
    rcases max_choice w p with h|h <;> rw [h]
    · exact hu.sub hv
    · exact (hu.sub hv).reprice d
  (reel_bell hv).add (((Rings.item Family.Item.reel).smul (reel_bell a)).mono (by
    rw [neg_add_eq_sub, le_sub_iff_add_le, add_max, add_zero, add_sub_cancel]))

end

namespace Cusp

variable [BellTheory] [ArcTheory]

theorem step_gain (hp : P.Valid k) (hw : 100*k ≤ w)
    {j : Paths} (hj : Bell P (w+10*k) (fun t => j t - base))
    {u v : Paths} (hu : Bell P w u) (hv : Bell P w v)
    (d : ∀ t, Price p (u t - v t)) (t) :
    Price (p+1) (step j u t - step j v t) := by
  have h := rings_step (j := fun _ => j) (hp.reel (p-w)) hw (reel_bell hj)
    (reel_pair_bell hu hv d)
  simpa only [one_smul, zero_smul, add_zero, add_sub_cancel,
    show w + 1 + (p - w) = p + 1 by ring] using (tape_bell h t).lip

theorem done (hF : F.Valid) (hw : 100*F.k ≤ w)
    {j : X → Paths} (hj : Rings F (w+10*F.k) (fun x t => j x t - base)) :
    Rings F w (fun x => result (j x)) ∧
      ∀ x ∈ F.dom, Sym (j x) → ∃ ℓ A, 0 < ℓ ∧ ∀ t,
        goal (j x) (result (j x)) t = calm ℓ A := by
  obtain ⟨h,f⟩ := Rings.picard (f := fun x => step (j x)) hF
    (fun hu => (rings_step hF hw hj hu).mono (le_add_of_nonneg_right zero_le_one))
    (fun hu hv _ d x hx => step_gain (hF.plan _ hx) hw (hj.bell _ hx)
      (hu.bell _ hx) (hv.bell _ hx) (d x hx))
  exact ⟨h, fun x hx s => goal_calm (hF.plan _ hx)
    ((rings_target hF hw hj h).bell _ hx) (by price [hF.lower, hw]) s (f x hx)⟩

end Cusp

/-- Parameters for the normalizing chart, extracted purely from the
metric germ along the axis. -/
def key (g : LabTen) : Cusp.Paths :=
  Cusp.result (jet (centerMetric g))

theorem key_eq {g h : LabTen} (e : ∀ t, centerMetric g =ᶠ[nhdsZ (axis t)] centerMetric h) :
    key g = key h :=
  congrArg Cusp.result (funext fun t => jet_eq (e t))

theorem key_zero {g : LabTen} (h : Centered g) :
    key g = 0 := by
  rw [key, funext (of_centered h).record, Cusp.result_empty]

theorem Clear.unlock [ArcTheory] [Cal.ZoomTheory] [Collar.ShiftAPI] [Hyp.ZoomAPI]
    [PaletteTheory] [Box.StepTheory] [Hyp.API] [BellTheory]
    {σ : X → Speed} {g : X → LabTen}
    (h : Clear F v σ g) :
    (clock F).Fee (v - 20*F.k) (fun u => key (g u.1) u.2) ∧
      ∀ a ∈ F.dom, ∃ ℓ A, 0 < ℓ ∧ ∀ t,
        Cusp.goal (jet (centerMetric (g a))) (key (g a)) t = calm ℓ A := by
  obtain ⟨r,e⟩ := Cusp.done (w := v-20*F.k) h.valid (by price [h.valid.lower, h.le])
    (j := fun a => jet (centerMetric (g a))) (by
      simp only [base_eq]
      exact (h.costed.rings h.valid).mono (by price [h.valid.lower]))
  refine ⟨clock_fee h.valid r, fun a ha => e a ha ?_⟩
  intro t
  ext i j
  exact (h.still ha t).isSymm.apply i.succ j.succ

end

/-! ## Jet geometry -/

section
open ZoomCalc Ext Ext.EE.Spot Wave Wave.Lab Echo Filter
open scoped Matrix
open Collar (block block_transpose block_mul block_zero block_succ put_zero put_succ)

section
variable [Zoom]

private theorem diag_mul (a b : K) (A B : Mat) :
    block a 0 0 A * block b 0 0 B = block (a*b) 0 0 (A*B) := by
  simp [block_mul]

private theorem mul_diag_col (a : K) (A : Mat) (m : KMat 4 4) (i) :
    (m * block a 0 0 A) i 0 = m i 0 * a := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [block_zero, put_zero, block_succ, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]

private theorem diag_mul_row (a : K) (A : Mat) (m : KMat 4 4) (i : Fin 3) :
    (block a 0 0 A * m) i.succ 0 = ∑ k, A i k * m k.succ 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [block_succ, put_zero, Pi.zero_apply, zero_mul, put_succ, zero_add]

private theorem pullD_entry (j : Trip) (p : K) (A R H : Mat)
    (dJ dg : Fin 4 → KMat 4 4) (i k : Fin 3)
    (hd : ∀ a b : Fin 3, dg b.succ a.succ 0 = j.2.2 a b)
    (h : dJ k.succ 0 i.succ = H i k)
    (r : ∀ b : Fin 3, dJ k.succ b.succ 0 = R b k) :
    EE.pullD (block p 0 0 A) dJ (block j.1 0 0 j.2.1) dg k.succ i.succ 0 =
      (warp p A R H j).2.2 i k := by
  rw [EE.pullD, block_transpose, diag_mul, Matrix.add_apply, mul_diag_col, Matrix.add_apply,
    mul_diag_col, diag_mul_row, diag_mul_row]
  have e (c : Fin 3) :
      (∑ a, block p 0 0 A a k.succ • dg a) c.succ 0 = (j.2.2 * A) c k := by
    rw [Fin.sum_univ_succ]
    simp only [block_zero, put_succ, Pi.zero_apply, zero_smul, block_succ,
      zero_add, Matrix.sum_apply, Matrix.smul_apply, hd, smul_eq_mul,
      mul_comm _ (j.2.2 c _)]
    rfl
  rw [Matrix.transpose_apply, h]
  simp only [warp, e, r, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change (H i k * j.1 + (Aᵀ * (j.2.2 * A)) i k) * p + (Aᵀ * j.2.1 * R) i k = _
  rw [mul_assoc Aᵀ j.2.2]
  ring

/-- Jet of a chart at the axis. `y` is target time. -/
structure Torque (f : KV 4 → KV 4) (t y p : K) (A R H : Mat) : Prop where
  hol : HolAt f (axis t)
  val : f (axis t) = axis y
  jac : Cal.Jac f (axis t) = block p 0 0 A
  rate (i k : Fin 3) :
    dm (Cal.Jac f) (axis t) k.succ i.succ 0 = R i k
  hess (i k : Fin 3) :
    dm (Cal.Jac f) (axis t) k.succ 0 i.succ = H i k

variable {f : KV 4 → KV 4} {t y p : K} {A R H : Mat}
  [Cal.ZoomTheory]

theorem Torque.warp_jet (hf : Torque f t y p A R H)
    {g : Field4} (hg : Still g y) :
    jet (pulled f g) t = warp p A R H (jet g y) := by
  have v : pulled f g (axis t) =
      block (p^2 * (jet g y).1) 0 0 (Aᵀ * (jet g y).2.1 * A) := by
    rw [pulled, hf.val, hf.jac, block_transpose, hg.value, diag_mul, diag_mul, pow_two,
      mul_right_comm p _ p]
  rw [jet, v]
  simp only [block_zero, put_zero, block_succ, put_succ]
  refine Prod.ext rfl (Prod.ext rfl (Matrix.ext fun i k => ?_))
  dsimp only [Matrix.of_apply]
  rw [pulled_eq, dm_pull (Cal.niceV_zoom.mpr hf.hol) (by rw [hf.val]; exact hg.nice),
    funext (jac_self f), hf.val, hf.jac, hg.value]
  exact pullD_entry _ _ _ _ _ _ _ _ _ (fun _ _ => rfl) (hf.hess ..) (fun _ => hf.rate ..)

end

section
variable [Zoom]

theorem xLine (t : K) (x : KV 3) (i : Fin 3) (s : K) :
    ktx t x + s • (Pi.single i.succ 1 : KV 4) =
      ktx t (x + s • Pi.single i 1) := by
  funext j
  cases j using Fin.cases
  · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero _)),
      smul_zero, add_zero, ktx_zero, ktx_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, Fin.succ_inj, ktx_succ]

theorem d_space (f : KV 4 → K) (t x) (i : Fin 3) :
    Cal.D i.succ f (ktx t x) = Cal.D i (fun y => f (ktx t y)) x :=
  difZ_congr_line (Eventually.of_forall fun s => by rw [xLine])

variable [ArcTheory]

theorem dif_quad (a b c : K) : difZ (fun s => a + s * (b + s * c)) 0 1 = b := by
  have i : HolAt (fun s => s) (0 : K) := .id
  have h : HolAt (fun s => b + s * c) 0 := (HolAt.const _).add (i.mul (.const _))
  rw [(HolAt.const _).difZ_add (i.mul h), difZ_const, i.difZ_mul h, difZ_id]
  simp

/-- Evaluate an axial derivative via a quadratic expansion on a line. -/
theorem d_quad {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → K) → K}
    {x : ι → K} {i : ι} (a : K) {b} (c : K)
    (e : ∀ᶠ s in nhdsZ 0, f (x + s • Pi.single i 1) = a + s * (b + s * c)) :
    Cal.D i f x = b := by
  rw [Cal.D_zoom, ← difZ_line, difZ_congr e, dif_quad]

theorem d_aff {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → K) → K}
    {x : ι → K} {i : ι} (a : K) {b}
    (e : ∀ᶠ s in nhdsZ 0, f (x + s • Pi.single i 1) = a + s*b) :
    Cal.D i f x = b :=
  d_quad a 0 (by simpa only [mul_zero, add_zero] using e)

theorem d_tilt {f : KV 3 → K} {x : KV 3} {a} {Q : Mat}
    (h : ∀ᶠ y in nhdsZ x, f y = a + y ⬝ᵥ (Q *ᵥ y)) (i) :
    Cal.D i f x = ((Cusp.sym Q) *ᵥ x) i := by
  apply d_quad (a + x ⬝ᵥ (Q *ᵥ x)) (Q i i)
  refine ((limZ_line x (Pi.single i 1)).tendsto.eventually h).mono fun s e => ?_
  rw [e, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one, add_dotProduct,
    dotProduct_add, dotProduct_smul, smul_dotProduct, single_dotProduct, Cusp.sym,
    Matrix.add_mulVec]
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, Matrix.col_apply]
  rw [dotProduct_comm x (Q.col i)]
  change a + (_ + _) = _ + s * (((Q *ᵥ x) i + (Q.col i ⬝ᵥ x)) + _)
  ring

theorem d_axial {f : KV 3 → K} {A : Mat} {i}
    (h : ∀ᶠ x in nhdsZ 0, f x = (A *ᵥ x) i) (j) :
    Cal.D j f 0 = A i j := by
  apply d_aff 0
  refine ((limZ_line 0 (Pi.single j 1)).tendsto.eventually h).mono fun s e => ?_
  rw [e, zero_add, Matrix.mulVec_smul, Matrix.mulVec_single_one, zero_add]; rfl

/-- Easy conditions for realizing a given warp. -/
structure Axial (f : KV 4 → KV 4) (y : K → K) (A Q : K → Mat) : Prop where
  val (t) : f (axis t) = axis (y t)
  tilt (t) : ∀ᶠ x in nhdsZ 0, f (ktx t x) 0 = y t + x ⬝ᵥ (Q t *ᵥ x)
  ang (t) (i j : Fin 3) :
    Cal.D j (fun x => f (ktx t x) i.succ) 0 = A t i j

variable {f : KV 4 → KV 4} {y : K → K} {A Q : K → Mat}

theorem axial (h : ∀ t, ∀ᶠ x in nhdsZ 0,
    f (ktx t x) = ktx (y t + x ⬝ᵥ (Q t *ᵥ x)) (A t *ᵥ x)) :
    Axial f y A Q where
  val t := by
    rw [axis, mem_of_mem_nhdsZ (h t), Matrix.mulVec_zero, dotProduct_zero, add_zero,
      Matrix.mulVec_zero, axis]
  tilt t := (h t).mono fun _ e => by rw [e, ktx_zero]
  ang t _ _ := d_axial ((h t).mono fun _ e => by rw [e, ktx_succ]) _

theorem Axial.jac (h : Axial f y A Q) (t) :
    Cal.Jac f (axis t) = block (Cusp.dt y t) 0 0 (A t) := by
  ext i j
  rw [Cal.Jac, Matrix.of_apply]
  cases j using Fin.cases
  · rw [d_time]
    simp only [h.val]
    cases i using Fin.cases
    · rfl
    · simp only [axis, ktx_succ, difZ_const, block_succ, put_zero, Pi.zero_apply]
  · rw [axis, d_space]
    cases i using Fin.cases
    · rw [d_tilt (h.tilt t), Matrix.mulVec_zero, block_zero, put_succ]
    · rw [block_succ, put_succ, h.ang]

theorem Axial.torque [Cal.ZoomTheory] (h : Axial f y A Q)
    {t} (hf : HolAt f (axis t)) (ha : HolAt A t) :
    Torque f t (y t) (Cusp.dt y t) (A t) (Cusp.dt A t) (Cusp.sym (Q t)) where
  hol := hf
  val := h.val t
  jac := h.jac t
  rate i k := by
    rw [← funext (jac_self f), dm_jac_symm _ (Cal.niceV_zoom.mpr hf),
      funext (jac_self f), dm, Matrix.of_apply, d_time]
    simp only [h.jac, block_succ, put_succ]
    exact ha.difZ_linear (Matrix.entryLinearMap K K i k) _
  hess i k := by
    rw [dm, Matrix.of_apply, axis, d_space]
    refine d_axial (((eventually_eventually_nhdsZ (h.tilt t)).mono fun x hx => ?_)) k
    rw [Cal.Jac, Matrix.of_apply, d_space, d_tilt hx]

end

/-! ## Chart operations -/

section
variable [Zoom] {x : KV 4} {f g : KV 4 → KV 4}

theorem jac_eq (e : f =ᶠ[nhdsZ x] g) :
    Cal.Jac f x = Cal.Jac g x :=
  Matrix.ext fun i _ => difZ_congr (e.mono fun _ t => congrFun t i) _

theorem flip_entry (x : KV 4) (i) : flipX x i = sgn i * x i := by
  cases i using Fin.cases
  · rw [flipX, ktx_zero, sgn, ite_eq_left rfl, one_mul]
  · rw [flipX, ktx_succ, sgn, ite_eq_right (Fin.succ_ne_zero _), neg_one_mul]; rfl

theorem mir_inv : mirDisk * mirDisk = 1 := by
  rw [mir_diag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  unfold sgn
  split <;> simp

theorem mir_sym : mirDiskᵀ = mirDisk := by rw [mir_diag, Matrix.diagonal_transpose]

variable [Cal.ZoomTheory]

theorem jac_id : Cal.Jac (fun y => y) x = 1 := by
  ext i j
  rw [Cal.Jac, Matrix.of_apply, Cal.D_proj, Matrix.one_apply]
  simp only [eq_comm]

theorem jac_move (h : HolAt f x) :
    Cal.Jac (fun y => y + f y) x = 1 + Cal.Jac f x := by
  rw [← jac_id (x := x)]
  exact Matrix.ext fun i j =>
    Cal.D_add (Cal.nice_proj i) (Cal.niceV_zoom.mpr h i) j

theorem flip_nice : Cal.niceV flipX x :=
  fun i => by
    simp only [flip_entry]
    exact (Cal.nice_const _).mul (Cal.nice_proj i)

theorem jac_flip : Cal.Jac flipX x = mirDisk := by
  ext i j
  simp only [Cal.Jac, Matrix.of_apply, flip_entry]
  rw [Cal.D_const_mul _ (Cal.nice_proj _), Cal.D_proj, mir_diag, Matrix.diagonal_apply]
  simp only [eq_comm, mul_ite, mul_one, mul_zero]

/-- Mirror symmetry under an equivariant change of coordinates. -/
theorem pulled_flip {g : Field4} (h : Cal.niceV f x) (k : Cal.niceV f (flipX x))
    (ef : ∀ y, f (flipX y) = flipX (f y))
    (eg : g (flipX (f x)) = mirDisk * g (f x) * mirDisk) :
    pulled f g (flipX x) = mirDisk * pulled f g x * mirDisk := by
  have a : Cal.Jac f (flipX x) * mirDisk = mirDisk * Cal.Jac f x := by
    have e := Cal.Jac_comp k flip_nice
    simp only [ef, jac_flip] at e
    rw [← e, Cal.Jac_comp flip_nice h, jac_flip]
  have b : mirDisk * Cal.Jac f (flipX x) = Cal.Jac f x * mirDisk := by
    calc
      _ = mirDisk * ((Cal.Jac f (flipX x) * mirDisk) * mirDisk) := by
        rw [mul_assoc (Cal.Jac _ _), mir_inv, mul_one]
      _ = _ := by rw [a, ← mul_assoc, ← mul_assoc, mir_inv, one_mul]
  have c := congrArg Matrix.transpose b
  rw [Matrix.transpose_mul, Matrix.transpose_mul, mir_sym] at c
  rw [pulled, pulled, ef, eg, ← mul_assoc, ← mul_assoc, c, mul_assoc _ mirDisk, b]
  simp only [mul_assoc]

namespace Bench
variable {X R : Type} [Reps X R] {B : Bench (X × KV 4)}
  {w p : ℝ} {φ : X → KV 4 → KV 4}
  [ArcTheory]

/-- Small chart on a bench. -/
structure Slip (B : Bench (X × KV 4)) (w p : ℝ) (φ : X → KV 4 → KV 4) : Prop where
  width : B.Width w
  fee : B.Fee p (fun u => φ u.1 u.2 - u.2)
  tiny : w < p

namespace Slip
variable (h : B.Slip w p φ) {a : X}
include h

omit [Cal.ZoomTheory] [ArcTheory] in
theorem mem (hu : (a,x) ∈ B.dom) : (a,φ a x) ∈ B.dom :=
  h.width.ball hu ((h.fee.price hu).high h.tiny)

omit [Cal.ZoomTheory] in
theorem hol_err (hu : (a,x) ∈ B.dom) : HolAt (fun y => φ a y - y) x :=
  h.fee.slice (g := fun a y => φ a y - y) h.width hu

omit [Cal.ZoomTheory] in
theorem holAt (hu : (a,x) ∈ B.dom) : HolAt (φ a) x := by
  simpa only [add_sub_cancel] using HolAt.id.add (h.hol_err hu)

theorem err : B.Fee (p-w) (fun u => Cal.Jac (φ u.1) u.2 - 1) := by
  apply (h.fee.jac h.width).congr
  intro u hu
  have e := jac_move (h.hol_err hu)
  simp only [add_sub_cancel] at e
  exact eq_sub_of_add_eq' e.symm

theorem chart (hu : (a,x) ∈ B.dom) : IsChartAt (φ a) x := by
  refine ⟨Cal.niceV_zoom.mpr (h.holAt hu), ?_⟩
  exact (low_near (Fee.ident.price hu) (by rw [Matrix.det_one]; exact ExactPrice.one.low)
    ((h.err.price hu).high (sub_pos.mpr h.tiny))).ne_zero

theorem jac : B.Fee 0 (fun u => Cal.Jac (φ u.1) u.2) := by
  simpa only [sub_add_cancel] using (h.err.mono (sub_pos.mpr h.tiny).le).add Fee.ident

theorem pull_change {g : X → Field4} (k : B.Fee 0 (fun u => g u.1 u.2)) :
    B.Fee (p-w) (fun u => pulled (φ u.1) (g u.1) u.2 - g u.1 u.2) := by
  have d := k.shift h.width h.fee h.tiny
  have z := k.move h.width h.fee h.tiny
  simp only [add_sub_cancel, zero_add] at d z
  apply ((((h.jac.transpose.unit_matMul z).unit_matMul h.err).add
    (h.err.transpose.matMul_unit z)).add d).congr
  intro u _
  dsimp only [pulled]
  rw [mul_sub, mul_one, Matrix.transpose_sub, Matrix.transpose_one, sub_mul,
    one_mul, sub_add_sub_cancel, sub_add_sub_cancel]

end Slip
end Bench
end

/-! ## Applying the gauge -/

section
variable [Request] [Design] [Block]

def cusp (s : Strip) (u : Cusp.Paths) (x : KV 4) : KV 4 :=
  x + flake s x • ktx
    (Cusp.T u (x 0) + ksp x ⬝ᵥ (Cusp.D u (x 0) *ᵥ ksp x))
    (Cusp.B u (x 0) *ᵥ ksp x)

theorem snow_flip (s : Strip) (x) : snow s (flipX x) = snow s x := by
  rw [snow, space_flipX, krad_neg]; rfl

theorem cloud_flip (s : Strip) (x) : Cloud s (flipX x) ↔ Cloud s x := by
  rw [Cloud, snow_flip, Cloud]

theorem cusp_zero (s : Strip) : cusp s 0 = fun x => x := by
  funext x
  simp only [cusp, Cusp.T, Cusp.B, Cusp.D, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero,
    Matrix.zero_mulVec, dotProduct_zero, add_zero, ktx_zero_zero, smul_zero]

theorem cusp_flip (s u x) : cusp s u (flipX x) = flipX (cusp s u x) := by
  rw [cusp, cusp, space_flipX, Matrix.mulVec_neg, Matrix.mulVec_neg, dotProduct_neg,
    neg_dotProduct, neg_neg, flake, snow_flip]
  funext i
  cases i using Fin.cases
  · rfl
  · simp only [flipX, Pi.add_apply, ktx_succ, Pi.neg_apply, Pi.smul_apply, ksp,
      smul_neg, ktx_zero, neg_add, flake]

end

variable [Request] [Design] [Block] [Loom]

def chart (s : Strip) (g : LabTen) : KV 4 → KV 4 :=
  cusp s (key g)

def trim (s : Strip) (g : LabTen) : Field4 := fun x =>
  kZ x ^ 2 • (pulled (chart s g) (centerMetric g) x - centerMetric g x)

def polish (s : Strip) (g : LabTen) : LabTen := g + (fun _ => trim s g)

theorem polish_eq (s g θ x) :
    polish s g θ x = g θ x + trim s g x := rfl

theorem polish_center (s g) (x) (z : kZ x ≠ 0) :
    centerMetric (polish s g) x = pulled (chart s g) (centerMetric g) x := by
  rw [centerMetric, polish_eq, smul_add, trim, inv_smul_smul₀ (pow_ne_zero _ z),
    centerMetric, add_sub_cancel]

variable {P : Plan} {k v : ℝ} {x : KV 4}

theorem trim_idle [Cal.ZoomTheory] (s g)
    (e : chart s g =ᶠ[nhdsZ x] fun y => y) :
    trim s g x = 0 := by
  rw [trim, pulled, spot e, jac_eq e, jac_id, Matrix.transpose_one, one_mul,
    mul_one, sub_self, smul_zero]

theorem polish_zero [Cal.ZoomTheory] (s) {g} (h : key g = 0) : polish s g = g := by
  funext θ x
  rw [polish_eq, trim_idle, add_zero]
  rw [chart, h, cusp_zero]

variable [ArcTheory] [BellTheory]

theorem trim_out [Cal.ZoomTheory] (hp : P.Valid k) (hx : 2 ≤ snow P.s x) (g) :
    trim P.s g x = 0 :=
  trim_idle _ _ ⟨2*k, fun y hy => by
    change chart P.s g y = y
    rw [chart, cusp, flake_out_disc hp hx hy, zero_smul, add_zero]⟩

theorem cusp_axial (hp : P.Valid k) (u) :
    Axial (cusp P.s u) (fun t => t + Cusp.T u t)
      (fun t => 1 + Cusp.B u t) (Cusp.D u) := by
  apply axial
  refine fun t => ⟨2*k, ?_⟩
  intro x hx
  have hx' : ktx t x ∈ disc (2*k) (ktx t 0) := by
    rw [mem_disc, ← ktx_sub, sub_self]
    exact High.zero.ktx hx
  show cusp _ _ _ = _
  rw [cusp, flake_one hp hx', one_smul, ← ktx_add, ktx_zero, ksp_ktx, add_assoc,
    Matrix.add_mulVec, Matrix.one_mulVec]

theorem cusp_goal [Cal.ZoomTheory] (hp : P.Valid k) {g : Field4} (hg : ∀ t, Still g t)
    {u : Cusp.Paths} (hu : Bell P v u) {t}
    (h : HolAt (cusp P.s u) (axis t)) :
    jet (pulled (cusp P.s u) g) t = Cusp.goal (jet g) u t := by
  have b : HolAt (Cusp.B u) t := bell_at hp hu.snd.fst t
  have a : HolAt (Cusp.T u) t := bell_at hp hu.fst t
  have e := (cusp_axial hp u).torque h ((HolAt.const _).add b)
  rw [e.warp_jet (hg _), Cusp.goal]
  unfold Cusp.dt
  rw [HolAt.id.difZ_add a, (HolAt.const _).difZ_add b, difZ_id, difZ_const, zero_add]

variable {X R : Type} [Reps X R] {F : Family X}

theorem cusp_small [ElemTheory] (hF : F.Valid)
    {f : X → Cusp.Paths} (hf : (clock F).Fee v (fun u => f u.1 u.2)) :
    (sky F).Fee v (fun u => cusp (F.strip u.1) (f u.1) u.2 - u.2) := by
  have h := hf.comp sky_time
  have s := sky_space hF
  simp only [cusp, add_sub_cancel_left]
  exact (sky_flake hF).unit_smul
    (.ktx (h.fst.add ((s.dot (h.snd.snd.mulVec_unit s)).mono (by rw [zero_add])))
      (h.snd.fst.mulVec_unit s))

variable [Cal.ZoomTheory]

theorem trim_fell (hF : F.Valid) (g : X → LabTen) :
    Fell F (fun u => trim (F.strip u.1) (g u.1) u.2) :=
  fun _ ha _ hx => trim_out (hF.plan _ ha) hx _

variable [ElemTheory] [Collar.ShiftAPI] [Hyp.ZoomAPI]
  [PaletteTheory] [Box.StepTheory] [Hyp.API]
  {σ : X → Speed} {g : X → LabTen}

namespace Clear
variable (h : Clear F v σ g)
include h

theorem slip :
    (sky F).Slip (2*F.k) (v - 20*F.k) (fun a => chart (F.strip a) (g a)) :=
  ⟨sky_width h.valid, cusp_small (f := fun a => key (g a)) h.valid h.unlock.1, by price [h.valid.lower, h.le]⟩

theorem sky_trim : (sky F).Fee (v - 22*F.k)
    (fun u => trim (F.strip u.1) (g u.1) u.2) := by
  rw [show v - 22*F.k = v - 20*F.k - 2*F.k by ring]
  exact ((sky_z h.valid).unit_pow 2).unit_smul
    (h.slip.pull_change (g := fun a => centerMetric (g a)) h.sharp.fee)

theorem bulk_trim : F.Bulk (v - 22*F.k)
    (fun a _ => trim (F.strip a) (g a)) :=
  (trim_fell h.valid g).bulk h.sky_trim h.toCold

variable {a : X}

omit [ArcTheory] [BellTheory] [Cal.ZoomTheory] [ElemTheory] [Collar.ShiftAPI]
  [Hyp.ZoomAPI] [PaletteTheory] [Box.StepTheory] [Hyp.API] in
theorem center_eq {x} (hu : (a,x) ∈ (sky F).dom) :
    centerMetric (polish (F.strip a) (g a)) x =
      pulled (chart (F.strip a) (g a)) (centerMetric (g a)) x :=
  polish_center _ _ x (tiny_z (sky_high h.valid hu)).low.ne_zero

theorem polish_jet (ha : a ∈ F.dom) :
    ∃ ℓ A, 0 < ℓ ∧ ∀ t,
      jet (centerMetric (polish (F.strip a) (g a))) t = calm ℓ A := by
  obtain ⟨ℓ,A,l,e⟩ := h.unlock.2 a ha
  have k := (h.unlock.1.rings h.valid).bell a ha
  refine ⟨ℓ,A,l,fun t => ?_⟩
  have j := cusp_goal (h.valid.plan _ ha) (h.still ha) k (t := t)
    (h.slip.holAt ⟨ha,cloud_ktx ..⟩)
  exact (jet_eq ((eventually_cloud (h.valid.plan _ ha) (cloud_ktx ..)).mono
    fun _ hx => h.center_eq ⟨ha,hx⟩)).trans (j.trans (e t))

end Clear

end

/-!
## The gauge doesn't touch the wall

To preserve FG conditions and wall readings we will use that the metric
is *unchanged* near the wall. Here are some tools for such arguments.
-/

section
open ZoomCalc Ext Ext.EE.Spot Wave Wave.Lab Echo Filter
open scoped Matrix

section
variable [Zoom]

theorem coeff_eq (n : ℕ) {f g : K → K} {t}
    (e : f =ᶠ[nhdsZ t] g) : Cal.coeff n f t = Cal.coeff n g t := by
  have k : Cal.dot^[n] f =ᶠ[nhdsZ t] Cal.dot^[n] g := by
    induction n with
    | zero => exact e
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (eventually_eventually_nhdsZ ih).mono fun x h => by
        rw [Cal.dot_zoom, Cal.dot_zoom, difZ_congr h]
  rw [Cal.coeff, Cal.coeff, mem_of_mem_nhdsZ k]

variable {g h : Field4} {t : K} {w : KV 3}

theorem pt_zero (t : K) (w) :
    Collar.pt 0 t w = ktx t w := by
  rw [Collar.pt, Collar.rad, sub_zero, add_zero, div_self (by norm_num), one_smul]
  rfl

theorem fg_zero (g : Field4) (t w) :
    FG.coef 0 g t w = FG.wall g t w :=
  Matrix.ext fun _ _ => Cal.coeff_zero _ _

theorem wall_eq_fg (e : g (ktx t w) = h (ktx t w)) :
    FG.wall g t w = FG.wall h t w := by
  simp only [FG.wall, FG.gamma, FG.pack, pt_zero, e]

variable [ArcTheory]

theorem pt_tendsto (t : K) (w) :
    Tendsto (fun y => Collar.pt y t w) (nhdsZ 0) (nhdsZ (ktx t w)) := by
  have r : HolAt (fun y => Collar.rad y) (0 : K) :=
    ((HolAt.const _).sub .id).div ((HolAt.const _).add .id) (by norm_num)
  have e : (fun y => Collar.pt y t w) =
      fun y => ktx t 0 + Collar.rad y • ktx 0 w := by
    funext y
    rw [← ktx_smul, mul_zero, ← ktx_add, add_zero, zero_add]
    rfl
  have h : HolAt (fun y => Collar.pt y t w) 0 := by
    rw [e]
    exact (HolAt.const _).add (r.smul (.const _))
  rw [← pt_zero]
  exact h.contAtZ.tendsto

theorem fg_eq (n) (e : g =ᶠ[nhdsZ (ktx t w)] h) :
    FG.coef n g t w = FG.coef n h t w :=
  Matrix.ext fun _ _ => coeff_eq n (((pt_tendsto t w).eventually e).mono fun _ k => by
    simp only [FG.gamma, FG.pack, k])

theorem strip_eq (n) {x} (e : g =ᶠ[nhdsZ x] h) :
    FG.stripM n g x = FG.stripM n h x := by
  ext i j
  simp only [FG.stripM, Matrix.of_apply, FG.strip]
  split
  · have k := pt_tendsto (x 0) (Collar.tail x)
    rw [show ktx (x 0) (Collar.tail x) = x from ktx_ksp x] at k
    exact coeff_eq _ ((k.eventually e).mono fun _ l => congrArg (fun m => m i j) l)
  · rw [spot e]

theorem res_eq_fg {x} (e : g =ᶠ[nhdsZ x] h) :
    FG.res (vol g) g x = FG.res (vol h) h x := by
  refine strip_eq 4 ((eventually_eventually_nhdsZ e).mono fun y k => ?_)
  simp only [WAction.S, WAction.T, WAction.data, WAction.wjet, vol]
  rw [WAction.jet, WAction.jet, spot k, dm_eq k, ddm_eq k]

variable [Cal.ZoomTheory] [Collar.Theory]

omit [ArcTheory] in
theorem patch_zero (g : Field4) (t) :
    FG.patch (FG.wall g) t 0 = 0 := by
  have r : Collar.radius (0 : KV 3) = 0 := by
    rw [← sq_eq_zero_iff, Collar.radius_sq, dotProduct_zero]
  simp [FG.patch, Collar.turn, r, Collar.unit, Collar.nn]

omit [ArcTheory] in
theorem target_fg {g h : Field4}
    (s : ∀ t (w : KS2), g (ktx t w.1) = h (ktx t w.1)) (t) :
    FG.target (FG.wall g) t = FG.target (FG.wall h) t := by
  have e : FG.patch (FG.wall g) t = FG.patch (FG.wall h) t := by
    funext v
    by_cases z : v = 0
    · rw [z, patch_zero, patch_zero]
    · rw [FG.patch, FG.patch, wall_eq_fg (s _ ⟨_,Collar.dot_unit z⟩)]
  funext w
  rw [FG.target, FG.target, e]

theorem clean_fg {g h : Field4}
    (s : ∀ t (w : KS2), g =ᶠ[nhdsZ (ktx t w.1)] h) {t} (w : KS2)
    (c : FG.Clean h t w.1) :
    FG.Clean g t w.1 where
  one := by rw [fg_eq 1 (s t w), c.one]
  two := by rw [fg_eq 2 (s t w), c.two, target_fg (fun t w => spot (s t w))]
  tf := by
    rw [FG.CubicTF, fg_eq 3 (s t w), wall_eq_fg (spot (s t w))]
    exact c.tf

end

variable [Request] [Design] [Block] [Loom]
  {P : Plan} {k : ℝ} {x : KV 4}

theorem collar_out (hp : P.Valid k) (hx : P.s.Collar x) :
    ¬ Cloud P.s x := by
  intro h
  have a := hp.strip.fringe_depth (by rw [hx.fringe_eq_one]; exact one_ne_zero)
  exact not_le.mpr (by price []) (a.le (tiny_z (h.high hp)).low)

theorem outer_out (hp : P.Valid k) (hx : (2:K)⁻¹ ≤ krad (ksp x)) :
    ¬ Cloud P.s x := by
  intro h
  have l := (exact_num 2).inv
  rw [neg_zero] at l
  have e := (h.high hp).krad.abs_lt l.low
  rw [abs_of_pos (by norm_num : (0:K) < 2⁻¹)] at e
  exact not_le.mpr e (hx.trans (le_abs_self _))

theorem sphere_out (hp : P.Valid k) (t) (w : KS2) :
    ¬ Cloud P.s (ktx t w.1) :=
  outer_out hp (by rw [ksp_ktx, KSph.krad_val]; norm_num)

theorem eventually_out (hp : P.Valid k) (hx : ¬ Cloud P.s x) :
    ∀ᶠ y in nhdsZ x, ¬ Cloud P.s y :=
  ⟨2*k, fun _ hy cy => hx (cy.of_disc hp ((mem_disc.mp hy).sub_symm.mono (ray_le hp _)))⟩

variable [ArcTheory] [BellTheory] [Cal.ZoomTheory]
    {g : LabTen}

/-- The gauge doesn't touch this point. -/
theorem polish_same (hp : P.Valid k) (hx : ¬ Cloud P.s x) (g : LabTen) (θ) :
    polish P.s g θ x = g θ x := by
  have h : 2 ≤ snow P.s x :=
    le_of_not_gt fun a => hx (cloud_of_le_price hp.strip (.ofNat 2) a.le)
  rw [polish_eq, trim_out hp h, add_zero]

theorem polish_coef (hp : P.Valid k) (g : LabTen) (n) :
    coef n (polish P.s g) = coef n g := by
  funext θ z
  exact fg_eq _ ((eventually_out hp (sphere_out hp z.1 z.2)).mono
    fun _ hx => polish_same hp hx g θ)

theorem polish_mom (hp : P.Valid k) (σ) (g : LabTen) :
    mom σ (polish P.s g) = mom σ g := by
  simp only [mom, dDrive, polish_coef hp]

theorem polish_drive (hp : P.Valid k) (σ) (g : LabTen) :
    drive σ (polish P.s g) = drive σ g := by
  funext θ x
  simp only [drive, dDrive, polish_coef hp]

theorem polish_stamp_out (hp : P.Valid k) (hx : ¬ Cloud P.s x) (g : LabTen) (ν θ) :
    Lab.stamp ν (polish P.s g) θ =ᶠ[nhdsZ x] Lab.stamp ν g θ :=
  (eventually_out hp hx).mono fun _ hy => polish_same hp hy _ _

theorem polish_res_out (hp : P.Valid k) (hx : ¬ Cloud P.s x) (g : LabTen) (ν θ) :
    Lab.res ν (polish P.s g) θ x = Lab.res ν g θ x :=
  res_eq_fg (polish_stamp_out hp hx g _ _)

theorem polish_clean [Collar.Theory] (hp : P.Valid k) {ν} (c : Clean ν g) :
    Clean ν (polish P.s g) :=
  fun θ _ _ =>
    clean_fg (fun t w => polish_stamp_out hp (sphere_out hp t w) _ ν θ) _ (c θ _ _)

end

open ZoomCalc Ext Ext.EE.Spot Wave Wave.Lab Echo
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/-! ## Orbit compatibility -/

variable {r : Phase → Phase → Prop} {σ τ : Speed} {g h : LabTen}

theorem drive_agree (hr : Relation σ τ r) (e : AgreeT r g h kTube) :
    AgreeW r (drive σ g) (drive τ h) := by
  intro θ ψ hθ
  funext x
  have eq : coef 0 g θ x = coef 0 h ψ x := by
    rw [coef, coef, fg_zero, fg_zero]
    exact wall_eq_fg (e hθ (by
      rw [← Trim.shell_full]
      change krad (ksp _) ∈ Set.Icc 0 1
      rw [ksp_ktx, KSph.krad_val]
      exact ⟨zero_le_one,le_rfl⟩))
  simp only [drive, dDrive, inert, wCo, hr.d0, hr.omega, eq]

variable [ArcTheory] [Cal.ZoomTheory] [PaletteTheory] [BellTheory]
  {P Q : Plan} {k k' v v' : ℝ}

theorem polish_agree (a : P.Valid k) (b : Q.Valid k') (s : P.s = Q.s)
    (gP : P.Metric k σ v g) (hQ : Q.Metric k' τ v' h)
    (e : AgreeT r g h kTube) (n : ∃ θ ψ, r θ ψ)
    (mem : ∀ x, Cloud P.s x → Cloud P.s (chart P.s g x)) :
    AgreeT r (polish P.s g) (polish Q.s h) kTube := by
  have j := key_eq (axis_agree a b gP hQ e n)
  have eq : chart Q.s h = chart P.s g := by rw [chart, chart, s, j]
  have d {x} (cx : Cloud P.s x) : centerMetric g x = centerMetric h x :=
    cloud_agree a b gP hQ e n cx (by rwa [← s])
  intro θ ψ hθ x hx
  by_cases c : Cloud P.s x
  · rw [polish_eq, polish_eq, e hθ hx, trim, trim, eq, d c, pulled, pulled, d (mem x c)]
  · rw [polish_same a c, polish_same b (by rwa [← s]), e hθ hx]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge
