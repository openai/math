module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes

/-!
# Mixed phase geometry for seam FIOs

Estimates following from the `Good` hypotheses on the mixed phase. Used
for the canonical kernel comparison (`Kernel`) and wavefront estimates,
including the perturbative Gram estimate (`Solution`).

* `Close`: coarse graph geometry at grid scale.
* `Bias`: gradient estimate uniform in separation, for nonstationary phase.
  `slice_bias` for differences in either argument (kernel and Gram analyses
  respectively); `linear_bias` after linearizing the phase.
* Also here: symbol bounds on geometric factors (`sym_density`), and
  on oscillatory factors at physical frequency (`sym_osc`) or at
  square-root frequency if centered (`centered_drift` + `oscillator`).
  `linearize`: error linearizing within such windows, sensitive to the
  actual separation within the window.
* `lift_η`: exact output frequency lifting.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Setup

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

open Scale Gauge
open MeasureTheory Filter
open scoped ComplexConjugate Topology

variable {P : Setup}

/-- Power scale. -/
abbrev k (P : Setup) (a : ℝ) : ℋ ℝ := P.K.val ^ a

theorem mag (P : Setup) (a : ℝ) : P.K.Mag a (P.k a) := P.K.pow_mag a

section Powers
variable {ι : Type}

abbrev cap (P : Setup) (a : ℝ) : ℋ (ι → ℝ) := fun _ => P.k a

theorem k_pos (P : Setup) (a : ℝ) [Cur] : 0 < P.k a := Real.rpow_pos_of_pos P.K.pos _

theorem k_zero (P : Setup) [Cur] : P.k 0 = 1 := Real.rpow_zero _

theorem k_add (P : Setup) (a b : ℝ) [Cur] : P.k (a + b) = P.k a * P.k b :=
  Real.rpow_add P.K.pos _ _

theorem cap_eq (P : Setup) (b : ℝ) (w : List ι) [Cur] :
    (w.map (P.cap b)).prod = P.k (b * w.length) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [mul_add, mul_one, k_add, mul_comm]

theorem k_dom {a b : ℝ} (h : a ≤ b) : P.K.g.Dom (P.k a) (P.k b) :=
  ((P.mag a).bd.mono h).dom

end Powers

/-! ## Collar geometry -/

section Close

variable {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {x y z : ℋ V}

theorem Close.bd (h : P.Close x y) : P.K.Bd (-P.m) (x - y) := h

theorem Close.refl : P.Close x x := Bd.sub_diag

theorem Close.symm (h : P.Close x y) : P.Close y x := h.bd.sub_flip

theorem Close.trans (h : P.Close x y) (h' : P.Close y z) : P.Close x z := h.bd.sub_tri h'

theorem Close.fst {z z' : ℋ (V × W)} (h : P.Close z z') : P.Close z.1 z'.1 :=
  h.bd.fst

theorem Close.snd {z z' : ℋ (V × W)} (h : P.Close z z') : P.Close z.2 z'.2 :=
  h.bd.snd

theorem Close.pair {x x' : ℋ V} {y y' : ℋ W} (hx : P.Close x x') (hy : P.Close y y') :
    P.Close (x, y) (x', y') :=
  hx.bd.prodMk hy.bd

end Close

variable {q q' : ℋ Phase} {t : ℋ P.C.Tile}

theorem collar (hq : Ev (q ∈ P.C.D)) : P.Collar q := ⟨q, hq, Bd.sub_diag⟩

theorem At.collar (hq : P.At t q) : P.Collar q := Setup.collar hq.1

theorem Collar.move (hq : P.Collar q) (h : P.K.Bd (-P.m / 2) (q' - q)) :
    P.Collar q' := by
  obtain ⟨q₀, hq₀, h'⟩ := hq
  exact ⟨q₀, hq₀, h.sub_tri h'⟩

theorem At.p (hq : P.At t q) : P.Close (P.C.p t) q.2 := hq.2.snd.symm

theorem At.pair (hq : P.At t q) {y : ℋ Y} (hy : P.Close y q.1) :
    P.Close (y, P.C.p t) q := hy.pair hq.p

abbrev Coord := Fin 3 ⊕ Fin 3

namespace Good
variable (h : P.Good)
include h

theorem x_pos : 0 < P.x := by linarith only [h.gap, h.m_pos]

theorem half_le : P.m ≤ P.x / 2 := by linarith only [h.gap, h.m_pos]

theorem m_le : P.m ≤ P.x := by linarith only [h.half_le, h.m_pos]

theorem move_close (hq : P.Collar q) (h' : P.Close q' q) : P.Collar q' :=
  hq.move (h'.bd.mono (by linarith only [h.m_pos]))

theorem close_of_left (hq : P.Collar q) (hq' : P.Collar q')
    (hl : P.Close (P.C.left q) (P.C.left q')) : P.Close q q' :=
  of_dom_bd (h.twist_left hq hq') hl.bd.norm

theorem close_of_right (hq : P.Collar q) (hq' : P.Collar q')
    (hr : P.Close (P.C.right q) (P.C.right q')) : P.Close q q' :=
  of_dom_bd (h.twist_right hq hq') hr.bd.norm

theorem at_close (hq : P.At t q) (hq' : P.At t q') : P.Close q q' :=
  h.close_of_left hq.collar hq'.collar (hq.2.trans hq'.2.symm)

/-! Estimates for differences of first derivatives. The nonempty jets
have the needed gain in the separation by the mean value theorem if
close, and automatically otherwise (the separation beats the mesh). -/

theorem pd_rest (hq : P.Collar q) (i j : Coord) (w : List Coord) :
    P.K.Bd (P.m * w.length) (pd j (pds w (pd i P.C.φ)) q) := by
  have h' := h.derivatives hq (j :: (w ++ [i]))
  simpa [pds_cons, pds_nil, pds_append] using h'

/-- A first phase derivative varies like a symbol of order `-a`, if at
resolution `K^a` at least as fine as the grid. -/
theorem pd_drift {a : ℝ} (ha : P.m ≤ a) (hq : P.Collar q) (i : Coord) :
    P.K.g.Drift ⊤ (pd i P.C.φ) q (P.cap a) (P.k (-a)) := by
  refine ⟨(h.regular hq).pd i le_top, ?_⟩
  intro w hw _ _
  match w with
  | [] => contradiction
  | j :: w =>
    simp only [cap_eq, ← k_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [← bd_iff_dom, mul_add, mul_one, add_comm _ a, ← add_assoc, neg_add_cancel, zero_add]
    exact (h.pd_rest hq i j w).mono (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))

theorem pd_diff_small (hq' : P.Collar q') (hd : P.Close q q')
    (i : Coord) (w : List Coord) :
    P.K.g.Dom (pds w (pd i P.C.φ) q - pds w (pd i P.C.φ) q')
      (‖q - q'‖ * (w.map (P.cap P.m)).prod) := by
  simp only [cap_eq]
  refine (dom_segment (s := P.k (P.m * w.length)) ?_).congr_right (Ev.all (mul_comm ..))
  intro z hz
  have h' := h.move_close hq' (hd.bd.segment_left hz)
  have hu := (h.pd_drift le_rfl h' i).uc
  exact ⟨(hu.pds w le_top).diff le_top, fun j => (h.pd_rest h' i j w).dom⟩

theorem pd_diff (hq : P.Collar q) (hq' : P.Collar q')
    (i : Coord) {w : List Coord} (hw : w ≠ []) :
    P.K.g.Dom (pds w (pd i P.C.φ) q - pds w (pd i P.C.φ) q')
      (‖q - q'‖ * (w.map (P.cap P.m)).prod) := by
  rcases P.K.bd_or_lo (-P.m) (q - q') with hd | hd
  · exact h.pd_diff_small hq' hd i w
  · exact ((h.pd_drift le_rfl hq i).bound w hw le_top |>.sub
      ((h.pd_drift le_rfl hq' i).bound w hw le_top)).trans (hd.dom.mul_right _)

theorem bd_pd_diff (hq' : P.Collar q') {a : ℝ} (hd : P.K.Bd a (q - q'))
    (ha : a ≤ -P.m) (i : Coord) :
    P.K.Bd a (pd i P.C.φ q - pd i P.C.φ q') := by
  have H := h.pd_diff_small hq' (hd.mono ha) i []
  simp only [pds_nil, List.map_nil, List.prod_nil, mul_one] at H
  exact of_dom_bd H hd.norm

theorem close_left (hq' : P.Collar q') (hd : P.Close q q') :
    P.Close (P.C.left q) (P.C.left q') := by
  refine Close.pair ?_ hd.snd
  exact Bd.pi fun i => h.bd_pd_diff hq' hd.bd le_rfl (.inr i)

theorem close_right (hq' : P.Collar q') (hd : P.Close q q') :
    P.Close (P.C.right q) (P.C.right q') :=
  hd.fst.pair (Bd.pi fun i => h.bd_pd_diff hq' hd.bd le_rfl (.inl i))

theorem rel_unique_aux {z z' : ℋ Phase}
    (hz : P.Rel t z) (hz' : P.Rel t z') : P.Close z z' := by
  obtain ⟨q, hq, hz⟩ := hz
  obtain ⟨q', hq', hz'⟩ := hz'
  exact (hz.symm.trans (h.close_right hq'.collar (h.at_close hq hq'))).trans hz'

end Good

/-! ## Differences of the phase on slices

The same calculation handles the output-side kernel (vary p)
and column correlations (vary y).
-/

open SP

@[expose] section

/-- Nonstationarity control at the symbol scale, with respect to a
separation vector `d`. Useful even at zero separation. -/
structure Bias (P : Setup) (f : ℋ (Y → ℝ)) (y d : ℋ Y) : Prop where
  reg : UCAt ⊤ f y
  twist : P.K.g.Dom d ‖grd f y‖
  sym : P.K.g.Sym ⊤ (grd f) y (P.cap P.m) ‖grd f y‖

/-- Which argument to differentiate. -/
inductive Slice
  | y
  | p

namespace Slice

def dir : Slice → Fin 3 → Coord
  | y => Sum.inl
  | p => Sum.inr

/-- Hold d fixed and vary x. -/
def ins (s : Slice) (d x : Y) : Phase :=
  match s with
  | .y => (x, d)
  | .p => (d, x)

def phase (s : Slice) (C : Chart) (d d' x : Y) : ℝ :=
  C.φ (s.ins d x) - C.φ (s.ins d' x)

variable (s : Slice) {C : Chart} {k : ℕ∞} {d d' x : Y}

theorem reg (h : CAt k C.φ (s.ins d x)) : CAt k (fun z => C.φ (s.ins d z)) x := by
  apply CAt.chain h
  cases s
  · exact contDiffAt_id.prodMk contDiffAt_const
  · exact contDiffAt_const.prodMk contDiffAt_id

theorem pds_phase (v : List (Fin 3))
    (h : CAt v.length C.φ (s.ins d x))
    (h' : CAt v.length C.φ (s.ins d' x)) :
    pds v (s.phase C d d') x =
      pds (v.map s.dir) C.φ (s.ins d x) - pds (v.map s.dir) C.φ (s.ins d' x) := by
  unfold phase
  rw [pds_sub v (s.reg h) (s.reg h')]
  cases s
  · exact congrArg₂ _ (pds_left v h) (pds_left v h')
  · exact congrArg₂ _ (pds_right v h) (pds_right v h')

theorem pds_grd (w : List (Fin 3)) (i : Fin 3)
    (h : CAt (w ++ [i]).length C.φ (s.ins d x))
    (h' : CAt (w ++ [i]).length C.φ (s.ins d' x)) :
    pds w (pd i (s.phase C d d')) x =
      pds (w.map s.dir) (pd (s.dir i) C.φ) (s.ins d x) -
      pds (w.map s.dir) (pd (s.dir i) C.φ) (s.ins d' x) := by
  simpa only [pds_append, pds_cons, pds_nil, List.map_append, List.map_cons, List.map_nil]
    using s.pds_phase _ h h'

def grad (s : Slice) (C : Chart) (q : Phase) : Y := fun i => pd (s.dir i) C.φ q

theorem grd_eq
    (h : CAt (↑(1 : ℕ)) C.φ (s.ins d x))
    (h' : CAt (↑(1 : ℕ)) C.φ (s.ins d' x)) :
    grd (s.phase C d d') x = s.grad C (s.ins d x) - s.grad C (s.ins d' x) := by
  funext i
  have he := s.pds_grd [] i h h'
  simp only [pds_nil, List.map_nil] at he
  exact he

theorem norm_diff : ‖s.ins d x - s.ins d' x‖ = ‖d - d'‖ := by
  cases s <;> simp [ins, Prod.norm_def]

end Slice
end

theorem norm_left_diff (C : Chart) (y y' p : Y) :
    ‖C.left (y, p) - C.left (y', p)‖ = ‖(C.left (y, p)).1 - (C.left (y', p)).1‖ := by
  simp [Chart.left, Prod.norm_def]

theorem norm_right_diff (C : Chart) (y p p' : Y) :
    ‖C.right (y, p) - C.right (y, p')‖ = ‖(C.right (y, p)).2 - (C.right (y, p')).2‖ := by
  simp [Chart.right, Prod.norm_def]

namespace Good
variable (h : P.Good) (s : Slice) {d d' x : ℋ Y}
include h

theorem slice_eq (hq : P.Collar (s.ins d x)) (hq' : P.Collar (s.ins d' x)) :
    Ev (grd (s.phase P.C d d') x =
      s.grad P.C (s.ins d x) - s.grad P.C (s.ins d' x)) := by
  evt [h.regular hq 1 le_top, h.regular hq' 1 le_top] with hq hq'
  exact s.grd_eq hq hq'

theorem slice_cube (hq : P.Collar (d, x)) (hq' : P.Collar (d', x)) :
    Ev (‖grd (Slice.p.phase P.C d d') x‖ ≤ 6) := by
  evt [h.slice_eq .p hq hq', h.cube hq, h.cube hq'] with he hq hq'
  rw [he, show (6 : ℝ) = 3 + 3 by norm_num]
  exact (norm_sub_le _ _).trans (add_le_add hq hq')

theorem slice_twist (hq : P.Collar (s.ins d x)) (hq' : P.Collar (s.ins d' x)) :
    P.K.g.Dom (s.ins d x - s.ins d' x) ‖grd (s.phase P.C d d') x‖ := by
  have he := h.slice_eq s hq hq'
  cases s
  · refine (h.twist_right hq hq').congr_right ?_
    evt [he]
    rw [he]
    exact norm_right_diff P.C x d d'
  · refine (h.twist_left hq hq').congr_right ?_
    evt [he]
    rw [he]
    exact norm_left_diff P.C d d' x

/-- Nonstationarity estimates for a difference phase, on either slice.

The symbol proof needs control even for very small separations; the
nonconstant jets are handled by `pd_diff`. -/
theorem slice_bias (hq : P.Collar (s.ins d x)) (hq' : P.Collar (s.ins d' x)) :
    P.Bias (s.phase P.C d d') x (d - d') := by
  have ht := h.slice_twist s hq hq'
  have hr : UCAt ⊤ (s.phase P.C d d') x := by
    intro n _
    evt [h.regular hq n le_top, h.regular hq' n le_top] with hn hn'
    exact (s.reg hn).sub (s.reg hn')
  refine ⟨hr, ht.mono_left (Ev.all s.norm_diff.ge), Drift.sym ?_ Dom.self_norm⟩
  apply Drift.pi
  intro i
  refine ⟨hr.pd i le_top, ?_⟩
  intro w hw _ _
  have hne : w.map s.dir ≠ [] := by simpa using hw
  have hd := (h.pd_diff hq hq' (s.dir i) hne).trans (ht.norm.mul_right _)
  simp only [cap_eq, List.length_map] at hd ⊢
  refine hd.congr ?_
  let n := (w ++ [i]).length
  evt [h.regular hq n le_top, h.regular hq' n le_top] with hn hn'
  exact (s.pds_grd w i hn hn').symm

end Good

/-! ## Mixed Hessian -/

variable {L : ℋ ℝ}

theorem trim_l : P.K.g.Dom (1 * L) L := by simp only [one_mul]; exact .refl

theorem trim_r : P.K.g.Dom (L * 1) L := by simp only [mul_one]; exact .refl

theorem trim_k {a : ℝ} : P.K.g.Dom (P.k (-a) * P.k a) 1 := by
  simp only [← k_add, neg_add_cancel, k_zero]
  exact .refl

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

theorem sym_det {F : ℋ (Phase → Mat)}
    (hf : ∀ i j, P.K.g.Sym ⊤ (fun z => F z i j) q (P.cap P.m) 1) :
    P.K.g.Sym ⊤ (fun z => (F z).det) q (P.cap P.m) 1 := by
  simp only [Matrix.det_apply']
  apply Sym.sum
  intro σ _
  have hp : P.K.g.Sym ⊤ (fun z => ∏ i, F z (σ i) i) q (P.cap P.m) 1 := by
    refine (Sym.prod _ (s := fun _ => 1) (fun i _ => hf _ _)).mono ?_
    simp only [Finset.prod_const_one]
    exact .refl
  exact ((Sym.fixed _).mul hp).mono trim_r

namespace Good
variable (h : P.Good)
include h

theorem sym_hess (hq : P.Collar q) (i j : Fin 3) :
    P.K.g.Sym ⊤ (fun z => P.C.hess z i j) q (P.cap P.m) 1 :=
  ((h.pd_drift le_rfl hq (.inl i)).pd (.inr j) le_top).mono trim_k

theorem drift_η (hq : P.Collar q) :
    P.K.g.Drift ⊤ (fun z => (P.C.right z).2) q (P.cap P.m) (P.k (-P.m)) :=
  Drift.pi fun i => h.pd_drift le_rfl hq (.inl i)

theorem drift_left (hq : P.Collar q) :
    P.K.g.Drift ⊤ (fun z => (P.C.left z).1) q (P.cap P.m) (P.k (-P.m)) :=
  Drift.pi fun i => h.pd_drift le_rfl hq (.inr i)

theorem sym_det_hess (hq : P.Collar q) :
    P.K.g.Sym ⊤ (fun z => (P.C.hess z).det) q (P.cap P.m) 1 :=
  sym_det (h.sym_hess hq)

theorem dom_adj (hq : P.Collar q) (i j : Fin 3) :
    P.K.g.Dom ((P.C.hess q).adjugate i j) 1 := by
  simp only [Matrix.adjugate_apply]
  refine (sym_det (q := q)
    (F := fun z => (P.C.hess z).updateRow j (Pi.single i 1)) ?_).val
  intro k l
  by_cases hk : k = j
  · simp only [Matrix.updateRow_apply, ite_eq_left hk]
    exact Sym.fixed _
  · simp only [Matrix.updateRow_apply, ite_eq_right hk]
    exact h.sym_hess hq _ _

open scoped Matrix in
theorem dom_linear (hq : P.Collar q) (d : ℋ Y) :
    P.K.g.Dom d ‖d ᵥ* (P.C.hess q)‖ := by
  let A : ℋ Mat := P.C.hess q
  let b : ℋ Y := d ᵥ* A
  have hb : P.K.g.Dom (b ᵥ* A.adjugate) ‖b‖ :=
    Dom.pi fun i => Dom.sum Finset.univ fun j _ =>
      (((Dom.self_norm (x := b)).coord j).mul (h.dom_adj hq j i)).trans trim_r
  have ha : P.K.g.Dom A.det⁻¹ 1 :=
    Bd.zero_iff.mp ((h.det hq).inv.mono (by simp))
  refine ((ha.smul hb).trans trim_l).congr ?_
  evt [(h.det hq).ne_zero] with hne
  change A.det⁻¹ • ((d ᵥ* A) ᵥ* A.adjugate) = d
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  exact inv_smul_smul₀ hne d

end Good

variable {a : ℝ}

theorem bd_sqrt (h : P.K.Bd a L) : P.K.Bd (a / 2) √L := by
  intro c hc
  evt [h (c + c) (by linarith only [hc])] with h
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
  rw [Real.rpow_add P.K.pos, ← sq, Real.norm_eq_abs] at h
  exact ⟨(P.k_pos c).le, (le_abs_self L).trans h⟩

theorem mag_sqrt (h : P.K.Mag a L) (hn : Ev (0 < L)) : P.K.Mag (a / 2) √L := by
  refine ⟨bd_sqrt h.bd, fun c hc => ?_⟩
  evt [hn, h.lo (c + c) (by linarith only [hc])] with hn h
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.le_sqrt (P.k_pos c).le hn.le]
  simpa only [sq, Real.rpow_add P.K.pos, Real.norm_of_nonneg hn.le] using h

theorem sqrt_sym {f : ℋ (Phase → ℝ)} (hf : P.K.g.Sym ⊤ f q (P.cap P.m) 1)
    (hl : P.K.Lo 0 (f q)) (hp : Ev (0 < f q)) :
    P.K.g.Sym ⊤ (fun z => √(f z)) q (P.cap P.m) 1 := by
  refine (hf.drift.sqrt ?_ hp).mono ?_
  · exact (P.K.const_bd _).dom_of_lo hl
  · exact Bd.zero_iff.mp ((bd_sqrt (Bd.zero_iff.mpr hf.val)).mono (by simp))

theorem Good.sym_density (h : P.Good) (hq : P.Collar q) :
    P.K.g.Sym ⊤ (fun z => √|(P.C.hess z).det|) q (P.cap P.m) 1 := by
  have hd := h.sym_det_hess hq
  have hl := h.det hq
  have hs := sqrt_sym ((hd.mul hd).mono trim_r)
    ((hl.mul hl).mono (by simp)) (hl.ne_zero.mono fun hn => mul_self_pos.mpr hn)
  simp only [← sq, Real.sqrt_sq_eq_abs] at hs
  exact sqrt_sym hs hl.norm (hl.ne_zero.mono fun hn => abs_pos.mpr hn)

/-! ## Linearized phase -/

@[expose] def η (C : Chart) (q : Phase) : Y := (C.right q).2

/-- Linear term in the two-point phase with displacement d. -/
@[expose] def linear (C : Chart) (y d p : Y) : ℝ := d ⬝ᵥ η C (y, p)

variable {y p d : ℋ Y}

section Internal
variable {C : Chart} {y₀ p₀ : Y}

theorem diff_η (hr : CAt 1 (η C) (y₀, p₀)) :
    DifferentiableAt ℝ (fun z => η C (y₀, z)) p₀ :=
  hr.diff1.comp p₀ (differentiableAt_const _ |>.prodMk differentiableAt_id)

theorem pd_η (hr : CAt 1 (η C) (y₀, p₀)) (i j : Fin 3) :
    pd j (fun z => η C (y₀, z)) p₀ i = C.hess (y₀, p₀) i j := by
  have he := pds_right [j] (g := η C) (x := p₀) (y := y₀) (by simpa using hr)
  simp only [pds_cons, pds_nil, List.map_cons, List.map_nil] at he
  rw [he, ← pd_apply _ hr.diff1]
  rfl

open scoped Matrix in
theorem grd_linear (hr : CAt 1 (η C) (y₀, p₀)) (d₀ : Y) :
    grd (linear C y₀ d₀) p₀ = d₀ ᵥ* C.hess (y₀, p₀) := by
  funext j
  calc
    _ = dotCLM _ d₀ (pd j (fun z => η C (y₀, z)) p₀) :=
      pd_clm j _ (diff_η hr)
    _ = _ := congrArg (dotCLM _ d₀) (funext fun i => pd_η hr i j)

end Internal

theorem cap_trim (i : Fin 3) :
    P.K.g.Dom (L * P.k (-P.m) * (P.cap P.m) i) L := by
  simp only [mul_assoc]
  exact (trim_k.mul_left L).trans trim_r

namespace Good
variable (h : P.Good)
include h

theorem η_one (hq : P.Collar q) : Ev (CAt 1 (η P.C) q) :=
  (h.drift_η hq).uc.ev_one le_top

theorem linear_bias (hq : P.Collar (y, p)) (d : ℋ Y) :
    P.Bias (linear P.C y d) p d := by
  have ht : P.K.g.Dom d ‖grd (linear P.C y d) p‖ := by
    refine (h.dom_linear hq d).congr_right ?_
    evt [h.η_one hq] with hr
    rw [grd_linear hr]
  have hs : P.K.g.Drift ⊤ (fun z => η P.C (y, z)) p (P.cap P.m) (P.k (-P.m)) :=
    (h.drift_η hq).pullAxes (A := fun z => (y, z)) _ (Ev.all (AxisMap.right y))
      (fun _ _ _ => .refl) (fun _ _ _ => trivial)
  have hd : P.K.g.Drift ⊤ (linear P.C y d) p (P.cap P.m)
      (‖grd (linear P.C y d) p‖ * P.k (-P.m)) :=
    hs.map (ht.clm (dotCLM _))
  exact ⟨hd.uc, ht, Sym.pi fun i => (hd.pd i le_top).mono (cap_trim i)⟩

end Good

/-! ## Linearization error -/

/-- Centered y-phase at normalized output frequency ξ. -/
@[expose] def centered (C : Chart) (p ξ z : Y) : ℝ :=
  C.φ (z, p) - ξ ⬝ᵥ z

section
variable {C : Chart} {p z : Y}

private theorem pd_dot (i : Fin 3) (ξ z : Y) :
    pd i (dotCLM _ ξ) z = ξ i := by
  rw [pd, (dotCLM _ ξ).fderiv, dotCLM_apply, axis_pi, dotProduct_single, mul_one]

theorem centered_reg {k : ℕ∞} (hr : CAt k C.φ (z, p)) (ξ : Y) :
    CAt k (centered C p ξ) z :=
  (Slice.y.reg hr).sub (dotCLM _ ξ).contDiff.contDiffAt

theorem centered_pd (hr : CAt 1 C.φ (z, p)) (ξ : Y) (i : Fin 3) :
    pd i (centered C p ξ) z = pd (.inl i) C.φ (z, p) - ξ i := by
  have hp := pds_left [i] (g := C.φ) (x := z) (y := p) (by simpa using hr)
  simp only [pds_cons, pds_nil, List.map_cons, List.map_nil] at hp
  have hd : DifferentiableAt ℝ (fun y => C.φ (y, p)) z := (Slice.y.reg hr).diff1
  rw [show centered C p ξ = fun y => C.φ (y, p) - dotCLM _ ξ y from rfl,
    pd_sub i hd (dotCLM _ ξ).differentiableAt, pd_dot, hp]

theorem linear_id (C : Chart) (y y' z p : Y) :
    centered C p (η C (z, p)) y - centered C p (η C (z, p)) y' =
      Slice.p.phase C y y' p - linear C z (y - y') p := by
  unfold centered linear
  rw [dotProduct_comm (y - y'), dotProduct_sub, sub_sub_sub_comm]
  rfl

end

namespace Good
variable (h : P.Good)
include h

/-- On scale `K^(-a)` the centered phase drifts at order `-2a`. -/
theorem centered_drift (ha : P.m ≤ a) {z : ℋ Y} (hq : P.Collar (z, p))
    (hy : P.K.Bd (-a) (y - z)) :
    P.K.g.Drift ⊤ (centered P.C p (η P.C (z, p))) y (P.cap a) (P.k (-a - a)) := by
  have hd : P.K.Bd (-a) ((y, p) - (z, p)) := hy.prodMk Bd.sub_diag
  have hc := h.move_close hq (hd.mono (neg_le_neg ha))
  have hu : UCAt ⊤ (centered P.C p (η P.C (z, p))) y :=
    fun n hn => (h.regular hc n hn).mono fun hr => centered_reg hr _
  refine .of_pd_top hu fun i => ?_
  simp only [cap, ← k_add, sub_add_cancel]
  have hf := h.pd_drift ha hc (.inl i)
  refine ((hf.sub (.const _)).sym (h.bd_pd_diff hq hd (neg_le_neg ha) _).dom).curryL.congr ?_
  evt [(h.regular hc).ev_one le_top] with hr
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually (hr.eventually (by simp))]
  exact fun _ hr => centered_pd hr _ _

/-- Error linearizing at `z` on the `K^(-a)` window. -/
theorem linearize (ha : P.m ≤ a) {y' z : ℋ Y} (hq : P.Collar (z, p))
    (hy : P.K.Bd (-a) (y - z))
    {b : ℝ} (hd : P.K.Bd b (y - y')) (hb : b ≤ -a) :
    P.K.Bd (b + -a) (Slice.p.phase P.C y y' p - linear P.C z (y - y') p) := by
  simp only [← linear_id]
  have hlin := hd.sub_flip.wander_lip fun _ hw => h.centered_drift ha hq ((hw.mono hb).sub_tri hy)
  exact hlin.sub_flip.mono (by rw [sub_add_cancel, add_comm])

theorem oscillator {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Axes V ι] {f : ℋ (V → ℝ)} {z : ℋ V}
    (hd : P.K.g.Drift ⊤ f z (P.cap a) (P.k (-P.x))) :
    P.K.g.Sym ⊤ (fun y => Complex.exp (↑(P.C.M * f y) * Complex.I)) z (P.cap a) 1 := by
  apply Drift.phase
  refine (hd.map (h.M_mag.bd.dom.smul (Dom.const (ContinuousLinearMap.id ℝ ℝ)))).mono ?_
  change P.K.g.Dom (P.k P.x * 1 * P.k (-P.x)) 1
  simp only [mul_one, ← k_add, add_neg_cancel, k_zero]
  exact .refl

theorem sym_osc (hq : P.Collar q) :
    P.K.g.Sym ⊤ P.C.osc q (P.cap P.x) 1 := by
  unfold Chart.osc
  simp only [mul_comm Complex.I]
  apply h.oscillator
  refine .of_pd_top (h.regular hq) fun i => ?_
  simp only [cap, ← k_add, neg_add_cancel]
  refine ((h.pd_drift h.m_le hq i).mono (k_dom (neg_nonpos.mpr h.x_pos.le))).sym ?_
  exact ((h.derivatives hq [i]).mono (by simp)).dom

end Good

/-! ## Output-frequency change of variables -/

open Metric

section
variable {C : Chart} {y p : Y}

theorem det_η (hr : CAt 1 (η C) (y, p)) :
    (fderiv ℝ (fun z => η C (y, z)) p).det = (C.hess (y, p)).det := by
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix']
  apply congrArg Matrix.det
  ext i j
  rw [LinearMap.toMatrix'_apply, ← pd_η hr i j, pd, axis_pi]
  rfl

theorem det_scaled (hr : CAt 1 (η C) (y, p)) :
    (fderiv ℝ (fun z => C.M • η C (y, z)) p).det =
      C.M ^ 3 * (C.hess (y, p)).det := by
  change (fderiv ℝ (C.M • fun z => η C (y, z)) p).det = _
  rw [((diff_η hr).hasFDerivAt.const_smul C.M).fderiv, ← det_η hr]
  have hh := LinearMap.det_smul C.M (fderiv ℝ (fun z => η C (y, z)) p).toLinearMap
  rw [show Module.finrank ℝ Y = 3 by simp [Y, X]] at hh
  exact hh

end

theorem nearest {f : Y → Y} {p ξ : Y} (hf : CAt 1 f p)
    (hd : (fderiv ℝ f p).det ≠ 0)
    (hm : ∀ᶠ z in 𝓝 p, dist (f p) ξ ≤ dist (f z) ξ) : f p = ξ := by
  let e := ((fderiv ℝ f p).toLinearMap.equivOfDetNeZero hd).toContinuousLinearEquiv
  have he : HasStrictFDerivAt f (e : Y →L[ℝ] Y) p := hf.hasStrictFDerivAt (by simp)
  have hn : ∀ᶠ x in 𝓝 (f p), dist (f p) ξ ≤ dist x ξ := by
    rw [← he.map_nhds_eq_of_equiv, eventually_map]
    exact hm
  by_contra h
  have hc : f p ∈ closure (ball ξ (dist (f p) ξ)) := by
    rw [closure_ball _ (dist_ne_zero.mpr h)]
    exact mem_closedBall.mpr le_rfl
  obtain ⟨x, hx, hb⟩ := mem_closure_iff_nhds.mp hc _ hn
  exact (mem_ball.mp hb).not_ge hx

theorem bd_lt {V : Type} [Norm V] {x : ℋ V} {b : ℝ}
    (hx : P.K.Bd a x) (hab : a < b) : Ev (‖x‖ < P.k b) := by
  evt [hx.ev_lt (P.mag b).lo hab] with h
  rwa [Real.norm_of_nonneg (P.k_pos b).le] at h

namespace Good
variable (h : P.Good)
include h

/-- At fixed output position `y`, every frequency close to the one
at `p` is attained. Minimize the distance to the target frequency over
a closed input-frequency ball. By twist (and target closeness) the
minimizer is close to `p`, hence interior; by invertibility the distance
is zero. No quantitative IFT required. -/
theorem lift_η (hq : P.Collar (y, p)) {ξ : ℋ Y}
    (hξ : P.Close (η P.C (y, p)) ξ) :
    ∃ p' : ℋ Y, P.Close p' p ∧ Ev (η P.C (y, p') = ξ) := by
  let s : ℋ (Set Y) := closedBall p (P.k (-P.m / 2))
  have hs (z : ℋ Y) (hz : Ev (z ∈ s)) : P.Collar (y, z) := by
    refine hq.move (Bd.prodMk Bd.sub_diag (Bd.of_le ?_))
    evt [hz]
    rw [← dist_eq_norm_sub]
    exact mem_closedBall.mp hz
  let D : ℋ (Y → ℝ) := fun z => dist (η P.C (y, z)) ξ
  have hc : Ev (ContinuousOn D s) := by
    refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
    evt [h.η_one (hs z hz)] with hr
    exact ContinuousAt.continuousWithinAt ((diff_η hr).continuousAt.dist continuousAt_const)
  have hp : Ev (p ∈ s) := Ev.all (mem_closedBall_self (P.k_pos _).le)
  have hex : Ev (∃ z ∈ s, IsMinOn D s z) := by
    evt [hc, hp]
    exact (isCompact_closedBall _ _).exists_isMinOn ⟨p, hp⟩ hc
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp hex
  have hcol := hs z (Ev.and_iff.mp hz).1
  have he : P.Close (η P.C (y, z)) ξ := by
    refine hξ.bd.mono_left ?_
    evt [hz, hp]
    rw [← dist_eq_norm_sub, ← dist_eq_norm_sub]
    exact hz.2 hp
  have hzp := (h.close_of_right hcol hq
    (Close.refl.pair (he.trans hξ.symm))).snd
  refine ⟨z, hzp, ?_⟩
  have ha : -P.m < -P.m / 2 := by linarith only [h.m_pos]
  evt [hz, h.η_one hcol, (h.det hcol).ne_zero, bd_lt hzp.bd ha] with hz hr hd hi
  apply nearest (f := fun w => η P.C (y, w))
  · exact hr.chain (contDiffAt_const.prodMk contDiffAt_id)
  · rwa [det_η hr]
  · rw [← dist_eq_norm_sub] at hi
    filter_upwards [closedBall_mem_nhds_of_mem (mem_ball.mpr hi)] with w hw
    exact hz.2 hw

end Good

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Setup
