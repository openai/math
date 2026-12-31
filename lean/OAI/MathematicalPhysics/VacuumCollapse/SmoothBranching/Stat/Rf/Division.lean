module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfDivisionGeometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolAPI

/-!
# Tools for local division

We aim to carry the modal normal form over to the physical quadratic Taylor term.
The modal angular geometry and the commutator assembly in
`VertexAlgebra` leave two comparison problems.
We work in the region of these problems: three focused scales
(only sharp largeness needed), output no higher than max input up to
sharp loss. On each port we have a splitter into clusters.

* Linear intertwining: use the intertwining of principal symbols;
  the interchange defect is order zero on the focused annulus.
* Bilinear comparison: on the same annuli the difference between
  actual interaction and quantized modal interaction costs the same
  as a division. Again, use principal symbols on each port and an
  order-one improvement for operator differences.

These are **port-by-port** arguments with ordinary (linear)
operator calculus. In particular the residual errors here
require neither angular geometry nor division. The frequency annuli
are smooth buffered, so that all principal symbol computations on
them are exact, and the ports are exactly localized for each use of
the vertex estimates.

Here we prepare tools for both comparisons; the specific pricing
here is local (standard operators), used as a building block in
pricing for systems allowing transfer. See next `Wave`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Division

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra Micro Set
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate FastInstances FastInstances.Elementwise
sb_fix_matrix

open Freq (N)
variable {I J : Type}

open scoped FilterAll Ultra.Grow
open Angular

/-! ## Geometry on a single port -/

variable {X : Indices}

section
variable [Freq] {p : Hy ℝ} {ξ : Hy (V 3)}

theorem AtFocus.cut (h : AtFocus p ξ) : Ev (lpLowSym 1 ξ = 0) :=
  (h.eucl_gt _).mono fun hi ↦ lpLowSym_eq_zero zero_lt_one hi.le

theorem Focus.cut (hp : Focus p) {M : ℝ} (hm : 1 ≤ M) :
    Ev (∀ ξ, bufSym M p ξ ≠ 0 → lpLowSym 1 ξ = 0) :=
  ev_forall.mpr fun _ ↦ ev_imp.mpr fun h ↦ (hp.at_buf hm h).cut

variable [Later]

theorem AtFocus.low (h : AtFocus p ξ) : Ev (lpLowSym (N ^ 2) ξ = 1) := by
  have h' : eucl ξ ≲ₛ N := (h.eucl_same.1.mono sharp_le).trans h.cap
  have le : Ev (eucl ξ ≤ N ^ 2) := by
    ugrow [h', Freq.high.large, Freq.high.pos, Ev.of_forall (eucl_nonneg ξ)]
  exact filter_all _ => lpLowSym_eq_one (pow_pos ¡(Freq.huge.pos) _) ¡le

/-- Exact identities on the inner buffer support. -/
structure Clear (n p : ℝ) (ξ : V 3) : Prop where
  ne : ξ ≠ 0
  cut : lpLowSym 1 ξ = 0
  low : lpLowSym (n ^ 2) ξ = 1
  taper : bufSym 64 p ξ = 1
  buf : bufSym 512 p ξ = 1

theorem Focus.clear (hp : Focus p) : Ev (∀ ξ, bufSym 16 p ξ ≠ 0 → Clear N p ξ) := by
  refine ev_forall.mpr fun ξ ↦ ev_imp.mpr fun h ↦ ?_
  have hm : (1 : ℝ) ≤ 16 := by norm_num
  have f := hp.at_buf hm h
  filter_upwards [f.ne, f.cut, f.low, h, hp.one_le] with _ hn hc hl hi hp
  have hz := bufSym_support hm hp hi
  norm_num at hz
  refine ⟨hn, hc, hl, bufSym_one (by norm_num) hp hz, bufSym_one (by norm_num) hp ?_⟩
  exact ⟨by linarith only [hz.1, hp], by linarith only [hz.2, hp]⟩

end

/-! ## Splitters resolve the identity -/

variable [Fintype I]

private theorem sumProj [DecidableEq I] (s : Sys I X) (t : ℝ)
    (hd : ∀ z, z.2 ≠ 0 → Diagonal s t z) :
    ∑ i, homCut (s.proj i t) =
      fun z ↦ Complex.ofReal (1 - lpLowSym 1 z.2) • 1 := by
  funext z
  simp only [Finset.sum_apply, homCut, Complex.coe_smul, ← Finset.smul_sum]
  by_cases hz : z.2 = 0
  · rw [lpLowSym_eq_one zero_lt_one ((eucl_le_brk _).trans (by rw [hz, brk_zero])),
      sub_self, zero_smul, zero_smul]
  · rw [(hd z hz).total]

theorem resolves [Freq] {s : Hy (Sys I X)} (hs : Modes s) {p : Hy ℝ} (hp : Focus p) :
    Ev (∀ t, Resolves p (fun i ↦ splitter s p i t)) := by
  classical
  have hm : (1 : ℝ) ≤ 16 := by norm_num
  filter_upwards [hs.diagonal, hp.cut hm, hp.one_le] with _ hd hc hp t
  refine ⟨fun k ↦ bufSym 16 p (freq k.1) *
    (Complex.ofReal (1 - lpLowSym 1 (freq k.1)) * bufSym 16 p (freq k.1)), ?_, ?_⟩
  · apply LinearMap.ext; intro x
    rw [LinearMap.sum_apply]
    simp only [splitter, LinearMap.comp_apply]
    rw [← map_sum, ← LinearMap.sum_apply, ← map_sum, sumProj s t (hd t),
      qt_diag 0 (fun ξ ↦ Complex.ofReal (1 - lpLowSym 1 ξ))]
    funext k
    simp only [buf_apply, diagOp_apply, mul_assoc]
  · intro k hk
    have h := bufSym_one hm hp hk
    beta_reduce
    rw [hc _ (by rw [h]; exact one_ne_zero), h, sub_zero, Complex.ofReal_one, one_mul, one_mul]

/-! ## The operators of a single port

`Projecting` covers the bare splitter and both port operators (pre-
or post-composed with more filters). Its symbol is a `stripe`: scalar
times the projection, with scalar supported in the inner ring. Exact
support in a narrow annulus is also recorded.
-/

variable {p : Hy ℝ} {s : Hy (Sys I X)} {i : X.Cluster}

/-- Projection times a scalar, tapered. -/
def stripe (p : ℝ) (r : PS 3 → ℝ) (a : MSym 3 I I) : MSym 3 I I :=
  fun z ↦ bufSym 16 p z.2 • r z • a z

structure Projecting (s : Hy (Sys I X)) (p : Hy ℝ) (i : X.Cluster)
    (A : Hy (ℝ → FOp 3 I I)) : Prop where
  box : Ev (∀ t, OpAnn 256 p (A t))
  smooth : OpSmooth 0 2 A
  symbol (t : Hy ℝ) :
    ∃ r : Hy (PS 3 → ℝ), Leading sharp 0 (A t) (stripe p r (s.proj i t))

namespace Projecting

variable {A : Hy (ℝ → FOp 3 I I)}

theorem path (h : Projecting s p i A) : Ev (AnnPath 1 256 p A) := by
  obtain ⟨_, d, e⟩ := h.smooth.next
  filter_upwards [h.box, d, e.continuous] with _ hb hd hc
  refine ⟨fun j k ↦ ?_, hb⟩
  have hh := fun t ↦ hasDerivWithinAt_univ.mp (hd j k t trivial)
  exact contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hh t).differentiableAt,
      (continuousOn_univ.mp (hc j k)).congr (fun t ↦ (hh t).deriv.symm)⟩

variable [QTAPI]

theorem diff (h : Projecting s p i A) (t : Hy ℝ) :
    StdOp sharp 0 (dop A t) := by
  obtain ⟨_, d, e⟩ := h.smooth.next
  refine (e.std t).congr_mat (fun _ ↦ h.path.mono fun a ↦ ?_) ?_
  · rw [← (a.diff.inp t).adj_adj (finite_ann ..)]
    exact byRows_adj _
  filter_upwards [d, h.path] with _ d a
  funext j k
  exact (hasDerivWithinAt_univ.mp (d j k t trivial)).unique (a.ck.deriv t j k)

theorem split (hs : Modes s) (hp : Ev (1 ≤ p)) (j : X.Cluster) :
    Projecting s p j (splitter s p j) := by
  classical
  have b := leadingBuf (I := I) (M := 16) (.of_forall (by norm_num)) hp
  refine ⟨?_, ?_, fun t ↦ ?_⟩
  · filter_upwards [hp] with _ hp t
    have le := ann_mono (I := I) (by norm_num) (by norm_num : (64 : ℝ) ≤ 256)
      (zero_le_one.trans hp)
    exact (splitter_box _ hp _ _).mono le le
  · unfold splitter
    exact ((OpSmooth.const b.std).comp
      (((hs.proj j).opSmooth 0 2).comp (.const b.std))).cong_order (by norm_num)
  · refine ⟨fun z ↦ bufSym 16 p z.2 * (1 - lpLowSym 1 z.2), ?_⟩
    simp only [splitter]
    have g := Leading.qt_left ((hs.proj j).cut_sym t)
    refine ((b.comp (g.comp b)).cong_order (by norm_num)).congr_sym (.of_forall ?_)
    intro; funext z
    rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul, homCut, stripe, mul_smul]

variable {F : Hy (FOp 3 I I)}

theorem pre (h : Projecting s p i A) (f : Band 256 p F) :
    Projecting s p i (fun t ↦ A t ∘ₗ F) where
  box := filter_all _ => fun t ↦ ((¡(h.box)) t).comp ¡(f.box)
  smooth := (h.smooth.comp (.const f.pass.zeroth)).cong_order (zero_add _)
  symbol t := by
    classical
    obtain ⟨r, hr⟩ := h.symbol t
    obtain ⟨a, ha⟩ := f.pass.scalar
    refine ⟨fun z ↦ a z * r z,
      ((hr.comp ha).cong_order (zero_add _)).congr_sym (.of_forall ?_)⟩
    intro; funext z
    rw [mul_smul_comm, mul_one, stripe, stripe, mul_smul, smul_comm]

theorem post (h : Projecting s p i A) (f : Band 256 p F) :
    Projecting s p i (fun t ↦ F ∘ₗ A t) where
  box := filter_all _ => fun t ↦ (¡(f.box)).comp ((¡(h.box)) t)
  smooth := ((OpSmooth.const f.pass.zeroth).comp h.smooth).cong_order (zero_add _)
  symbol t := by
    classical
    obtain ⟨r, hr⟩ := h.symbol t
    obtain ⟨a, ha⟩ := f.pass.scalar
    refine ⟨fun z ↦ a z * r z,
      ((ha.comp hr).cong_order (zero_add _)).congr_sym (.of_forall ?_)⟩
    intro; funext z
    rw [smul_mul_assoc, one_mul, stripe, stripe, mul_smul, smul_comm]

variable [Freq]

theorem in_project (hs : Modes s) (f : Band 16 p F) (j : X.Cluster) :
    Projecting s p j (fun t ↦ (inBind s N p F j t).op) := by
  simp only [inBind, ← LinearMap.comp_assoc]
  exact (split hs f.one_le j).post
    ((f.post Wire.capPass).mono (.of_forall (by norm_num)) (.const _))

theorem out_project (hs : Modes s) (f : Band 16 p F) (j : X.Cluster) :
    Projecting s p j (fun t ↦ (outBind s N p F j t).op) := by
  simp only [outBind]
  exact (split hs f.one_le j).pre
    ((f.comp Wire.capPass).mono (.of_forall (by norm_num)) (.const _))

end Projecting

/-! ## Scalar model operators

The angular problem uses left/right quantization with hard cap.
Because this generator's symbol is supported well within the cap,
the cap changes its quantization by a smoothing operator. -/

private theorem remote {R θ : ℝ} (hθ : θ = 0 ∨ θ = 1) (a : MSym 3 I I)
    (h : ∀ z, R/2 < brk z.2 → a z = 0) (k l : Port I)
    (hn : mat (op R θ a - qt θ a) k l ≠ 0) :
    ‖mat (op R θ a - qt θ a) k l‖ = ‖mat (qt θ a) k l‖ ∧
      brk (freq l.1) ≤ 2 * brk (freq (k.1 - l.1)) := by
  rw [mat_sub] at hn ⊢
  have out : ¬(k ∈ portBox R ∧ l ∈ portBox R) :=
    fun hh ↦ hn (sub_eq_zero.mpr (mat_op_eq _ _ hh.1 hh.2))
  have hz : mat (op R θ a) k l = 0 := by
    by_contra he
    exact out (mem_of_entry (box_op ..) he).symm
  rw [hz, zero_sub] at hn ⊢
  refine ⟨norm_neg _, ?_⟩
  have hin : brk (qtCenter θ k.1 l.1) ≤ R/2 := by
    by_contra! hh
    apply hn
    obtain ⟨k, i⟩ := k
    obtain ⟨l, j⟩ := l
    have h0 : (fun x ↦ a (x, qtCenter θ k l)) = 0 := funext fun x ↦ h _ hh
    rw [mat_qt, xhat, h0, map_zero]
    exact neg_zero
  rw [freq_sub]
  by_contra! hv
  have w := brk_add_le (freq k.1 - freq l.1) (freq l.1)
  have v := brk_sub_le (freq k.1) (freq k.1 - freq l.1)
  rw [sub_add_cancel] at w
  rw [sub_sub_cancel] at v
  apply out
  rcases hθ with rfl | rfl
  · rw [qtCenter_zero] at hin
    exact ⟨(norm_le_brk _).trans (by linarith only [hv, hin, w, brk_pos (freq l.1)]),
      (norm_le_brk _).trans (by linarith only [hin, brk_pos (freq l.1)])⟩
  · rw [qtCenter_one] at hin
    exact ⟨(norm_le_brk _).trans (by linarith only [hin, brk_pos (freq k.1)]),
      (norm_le_brk _).trans (by linarith only [hv, hin, v])⟩

variable [QTAPI]

private theorem lead_hard {a : Hy (MSym 3 I I)} (ha : Symb sharp 1 0 1 a)
    (R : Hy ℝ) (h : Ev (∀ z, R/2 < brk z.2 → a z = 0))
    {θ : ℝ} (hθ : θ = 0 ∨ θ = 1) :
    Leading sharp 1 (op R θ a) a := by
  have l := ha.leading θ
  have hp : OrdOp sharp 1 (op R θ a) := by
    simp only [op_eq]
    exact ((OrdOp.proj _).comp (l.ord.comp (.proj _))).cong_order (by norm_num)
  refine l.perturb (.of_smoothing (l.std.leakage (hp.sub l.ord).byRows ?_))
  intro k v hn
  have g := filter_all _ => remote hθ a ¡h k v ¡hn
  exact ⟨.of_ev_eq (g.mono fun _ i ↦ i.1),
    .trans (.of_le (.of_forall (brk_pos _).le) (g.mono fun _ i ↦ i.2))
      (.mul_left (.const _) .rfl)⟩

open scoped Classical in
theorem gen_leading [Freq] [Later] (hs : Modes s) (hp : Focus p) (i : X.Cluster)
    {θ : ℝ} (hθ : θ = 0 ∨ θ = 1) (t : Hy ℝ) :
    Leading sharp 1 (genOp I capFreq θ (gen s p i) t) (fun z => gen s p i t z • 1) := by
  simp only [genOp]
  refine lead_hard ?_ _ ?_ hθ
  · have b := leadingBuf (I := I) (M := 512) (.of_forall (by norm_num)) hp.one_le
    refine ((((hs.eig i).cut_sym t).smul b.sym).cong_order (add_zero _)).congr ?_
    filter_upwards [hp.cut (show (1:ℝ) ≤ 512 by norm_num)] with _ h
    funext z
    by_cases hz : bufSym 512 p z.2 = 0
    · rw [gen, hz, zero_smul, zero_smul, smul_zero, zero_smul]
    rw [gen, homCut, h _ hz, sub_zero, one_smul, smul_comm, smul_assoc]
  · have hh : Ev (4 * 512 * p ≤ capFreq / 2) := by
      unfold capFreq
      ugrow [hp.cap, hp.pos, Freq.high.large, Freq.high.pos]
    filter_upwards [hh, hp.one_le] with _ h hp z hz
    have hb : bufSym 512 p z.2 = 0 := by
      by_contra hi
      exact hz.not_ge ((bufSym_support (by norm_num) hp hi).2.trans h)
    rw [gen, hb, zero_smul, zero_smul]

omit [QTAPI] in
theorem boxed_gen (R θ : ℝ) (g : Gen) (t : ℝ) : Boxed (genOp I R θ g t) := by
  rw [genOp]; exact boxed_op ..

/-! ## Quantization of a single atom

The triadic quantization prescription (all frequencies evaluated
at actual ports) matches a physical-space atom with left quantization
on the inputs and right on the output. -/

section

variable [Fintype J]

private theorem sendColumn {a : Hy (MSym 3 I J)} {m} (ha : Symb sharp 1 0 m a) :
    Ev (∀ i : Port I, vsynth (qt 0 a (unit i)) =
      fun x ↦ osc i.1 x • (a (x, freq i.1) *ᵥ unit i.2)) := by
  refine ev_forall.mpr fun i ↦ ?_
  filter_upwards [(ha.raw 0).continuous, ha.periodic trivial,
    (Cash.nice_wave (ha.leading 0).ord i).summable] with _ hc hp hs
  have e : qt 0 a (unit i) = vanalyze (fun x ↦ osc i.1 x • (a (x, freq i.1) *ᵥ unit i.2)) := by
    classical
    have mv (x j) : (a (x, freq i.1) *ᵥ unit i.2) j = a (x, freq i.1) j i.2 := by
      simp [Matrix.mulVec, dotProduct, unit_apply]
    funext j
    rw [← mat, vanalyze_apply]
    simp only [Pi.smul_apply, mv, smul_eq_mul]
    rw [analyze_osc_mul]
    exact (mat_qt 0 a j.1 j.2 i.1 i.2).trans (by rw [qtCenter_zero, xhat_entry])
  rw [e] at hs ⊢
  refine vsynth_vanalyze ?_ ((continuous_osc _).smul
    ((hc.comp (continuous_id.prodMk continuous_const)).matrix_mulVec continuous_const)) hs
  intro x k
  beta_reduce
  rw [tper_osc _ x k, show a (_, _) = _ from hp _ x k]

omit [QTAPI] [Fintype J] in
private theorem sendRow {a : MSym 3 I J} (ha : Continuous a)
    {f : V 3 → Arr I} (hf : Continuous f) (j : Port J) :
    qt 1 a (vanalyze f) j = analyze (fun x ↦ (a (x, freq j.1) *ᵥ f x) j.2) j.1 := by
  have g : qt 1 a (vanalyze f) j =
      vmulOp (fun x ↦ a (x, freq j.1)) (vanalyze f) j := by
    rw [← qt_position 1]
    simp only [qt_eq, matK_eq, block_apply, scalarK_apply, qtKernel_apply, qtCenter_one, xhat]
  rw [g, vmulOp_vanalyze (M := fun x ↦ a (x, freq j.1))
    (matLp (ha.comp (continuous_id.prodMk continuous_const)) _)
    (memLp_tvol hf _), vanalyze_apply]

variable {K R : Type} [Fintype K] [Fintype R]

theorem quant_atom {a : Hy (MSym 3 I J)} {b : Hy (MSym 3 I K)}
    {c : Hy (V 3 → Matrix R (J × K) ℂ)} {d : Hy (MSym 3 R I)} {m n r}
    (ha : Symb sharp 1 0 m a) (hb : Symb sharp 1 0 n b)
    (hc : Ev (Continuous c)) (hd : Symb sharp 1 0 r d) :
    Ev (Quantizes (atom₂ (qt 0 a) (qt 0 b) c (qt 1 d)) (atomSig a b c d)) := by
  filter_upwards [sendColumn ha, sendColumn hb, hc, (ha.raw 0).continuous,
    (hb.raw 0).continuous, (hd.raw 0).continuous] with _ a' b' cc ca cb cd l j k
  rw [atom₂_apply, a', b']
  simp only [map_smul, LinearMap.smul_apply, Matrix.mulVec_smul, smul_smul]
  rw [sendRow cd]
  · simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← osc_add, atomSig]
    rw [analyze_osc_mul, sub_add_eq_sub_sub, sub_right_comm]
  · refine ((continuous_osc _).mul (continuous_osc _)).smul
      (cc.matrix_mulVec (continuous_pi fun z ↦ ?_))
    simp only [outer_apply]
    have ca' : Continuous (fun x ↦ a (x, freq l.1) *ᵥ unit l.2) :=
      (ca.comp (continuous_id.prodMk continuous_const)).matrix_mulVec continuous_const
    have cb' : Continuous (fun x ↦ b (x, freq j.1) *ᵥ unit j.2) :=
      (cb.comp (continuous_id.prodMk continuous_const)).matrix_mulVec continuous_const
    exact ((continuous_apply z.1).comp ca').mul ((continuous_apply z.2).comp cb')

end

/-! ## Bilinear comparison

Our final comparison target is a bilinear interaction at its actual
price divided by `min` of the three scales. That divided price is not
the price of the quantized model; it is the price of the **error** made
by using the quantized model. We prove this after acting on all three ports by splitter/filter operators,
using cash on atom errors after telescoping the three slot differences.
-/

variable [Freq]

/-- One port, now at a fixed time. -/
structure Sound (A : Hy (Bind I)) : Prop where
  focus : Focus A.scale
  box : Ev (OpAnn 256 A.scale A.op)
  sym : Symb sharp 1 0 0 (homCut A.proj)
  idem : Ev (∀ z, z.2 ≠ 0 → A.proj z * A.proj z = A.proj z)
  lead : ∃ r : Hy (PS 3 → ℝ), Leading sharp 0 A.op (stripe A.scale r A.proj)

omit [QTAPI] in
theorem Projecting.sound {A : Hy (ℝ → FOp 3 I I)} (h : Projecting s p i A)
    (hs : Modes s) (hp : Focus p) (t : Hy ℝ) :
    Sound ⟨p, A t, s.proj i t⟩ where
  focus := hp
  box := h.box.mono fun hi ↦ hi t
  sym := (hs.proj i).cut_sym t
  idem := hs.diagonal.mono fun hi z hz ↦ (hi t z hz).idem _
  lead := h.symbol t

namespace Sound
variable {A : Hy (Bind I)} [Fintype J] {m : ℝ}

omit [QTAPI] in
theorem std (h : Sound A) : StdOp sharp 0 A.op := h.lead.choose_spec.std

omit [QTAPI] in
theorem sym_out (h : Sound A) {a : Hy (MSym 3 J I)} (ha : Symb sharp 1 0 m (homCut a)) :
    Symb sharp 1 0 m (A.outSym a) := by
  classical
  have hm : (1:ℝ) ≤ 64 := by norm_num
  have b := (leadingBuf (I := I) (.of_forall hm) h.focus.one_le).sym
  refine ((b.mat_mul (h.sym.mat_mul ha)).cong_order (by simp)).congr ?_
  filter_upwards [h.focus.cut hm] with _ hc
  funext z
  rw [Bind.outSym, Matrix.smul_mul, Matrix.one_mul]
  by_cases hz : bufSym 64 A.scale z.2 = 0
  · rw [hz, zero_smul, zero_smul]
  rw [homCut, homCut, hc _ hz, sub_zero, one_smul, one_smul]

end Sound

open Cash

section
variable {p q o : Hy ℝ}
variable {K R : Type} [Fintype J] [Fintype K] [Fintype R] {m n r : ℝ}

/-- Finance one interaction error-term using local operators. -/
theorem Funded.atom [Later] [VertexAPI]
    (a : Focus p) (b : Focus q) (c : Focus o) {w : ℝ} (hw : 1 ≤ w)
    {x : Hy (FOp 3 I J)} {y : Hy (FOp 3 I K)} {z : Hy (FOp 3 R I)}
    {f : Hy (ℝ → V 3 → Matrix R (J × K) ℂ)} (hf : Macro f) (t : Hy ℝ)
    (hx : StdOp sharp m x) (hy : StdOp sharp n y) (hz : StdOp sharp r z)
    (ix : Ev (InSupp (ann w p) x)) (iy : Ev (InSupp (ann w q) y)) (iz : Ev (OutSupp (ann w o) z))
    (hs : p ^ m * q ^ n * o ^ r ≲[sharp] divCost p q o) :
    Funded p q o (atom₂ x y (f t) z) := by
  have sleeve {p : Hy ℝ} (a : Focus p) : Sleeve w p :=
    ⟨a.one_le, .of_forall hw, .const _⟩
  have pa := a.pos.mono le_of_lt
  have pb := b.pos.mono le_of_lt
  have pc := c.pos.mono le_of_lt
  have ha : p ≲[sharp] max p q := .of_le pa (.of_forall (le_max_left ..))
  have hb : q ≲[sharp] max p q := .of_le pb (.of_forall (le_max_right ..))
  have pm : Ev (1 ≤ max p q) := a.one_le.mono le_max_of_le_left
  let g : Hy (Interaction I) := atom₂ x y (f t) z
  let T : Hy (FVertex I I I) := joint g
  obtain ⟨e, ht⟩ : Ev (fire T = g) ∧ Ev (VertexAnn w p q o T) := by
    apply ev_and.mp
    filter_upwards [ix, iy, iz] with _ xx yy zz
    have e (u v) : g (projOp (ann w p) u) (projOp (ann w q) v) = g u v := by
      simp only [g, atom₂_apply, xx.proj, yy.proj]
    exact ⟨fire_joint e (finite_ann ..) (finite_ann ..), inSupp_joint e,
      outSupp_joint fun u v => by simp only [g, atom₂_apply]; exact zz.write _⟩
  have fx := (sleeve a).forge law hx ix ha
  have fy := (sleeve b).forge law hy iy hb
  have fz := (sleeve c).printer
    ((hz.comp ((hf.opSmooth 0).std t)).cong_order (add_zero _))
    (iz.mono fun h => h.comp _) pm
  have cash : Cash.Pair (max p q) (fun u v => fire T u v) (divCost p q o) := by
    refine ((pair_atom fx fy (((hf.nice t).smooth 0).mono fun hi => hi.continuous) fz).trans hs).congr ?_
    filter_upwards [e] with _ e' uv
    simp only [e', g, atom₂_apply]
  exact ⟨T, e, cash.mask pa pb pc pm ha hb (.of_ann (.const _) ht), cash.peak sharp_le⟩

omit [Fintype I] [Freq] [QTAPI] [Fintype R] in
theorem through_atom (A B C : Bind I)
    (x : FOp 3 I J) (y : FOp 3 I K) (g : V 3 → Matrix R (J × K) ℂ) (z : FOp 3 R I) :
    through A B C (atom₂ x y g z) = atom₂ (x ∘ₗ A.op) (y ∘ₗ B.op) g (C.op ∘ₗ z) := by
  apply LinearMap.ext; intro u; apply LinearMap.ext; intro v
  simp only [through_apply, atom₂_apply, LinearMap.comp_apply]

omit [QTAPI] [Freq] [Fintype I] [Fintype R] in
theorem telescope (x x' : FOp 3 I J) (y y' : FOp 3 I K) (z z' : FOp 3 R I)
    (g : V 3 → Matrix R (J × K) ℂ) :
    atom₂ (x-x') y g z + atom₂ x' (y-y') g z + atom₂ x' y' g (z-z') =
      atom₂ x y g z - atom₂ x' y' g z' := by
  apply LinearMap.ext; intro u; apply LinearMap.ext; intro v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, atom₂_apply, map_sub, Pi.sub_apply,
    Matrix.mulVec_sub]
  rw [← add_sub_assoc, ← map_add, ← map_add, ← map_add, ← map_add]
  simp only [Pi.add_def, sub_add_sub_cancel, sub_add_cancel]

omit [QTAPI] in
theorem bill (a : Focus p) (b : Focus q) (c : Focus o) (e : o ≲[sharp] max p q)
    (hs : Shape m n r) :
    (p ^ (m-1) * q ^ n * o ^ r ≲[sharp] divCost p q o) ∧
    (p ^ m * q ^ (n-1) * o ^ r ≲[sharp] divCost p q o) ∧
    (p ^ m * q ^ n * o ^ (r-1) ≲[sharp] divCost p q o) := by
  have ha := a.pos
  have hb := b.pos
  have hc := c.pos
  have h : p ^ m * q ^ n * o ^ r ≲[sharp] qCost p q := by
    unfold qCost
    cases hs <;>
      ugrow [ha, hb, hc, e, Ev.of_forall (le_max_left p q), Ev.of_forall (le_max_right p q)]
  unfold divCost
  have hm : Ev (0 < min (min p q) o) :=
    filter_all _ => lt_min (lt_min ¡ha ¡hb) ¡hc
  refine ⟨?_, ?_, ?_⟩
  · ugrow [ha, hb, hc, h, hm, Ev.of_forall ((min_le_left _ o).trans (min_le_left p q))]
  · ugrow [ha, hb, hc, h, hm, Ev.of_forall ((min_le_left _ o).trans (min_le_right p q))]
  · ugrow [ha, hb, hc, h, hm, Ev.of_forall (min_le_right (min p q) o)]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Division
