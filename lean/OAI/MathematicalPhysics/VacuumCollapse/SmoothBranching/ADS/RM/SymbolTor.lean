module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolTor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOKernel

/-!
# Torus step

Proof of `TorAPI`. We leverage the earlier torus symbolic calculus
`Micro.StdOp`, here in the simpler standard symbol class (no ρδ losses).
To detect exact symbols to the desired order from identities on operators,
we also use injectivity up to smoothing; see below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace TorProof

variable {n : ℕ} {I J K : Type} {b : Budget} {A B : Hy ℝ} {m l : ℝ}

/-! ## Preliminary lemmas -/

theorem inv_bd : A⁻¹ * A ≲[b] 1 := by
  apply Budget.Bound.of_abs_le
  apply Ev.of_forall
  by_cases h : A = 0 <;> simp [h]

def normed (A : ℝ) (a : MSym n I J) : MSym n I J :=
  (A : ℂ)⁻¹ • a

section Cost

variable [Fintype I] [Fintype J] {a : Hy (MSym n I J)}

theorem normalize (ha : TorSymbol b A m a) : Symb b 1 0 m (normed A a) := by
  refine ⟨fun _ => ha.per.mono fun h p x k =>
    congrArg ((A : ℂ)⁻¹ • ·) (h p x k), fun z _ j _ => ?_⟩
  simp only [normed, ← Complex.ofReal_inv, Pi.smul_apply, symZoom, zoom, neg_zero,
    Real.rpow_zero, one_smul, Real.rpow_one]
  have h := ha.jet z.1 z.2
  unfold SymbolAt at h
  refine ((h.const_smul (Budget.Bound.refl A⁻¹)).mono ?_ j)
  simp only [← mul_assoc]
  exact inv_bd.mul_left .rfl

theorem restore_eq (ha : TorSymbol b A m a) :
    Ev (a = (A : ℂ) • normed A a) := by
  simp only [normed, smul_smul, funext_iff, Pi.smul_apply]
  refine ev_forall.mpr fun z => ?_
  have h := ha.jet z.1 z.2
  unfold SymbolAt at h
  obtain ⟨C, -, -, hh⟩ := h.val
  filter_upwards [hh] with i hi
  by_cases e : A = 0
  · simpa [e] using hi
  · rw [mul_inv_cancel₀ (by exact_mod_cast e), one_smul]

theorem restore (ha : Symb b 1 0 m a) {g : Hy (MSym n I J)}
    (he : Ev (g = (A : ℂ) • a)) : TorSymbol b A m g := by
  refine ⟨?_, fun x p => ?_⟩
  · filter_upwards [he, ha.periodic trivial] with i he hp
    rw [he]
    exact fun p x k => congrArg ((A : ℂ) • ·) (hp p x k)
  · have h := (ha.allJet (x, p)).const_smul (Budget.Bound.refl A)
    simp only [symZoom, zoom, neg_zero, Real.rpow_zero, one_smul, Real.rpow_one] at h
    unfold SymbolAt
    refine h.congr (he.mono fun he => ?_)
    exact Filter.Eventually.of_forall fun _ => congrFun he _

end Cost

section Product

variable [Fintype I] [Fintype J] [Fintype K]

def pair2 (a : MSym n J K) (g : MSym n I J) :=
  ∑ j ∈ Finset.range 2, mixTerm (.comp 0 0 0) j a g

theorem pair2_eq (a : MSym n J K) (g : MSym n I J) (z) :
    pair2 a g z = a z * g z - Complex.I • (∑ i, pξ i a z * px i g z) := by
  simp [pair2, Finset.sum_range_succ, mixTerm_zero, mixTerm_one, mixD, Mix.comp,
    Complex.inv_I, ← Finset.smul_sum, sub_eq_add_neg]

theorem pair2_smul (a : MSym n J K) (g : MSym n I J) (x y : ℂ) :
    pair2 (x • a) (y • g) = (x * y) • pair2 a g := by
  funext z
  simp only [Pi.smul_apply, pair2_eq, pξ, px, fderiv_const_smul_field,
    smul_apply, Matrix.smul_mul, Matrix.mul_smul,
    ← Finset.smul_sum, smul_sub, mul_smul, smul_comm Complex.I, smul_comm y x]

variable {a : Hy (MSym n J K)} {g : Hy (MSym n I J)}

theorem pair2_sym (ha : Symb b 1 0 m a) (hg : Symb b 1 0 l g) :
    Symb b 1 0 (m + l) (pair2 a g) :=
  .sum fun j _ => (ha.mixTerm hg _ j).mono_order (by simp)

end Product

theorem torLeft_eq [Fintype I] (a : MSym n I J) :
    torLeft a = MatOp.pack (qt 0 a) := by
  apply MatOp.ext
  rintro ⟨j, k⟩ ⟨i, l⟩
  rw [torLeft_get, MatOp.pack_get, mat_qt, qtCenter_zero]
  rfl

section Orders

variable {T U : Hy (MatOp (Λ n × I) (Λ n × J))}

theorem cast_bd : ‖(A : ℂ)‖ ≲[b] A := by
  exact .of_abs_le (.of_forall (by simp))

theorem normalize_ord (h : TorOrd b A m T) :
    OrdOp b m (((A : ℂ)⁻¹ • T).run) := by
  refine .of_bd fun s => ?_
  simp only [MatOp.run_smul, ← Complex.ofReal_inv]
  exact (RBd.smul (h s) cast_bd).trans inv_bd

theorem restore_ord (h : OrdOp b m T.run) (he : Ev (U = (A : ℂ) • T)) :
    TorOrd b A m U := by
  intro s
  have ht' := (h.bd s).smul (cast_bd (A := A))
  simp only [mul_one, ← MatOp.run_smul] at ht'
  exact ht'.congr (he.mono fun e => congrArg _ e.symm)

end Orders

abbrev OpM (n : ℕ) (I J : Type) := MatOp (Λ n × I) (Λ n × J)

variable [QTAPI] [Fintype I] [Fintype J] [Fintype K]

/-! ## Commutators

We use the standard class over cost `1`, rescaling as needed. The action
`run` on all arrays (even non-summable ones) can be tracked via `adj (adj ·)`.
For instance, an identity at the operator level feeds back into a
standard-class estimate for a matrix product. No extension conventions
need to be compatible off of Sobolev spaces.
-/

theorem lead_pack {T : Hy (FOp n I J)} {a : Hy (MSym n I J)}
    (h : Leading b m T a) : Leading b m (MatOp.pack T).run a := by
  simp only [MatOp.run_pack]
  simpa only [Matrix.conjTranspose_conjTranspose] using h.adj.adj

theorem lead {a : Hy (MSym n I J)} (ha : Symb b 1 0 m a) :
    Leading b m (torLeft a).run a := by
  simp only [torLeft_eq]
  exact lead_pack (.qt_left ha)

section Scalar

variable [DecidableEq I]

theorem scalar {f : Hy (V n → ℂ)} (hf : TorCoeff b 1 f) :
    Leading b 0 (torScalarOp (I := I) f).run (fun z => f z.1 • 1) := by
  have hs : Symb b 1 0 0 (fun z => f z.1) :=
    .position le_rfl (fun _ => hf.per) (fun x j _ => hf.jet x j)
  simp only [← torLeft_scalar]
  exact lead ((hs.smul .matrix_one).cong_order (zero_add _))

def dterm (v : V n → V n) (i : Fin n) : OpM n I I :=
  torScalarOp (fun x => v x i) ⊚ torDiffOp i

def dsym (v : V n → V n) (i : Fin n) (z : PS n) : ℂ :=
  (v z.1 i : ℂ) * (Complex.I * z.2 i)

def momsym (v : V n → V n) (z : PS n) : ℂ :=
  (-Complex.I / 2) * ((∑ i, dsym v i z) - conj (∑ i, dsym v i z))

variable {v : Hy (V n → V n)}

theorem lead_dterm (hv : TorCoeff b 1 v) (i : Fin n) :
    Leading b 1 (dterm (I := I) v i).run (fun z => dsym v i z • 1) := by
  have hc : TorCoeff b 1 (fun x => (v x i : ℂ)) :=
    ⟨hv.per.mono fun h x k => congrArg (fun y : V n => (y i : ℂ)) (h x k),
     fun x => ((hv.jet x).apply i).map Complex.ofRealCLM⟩
  have hd : Leading b 1 (torDiffOp (I := I) i).run (fun z => (Complex.I * z.2 i) • 1) :=
    lead_pack (.diff i)
  simp only [dterm, MatOp.mul_eq]
  refine lead_pack ?_
  simpa only [dsym, mul_smul, Matrix.smul_mul, Matrix.one_mul, zero_add]
    using (scalar hc).comp hd

theorem mom (hv : TorCoeff b 1 v) :
    Leading b 1 (torMomOp (I := I) v).run (fun z => momsym v z • 1) := by
  have h : Leading b 1 (∑ i, dterm (I := I) v i).run
      (∑ i, fun z => dsym v i z • 1) := by
    simp only [MatOp.run_sum]
    exact .sum fun i _ => lead_dterm hv i
  simp only [torMomOp, MatOp.run_smul, MatOp.run_sub, MatOp.run_dag]
  refine ((h.sub h.adj).smul (r := -Complex.I / 2) (.const _)).congr_sym ?_
  apply Ev.of_forall
  intro
  funext z
  simp only [momsym, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply,
    ← Finset.sum_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Complex.star_def, mul_smul, sub_smul]

end Scalar

theorem comm [DecidableEq I] [DecidableEq J]
    {T : Hy (OpM n I J)} (h : TorPDO b A m T)
    {X : Hy (OpM n I I)} {Y : Hy (OpM n J J)} {f : Hy (PS n → ℂ)}
    (hx : Leading b l X.run (fun z => f z • 1))
    (hy : Leading b l Y.run (fun z => f z • 1)) :
    TorPDO b A (m + l - 1) (Y ⊚ T - T ⊚ X) := by
  unfold TorPDO at *
  obtain ⟨U, hu, e⟩ := h
  refine ⟨Y ⊚ U - U ⊚ X, ?_, e.mono fun e => ?_⟩
  · simp only [MatOp.mul_eq, ← map_sub, MatOp.run_pack]
    exact (hu.comm_scalar hx hy).sub_symm.adj.adj
  · dsimp only at e ⊢
    rw [e, MatOp.mul_smul, MatOp.smul_mul, smul_sub]

/-! ## Detection of symbols

An operator relation entails symbol agreement. To get the exact
order (not epsilon worse) it is convenient to use `StdOp` itself,
not just Sobolev order, and to leverage Q-injectivity a little
deeper.
-/

theorem detect {a : Hy (MSym n I J)} (ha : Symb b 1 0 m a) (hl : l ≤ m)
    (h : StdOp b l (qt 0 a)) : Symb b 1 0 l a := by
  obtain ⟨g, hg, he⟩ := h (l - 1)
  simp only [← map_sub] at he
  have h' : Symb b 1 0 l (a - g) :=
    (ha.sub (hg.mono_order hl)).of_ord_left he (by simp)
  simpa only [sub_add_cancel] using h'.add hg

theorem adjoint_sym {a : Hy (MSym n I J)} {c : Hy (MSym n J I)}
    (ha : Symb b 1 0 m a) (hc : Symb b 1 0 m c)
    (he : Ev (torLeft c = (torLeft a)†)) :
    Symb b 1 0 (m - 1) (fun z => c z - (a z)ᴴ) := by
  change Symb _ _ _ _ (c - fun z => (a z)ᴴ)
  refine detect (hc.sub ha.conjTranspose) (by simp) ?_
  simp only [map_sub]
  refine (lead hc).sub_qt.sub_symm.sub_trans ?_
  have h := (lead ha).adj.sub_qt
  exact h.congr (he.mono fun e => by rw [e, MatOp.run_dag])

omit [QTAPI] in
theorem std_pack {T : Hy (FOp n I J)} (h : OrdOp b m T)
    (hp : StdOp b l (MatOp.pack T).run) : StdOp b l T :=
  hp.congr_fits fun s => (h.bd_in s).maps.mono fun h x hx => by
    rw [MatOp.run_pack]
    exact h.adj_adj hx

omit [QTAPI] [Fintype I] [Fintype J] [Fintype K] in
theorem pack_mul {T : Hy (FOp n J K)} {U : Hy (FOp n I J)}
    (ht : OrdOp b m T) (hu : OrdOp b l U) :
    Ev (MatOp.pack T ⊚ MatOp.pack U = MatOp.pack (T ∘ₗ U)) := by
  filter_upwards [(ht.bd_in 0).maps, (hu.bd 0).maps] with i ht hu
  refine MatOp.ext_col fun p => ?_
  rw [MatOp.mul_col, MatOp.run_pack, MatOp.pack_col, MatOp.pack_col]
  exact ht.adj_adj (hu.ap (ball_unit _ _).fits)

theorem product_sym
    {a : Hy (MSym n J K)} {g : Hy (MSym n I J)} {c : Hy (MSym n I K)}
    (ha : Symb b 1 0 m a) (hg : Symb b 1 0 l g) (hc : Symb b 1 0 (m + l) c)
    (he : StdOp b (m + l - 2) (torLeft c - torLeft a ⊚ torLeft g).run) :
    Symb b 1 0 (m + l - 2) (c - pair2 a g) := by
  have h₁ := ha.qt_order .standard 0
  have h₂ := hg.qt_order .standard 0
  have h : StdOp b (m + l - 2) (qt 0 c - qt 0 a ∘ₗ qt 0 g) :=
    std_pack ((hc.qt_order .standard 0).sub (h₁.comp h₂))
      (he.congr ((pack_mul h₁ h₂).mono fun e => by
        rw [torLeft_eq, torLeft_eq, torLeft_eq, e, map_sub]))
  refine detect (hc.sub (pair2_sym ha hg)) (by simp) ?_
  simp only [map_sub]
  exact h.sub_trans (by
    simpa only [Nat.cast_ofNat, pair2] using ha.std_comp hg 0 0 0 2)

/-! ## With costs -/

theorem adjoint {a : Hy (MSym n I J)} {c : Hy (MSym n J I)}
    (ha : TorSymbol b A m a) (hc : TorSymbol b A m c)
    (he : Ev (torLeft c = (torLeft a)†)) :
    TorSymbol b A (m - 1) (fun z => c z - (a z)ᴴ) := by
  refine restore (adjoint_sym (normalize ha) (normalize hc) ?_) ?_
  · simp only [normed, map_smul, MatOp.dag_smul, map_inv₀, Complex.conj_ofReal]
    exact he.mono fun e => by rw [e]
  · filter_upwards [restore_eq ha, restore_eq hc] with i ha hc
    funext z
    simp only [Pi.smul_apply, smul_sub]
    rw [← Pi.smul_apply, ← hc, ← Complex.conj_ofReal A, ← Complex.star_def,
      ← Matrix.conjTranspose_smul, ← Pi.smul_apply, ← ha]

theorem product
    {a : Hy (MSym n J K)} {g : Hy (MSym n I J)} {c : Hy (MSym n I K)}
    (ha : TorSymbol b A m a) (hg : TorSymbol b B l g)
    (hc : TorSymbol b (A * B) (m + l) c)
    (he : ∀ r : ℝ, TorOrd b (A * B) r (torLeft c - torLeft a ⊚ torLeft g)) :
    TorSymbol b (A * B) (m + l - 2)
      (fun z => c z - a z * g z + Complex.I • (∑ i, pξ i a z * px i g z)) := by
  refine restore (product_sym (normalize ha) (normalize hg) (normalize hc) ?_) ?_
  · refine .of_smoothing fun r => (normalize_ord (he r)).congr (.of_forall ?_)
    intro
    simp only [normed, map_smul, MatOp.smul_mul, MatOp.mul_smul,
      smul_sub, smul_smul, Complex.ofReal_mul, mul_inv, mul_comm]
  · filter_upwards [restore_eq ha, restore_eq hg, restore_eq hc] with i ha hg hc
    rw [smul_sub, ← hc, Complex.ofReal_mul, ← pair2_smul, ← ha, ← hg]
    funext z
    simp only [Pi.sub_apply, pair2_eq, sub_add]

theorem pdo {a : Hy (MSym n I J)} (ha : TorSymbol b A m a) :
    TorPDO b A m (torLeft a) := by
  unfold TorPDO
  refine ⟨_, (lead (normalize ha)).std, (restore_eq ha).mono fun e => ?_⟩
  rw [← map_smul, ← e]

omit [QTAPI] in
theorem of_std {T : Hy (OpM n I J)} (h : StdOp b m T.run) : TorPDO b 1 m T := by
  unfold TorPDO
  exact ⟨_, h, .of_forall (by simp)⟩

theorem order {T : Hy (OpM n I J)} (h : TorPDO b A m T) : TorOrd b A m T := by
  unfold TorPDO at h
  obtain ⟨_, h, e⟩ := h
  exact restore_ord h.ord e

end TorProof

open TorProof in
public theorem makeTorAPI [QTAPI] : TorAPI where
  order := order
  pdo := pdo
  pdo_torScalarOp hf := by classical exact of_std (scalar hf).std
  pdo_torMomOp hv := by classical exact of_std (mom hv).std
  comm_scalar h _ hf := by
    classical
    simpa only [add_zero] using TorProof.comm h (scalar hf) (scalar hf)
  comm_mom h _ hv := by
    classical
    simpa only [add_sub_cancel_right] using TorProof.comm h (mom hv) (mom hv)
  mono_budget h _ hb := by
    unfold TorPDO at *
    obtain ⟨_, h, e⟩ := h
    exact ⟨_, h.mono_budget hb, e⟩
  product := product
  adjoint := adjoint

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.makeTorAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
