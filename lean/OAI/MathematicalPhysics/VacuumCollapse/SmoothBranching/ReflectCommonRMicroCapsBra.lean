module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSwap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight

/-!
# Bilinear pairing on cylinder fields

In `Caps.Swap` the possible permutations of components are made
explicit via `Swap`; complex conjugation `cbar` on fields and
`cbarMat` on operators incorporate such a permutation.
This file is a guide to calculations with the bilinear pairing
`cbra x y := pair (cbar x) y`, the natural convention
for variations in ADS Parts X and Y.

Proof dependencies: assume `[BaseAPI]` to use these lemmas.
`Base.SignedTheory`, `Base.AbsoluteApp`, `Base.AbsoluteComp`
are pieces of this API (not separate contracts).

* Bilinearity holds even with no summability hypothesis.
  As in `Micro`, infinite sums use linear extension;
  regularity is needed for rearrangement, e.g. for symmetry,
  see `cbra_comm`, `Fits.cbra_comm_one`.
* Transpose is `cbarMat T†`, or just `T†` when `T` is real
  (`transpose_real`). See `MMaps.cbraLaw`.
* On suitable test domains (`BraDom`) this is all compatible
  with the algebra of `Ready` operators.
  See `Ready.cbarLaw`, `Ready.cbraLaw`, `Ready.transpose`.
  Example of use: given `d : BraDom D` and a real Hessian
  with `h : Ready D D T`, `hr : Ev (cbarMat T = T)`, get
  `h.cbraLaw_real' d hr hx hy : Ev (cbra y (T x) = cbra (T† y) x)`
  where `hx : D x`, `hy : D y`.
* Weak formulations even without regularity:
  `TestDom.cbra_ext`, `TestDom.ap_of_cbra`, `TestDom.transpose_of_cbra`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace ADS.RM
open scoped FilterAll
open Micro Ultra
open scoped ComplexConjugate

section

variable {I J : Type} [Swap I] [Swap J]

/-! ### Linear identities -/

theorem cbra_zero_left (y : CField I) : cbra 0 y = 0 := by
  rw [cbra, map_zero, pair_zero_left]

theorem cbra_zero_right (x : CField I) : cbra x 0 = 0 := pair_zero_right _

theorem cbra_add_left (x y z : CField I) :
    cbra (x + y) z = cbra x z + cbra y z := by
  rw [cbra, map_add, pair_add_left]
  rfl

theorem cbra_add_right (x y z : CField I) :
    cbra x (y + z) = cbra x y + cbra x z := pair_add_right ..

theorem cbra_neg_left (x y : CField I) : cbra (-x) y = -cbra x y := by
  rw [cbra, map_neg, pair_neg_left]; rfl

theorem cbra_neg_right (x y : CField I) : cbra x (-y) = -cbra x y := pair_neg_right ..

theorem cbra_sub_left (x y z : CField I) :
    cbra (x - y) z = cbra x z - cbra y z := by
  rw [cbra, map_sub, pair_sub_left]; rfl

theorem cbra_sub_right (x y z : CField I) :
    cbra x (y - z) = cbra x y - cbra x z := pair_sub_right ..

theorem cbra_smul_left (a : ℂ) (x y : CField I) :
    cbra (a • x) y = a * cbra x y := by
  rw [cbra, map_smulₛₗ, pair_smul_left, starRingEnd_self_apply]
  rfl

theorem cbra_smul_right (x : CField I) (a : ℂ) (y : CField I) :
    cbra x (a • y) = a * cbra x y := pair_smul_right ..

theorem cbra_rsmul_left (a : ℝ) (x y : CField I) :
    cbra (a • x) y = a * cbra x y := by
  rw [← Complex.coe_smul, cbra_smul_left]

theorem cbra_rsmul_right (x : CField I) (a : ℝ) (y : CField I) :
    cbra x (a • y) = a * cbra x y := by
  rw [← Complex.coe_smul, cbra_smul_right]

theorem cbra_sum_left {α : Type} (s : Finset α) (f : α → CField I) (x : CField I) :
    cbra (∑ i ∈ s, f i) x = ∑ i ∈ s, cbra (f i) x := by
  rw [cbra, map_sum, pair_sum_left]
  rfl

theorem cbra_sum_right {α : Type} (x : CField I) (s : Finset α) (f : α → CField I) :
    cbra x (∑ i ∈ s, f i) = ∑ i ∈ s, cbra x (f i) := pair_sum_right ..

theorem cbra_cbar_left (x y : CField I) :
    cbra (cbar x) y = pair x y := by rw [cbra, cbar_cbar]

theorem conj_cbra (x y : CField I) :
    conj (cbra x y) = cbra (cbar y) (cbar x) := by rw [cbra_cbar_left, cbra, conj_pair]

/-! ### Symmetry and tests -/

variable {x y : CField I}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FinSupp.cbar (hx : FinSupp x) : FinSupp (cbar x) := by
  rw [RM.cbar]
  refine (Set.Finite.preimage cbarSigned.equiv.injective.injOn hx).subset ?_
  intro i hi
  change _ ≠ 0 at hi
  change x (cbarSigned.idx i) ≠ 0
  rw [Signed.bar_apply] at hi
  exact fun h => hi (by rw [h, map_zero, mul_zero])

theorem cbra_unit (i) (y : CField I) : cbra (cbar (unit i)) y = y i := by
  rw [cbra_cbar_left, pair_unit_left]

theorem cbra_ext (h : ∀ z, FinSupp z → cbra z x = cbra z y) : x = y := by
  funext i
  simpa only [cbra_unit] using h _ (FinSupp.unit i).cbar

private theorem ball_cbar_one {r : ℝ} (hx : Ball 1 x r) : Ball 1 (cbar x) r := by
  rw [cbar]
  exact Signed.bar_ball _ (fun _ => rfl) hx

private theorem fits_cbar_one (hx : Fits 1 x) : Fits 1 (cbar x) := by
  obtain ⟨_, hx⟩ := hx
  exact ⟨_, ball_cbar_one hx⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Ball.cbra_le_one {r s : ℝ} (hx : Ball 1 x r) (hy : Ball 1 y s) :
    ‖cbra x y‖ ≤ r * s :=
  (ball_cbar_one hx).pair_le_one hy

section
variable [Base.SignedTheory]

/-- Caution: the extended sum need not respect permuting index.
Symmetry claims require actual summability. -/
theorem cbra_comm (h : Summable (fun i => conj (cbar x i) * y i)) :
    cbra x y = cbra y x := by
  have hh : pair (cbar (cbar x)) (cbar y) = conj (cbra x y) := by
    rw [cbra, cbar] at *
    exact Signed.pair_bar _ h
  rw [cbar_cbar] at hh
  rw [← starRingEnd_self_apply (cbra x y), ← hh, conj_pair]
  rfl

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FinSupp.cbra_comm (hx : FinSupp x) (y : CField I) :
    cbra x y = cbra y x :=
  RM.cbra_comm (hx.cbar.hasSum_pair_left y).summable

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Fits.cbra_comm {w} (hx : Fits w⁻¹ (cbar x)) (hy : Fits w y) :
    cbra x y = cbra y x :=
  RM.cbra_comm (hx.hasSum_pair hy).summable

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Fits.cbra_comm_one (hx : Fits 1 x) (hy : Fits 1 y) :
    cbra x y = cbra y x :=
  RM.cbra_comm ((fits_cbar_one hx).hasSum_pair_one hy).summable

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Fits.cbra_cbar_cbar (hx : Fits 1 x) (hy : Fits 1 y) :
    cbra (cbar x) (cbar y) = conj (cbra x y) := by
  rw [hx.cbra_comm_one hy, conj_cbra]

end

end

section

variable {I J : Type} [Swap I] [Swap J] {T : COp I J}
variable {x : CField I} {y : CField J}

theorem transpose_transpose (T : COp I J) :
    cbarMat (cbarMat T†)† = T := by
  rw [dag_cbarMat, cbarMat_cbarMat, MatOp.dag_dag]

theorem transpose_real {T : COp I J} (h : cbarMat T = T) : cbarMat T† = T† := by
  rw [← dag_cbarMat, h]

variable [Base.SignedTheory]

private theorem barLaw (h : T.AppOK x) : cbarMat T (cbar x) = cbar (T x) := by
  rw [cbarMat, cbar, cbar]
  exact Signed.bars_ap_bar _ _ h

private theorem barLaw' (h : T.AppOK (cbar x)) :
    cbar (cbarMat T x) = T (cbar x) := by
  have g := barLaw h
  rw [cbar_cbar] at g
  rw [g, cbar_cbar]

theorem cbraLaw_of_pair (h : T†.AppOK (cbar y))
    (he : pair (cbar y) (T x) = pair (T† (cbar y)) x) :
    cbra y (T x) = cbra (cbarMat T† y) x := by
  rw [cbra, cbra, barLaw' h, he]

variable [Base.AbsoluteApp]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FinSupp.cbraLaw' (hy : FinSupp y) (T : COp I J) (x : CField I) :
    cbra y (T x) = cbra (cbarMat T† y) x := by
  apply cbraLaw_of_pair (.of_finSupp hy.cbar)
  rw [MatOp.pair_finSupp hy.cbar T†, MatOp.dag_dag]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FinSupp.cbraLaw (hx : FinSupp x) (T : COp I J) (y : CField J) :
    cbra (T x) y = cbra x (cbarMat T† y) := by
  rw [hx.cbraLaw', transpose_transpose]

variable {w : Wt (CIdx × I)} {z : Wt (CIdx × J)}

theorem MMaps.cbraLaw' (h : MMaps w z T) (hx : Fits w x) (hy : Fits z⁻¹ (cbar y)) :
    cbra y (T x) = cbra (cbarMat T† y) x :=
  cbraLaw_of_pair (.of_mmaps h.dag hy) (h.law' hx hy)

theorem MMaps.cbraLaw (h : MMaps w z T) (hx : Fits w x) (hy : Fits z⁻¹ (cbar y)) :
    cbra (T x) y = cbra x (cbarMat T† y) := by
  have ha : Fits w⁻¹ (cbar (cbarMat T† y)) := by
    rw [barLaw' (.of_mmaps h.dag hy)]
    exact h.dag.ap hy
  rw [← hy.cbra_comm (h.ap hx), h.cbraLaw' hx hy, ha.cbra_comm hx]

end

/-! ### Test domains and square-summable rows

Frequently we want to apply one algebraic calculation on a fixed
regularity domain of full or conormal fields. Recall `Ready` records
the pairing law for a matrix and its adjoint preserving test domains.
If domain vectors are square-summable, one also gets absolute summability
(AppOK, CompOK) and, with conjugation invariance, an analogous algebra
of conjugated matrices and transposes.
-/

section Square
variable {I J K : Hy Type}
variable {D : ([UIdx] → Arr I) → Prop} {E : ([UIdx] → Arr J) → Prop}
    {F : ([UIdx] → Arr K) → Prop}
variable {T : [UIdx] → MatOp I J} {S : [UIdx] → MatOp J K}
variable {x : [UIdx] → Arr I}

/-- Domain lies in square-summable sequences. -/
def FitsDom (D : ([UIdx] → Arr I) → Prop) : Prop :=
  ∀ ⦃x : [UIdx] → Arr I⦄, D x → Ev (Fits 1 x)

namespace Ready

theorem col_fits (h : Ready D E T) (e : FitsDom E) :
    Ev (∀ i, Fits 1 (T.col i)) := by
  have hf : Ev (∀ x : Arr I, FinSupp x → Fits 1 (T x)) :=
    ev_forall'.mpr fun _ => ev_imp.mpr fun hx => e (h.ap (h.left.fin hx))
  filter_upwards [hf] with _ hf i
  rw [← MatOp.ap_unit]
  exact hf _ (.unit i)

theorem row_fits (h : Ready D E T) (d : FitsDom D) :
    Ev (∀ j, Fits 1 (T†.col j)) :=
  h.dag.col_fits d

theorem appOK_of_fits [Base.AbsoluteApp] (h : Ready D E T) (d : FitsDom D)
    (hx : Ev (Fits 1 x)) : Ev (T.AppOK x) :=
  filter_all _ => MatOp.AppOK.of_one ¡(h.row_fits d) ¡hx

theorem appOK [Base.AbsoluteApp] (h : Ready D E T) (d : FitsDom D) (hx : D x) :
    Ev (T.AppOK x) :=
  h.appOK_of_fits d (d hx)

theorem compOK [Base.AbsoluteComp] (g : Ready E F S) (h : Ready D E T) (e : FitsDom E) :
    Ev (S.CompOK T) :=
  filter_all _ => MatOp.CompOK.of_one ¡(g.row_fits e) ¡(h.col_fits e)

end Ready

end Square

/-! ### Real domains for cylinder fields -/

variable {I J K : Type} [Swap I] [Swap J] [Swap K]
variable {D : Hy (CField I) → Prop} {E : Hy (CField J) → Prop}
    {F : Hy (CField K) → Prop}
variable {T : Hy (COp I J)} {S : Hy (COp J K)}
variable {x x' : Hy (CField I)} {y : Hy (CField J)}

/-- A conjugation-invariant test domain of square-summable fields. -/
structure BraDom (D : Hy (CField I) → Prop) : Prop extends TestDom D where
  fits : FitsDom D
  bar {x : Hy (CField I)} : D x → D (cbar x)

theorem BraDom.cbra_comm [Base.SignedTheory] (d : BraDom D) (hx : D x) (hx' : D x') :
    Ev (cbra x x' = cbra x' x) :=
  filter_all _ => Fits.cbra_comm_one ¡(d.fits hx) ¡(d.fits hx')

namespace Ready

variable [Base.AbsoluteApp] [Base.SignedTheory]

theorem cbarLaw (h : Ready D E T) (d : BraDom D) (hx : D x) :
    Ev (cbarMat T (cbar x) = cbar (T x)) :=
  filter_all _ => barLaw ¡(h.appOK d.fits hx)

theorem cbarLaw' (h : Ready D E T) (d : BraDom D) (hx : D x) :
    Ev (cbarMat T x = cbar (T (cbar x))) := by
  filter_upwards [h.cbarLaw d (d.bar hx)] with _ hc
  rwa [cbar_cbar] at hc

theorem cbraLaw' (h : Ready D E T) (e : BraDom E) (hx : D x) (hy : E y) :
    Ev (cbra y (T x) = cbra (cbarMat T† y) x) :=
  filter_all _ => cbraLaw_of_pair
    ¡(h.dag.appOK e.fits (e.bar hy)) ¡(h.law' hx (e.bar hy))

private theorem apBar (h : Ready D E T) (d : BraDom D) (e : BraDom E) (hx : D x) :
    E (cbarMat T x) :=
  h.right.congr (e.bar (h.ap (d.bar hx)))
    (filter_all _ => Eq.symm ¡(h.cbarLaw' d hx))

theorem cbraLaw (h : Ready D E T) (d : BraDom D) (e : BraDom E) (hx : D x) (hy : E y) :
    Ev (cbra (T x) y = cbra x (cbarMat T† y)) :=
  filter_all _ =>
    (¡(e.cbra_comm (h.ap hx) hy)).trans ((¡(h.cbraLaw' e hx hy)).trans
      ¡(d.cbra_comm (h.dag.apBar e d hy) hx))

theorem bar (h : Ready D E T) (d : BraDom D) (e : BraDom E) :
    Ready D E (cbarMat T) where
  left := h.left
  right := h.right
  ap := h.apBar d e
  adj hy := by
    simp only [dag_cbarMat]
    exact h.dag.apBar e d hy
  law {x y} hx hy := by
    filter_upwards [h.cbarLaw' d hx, h.cbraLaw d e (d.bar hx) hy] with _ hc hp
    rw [hc, dag_cbarMat]
    rwa [cbra_cbar_left] at hp

theorem transpose (h : Ready D E T) (d : BraDom D) (e : BraDom E) :
    Ready E D (cbarMat T†) :=
  h.dag.bar e d

/-! #### Real matrices -/

theorem bar_real (h : Ready D E T) (d : BraDom D) (hr : Ev (cbarMat T = T)) (hx : D x) :
    Ev (T (cbar x) = cbar (T x)) := by
  filter_upwards [h.cbarLaw d hx, hr] with _ hp hr
  rwa [hr] at hp

theorem cbraLaw_real (h : Ready D E T) (d : BraDom D) (e : BraDom E)
    (hr : Ev (cbarMat T = T)) (hx : D x) (hy : E y) :
    Ev (cbra (T x) y = cbra x (T† y)) := by
  filter_upwards [h.cbraLaw d e hx hy, hr] with _ hp hr
  rwa [transpose_real hr] at hp

theorem cbraLaw_real' (h : Ready D E T) (e : BraDom E)
    (hr : Ev (cbarMat T = T)) (hx : D x) (hy : E y) :
    Ev (cbra y (T x) = cbra (T† y) x) := by
  filter_upwards [h.cbraLaw' e hx hy, hr] with _ hp hr
  rwa [transpose_real hr] at hp

end Ready

namespace Ready
variable [Base.AbsoluteComp] [Base.SignedTheory]

theorem cbarMat_mul (g : Ready E F S) (h : Ready D E T) (e : BraDom E) :
    Ev (cbarMat (S ⊚ T) = cbarMat S ⊚ cbarMat T) := by
  filter_upwards [g.compOK h e.fits] with _ hc
  simp only [cbarMat]
  exact Signed.bars_mul _ _ _ hc

theorem mul_real (g : Ready E F S) (h : Ready D E T) (e : BraDom E)
    (gs : Ev (cbarMat S = S)) (ht : Ev (cbarMat T = T)) :
    Ev (cbarMat (S ⊚ T) = S ⊚ T) := by
  filter_upwards [g.cbarMat_mul h e, gs, ht] with _ hm hs ht
  rw [hm, hs, ht]

end Ready

/-! ### Weak formulations -/

namespace TestDom

theorem cbra_ext (d : TestDom D)
    (h : ∀ z : Hy (CField I), D z → Ev (cbra z x = cbra z x')) : Ev (x = x') := by
  have h' : Ev (∀ z, FinSupp z → cbra z x = cbra z x') :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => h z (d.fin hz)
  exact filter_all _ => RM.cbra_ext ¡h'

theorem cbra_ext' (d : TestDom D)
    (h : ∀ z : Hy (CField I), D z → Ev (cbra x z = cbra x' z)) : Ev (x = x') := by
  have he : Ev (cbar x = cbar x') := d.pair_ext' h
  filter_upwards [he] with _ he
  exact (cbar_cbar x).symm.trans ((congrArg cbar he).trans (cbar_cbar x'))

variable [Base.SignedTheory] [Base.AbsoluteApp]

theorem ap_of_cbra (e : TestDom E)
    (h : ∀ z : Hy (CField J), E z → Ev (cbra z y = cbra (cbarMat T† z) x)) :
    Ev (T x = y) := by
  have h' : Ev (∀ z, FinSupp z → cbra z y = cbra (cbarMat T† z) x) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => h z (e.fin hz)
  filter_upwards [h'] with _ hh
  apply RM.cbra_ext
  intro z hz
  rw [hh z hz, hz.cbraLaw']

theorem transpose_of_cbra (d : TestDom D)
    (h : ∀ z : Hy (CField I), D z → Ev (cbra (T z) y = cbra z x)) :
    Ev (cbarMat T† y = x) := by
  apply d.ap_of_cbra
  intro z hz
  simp only [transpose_transpose]
  exact filter_all _ => Eq.symm ¡(h z hz)

/-- No assumption of continuity or preservation: to identify
matrices as transpose, test them on any test domains. -/
theorem transpose_of_cbraLaw (d : TestDom D) (e : TestDom E)
    {A : Hy (COp J I)}
    (h : ∀ (x : Hy (CField I)) (y : Hy (CField J)), D x → E y →
      Ev (cbra (T x) y = cbra x (A y))) :
    Ev (cbarMat T† = A) :=
  e.mat_ext fun y hy => d.transpose_of_cbra fun x hx => h x y hx hy

theorem cbarMat_ext (d : TestDom D) {U : Hy (COp I J)}
    (h : ∀ x : Hy (CField I), D x → Ev (U (cbar x) = cbar (T x))) :
    Ev (cbarMat T = U) := by
  apply TestDom.finDom.mat_ext
  intro x hx
  have hf : Ev (FinSupp (cbar x)) := by
    change Ev (FinSupp x) at hx
    exact filter_all _ => FinSupp.cbar ¡hx
  filter_upwards [hf, h _ (d.fin hf)] with _ hf he
  rw [← barLaw (.of_finSupp hf), cbar_cbar] at he
  exact he.symm

theorem real_of_commute (d : TestDom D)
    (h : ∀ x : Hy (CField I), D x → Ev (T (cbar x) = cbar (T x))) :
    Ev (cbarMat T = T) :=
  d.cbarMat_ext h

end TestDom

end ADS.RM

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
