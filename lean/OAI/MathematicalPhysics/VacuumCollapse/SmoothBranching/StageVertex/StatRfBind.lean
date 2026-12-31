module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StageVertex.StatRfWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfSimulation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierBox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice
import Mathlib.Analysis.Matrix.PosDef

/-!
# Damping and local division assembly

We finish local division, using the same principal part hypothesis
on damped outputs as on wave outputs. We can then assemble both on
the torus and with transfer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StageVertex

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped Extensions.Matrix Ultra.Auction

open Stat hiding Band sandwich
open Stat.Rf Micro Ultra
open Stat.Power (Radial Leak)
open scoped FastInstances
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

open Stat.Rf.Division

/-!
## Routing the damped output

Witness for the damp leg of `Division.reassemble`. Companion of the wave case
`Script.piece`. With variable geometry, the damp mode eigenvalue need not
be a Fourier multiplier. We build a self-adjoint strictly dissipative model
with the right principal symbol, preserving the annulus `ann 256`:

  -(diag ε‖ξ‖cut + A* A),     A = buffered quantization of
  √(rate · length - ε‖ξ‖).

This auxiliary generator is fixed in time, so we can diagonalize on the annulus
once and for all. The resulting change of basis has negligible cost (only
output leg, so no peak estimates needed); it stays fixed through differentiation,
giving a damped route with exact diagonal generator and no new defects.
-/

section Spectral

variable {ι : Type}

/-- The dissipative generator; `A` boxed on a finite set. -/
def absorber (w : ι → ℝ) (A : Op ι ι) : Op ι ι :=
  -(diagOp (fun i => Complex.ofReal (w i)) + adj A ∘ₗ A)

open scoped ComplexOrder

open Matrix in
theorem psd [DecidableEq ι] [Fintype ι] {M : Matrix ι ι ℂ} (h : M.PosSemidef) :
    ∃ (U : Matrix ι ι ℂ) (e : ι → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i, 0 ≤ e i) ∧
      M * U = U * diagonal (fun i => Complex.ofReal (e i)) := by
  let P := h.1.eigenvectorUnitary
  let U := P.val
  have he : Uᴴ * U = 1 := P.property.1
  refine ⟨U, _, he, P.property.2, h.eigenvalues_nonneg, ?_⟩
  have q : M = U * diagonal (fun i => Complex.ofReal (h.1.eigenvalues i)) * Uᴴ :=
    h.1.spectral_theorem
  exact (congrArg (· * U) q).trans (by rw [mul_assoc, he, mul_one])

open Matrix in
theorem psd_shift [DecidableEq ι] [Fintype ι]
    {w : ι → ℝ} {c : ℝ} (h : ∀ i, c ≤ w i) (N : Matrix ι ι ℂ) :
    ∃ (U : Matrix ι ι ℂ) (e : ι → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i, c ≤ e i) ∧
      -(diagonal (fun i => Complex.ofReal (w i)) + Nᴴ * N) * U =
        U * diagonal (fun i => Complex.ofReal (-e i)) := by
  let M := diagonal (fun i => Complex.ofReal (w i)) + Nᴴ * N
  let S : Matrix ι ι ℂ := diagonal fun _ => ↑c
  have hp : (M - S).PosSemidef := by
    unfold M S
    rw [add_sub_right_comm, diagonal_sub]
    refine .add (posSemidef_diagonal_iff.mpr fun i => ?_) (posSemidef_conjTranspose_mul_self _)
    rw [sub_nonneg]
    exact_mod_cast h i
  obtain ⟨U,e,a,b,he,eq⟩ := psd hp
  have sc : S * U = U * S := by
    ext
    rw [diagonal_mul, mul_diagonal, mul_comm]
  rw [sub_mul, sc, sub_eq_iff_eq_add, ← mul_add] at eq
  refine ⟨U, fun i => e i + c, a, b, fun i => le_add_of_nonneg_left (he i), ?_⟩
  change -M * _ = _
  rw [neg_mul, eq, ← mul_neg]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j; simp [S]
  · simp [S, diagonal_apply_ne _ hij]

variable {s : Set ι} {A B : Op ι ι}

theorem diag_box (h : Box s s B) (g : Arr ι) : Box s s (B ∘ₗ diagOp g) := by
  refine ⟨.of_read fun _ _ e => h.1.read ?_, h.2.comp _⟩
  intro i hi
  rw [diagOp_apply, diagOp_apply, e hi]

theorem box_absorber (hA : Box s s A) (hB : Box s s B) (w : ι → ℝ) :
    Box s s (B ∘ₗ absorber w A) := by
  rw [absorber, LinearMap.comp_neg, LinearMap.comp_add]
  exact ((diag_box hB _).add (hB.comp (hA.adjoint.comp hA))).neg

theorem absorber_box (hA : Box s s A) (hB : Box s s B) (w : ι → ℝ) :
    Box s s (absorber w A ∘ₗ B) := by
  rw [absorber, LinearMap.neg_comp, LinearMap.add_comp]
  exact .neg (.add ⟨hB.1.comp _, .of_write fun x => (hB.2.write x).diag _⟩
    ((hA.adjoint.comp hA).comp hB))

theorem subMat_diag [DecidableEq s] (g : Arr ι) :
    subMat s s (diagOp g) = Matrix.diagonal (fun i : s => g i) := by
  ext i j
  rw [subMat_apply, mat_diagOp]
  classical
  simp [unit, Set.indicator, Matrix.diagonal_apply, Subtype.coe_inj]

theorem partial_iso (hs : s.Finite) (h : Box s s B)
    (e : adj B ∘ₗ B = projOp s) : Bd 1 1 B 1 := by
  apply Bd.of_wadj_comp ((h.boxed hs hs).maps_all _ _) zero_le_one
  rw [wadj, mul_one, inv_one, weightOp_one, LinearMap.comp_id, LinearMap.id_comp,
    one_pow, e]
  exact (bd_projOp _ _).test

theorem spectral (hs : s.Finite) (hA : Box s s A)
    {w : ι → ℝ} {c : ℝ} (hc : ∀ i ∈ s, c ≤ w i) :
    ∃ (U V : Op ι ι) (e : ι → ℝ),
      Box s s U ∧ Bd 1 1 U 1 ∧ Box s s V ∧ Bd 1 1 V 1 ∧
      U ∘ₗ V = projOp s ∧ (∀ i ∈ s, c ≤ e i) ∧
      absorber w A ∘ₗ U = U ∘ₗ diagOp (fun i => ↑(-e i)) := by
  classical
  let := hs.fintype
  obtain ⟨P,e,a,b,d,E⟩ := psd_shift (fun i : s => hc i i.2) (subMat s s A)
  let l (i : ι) := if h : i ∈ s then e ⟨i,h⟩ else 0
  have el (i : s) : l i = e i := dite_eq_left i.2
  let U := inclMat s s P
  have bx := box_inclMat P
  have p : U ∘ₗ adj U = projOp s := by
    rw [← inclMat_conjTranspose hs, ← inclMat_mul hs, b, inclMat_one hs]
  refine ⟨U, adj U, l, bx, partial_iso hs bx ?_, bx.adjoint, partial_iso hs bx.adjoint ?_,
    p, fun i hi => (el ⟨i,hi⟩).symm ▸ d _, ?_⟩
  · rw [← inclMat_conjTranspose hs, ← inclMat_mul hs, a, inclMat_one hs]
  · rw [(bx.boxed hs hs).adj_adj, p]
  · apply (absorber_box hA bx w).ext_subMat (diag_box bx _) hs
    rw [subMat_comp _ _ (.inr bx.2), subMat_comp _ _ (.inl bx.1)]
    rw [subMat_inclMat, absorber, map_neg, map_add, subMat_comp _ _ (.inr hA.2),
      subMat_adj, subMat_diag, subMat_diag]
    simp only [el]
    exact E

end Spectral

section Root

abbrev H (m : ℝ) (f : Hy (PS 3 → ℝ)) : Prop :=
  HomGood m (fun _ : ℝ => f)

theorem scale {f : Hy (PS 3 → ℝ)} (hf : H 1 f)
    {r : Hy ℝ} (hr : r ≲[sharp] 1) : H 1 (fun z => r * f z) := by
  have r0 : H 0 (fun _ => r) := .const (by aprice [hr])
  exact (r0.bilinear (ContinuousLinearMap.mul ℝ ℝ) hf).cong_degree (zero_add _)

theorem scale_length {l : Hy (PS 3 → ℝ)} (hl : LengthGood l)
    {r : Hy ℝ} (hr : Ev (0 < r) ∧ r ≐[sharp] 1) :
    LengthGood (fun z => r * l z) where
  hom := scale hl.hom hr.2.1
  nonneg := by
    filter_upwards [hr.1, hl.nonneg] with _ hp h z
    exact mul_nonneg hp.le (h z)
  elliptic z := by aprice [hr, hl.elliptic z]

/-- Extract a strictly elliptic diagonal part. -/
theorem extract {l : Hy (PS 3 → ℝ)} (hl : LengthGood l) :
    ∃ ε : Hy ℝ, Ev (0 < ε) ∧ ε ≐[sharp] 1 ∧
      Ev (∀ z, 2 * (ε * eucl z.2) ≤ l z) := by
  obtain ⟨C,hc,hp,h⟩ := sharp.uniform (fun _ => True)
    (fun z : PS 3 => eucl z.2) l (fun z _ => hl.elliptic z)
  have hb : C ≲[sharp] 1 := sharp.bound_one.mpr hc
  refine ⟨1 / (C+1) / 2, by aprice [hp], by aprice [hp,hb], ?_⟩
  filter_upwards [hp, h, hl.nonneg] with _ hp h n z
  specialize n z
  specialize h z trivial
  rw [abs_of_nonneg (eucl_nonneg _), abs_of_nonneg n] at h
  field_simp
  nlinarith

theorem sqrt_hom {f : Hy (PS 3 → ℝ)} (hf : H 1 f)
    {ε : Hy ℝ} (hp : Ev (0 < ε)) (he : ε ≐[sharp] 1)
    (h : Ev (∀ z, ε * eucl z.2 ≤ f z)) :
    H (1/2) (fun z => Real.sqrt (f z)) where
  hom := by
    filter_upwards [hf.hom] with _ h p x ξ hξ r hr
    rw [h p x ξ hξ r hr, Real.rpow_one, ← Real.sqrt_eq_rpow, smul_eq_mul,
      Real.sqrt_mul hr.le]
    rfl
  per := by
    filter_upwards [hf.per] with _ h p ξ hξ
    exact (h p ξ hξ).map Real.sqrt
  jet z hz k := by
    have le : Ev (ε ≤ f z.2) := by
      filter_upwards [h,hz] with _ h e
      simpa only [e, mul_one] using h z.2
    simpa only [abs_one, Real.sqrt_one] using
      JPrice.sqrt (hf.jet z hz k) (by aprice [hp,he,le])

theorem root {l : Hy (PS 3 → ℝ)} (hl : LengthGood l) :
    ∃ (ε : Hy ℝ) (q : Hy (PS 3 → ℝ)),
      Ev (0 < ε) ∧ ε ≐[sharp] 1 ∧ H (1/2) q ∧
      Ev (∀ z, ε * eucl z.2 + q z ^ 2 = l z) := by
  obtain ⟨ε,hp,he,h⟩ := extract hl
  let f : Hy (PS 3 → ℝ) := fun z => l z + (-ε) * eucl z.2
  have hf : H 1 f := hl.hom.add (scale homGood_eucl (by aprice [he]))
  have le : Ev (∀ z, ε * eucl z.2 ≤ f z) := by
    filter_upwards [h] with _ h z
    dsimp only [f]
    linarith only [h z]
  refine ⟨ε, _, hp, he, sqrt_hom hf hp he le, ?_⟩
  filter_upwards [hp,le] with _ hp le z
  rw [Real.sq_sqrt ((mul_nonneg hp.le (eucl_nonneg _)).trans (le z))]
  dsimp only [f]
  rw [neg_mul, add_left_comm, add_neg_cancel, add_zero]

end Root

section Model

variable {I : Type} {X : Indices}

def ramp (ε : ℝ) (ξ : V 3) :=
  (1 - lpLowSym 1 ξ) * (ε * eucl ξ)

def diagonal (ε : ℝ) (i : Port I) := ramp ε (freq i.1)

variable {p ε : Hy ℝ}

theorem lower [Freq] (hp : Focus p) (he : Ev (0 < ε)) :
    Ev (∀ i : Port I, i ∈ ann 256 p → (ε/2) * (p/256) ≤ diagonal ε i) := by
  have H : Ev (1024 ≤ p) := by aprice [hp.pos, hp.large]
  filter_upwards [H, he] with _ hp he i hi
  have hb := hi.1.trans (brk_le_one_add_eucl _)
  rw [diagonal, ramp, lpLowSym_one_large (by linarith), sub_zero, one_mul]
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) he.le

open scoped Classical
variable [Fintype I]

theorem leading_diag (he : ε ≐[sharp] 1) :
    Leading sharp 1
      (diagOp (fun i : Port I => ↑(diagonal ε i)))
      (fun z => (ramp ε z.2 : ℂ) • 1) :=
  Leading.diag (q := fun ξ => ↑(ramp ε ξ))
    (((scale homGood_eucl he.1).cut_sym 0).map Complex.ofRealCLM)

theorem buffered [QTAPI] [Freq] [Later] (hp : Focus p)
    {q : Hy (PS 3 → ℝ)} (hq : H (1/2) q) :
    ∃ (A : Hy (FOp 3 I I)) (b : Hy (MSym 3 I I)),
      Ev (OpAnn 256 p A) ∧ Leading sharp (1/2) A b ∧
        Ev (∀ z, bufSym 16 p z.2 ≠ 0 → b z = q z • 1) := by
  let a : Hy (MSym 3 I I) := fun z => homCut q z • 1
  have ha : Symb sharp 1 0 (1/2) a :=
    (hq.cut_sym 0).map (ContinuousLinearMap.id ℝ ℝ |>.smulRight 1)
  have hw : 1 ≤ (64:ℝ) := by norm_num
  have hb := leadingBuf (I := I) (M := 64) (.of_forall hw) hp.one_le
  refine ⟨_, _, ?_, ((hb.comp (.qt_left ha)).comp hb).cong_order (by norm_num), ?_⟩
  · filter_upwards [hp.one_le] with _ hp
    rw [show (256:ℝ) = 4*64 by norm_num]
    exact ⟨(inSupp_buf hw hp).comp _, ((outSupp_buf hw hp).comp _).comp _⟩
  · filter_upwards [hp.clear] with _ h z hz
    specialize h z.2 hz
    rw [h.taper, one_smul, one_mul, mul_one]
    dsimp only [a, homCut]
    rw [h.cut, sub_zero, one_smul]

theorem model (a : Paint) [a.Law] [QTAPI] [Freq] [Later] {s : Hy (Sys I X)} (hs : Modes s)
    (hp : Focus p) (j : X.Damp) :
    ∃ (w : Hy (Port I → ℝ)) (A : Hy (FOp 3 I I)) (c : Hy ℝ),
      (Ev (0 < c) ∧ c ≐[sharp] 1) ∧
      Ev (∀ i ∈ ann 256 p, c * (p/256) ≤ w i) ∧
      Ev (OpAnn 256 p A) ∧ ModelEigen a s p (.inr j) (fun _ => absorber w A) := by
  obtain ⟨ε,q,pos,he,hq,h⟩ := root (scale_length hs.length (hs.rate j))
  obtain ⟨A,b,bx,hA,hb⟩ := buffered (I := I) hp hq
  refine ⟨diagonal ε, A, ε/2, by aprice [pos,he], lower hp pos, bx, fun t => ?_⟩
  refine ⟨_, .of_leading ((leading_diag he).add
    ((hA.adj.comp hA).cong_order (by norm_num))).neg, ?_⟩
  filter_upwards [hp.clear, hb, h] with _ hc hb h z hz
  specialize hc z.2 hz
  rw [Pi.neg_apply, Pi.add_apply, hb z hz, ramp, hc.cut, sub_zero, one_mul]
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one,
    smul_mul_assoc, one_mul, smul_smul, Complex.coe_smul, ← add_smul, ← sq, h]
  simp only [scalar, Sys.eig, Sum.elim_inr, neg_mul, neg_smul, ← Complex.ofReal_mul, Complex.coe_smul]

end Model

section Transfer

variable {I : Type} {X Z : Indices}
  {U V : Hy (FOp 3 I I)}

theorem compose_fee {W : Hy (FOp 3 I I)}
    (h : OutputFee U) (g : OutputFee V) (e : Ev (U ∘ₗ V = W)) : OutputFee W where
  box := by
    filter_upwards [e,h.box,g.box] with _ e a b
    exact e ▸ a.comp b
  bd := by
    have := h.bd.comp g.bd
    simp only [one_mul] at this
    exact this.congr e

theorem steady {o : ℝ} {T : FOp 3 I I} (h : OpAnn 256 o T) (n) :
    AnnPath n 256 o (fun _ => T) := ⟨fun _ _ => contDiff_const, fun _ => h⟩

variable {p q o : Hy ℝ} [Fintype I]

theorem fee_one (box : Ev (OpAnn 256 o U)) (bd : Ev (Bd 1 1 U 1)) : OutputFee U :=
  ⟨box.mono (fun h => h.boxed (finite_ann ..) (finite_ann ..)), 1, bd, by aprice []⟩

variable [Freq] {d : Hy (Sys I Z)} {f g : Hy (FOp 3 I I)} {C : Hy (ℝ → FOp 3 I I)}

theorem adapt (h : Output d o (fun _ => f) C)
    (box : Ev (OpAnn 256 o U)) (fee : OutputFee U) (e : Ev (f ∘ₗ U = U ∘ₗ g)) :
    Output d o (fun _ => g) (fun t => C t ∘ₗ U) where
  path := by
    filter_upwards [h.path, box] with _ a b
    exact a.comp (steady b _) (finite_ann ..)
  fee t := compose_fee (h.fee t) fee (.of_forall rfl)
  fee_defect t := by
    refine compose_fee (h.fee_defect t) fee ?_
    filter_upwards [h.path, box, e] with _ a b e
    have z : defect (fun _ => g) (fun _ => f) (fun _ => U) t = 0 := by
      rw [defect, dop_const, e, sub_add_cancel]
    rw [a.ck.defect_comp _ (fun _ => f) _ (steady b 1).ck
      (finite_ann ..) (.inr fun _ => b.2) (finite_ann ..) (fun _ => b.1), z,
      LinearMap.comp_zero, add_zero]

variable [VertexAPI] [Later] {v : Hy (ℝ → FVertex I I I)}

theorem routes {w : Hy (Port I → ℝ)} {A : Hy (FOp 3 I I)} {c : Hy ℝ}
    (hc : Ev (0 < c) ∧ c ≐[sharp] 1)
    (hc' : Ev (∀ i ∈ ann 256 o, c * (o/256) ≤ w i)) (box : Ev (OpAnn 256 o A))
    (h : Output d o (fun _ => absorber w A) C)
    (path : Ev (VertexPath 0 256 p q o v))
    (fee : ∀ t : Hy ℝ, Fee sharp p q o (v t) (qCost p q)) :
    Routes d p q o v C := by
  obtain ⟨U, hu⟩ := ev_exists.mp ((box.and hc').mono fun x =>
    spectral (finite_ann ..) x.1 x.2)
  obtain ⟨V, hv⟩ := ev_exists.mp hu
  obtain ⟨e, he⟩ := ev_exists.mp hv
  simp only [ev_and] at he
  obtain ⟨bu,du,bv,dv,inv,lo,eq⟩ := he
  refine ⟨⟨e,c⟩, (fun t => C t ∘ₗ U), (fun t => V ∘ₗ v t), ⟨hc,lo⟩,
    adapt h bu (fee_one bu du) eq, ?_, ?_, ?_⟩
  · filter_upwards [path,bv] with _ g b
    exact (steady b 0).comp g (finite_ann ..)
  · intro t
    have g := fee_one bv dv
    simpa only [one_mul] using (fee t).post sharp_le g.box g.bd
  · filter_upwards [path,inv] with _ g i t
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ U, i, (g.box t).2]

theorem Frame.route [QTAPI] {a : Paint} [a.Law] {s : Hy (Sys I X)}
    (h : Frame a s d) (ho : Focus o)
    (path : Ev (VertexPath 0 256 p q o v))
    (fee : ∀ t : Hy ℝ, Fee sharp p q o (v t) (qCost p q))
    (j : X.Damp) :
    Routes d p q o v (splitter s o (.inr j)) := by
  obtain ⟨w,A,c,hc,lower,box,eig⟩ := model a h.toModes ho j
  have proj := Projecting.split h.toModes ho.one_le (.inr j)
  refine routes hc lower box (h.output ho proj eig (fun t => ?_)) path fee
  filter_upwards [proj.box, box] with _ b g
  exact (box_absorber g (b t) w).boxed (finite_ann ..) (finite_ann ..)

end Transfer

/-!
## Assembly
-/

variable {I : Type} [Fintype I] {X : Indices} {a : Paint} {s : Hy (Sys I X)}

public theorem Via.id {J : Type} [Fintype J] {m : ℝ} {x : Hy (FOp 3 I J)} {σ : Hy (MSym 3 I J)}
    (h : Lead a sharp m x (homCut σ)) :
    Via a LinearMap.id m x σ :=
  ⟨h.sym, h.sub_qt⟩

public theorem Lane.id [a.Law] : Lane a s LinearMap.id where
  toCable := .id
  proj i t := by simp only [LinearMap.id_comp, LinearMap.comp_id, sub_self]; exact .zero
  comm i t := by simp only [LinearMap.id_comp, LinearMap.comp_id, sub_self]; exact .zero

section

-- We need the same set of damped indices, but not the same slot types.

variable [QTAPI] [a.Law] [Freq] [Later] [VertexAPI] [Angular.ModalAPI] [Leak a]

public theorem Script.divides (Z : Indices)
    {d : Hy (Sys I { Z with Damp := X.Damp, finDamp := X.finDamp })}
    {T U : Hy (FOp 3 I I)}
    (h : Script a s d T U) (hg : Ev (GalData d)) (hr : Raw d)
    {p q o : Hy ℝ} {A B C : Hy (FOp 3 I I)}
    (g : DivRegion p q o) (ha : Band 16 p A) (hb : Band 16 q B) (hc : Band 16 o C) :
    Divides d p q o (fun t => d.vertex Freq.N t A B C) := by
  refine Divides.reduce_vertex hr hg ?_ g ha hb hc
  clear g ha hb hc p q o A B C
  intro p q o A B C g ha hb hc
  have w := good_working g
  refine reassemble hg g.toDivRegion ?_ (fun t => hr.fee t ha hb hc.output)
    (resolves h.toModes w.fp) (resolves h.toModes w.fq) (resolves h.toModes w.fo)
    (fun _ _ _ => h.piece g ha hb hc) (h.toFrame.route w.fo)
  filter_upwards [Sys.vertex_cont (A := A) (B := B) hg hc.pass, ha.box, hb.box, hc.box]
    with _ hv a b c
  exact ⟨.of_entry hv, fun t => d.box_vertex _ t a.inp b.inp c.out⟩

end

variable [QTAPI]

theorem torusScript [Freq] [Later] (h : Good s) :
    Script .std s s LinearMap.id LinearMap.id where
  toStageSet := ⟨h.modes, h.L.top, h.U₀.top, h.U₁.top, h.V₀.top, h.V₁.top, h.q₀, h.q₁, h.q₂⟩
  generator t := .of_leading (h.H.leading t)
  null := .inr ⟨rfl,h.null⟩
  left := .id
  right := .id
  atoms t := ⟨_, _, .id (.of_leading (h.L.leading t)),
    .id (.of_leading (h.U₀.leading t)), .of_forall rfl⟩
  via₀ t := .id (.of_leading (h.U₀.leading t))
  via₁ t := .id (.of_leading (h.U₁.leading t))
  lead₀ t := .of_leading (h.V₀.leading t)
  lead₁ t := .of_leading (h.V₁.leading t)

public theorem mkDivision [VertexAPI] [Angular.ModalAPI] [GalAPI] [RawAPI] :
    LocalDivision where
  division {_} _ {X} _ _ _ _ _ _ _ _ _ h := (torusScript h).divides X h.galData h.raw

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.StageVertex.mkDivision

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StageVertex
