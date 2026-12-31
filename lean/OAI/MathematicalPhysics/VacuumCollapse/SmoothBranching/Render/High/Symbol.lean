module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Flux
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Chart.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignHClass
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Symbol building blocks for the spacetime parametrix

* Homogeneous symbols from annular cutoffs and smooth functions on cosphere.
* Differential operator in non-divergence form: principal and subprincipal
  symbols, with the identity expressing Hermitian subprincipal.
* Hamiltonian conservation along rays by the polarization flux identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Cyl Micro Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Micro.FastC
sb_fix_matrix

abbrev Phase := PS 4

variable {α : Type*} {l : Filter α} {k : ℕ}

/-! ## Cosphere symbols -/

section Shell
open SmoothBranching.Extensions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {χ : V 4 → ℝ} {z : Phase}

def shell (m : ℝ) (χ : V 4 → ℝ) (f : Phase → E) (z : Phase) : E :=
  (χ (wrap z.1) * freqRad m z) • f (wrap z.1, dir z.2)

lemma shell_deck (m : ℝ) (χ : V 4 → ℝ) (f : Phase → E) (z : Phase) (j : Λ 4) :
    shell m χ f (deckPhase j z) = shell m χ f z := by
  simp only [shell, deckPhase, freqRad, wrap_grid]

lemma shell_dil (m : ℝ) (χ : V 4 → ℝ) (f : Phase → E) {r : ℝ} (hr : 0 < r)
    (hz : z.2 ≠ 0) :
    shell m χ f (dilPhase r z) = r ^ m • shell m χ f z := by
  rw [shell, shell, (HClass.freqRad (k := 0) m).dil hz hr, smul_smul, smul_eq_mul]
  dsimp only [dilPhase]
  rw [dir_smul hr, mul_left_comm]

lemma shell_eq (hχ : Mask χ) (hz : ‖z.1‖ < 3/4)
    (m : ℝ) (f : Phase → E) :
    shell m χ f z = (χ z.1 * freqRad m z) • f (z.1, dir z.2) := by
  have hs : Short (fun x => (χ x * freqRad m z) • f (x, dir z.2)) :=
    hχ.short.of_vanish (fun _ hx => by rw [hx, zero_mul, zero_smul])
  exact hs.wrap_eq hz

private lemma shell_tends_in (m : ℝ) (hχ : Mask χ) {f : α → Phase → E} {f₀ : Phase → E}
    (hf : ∀ {y : Phase}, y.1 ≠ 0 → y.2 ≠ 0 → TendsCAt k l f f₀ y)
    (hz : z.2 ≠ 0) (hx : ‖z.1‖ < 3 / 4) :
    TendsCAt k l (fun i => shell m χ (f i)) (shell m χ f₀) z := by
  have hs : ∀ᶠ y in 𝓝 z, ‖y.1‖ < 3 / 4 :=
    continuousAt_fst.norm.eventually (gt_mem_nhds hx)
  by_cases h : z.1 = 0
  · have he : ∀ᶠ y in 𝓝 z, ∀ g : Phase → E, 0 = shell m χ g y :=
      (hs.and (continuousAt_fst.eventually (h ▸ hχ.annular.ev_zero))).mono fun _ ⟨hy, he⟩ g => by
        rw [shell_eq hχ hy, he, Pi.zero_apply, zero_mul, zero_smul]
    exact (tendsCAt_fixed (c := 0)).congr
      ((tendsto_snd.eventually he).mono fun _ h => h _) (he.mono fun _ h => h _)
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have h1 : ContDiffAt ℝ k (fun y => χ y.1 * freqRad m y) z :=
    ((hχ.smooth.of_le hk).contDiffAt.comp z contDiffAt_fst).mul
      ((HClass.freqRad m).cd hz)
  have h2 : ContDiffAt ℝ k (fun y => (y.1, dir y.2)) z :=
    contDiffAt_fst.prodMk ((contDiffAt_dir hz).comp z contDiffAt_snd)
  exact (h1.tendsCAt.smul (h2.tendsCAt.andThen (hf h (dir_eq_zero.not.mpr hz)))).congr
    ((tendsto_snd.eventually hs).mono fun _ hy => (shell_eq hχ hy ..).symm)
    (hs.mono fun _ hy => (shell_eq hχ hy ..).symm)

private lemma shell_tends (m : ℝ) (hχ : Mask χ) {f : α → Phase → E} {f₀ : Phase → E}
    (hf : ∀ {y : Phase}, y.1 ≠ 0 → y.2 ≠ 0 → TendsCAt k l f f₀ y)
    (hz : z.2 ≠ 0) :
    TendsCAt k l (fun i => shell m χ (f i)) (shell m χ f₀) z := by
  obtain ⟨j, hj⟩ := exists_wrap_grid z.1
  have hx : ‖(deckPhase j z).1‖ < 3/4 := by
    simp only [deckPhase, hj]
    exact (norm_wrap _).trans_lt (by norm_num)
  have hd : ContDiffAt ℝ k (deckPhase j) z :=
    (contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_snd
  have h := hd.tendsCAt.andThen (shell_tends_in m hχ hf hz hx)
  simpa only [shell_deck] using h

lemma shell_hClass (m : ℝ) (hχ : Mask χ) {f : Phase → E}
    (hf : ∀ {y : Phase}, y.1 ≠ 0 → y.2 ≠ 0 → ContDiffAt ℝ k f y) :
    HClass k m (shell m χ f) :=
  ⟨fun hz => (shell_tends m hχ (l := pure ()) (fun hy hz => (hf hy hz).tendsCAt) hz).contDiffAt,
    fun hz _ hr => shell_dil _ _ _ hr hz, fun _ _ => shell_deck ..⟩

lemma shell_hTends (m : ℝ) (hχ : Mask χ) {f : α → Phase → E} {f₀ : Phase → E}
    (he : ∀ᶠ i in l, ∀ y : Phase, y.1 ≠ 0 → y.2 ≠ 0 → ContDiffAt ℝ k (f i) y)
    (hf : ∀ {y : Phase}, y.1 ≠ 0 → y.2 ≠ 0 → TendsCAt k l f f₀ y) :
    HTends l k m (fun i => shell m χ (f i)) (shell m χ f₀) :=
  ⟨shell_hClass m hχ (fun hy hz => (hf hy hz).contDiffAt),
    he.mono (fun _ h => shell_hClass m hχ (h _)), shell_tends m hχ hf⟩

/-- Application to symbols depending on coefficients. -/
lemma shell_of_field (m : ℝ) (hχ : Mask χ) {R : Type}
    [NormedAddCommGroup R] [NormedSpace ℝ R] {s : Set R}
    {u : α → V 4 → R} {u₀ : V 4 → R} {F : Phase → R → E}
    (hF : ∀ x ξ r, x ≠ 0 → ξ ≠ 0 → r ∈ s →
        ContDiffAt ℝ k (Function.uncurry F) ((x, ξ), r))
    (hu : ∀ x, x ≠ 0 → u₀ x ∈ s ∧ TendsCAt k l u u₀ x)
    (he : ∀ᶠ i in l, ∀ x, x ≠ 0 → u i x ∈ s ∧ ContDiffAt ℝ k (u i) x) :
    HTends l k m (fun i => shell m χ (fun z => F z (u i z.1)))
      (shell m χ (fun z => F z (u₀ z.1))) := by
  apply shell_hTends m hχ
  · exact he.mono fun _ h z hx hξ =>
      (hF _ _ _ hx hξ (h _ hx).1).comp z (g := Function.uncurry F)
        (contDiffAt_id.prodMk ((h _ hx).2.comp z contDiffAt_fst))
  · intro z hx hξ
    exact (tendsCAt_id.prodMk (contDiffAt_fst.tendsCAt.andThen (hu _ hx).2)).post
      (hF _ _ _ hx hξ (hu _ hx).1)

end Shell

/-! ## Differential operator and Weyl symbol -/

abbrev Slot := Fin 4
abbrev Pol := Fin 10
abbrev CM := Matrix Pol Pol ℂ
abbrev RM := Matrix Pol Pol ℝ
abbrev Sym := Phase → CM

def cpx : RM →L[ℝ] CM :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r => r.map Complex.ofReal
      map_add' := fun _ _ => Matrix.ext fun _ _ => Complex.ofReal_add ..
      map_smul' := fun _ _ => Matrix.ext fun _ _ => Complex.ofReal_mul .. }

lemma cpx_eq (r : RM) : cpx r = r.map Complex.ofReal := rfl

lemma cpx_one : cpx 1 = 1 := by
  rw [cpx_eq]; ext; simp [Matrix.one_apply]; split <;> simp

lemma cpx_mul (r t : RM) : cpx (r*t) = cpx r * cpx t :=
  Matrix.map_mul (f := Complex.ofRealHom) ..

lemma star_cpx (r : RM) : star (cpx r) = cpx (rᵀ) := by
  ext; simp [cpx_eq]

structure DiffOp where
  a : Slot → Slot → V 4 → RM
  b : Slot → V 4 → RM

namespace DiffOp

variable (D : DiffOp)

/-- Principal symbol (real). -/
def princ (z : Phase) : RM :=
  ∑ i, ∑ j, (z.2 i * z.2 j) • D.a i j z.1

def top (z : Phase) : CM := cpx (D.princ z)

/-- Weyl subprincipal (for minus `a ∂²` minus `b ∂`). -/
def divA (j : Slot) (x : V 4) : RM :=
  ∑ i, (pd i (D.a i j) x + pd i (D.a j i) x)

def sub (z : Phase) : CM :=
  Complex.I • cpx (∑ j, z.2 j • ((1/2:ℝ) • D.divA j z.1 - D.b j z.1))

lemma star_top (z : Phase) (ha : ∀ i j, (D.a i j z.1)ᵀ = D.a j i z.1) :
    star (D.top z) = D.top z := by
  simp only [top, princ, star_cpx, Matrix.transpose_sum, Matrix.transpose_smul, ha]
  rw [Finset.sum_comm]
  simp only [mul_comm]

lemma star_sub (z : Phase) (hb : ∀ j, D.b j z.1 + (D.b j z.1)ᵀ = D.divA j z.1) :
    star (D.sub z) = D.sub z := by
  have e (j : Slot) : ((1/2:ℝ) • D.divA j z.1 - D.b j z.1)ᵀ =
      -((1/2:ℝ) • D.divA j z.1 - D.b j z.1) := by
    rw [← hb, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_transpose, add_comm (D.b j z.1)]
    rw [← add_eq_zero_iff_eq_neg, sub_add_sub_comm, ← add_smul, add_halves,
      one_smul, sub_self]
  simp only [sub, star_smul, Complex.star_def, Complex.conj_I, star_cpx, Matrix.transpose_sum]
  simp only [Matrix.transpose_smul, e, smul_neg, Finset.sum_neg_distrib,
    map_neg, neg_smul, neg_neg]

/-! ## Subprincipal via first Weyl composition correction -/

def quad (i j : Slot) (z : Phase) : CM := (z.2 i * z.2 j) • 1
def minusD (i : Slot) (z : Phase) : CM := (-Complex.I) • z.2 i • 1

lemma quad_hClass (i j : Slot) : HClass k 2 (quad i j) := by
  rw [show quad i j =
    fun z => z.2 i • z.2 j • (1 : CM) from funext fun _ => mul_smul ..]
  exact ((HClass.coord i).smul ((HClass.coord j).smul (HClass.const _))).order (by norm_num)

lemma minusD_hClass (i : Slot) : HClass k 1 (minusD i) :=
  (((HClass.coord i).smul (HClass.const _)).order (add_zero 1)).const_smul _

def mainQuad (i j : Slot) (z : Phase) : CM := cpx (D.a i j z.1) * quad i j z

lemma top_sum (z : Phase) : D.top z = ∑ i, ∑ j, D.mainQuad i j z := by
  simp only [top, princ, map_sum, map_smul, mainQuad, quad, mul_smul_comm, mul_one]

private lemma fd_quad (i j : Slot) (z u : Phase) :
    fderiv ℝ (quad i j) z u = (u.2 i * z.2 j + u.2 j * z.2 i) • 1 := by
  let X (i : Slot) : Phase →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ..)
  change fderiv ℝ (fun y => (X i y * X j y) • (1 : CM)) z u = _
  rw [fderiv_smul_const ((X i).differentiableAt.fun_mul (X j).differentiableAt),
    fderiv_fun_mul (X i).differentiableAt (X j).differentiableAt,
    (X i).fderiv, (X j).fderiv]
  change (z.2 i * u.2 j + z.2 j * u.2 i) • (1 : CM) = _
  rw [add_comm, mul_comm (z.2 i), mul_comm (z.2 j)]

def bracketQuad (i j : Slot) : Sym :=
  pbracket (fun z => cpx (D.a i j z.1)) (quad i j)

private lemma bracketQuad_eq (z : Phase) (i j : Slot) (ha : DifferentiableAt ℝ (D.a i j) z.1) :
    D.bracketQuad i j z = -cpx (z.2 i • pd j (D.a i j) z.1 + z.2 j • pd i (D.a i j) z.1) := by
  have e (k : Fin 4) : px k (fun y => cpx (D.a i j y.1)) z = cpx (pd k (D.a i j) z.1) := by
    change fderiv ℝ ((cpx ∘ D.a i j) ∘ Prod.fst) z _ = _
    rw [fderiv_comp z (cpx.differentiableAt.comp _ ha) differentiableAt_fst,
      fderiv_comp z.1 cpx.differentiableAt ha, cpx.fderiv, fderiv_fst]
    rfl
  simp only [bracketQuad, pbracket, e]
  simp only [px, pξ, fd_quad, mul_smul_comm, mul_one, Pi.zero_apply, zero_mul, zero_add,
    zero_smul, mul_zero, zero_sub, add_smul, mul_add, Finset.sum_neg_distrib,
    Finset.sum_add_distrib]
  simp [Pi.single_apply, ite_smul, add_comm]

private lemma sum_bracketQuad (z : Phase) (ha : ∀ i j, DifferentiableAt ℝ (D.a i j) z.1) :
    ∑ i, ∑ j, D.bracketQuad i j z = -cpx (∑ j, z.2 j • D.divA j z.1) := by
  simp only [D.bracketQuad_eq z _ _ (ha _ _), Finset.sum_neg_distrib, ← map_sum,
    divA, Finset.smul_sum, smul_add, Finset.sum_add_distrib]
  rw [add_comm]
  rw [Finset.sum_comm]

lemma sub_sum (z : Phase) (ha : ∀ i j, DifferentiableAt ℝ (D.a i j) z.1) :
    D.sub z =
      (∑ i, ∑ j, (1/(2*Complex.I)) • D.bracketQuad i j z) +
      ∑ i, cpx (D.b i z.1) * minusD i z := by
  have e : (1/(2*Complex.I)) = (1/2:ℝ) • (-Complex.I) := by
    rw [one_div, mul_inv_rev, Complex.inv_I, Complex.real_smul, one_div,
      Complex.ofReal_inv, Complex.ofReal_ofNat, mul_comm]
  rw [sub]
  simp only [← Finset.smul_sum]
  rw [D.sum_bracketQuad z ha, e, smul_assoc, neg_smul, smul_neg Complex.I, neg_neg,
    smul_comm (1/2:ℝ)]
  simp only [minusD, smul_sub, Finset.sum_sub_distrib, map_sub, mul_smul_comm, mul_one,
    ← map_smul, ← Finset.smul_sum, ← map_sum]
  simp only [neg_smul, smul_comm (_:ℝ) (1/2:ℝ), ← Finset.smul_sum, sub_eq_add_neg]

/-! ## Regularity -/

structure Tends (l : Filter α) (k : ℕ) (d : α → DiffOp) (D : DiffOp) : Prop where
  a (i j : Slot) : HTends l k 0 (fun u z => (d u).a i j z.1) (fun z => D.a i j z.1)
  b (i : Slot) : HTends l k 0 (fun u z => (d u).b i z.1) (fun z => D.b i z.1)

variable {D} {d : α → DiffOp}

protected lemma Tends.top (h : Tends l k d D) :
    HTends l k 2 (fun u => (d u).top) D.top := by
  unfold top princ
  refine HTends.map (HTends.sum fun i _ => HTends.sum fun j _ => ?_) cpx
  have h1 := (HClass.coord (k := k) i).smul (HClass.coord j)
  exact (h1.fixed.smul (h.a i j)).order (by norm_num)

private lemma pd_px {f : V 4 → RM} (hf : HClass (k+1) 0 (fun z => f z.1)) (i : Slot) :
    (fun z => pd i f z.1) = px i (fun z => f z.1) := by
  funext z
  have hf1 : DifferentiableAt ℝ (fun z => f z.1) (z.1, (Pi.single i 1 : V 4)) :=
    (hf.cd (by simp)).differentiableAt (by simp)
  have hd := hf1.comp (f := fun x => (x, (Pi.single i 1 : V 4))) z.1
    (differentiableAt_id.prodMk (differentiableAt_const _))
  change DifferentiableAt ℝ f z.1 at hd
  change _ = fderiv ℝ (f ∘ Prod.fst) z _
  rw [fderiv_comp z hd differentiableAt_fst, fderiv_fst]
  rfl

private lemma ht_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : α → Phase → E} {f₀ g₀} {m}
    (hf : HTends l k m f f₀) (h : g =ᶠ[l] f) (h₀ : g₀ = f₀) :
    HTends l k m g g₀ := by
  subst g₀
  exact ⟨hf.base, h.mp (hf.eventually.mono fun _ hf eq => eq.symm ▸ hf),
    fun hz => (hf.tends hz).congr
      ((tendsto_fst.eventually h.symm).mono fun _ h => congrFun h _) .rfl⟩

protected lemma Tends.sub (h : Tends l (k+1) d D) :
    HTends l k 1 (fun u => (d u).sub) D.sub := by
  have hp (i j t : Slot) : HTends l k 0
      (fun u z => pd t ((d u).a i j) z.1) (fun z => pd t (D.a i j) z.1) :=
    ht_congr ((h.a i j).px t) ((h.a i j).eventually.mono fun _ h => pd_px h _)
      (pd_px (h.a i j).base _)
  have hd (j : Slot) : HTends l k 0
      (fun u z => (d u).divA j z.1) (fun z => D.divA j z.1) :=
    HTends.sum fun i _ => (hp i j i).add (hp j i i)
  unfold sub
  refine HTends.const_smul (HTends.map (HTends.sum fun j _ => ?_) _) _
  exact ((HClass.coord j).fixed.smul (((hd j).const_smul _).sub
    ((h.b j).of_le (k.le_succ)))).order (add_zero _)

end DiffOp

/-! ## Transport -/

structure Model where
  D : DiffOp
  v : Sym
  p : Phase → ℝ

namespace Model

def rate (m : Model) (z : Phase) : CM :=
  generatorSub (m.D.sub z) (m.v z) (pbracket m.D.top m.v z)

structure Tends (l : Filter α) (k : ℕ) (u : α → Model) (m : Model) : Prop where
  diff : DiffOp.Tends l k (fun i => (u i).D) m.D
  v : HTends l k (-1) (fun i => (u i).v) m.v
  p : HTends l k 1 (fun i => (u i).p) m.p

protected lemma Tends.rate {u : α → Model} {m : Model}
    (h : Tends l (k+1) u m) : HTends l k 0 (fun i => (u i).rate) m.rate :=
  HTends.sub
    (((h.diff.sub.mmul (h.v.of_le k.le_succ)).order (by norm_num)).const_smul _)
    (((h.diff.top.pbracket h.v).order (by norm_num)).const_smul _)

/-- Properties for the stationary model. -/
structure Flux (m : Model) : Prop where
  product : ∀ z : Phase, z.2 ≠ 0 → m.D.top z * m.v z = m.p z • 1
  hermV : ∀ z : Phase, z.2 ≠ 0 → star (m.v z) = m.v z
  hermTop : ∀ z : Phase, star (m.D.top z) = m.D.top z
  hermSub : ∀ z : Phase, star (m.D.sub z) = m.D.sub z

variable {m : Model} {z : Phase}

structure Smooth (k : ℕ) (m : Model) : Prop where
  top : HClass (k+1) 2 m.D.top
  v : HClass (k+1) (-1) m.v
  p : HClass (k+1) 1 m.p
  rate : HClass k 0 m.rate

lemma Tends.smooth {u : α → Model} (h : Tends l (k+1) u m) : Smooth k m :=
  ⟨h.diff.top.base, h.v.base, h.p.base, h.rate.base⟩

lemma flux (h : Flux m) (s : Smooth k m) (hz : z.2 ≠ 0) :
    fderiv ℝ m.v z (hamVF m.p z) = -(star (m.rate z) * m.v z + m.v z * m.rate z) := by
  rw [hamVF_sum]
  have hk : ((k+1 : ℕ) : ℕ∞ω) ≠ 0 := by simp
  have he := continuousAt_snd.eventually_ne hz
  exact flux_identity (fun i => (Pi.single i 1, 0)) (fun i => (0, Pi.single i 1))
    ((s.top.cd hz).differentiableAt hk)
    ((s.v.cd hz).differentiableAt hk)
    ((s.p.cd hz).differentiableAt hk) (.of_forall h.hermTop)
    (he.mono h.hermV) (he.mono h.product) (h.hermSub z)

def speed (m : Model) (T : ℝ) (z : Phase) : ℝ := T • m.p z
def growth (m : Model) (T : ℝ) (z : Phase) : CM := T • m.rate z

structure Ray (m : Model) (T : ℝ) (r : ℝ → Phase) (R : ℝ → CM) : Prop where
  ne : ∀ t, (r t).2 ≠ 0
  deriv : ∀ t, HasDerivAt r (hamVF (m.speed T) (r t)) t
  amp : ∀ t, HasDerivAt R (m.growth T (r t) * R t) t
  one : R 0 = 1

variable {T : ℝ} {r : ℝ → Phase} {R : ℝ → CM}

lemma ham_speed (s : Smooth k m) (hz : z.2 ≠ 0) :
    hamVF (m.speed T) z = T • hamVF m.p z := by
  rw [show m.speed T = T • m.p from rfl, hamVF, hamVF,
    fderiv_const_smul ((s.p.cd hz).differentiableAt (by simp))]
  refine Prod.ext rfl ?_
  exact funext fun i => (smul_neg T ((fderiv ℝ m.p z) (Pi.single i 1, 0))).symm

lemma Ray.velocity (h : Ray m T r R) (s : Smooth k m) (t : ℝ) :
    HasDerivAt r (T • hamVF m.p (r t)) t := by
  rw [← ham_speed s (h.ne t)]
  exact h.deriv t

/-- Local conservation law for the given quadratic form. -/
def Current (m : Model) (F : Sym) (z : Phase) : Prop :=
  DifferentiableAt ℝ F z ∧
  fderiv ℝ F z (hamVF m.p z) = -(star (m.rate z) * F z + F z * m.rate z)

lemma current_v (hf : Flux m) (s : Smooth k m) (hz : z.2 ≠ 0) : m.Current m.v z :=
  ⟨(s.v.cd hz).differentiableAt (by simp), flux hf s hz⟩

lemma Ray.conservation (h : Ray m T r R) (s : Smooth k m)
    {F : Sym} (hf : ∀ t ∈ Set.Icc 0 1, m.Current F (r t)) :
    star (R 1) * F (r 1) * R 1 = F (r 0) := by
  refine conserved (V := F ∘ r) (K := fun t => m.growth T (r t)) ?_ h.amp h.one
  intro t ht
  have hd := (hf t ht).1.hasFDerivAt.comp_hasDerivAt t (h.velocity s t)
  rw [map_smul, (hf t ht).2] at hd
  rw [growth, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, ← smul_add, ← smul_neg]
  exact hd

lemma Ray.p_const (h : Ray m T r R) (s : Smooth k m) (t u : ℝ) :
    m.p (r t) = m.p (r u) := by
  have e : ∀ x, HasDerivAt (m.p ∘ r) 0 x := by
    intro x
    have hd := ((s.p.cd (h.ne x)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
      (h.velocity s x)
    rw [map_smul, ← hamApply, hamApply_eq] at hd
    simpa only [smul_eq_mul, mul_comm, sub_self, Finset.sum_const_zero, mul_zero] using hd
  exact is_const_of_deriv_eq_zero (fun _ => (e _).differentiableAt)
    (fun _ => (e _).deriv) t u

end Model

/-! ## Keeping trajectories in the propagation tube -/

open Set Chart

private lemma log_radius_bound {x v : ℝ → V 4} (hd : ∀ t, HasDerivAt x (v t) t)
    {C : ℝ} (hb : ∀ t, rad (v t) ≤ C * rad (x t))
    (hx : x 0 ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    x t ≠ 0 ∧ |ell (x t) - ell (x 0)| ≤ C * t := by
  have hm : Monotone (fun t => Real.exp (2*C*t) * rad (x t)^2) := by
    have he (t : ℝ) : HasDerivAt (fun t => Real.exp (2*C*t) * rad (x t)^2)
        (Real.exp (2*C*t) * (2*C) * rad (x t)^2 + Real.exp (2*C*t) * (2 * (x t ⬝ᵥ v t))) t := by
      have h₁ := ((hasDerivAt_id' t).const_mul (2*C)).exp
      rw [mul_one] at h₁
      have h₂ := ((contDiff_sq_rad (k := 1)).differentiable one_ne_zero (x t)).hasFDerivAt
        |>.comp_hasDerivAt t (hd t)
      rw [fderiv_sq_rad] at h₂
      exact h₁.mul h₂
    refine monotone_of_deriv_nonneg (fun t => (he t).differentiableAt) fun t => ?_
    rw [(he t).deriv, mul_assoc (Real.exp _), ← mul_add]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have h := (neg_le_abs _).trans ((abs_dotProduct_le (x t) (v t)).trans
      (mul_le_mul_of_nonneg_left (hb _) (rad_nonneg _)))
    linarith only [h]
  have hn (t : ℝ) (ht : 0 ≤ t) : x t ≠ 0 := fun hz =>
    (lt_of_lt_of_le (mul_pos (Real.exp_pos _) (pow_pos (rad_pos_iff.mpr hx) _))
      (hm ht)).ne' (by simp [hz])
  refine ⟨hn _ ht, ?_⟩
  have he (t) (ht : 0 ≤ t) :
      HasDerivAt (fun t => ell (x t)) ((dir (x t) ⬝ᵥ v t) / rad (x t)) t := by
    have h := (differentiableAt_rad (hn t ht)).hasFDerivAt.comp_hasDerivAt t (hd t)
    rw [fderiv_rad (hn t ht)] at h
    exact h.log (rad_eq_zero.not.mpr (hn t ht))
  rw [← Real.norm_eq_abs]
  convert (convex_Ici 0).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
    (fun t ht => (he t ht).hasDerivWithinAt) ?_ self_mem_Ici ht using 1
  · rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht]
  · intro u hu
    have h := abs_dotProduct_le (dir (x u)) (v u)
    rw [rad_dir (hn u hu), one_mul] at h
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (rad_nonneg _)]
    exact (div_le_iff₀ (rad_pos_iff.mpr (hn u hu))).mpr (h.trans (hb _))

lemma Model.Ray.tube {m : Model} {T : ℝ} {r : ℝ → Phase} {R}
    (h : Ray m T r R) (s : Smooth k m)
    {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ z : Phase, z.2 ≠ 0 → rad (hamVF m.p z).1 ≤ C * rad z.1)
    {w : ℕ} (hw : |T| * C + (8 + 1) ≤ depth w / 2)
    (hx : (r 0).1 ∈ around w (8 + 1)) {t} (ht : t ∈ Icc 0 1) :
    (r t).1 ∈ around w (depth w / 2) := by
  have hv (t : ℝ) : rad (T • hamVF m.p (r t)).1 ≤ |T| * C * rad (r t).1 := by
    rw [Prod.smul_fst, rad_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb _ (h.ne t)) (abs_nonneg _)
  obtain ⟨hne, hb'⟩ := log_radius_bound (fun t => (h.velocity s t).fst) hv hx.1 ht.1
  have hh := hb'.trans (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hc) ht.2)
  have ha := (mem_around.mp hx).2
  apply mem_around.mpr
  refine ⟨hne, ?_⟩
  rw [← sub_add_cancel (ell (r t).1) (ell (r 0).1), add_assoc]
  exact (abs_add_le ..).trans ((add_le_add hh ha).trans hw)

/-! A speed bound uniform in width. We use that the momentum derivative is
homogeneous of degree zero, and check the estimate on the unit sphere from
separation of a bounded spatial taper and radius.
-/

private lemma rad_wrap (x : V 4) : rad (wrap x) ≤ 2 * rad x := by
  have hr := rad_nonneg x
  by_cases h : ‖x‖ < 1 / 2
  · rw [wrap_eq h]; exact le_mul_of_one_le_left hr (by norm_num)
  · have hw : ‖wrap x‖ ≤ rad x :=
      (norm_wrap _).trans ((not_lt.mp h).trans (norm_le_rad _))
    have hb := rad_le (wrap x)
    norm_num at hb
    rw [show Real.sqrt 4 = 2 from
      (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hw (by norm_num))

section Speed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma elem {F : E × V 4 → ℝ} {r : E} {ξ : V 4} (h : DifferentiableAt ℝ F (r, ξ))
    (i : Slot) :
    pd i (fun y => F (r, y)) ξ = fderiv ℝ F (r, ξ) (0, Pi.single i 1) := by
  have hd := h.hasFDerivAt.comp (f := fun y => (r, y)) ξ
    ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id ξ))
  exact DFunLike.congr_fun hd.fderiv (Pi.single i 1)

private lemma compact_bound {F : E → V 4 → ℝ} {K : Set E} (hK : IsCompact K)
    (hd : ∀ r ∈ K, ∀ ξ : V 4, ξ ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry F) (r, ξ)) :
    ∃ C, 0 ≤ C ∧ ∀ r ∈ K, ∀ ξ, rad ξ = 1 →
      rad (fun i => pd i (F r) ξ) ≤ C := by
  let S := K ×ˢ {ξ : V 4 | rad ξ = 1}
  let J := fderiv ℝ (Function.uncurry F)
  have hcd (z) (hz : z ∈ S) := hd _ hz.1 _ (rad_eq_zero.not.mp (hz.2.trans_ne one_ne_zero))
  have h : ContinuousOn (fun z => rad (fun i => J z (0, Pi.single i 1))) S := by
    refine continuous_rad.comp_continuousOn (continuousOn_pi.mpr fun i z hz => ?_)
    exact (((hcd z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
      |>.continuousWithinAt
  obtain ⟨C, hC⟩ := ((hK.prod (isCompact_rad_eq _)).image_of_continuousOn h).bddAbove
  refine ⟨max 0 C, le_max_left .., fun r hr ξ hξ => ?_⟩
  have hz : (r, ξ) ∈ S := ⟨hr, hξ⟩
  have e (i) : pd i (F r) ξ = J (r, ξ) (0, Pi.single i 1) :=
    elem ((hcd _ hz).differentiableAt one_ne_zero) i
  simp only [e]
  exact (hC (mem_image_of_mem _ hz)).trans (le_max_right ..)

lemma speed_bound {F : E → V 4 → ℝ} {K : Set E} (hK : IsCompact K)
    (hd : ∀ r ∈ K, ∀ ξ : V 4, ξ ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry F) (r, ξ)) :
    ∃ C, 0 ≤ C ∧
      ∀ (p : Phase → ℝ), HClass 1 1 p →
      ∀ (g : V 4 → E), (∀ x, x ≠ 0 → g x ∈ K) →
      ∀ (τ : V 4 → ℝ), (∀ x, |τ x| ≤ 1) →
      (∀ x ξ, p (x, ξ) = τ (wrap x) * rad (wrap x) * F (g (wrap x)) ξ) →
      ∀ z : Phase, z.2 ≠ 0 → rad (hamVF p z).1 ≤ C * rad z.1 := by
  obtain ⟨D, hD, h⟩ := compact_bound hK hd
  refine ⟨2*D, by positivity, fun p hp g hg τ hτ he z hz => ?_⟩
  have hz' := dir_eq_zero.not.mpr hz
  let z' : Phase := (z.1, dir z.2)
  have hdil : dilPhase (rad z.2) z' = z := Prod.ext rfl (rad_smul_dir _)
  have hh (i : Slot) : (hamVF p z).1 i = pd i (fun ξ => p (z.1, ξ)) z'.2 := by
    rw [elem ((hp.cd (z := z') hz').differentiableAt one_ne_zero)]
    have h₁ := (hp.pξ i).dil (z := z') hz' (rad_pos_iff.mpr hz)
    rw [hdil, sub_self, Real.rpow_zero, one_smul] at h₁
    exact h₁
  simp only [he, pd_const_mul] at hh
  let y := wrap z.1
  have eq : (hamVF p z).1 = (τ y * rad y) • fun i => pd i (F (g y)) (dir z.2) :=
    funext hh
  rw [eq, rad_smul, abs_mul, abs_of_nonneg (rad_nonneg _)]
  by_cases hy : y = 0
  · rw [hy, rad_zero, mul_zero, zero_mul]; exact mul_nonneg (by positivity) (rad_nonneg _)
  rw [mul_right_comm 2 D]
  exact mul_le_mul
    ((mul_le_of_le_one_left (rad_nonneg _) (hτ _)).trans (rad_wrap _))
    (h _ (hg _ hy) _ (rad_dir hz)) (rad_nonneg _) (mul_nonneg (by norm_num) (rad_nonneg _))

end Speed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High
