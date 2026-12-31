module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Inner.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOOp

/-!
# Symbol bounds relative to pointwise prices

We use smooth scalar symbols in spacetime, in classes (1, δ) with δ
quite close to one. Basic calculus on this torus is available in
`Micro`. Here we add the bookkeeping needed for the large weights
and for first-order commutators: symbol bounds relative to an
amplitude *at a single phase point*, and tracking the first free
positional derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Inner

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

open Filter Set
open scoped ContDiff Topology ComplexConjugate Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open scoped VacuumCollapse.Extensions.Matrix FilterAll RealArith Ultra.Grow

open Ultra Micro
sb_fix_matrix

abbrev X := V 4
abbrev PZ := PS 4
abbrev Sym := PZ → ℂ
abbrev RSym := PZ → ℝ
abbrev B (z : PZ) : ℝ := brk z.2

section

variable [Lab] [Scene]

abbrev m : ℝ := q.m

def δ : ℝ := 1 - q.ε / 8
abbrev gap : ℝ := 1 - δ
abbrev gW : ℝ := 1 + q.ε / 3

theorem δ_large : 0.8 ≤ δ := by unfold δ; linarith only [hq.ε.2]

theorem qt_good : QTGood 1 δ :=
  ⟨by linarith only [δ_large], by unfold δ; rarith [hq.ε.1], le_rfl⟩

theorem δ_gain : 1 < gW * δ := by
  unfold gW δ; rarith [hq.ε.2 * hq.ε.1, hq.ε.1]

theorem gap_pos : 0 < gap := sub_pos.mpr qt_good.lt

theorem m_big : 110 ≤ m := by exact_mod_cast Scene.level

/-- Plain symbol bounds in our scene. -/
abbrev G {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℝ) (a : Hy (PZ → F)) := Symb b 1 δ s a

variable {z : Hy PZ} {s t : ℝ} {r o : Hy ℝ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a c : Hy (PZ → F)}

/-- Local symbol bounds of order `s`, relative to amplitude `r` at the point. -/
structure SJ (z : Hy PZ) (s : ℝ) (r : Hy ℝ) (a : Hy (PZ → F)) : Prop where
  per : Ev (∀ ξ, TPer fun x => a (x, ξ))
  jet : AllJetAt b (r * B z ^ s) (fun y => a (symZoom 1 δ z y)) 0

namespace SJ

theorem relax (ha : SJ z s r a)
    (h : r * B z ^ s ≲[b] o * B z ^ t) : SJ z t o a :=
  ⟨ha.per, ha.jet.mono h⟩

theorem mono (ha : SJ z s r a) (h : r ≲[b] o) : SJ z s o a :=
  ha.relax (h.mul .rfl)

theorem order (ha : SJ z s r a) (h : s ≤ t) : SJ z t r a :=
  ha.relax (Budget.Bound.mul .rfl (brk_pow_mono _ h))

theorem congr (ha : SJ z s r a) (he : Ev (a = c)) : SJ z s r c :=
  ⟨filter_all _ => ¡he ▸ ¡(ha.per), ha.jet.congr (he.mono fun e => e ▸ EventuallyEq.rfl)⟩

theorem of_germ_zero (hp : Ev (∀ ξ, TPer fun x => a (x, ξ)))
    (hv : Ev (a =ᶠ[𝓝 z] 0)) : SJ z s r a := by
  refine ⟨hp, AllJetAt.zero.congr ?_⟩
  exact hv.mono fun e => e.comp_tendsto (by
    simpa only [symZoom_zero] using (symZoom_cd (ρ:=1) (δ:=δ) (z:=z)
      (k:=∞)).continuous.tendsto 0)

theorem zero : SJ z s r (0 : Hy (PZ → F)) :=
  ⟨.of_forall (fun _ _ _ => rfl), AllJetAt.zero⟩

theorem add (ha : SJ z s r a) (hc : SJ z s r c) : SJ z s r (a+c) :=
  ⟨filter_all _ => fun ξ x k => congrArg₂ (·+·) ((¡(ha.per)) ξ x k) ((¡(hc.per)) ξ x k),
   ha.jet.add hc.jet⟩

theorem sub (ha : SJ z s r a) (hc : SJ z s r c) : SJ z s r (a-c) :=
  ⟨filter_all _ => fun ξ x k => congrArg₂ (·-·) ((¡(ha.per)) ξ x k) ((¡(hc.per)) ξ x k),
   ha.jet.sub hc.jet⟩

theorem sum {ι : Type*} {u : Finset ι} {f : Hy (ι → PZ → F)}
    (ha : ∀ i ∈ u, SJ z s r (f i)) : SJ z s r (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert k u h ih =>
    simp only [Finset.sum_insert h]
    exact (ha k (Finset.mem_insert_self ..)).add (ih (fun i hi => ha i (Finset.mem_insert_of_mem hi)))

theorem map {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ha : SJ z s r a) (D : F →L[ℝ] F') : SJ z s r (D ∘ a) :=
  ⟨ha.per.mono fun p ξ x k => congrArg D (p ξ x k), ha.jet.map D⟩

theorem income {u : Hy ℝ} (ha : SJ z s r a) (hu : u ≲[b] o) :
    SJ z s (o*r) (u • a) :=
  ⟨ha.per.mono fun p ξ x k => congrArg (u • ·) (p ξ x k),
    by simpa only [mul_assoc] using! (ha.jet.const_smul hu)⟩

theorem mul {F : Type} [NormedRing F] [NormedAlgebra ℝ F] {a c : Hy (PZ → F)}
    (ha : SJ z s r a) (hc : SJ z t o c) : SJ z (s+t) (r*o) (a*c) :=
  ⟨filter_all _ => fun ξ x k => congrArg₂ (·*·) ((¡(ha.per)) ξ x k) ((¡(hc.per)) ξ x k),
    by simpa only [B, Real.rpow_add (brk_pos _), mul_mul_mul_comm]
       using! (ha.jet.mul hc.jet)⟩

-- Same zoom derivative.

private theorem deriv_zoom {f : PZ → F} {p y : PZ}
    (hf : DifferentiableAt ℝ (fun y => f (symZoom 1 δ p y)) y) (v : PZ) :
    fderiv ℝ f (symZoom 1 δ p y) v =
      fderiv ℝ (fun y => f (symZoom 1 δ p y)) y (B p ^ δ • v.1, B p ^ (-1:ℝ) • v.2) := by
  have hd : HasFDerivAt (unzoom 1 δ p) (boxScale (B p ^ δ) (B p ^ (-1:ℝ)))
      (symZoom 1 δ p y) :=
    (boxScale ..).hasFDerivAt.comp _ ((hasFDerivAt_id ..).sub_const p)
  have eq := ((un_symZoom 1 δ p y).symm ▸ hf.hasFDerivAt).comp _ hd
  simpa only [Function.comp_def, sym_unzoom, un_symZoom] using! DFunLike.congr_fun eq.fderiv v

private theorem deriv (ha : SJ z s r a) (v : PZ)
    (hv : ‖(B z ^ δ • v.1, B z ^ (-1:ℝ) • v.2)‖ ≲[b] B z ^ t) :
    SJ z (t+s) r (fun p => fderiv ℝ a p v) where
  per := ha.per.mono fun e _ _ _ => DFunLike.congr_fun (tper_xy_fderiv e ..) _
  jet := by
    simp only [B, Real.rpow_add (brk_pos _), mul_left_comm _ (_ ^ t)]
    refine (ha.jet.fderiv.clm_apply_const hv).congr ((ha.jet 1).cd.mono fun e => ?_)
    exact (e.eventually (by simp)).mono fun _ he => deriv_zoom (he.differentiableAt (by simp)) _

protected theorem px (ha : SJ z s r a) (i) : SJ z (δ+s) r (px i a) := by
  apply ha.deriv
  exact .of_ev_eq (.of_forall (by simp [B, Pi.norm_single, Prod.norm_def, norm_smul,
    abs_of_pos (Real.rpow_pos_of_pos (brk_pos _) _), (Real.rpow_pos_of_pos (brk_pos _) _).le]))

protected theorem pξ (ha : SJ z s r a) (i) : SJ z (-1+s) r (pξ i a) := by
  apply ha.deriv
  exact .of_ev_eq (.of_forall (by simp [B, Pi.norm_single, Prod.norm_def, norm_smul,
    abs_of_pos (Real.rpow_pos_of_pos (brk_pos _) _), (Real.rpow_pos_of_pos (brk_pos _) _).le]))

end SJ

theorem G.of_sj (ha : ∀ z, SJ z s 1 a) : G s a where
  periodic _ := (ha 0).per
  jetAt z _ j _ := by simpa only [one_mul] using! (ha z).jet j

theorem G.sj (ha : G s a) (z : Hy PZ) : SJ z s 1 a :=
  ⟨ha.per, by simpa only [one_mul] using! ha.allJet z⟩

theorem G.diff (ha : G s a) : Ev (Differentiable ℝ a) :=
  (ha.cd (j:=1) le_top).mono fun h => h.differentiable (by simp)

end

/-! ## First free positional derivative -/

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a c : Hy (PZ → F)}

/-- Sharper symbol bounds for first-order compositions. -/
structure Strong (s : ℝ) (a : Hy (PZ → F)) : Prop where
  g : G s a
  x : ∀ i, G s (px i a)

namespace Strong

theorem of_std (ha : Symb b 1 0 s a) : Strong s a :=
  ⟨ha.weaken le_rfl qt_good.nonneg, fun i =>
    ((ha.px i).weaken le_rfl qt_good.nonneg).cong_order (add_zero _)⟩

theorem const_bound {u : Hy F} (hu : ‖u‖ ≲[b] 1) : Strong 0 (fun _ => u) :=
  of_std (.const_bound hu)

theorem const (u : F) : Strong 0 (fun _ => u) := of_std (.const u)

theorem congr (ha : Strong s a) (he : Ev (a = c)) : Strong s c :=
  ⟨ha.g.congr he, fun i => (ha.x i).congr (he.mono fun e => congrArg (px i) e)⟩

theorem order (ha : Strong s a) (hst : s ≤ t) : Strong t a :=
  ⟨ha.g.mono_order hst, fun i => (ha.x i).mono_order hst⟩

theorem add (ha : Strong s a) (hc : Strong s c) : Strong s (a+c) := by
  refine ⟨ha.g.add hc.g, fun i => ((ha.x i).add (hc.x i)).congr ?_⟩
  filter_upwards [ha.g.diff, hc.g.diff] with n ha hc
  funext p; rw [Pi.add_apply, px, px, px, fderiv_add (ha p) (hc p)]; rfl

theorem zero : Strong s (0 : Hy (PZ → F)) := of_std SymOn.zero

theorem sum {ι : Type*} {u : Finset ι} {f : Hy (ι → PZ → F)}
    (ha : ∀ i ∈ u, Strong s (f i)) : Strong s (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert k u h ih =>
    simp only [Finset.sum_insert h]
    exact (ha k (Finset.mem_insert_self ..)).add (ih (fun i hi => ha i (Finset.mem_insert_of_mem hi)))

theorem map {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ha : Strong s a) (D : F →L[ℝ] F') : Strong s (D ∘ a) := by
  refine ⟨ha.g.map D, fun i => ((ha.x i).map D).congr (ha.g.diff.mono fun h => ?_)⟩
  funext p
  simp only [px, (D.hasFDerivAt.comp p (h p).hasFDerivAt).fderiv]
  rfl

theorem mul {F : Type} [NormedCommRing F] [NormedAlgebra ℝ F] {a c : Hy (PZ → F)}
    (ha : Strong s a) (hc : Strong t c) : Strong (s+t) (a*c) := by
  refine ⟨ha.g.mul hc.g, fun i => ((ha.g.mul (hc.x i)).add
    ((hc.g.mul (ha.x i)).cong_order (add_comm ..))).congr ?_⟩
  filter_upwards [ha.g.diff, hc.g.diff] with n ha hc
  funext p; simp only [Pi.add_apply, px, fderiv_mul (ha p) (hc p)]
  rfl

omit [Lab] [Scene] in
private theorem dir_deriv {a : PZ → F} (ha : ContDiff ℝ 2 a) (v w p : PZ) :
    fderiv ℝ (fun y => fderiv ℝ a y v) p w = fderiv ℝ (fderiv ℝ a) p w v := by
  let T := ContinuousLinearMap.apply ℝ F v
  change fderiv ℝ (T ∘ (fderiv ℝ a)) p w = _
  rw [(T.hasFDerivAt.comp p ((ha.fderiv_right (m:=1) (by decide)).differentiable
    (by decide) p).hasFDerivAt).fderiv]; rfl

protected theorem pξ (ha : Strong s a) (i) : Strong (s-1) (pξ i a) := by
  refine ⟨ha.g.pξ i, fun j => ((ha.x j).pξ i).congr ?_⟩
  refine (ha.g.cd (j:=2) le_top).mono fun h => ?_
  change ContDiff ℝ 2 _ at h
  funext p
  unfold px pξ
  simp only [dir_deriv h]
  exact h.contDiffAt.isSymmSndFDerivAt (by simp) _ _

end Strong

end

/-! ## Expansion terms -/

abbrev σW : Mix := .comp (1/2) (1/2) (1/2)
abbrev mix : ℕ → Sym → Sym → Sym := mixTermC σW

omit [Lab] [Scene] in
private theorem mix_succ (j : ℕ) (a c : Sym) :
    mix (j+1) a c =
      (j+1:ℂ)⁻¹ • ∑ i : Fin 4, ((σW.t / Complex.I) • mix j (pξ i a) (px i c) +
        (σW.u / Complex.I) • mix j (px i a) (pξ i c)) := by
  funext p
  simp only [mix, mixTermC, mixTerm, Pi.smul_apply, Finset.sum_apply, Pi.add_apply, mixIter_succ',
    mixD, px_boxC, pξ_boxC, show σW.s=0 by exact sub_self _, show σW.v=0 by exact sub_self _,
    Complex.ofReal_zero, zero_div, zero_smul, zero_add, add_zero, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.add_apply]

  rw [mul_smul, Finset.smul_sum]
  simp only [smul_add, smul_comm (j.factorial:ℂ)⁻¹ (_ / Complex.I)]

variable {a c : Hy Sym}

theorem SJ.cmul (ha : SJ z s r a) (v : ℂ) : SJ z s r (v • a) :=
  ha.map (ContinuousLinearMap.lsmul ℝ ℂ (E:=ℂ) v)

theorem SJ.mix (ha : SJ z s r a) (hc : SJ z t o c) (j : ℕ) :
    SJ z (s+t-j*gap) (r*o) (mix j a c) := by
  induction j generalizing s a t c with
  | zero =>
    simp only [Inner.mix, mixTermC_zero, Nat.cast_zero, zero_mul, sub_zero]
    exact ha.mul hc
  | succ j ih =>
    simp only [mix_succ, Nat.cast_add, Nat.cast_one]
    refine cmul (sum (fun i _ => ?_)) _
    exact .add (((ih (ha.pξ i) (hc.px i)).order (by unfold gap; rarith [])).cmul _)
      (((ih (ha.px i) (hc.pξ i)).order (by unfold gap; rarith [])).cmul _)

structure Sharp (z : Hy PZ) (s : ℝ) (r : Hy ℝ) (a : Hy Sym) : Prop where
  sj : SJ z s r a
  x : ∀ i, SJ z s r (px i a)

theorem Strong.sharp (ha : Strong s a) (z : Hy PZ) : Sharp z s 1 a :=
  ⟨ha.g.sj z, fun i => (ha.x i).sj z⟩

theorem Sharp.mix (ha : Sharp z s r a) (hc : Sharp z t o c) (j : ℕ) :
    SJ z (s+t-1-j*gap) (r*o) (mix (j+1) a c) := by
  simp only [mix_succ]
  exact .cmul (.sum (fun i _ =>
    .add ((((ha.sj.pξ i).mix (hc.x i) j).order (by rarith [])).cmul _)
      ((((ha.x i).mix (hc.sj.pξ i) j).order (by rarith [])).cmul _))) _

theorem Sharp.bracket (ha : Sharp z s r a) (hc : Sharp z t o c) :
    SJ z (s+t-1) (r*o) (pbracketC a c) := by
  have hm := (ha.mix hc 0).cmul (2 * Complex.I)
  simpa only [Nat.cast_zero, zero_mul, sub_zero, show (0:ℕ)+1=1 from rfl, Inner.mix, σW,
    mixTermC_one_weyl, smul_smul, mul_inv_cancel₀
      (mul_ne_zero (by norm_num : (2:ℂ)≠0) Complex.I_ne_zero), one_smul] using! hm

theorem Strong.mix (ha : Strong s a) (hc : Strong t c) (j : ℕ) :
    G (s+t-1-j*gap) (mix (j+1) a c) :=
  G.of_sj fun z => ((ha.sharp z).mix (hc.sharp z) j).mono (by ugrow [])

theorem Strong.bracket (ha : Strong s a) (hc : Strong t c) :
    G (s+t-1) (pbracketC a c) :=
  G.of_sj fun z => ((ha.sharp z).bracket (hc.sharp z)).mono (by ugrow [])

omit [Lab] [Scene] in
theorem bracket_skew (a c : Sym) : pbracketC a c = -pbracketC c a := by
  funext z
  simp only [pbracketC, Pi.neg_apply, ← Finset.sum_neg_distrib, neg_sub]
  exact Finset.sum_congr rfl fun _ _ => congrArg₂ (· - ·) (mul_comm ..) (mul_comm ..)

/-! ## Spacetime weight

The positive weight itself. `logWeight` is its real logarithm;
`W` is the symbol we quantize. Include a factor `h^{-T}` to
account for normalizations; see below.
-/

abbrev M := q.P+1
abbrev T := M+q.A+1

def ψ : Hy (Z → ℝ) := @Classical.epsilon _ _ Escape

theorem esc [WeightTheory] : Escape ψ := @Classical.epsilon_spec _ Escape WeightTheory.escape

def ell (z : PZ) : ℝ := Real.log (B z)
def nVec (z : PZ) : X := (B z)⁻¹ • z.2

def ψphase : Hy RSym := fun z => ψ (loc z.1, nVec z, ell z)
def logWeight : Hy RSym := fun z => T*L + m*ell z + ψphase z

def wt : Hy RSym := fun z => Real.exp (logWeight z)
def W : Hy Sym := Complex.ofReal ∘ wt

theorem wt_pos [UIdx] (z : PZ) : 0 < wt z := Real.exp_pos _
theorem wt_ev (z : Hy PZ) : Ev (0 < wt z) := .of_forall (wt_pos _)
theorem W_ne [UIdx] (z : PZ) : W z ≠ 0 := Complex.ofReal_ne_zero.mpr (wt_pos z).ne'

theorem wt_eq : Ev (∀ z : PZ, wt z = h^(-T) * B z ^ m * Real.exp (ψphase z)) := by
  refine (hpow_log (-T)).mono fun e z => ?_
  rw [wt, logWeight, ell, Real.exp_add, Real.exp_add, mul_comm m,
    ←Real.rpow_def_of_pos (brk_pos _), e, neg_neg]

abbrev StdSym {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℝ) (a : Hy (PZ → F)) := Symb b 1 0 s a
abbrev testMap (z : PZ) := symZoom 1 0 z

theorem StdSym.invB : StdSym (-1) (fun z => (B z)⁻¹) := by
  have h : StdSym (-1) (fun z => B z ^ (-1:ℝ)) := SymOn.brk_power le_rfl _
  simpa only [Real.rpow_neg (brk_pos _).le, Real.rpow_one] using! h

theorem nVec_std : StdSym 0 nVec :=
  (StdSym.invB.smul (SymOn.frequency le_rfl)).cong_order (neg_add_cancel _)

theorem ell_jet (z : Hy PZ) :
    AllJetAt b 1 (fun y => ell (testMap z y) - ell z) 0 := by
  have jb : AllJetAt b (B z) (fun y => B (testMap z y)) 0 := by
    simpa only [Real.rpow_one] using! (show StdSym 1 B from SymOn.brk le_rfl).allJet z
  let u : Hy (PZ → ℝ) := fun y => (B z)⁻¹ * B (testMap z y)
  have ju : AllJetAt b 1 u 0 :=
    (jb.const_smul (c := (B z)⁻¹) .rfl).mono (by ugrow [])
  have jl : AllJetAt b 1 Real.log (u 0) :=
    (AllJetAt.of_near (contDiffAt_id.log (x := (1:ℝ)) one_ne_zero) (Near.const 1)).congr_point
      (.of_forall (by intro; simp only [u, testMap, symZoom_zero, inv_mul_cancel₀ (brk_pos _).ne']))
  refine (ju.comp_left jl).congr (.of_forall (.of_forall fun y => ?_))
  dsimp only [u]
  rw [mul_comm, ←div_eq_mul_inv, Real.log_div (brk_pos _).ne' (brk_pos _).ne']
  rfl

def chartArg [UIdx] (p z : PZ) : Z := (chart p.1 z.1, nVec z, ell z)

theorem chartArg_self [UIdx] (z : PZ) :
    chartArg z z = (loc z.1, nVec z, ell z) := by rw [chartArg, chart_self]

theorem ψphase_eq [WeightTheory] :
    Ev (∀ z : PZ, ψphase =ᶠ[𝓝 z] ψ ∘ chartArg z) := by
  filter_upwards [ample, esc.trim] with i ha ht z
  filter_upwards [continuous_fst.continuousAt.eventually (ha.around z.1)] with y hy
  change ψ (loc y.1, _, _) = ψ (chart z.1 y.1, _, _)
  rcases hy with h|⟨h, g⟩
  · rw [h]
  · rw [ht _ (fun hy => h (core_sub (by norm_num) hy)),
      ht _ (fun hy => g (core_sub (by norm_num) hy))]

theorem ψphase_std [WeightTheory] : StdSym 0 ψphase where
  periodic _ := .of_forall (fun ξ x k => by
    change ψ (loc (x+grid k), _, _) = ψ (loc x, _, _)
    rw [loc_per]
    rfl)
  jetAt z _ j _ := by
    simp only [Real.rpow_zero]
    have hy : AllJetAt b 1 (fun y => ψ (chartArg z (testMap z y))) 0 := by
      refine AllJetAt.comp_centered (esc.reg (chartArg z (testMap z 0))) ?_
      simp only [testMap, symZoom_zero, chartArg]
      refine .prodMk ?_ (.prodMk ?_ (ell_jet z))
      · have hi : AllJetAt b 1 (fun y : PZ => y) 0 := .id (.const _)
        simpa only [chart, dil, symZoom, zoom, neg_zero, Real.rpow_zero, one_smul, smul_add,
          add_sub_add_left_eq_sub, add_sub_cancel_left, mul_one] using! hi.fst.const_smul Rsub

      · simpa only [Real.rpow_zero] using!
          (nVec_std.allJet z).sub (.const (nVec_std.val z))
    exact (hy j).congr (ψphase_eq.mono fun he => (he z).comp_tendsto (by
      simpa only [symZoom_zero] using
        (symZoom_cd (ρ:=1) (δ:=0) (z:=z) (k:=∞)).continuous.tendsto 0))

theorem logWeight_per : Ev (∀ ξ, TPer fun x => logWeight (x, ξ)) :=
  .of_forall (fun ξ x k => by
    change _ + ψ (loc (x+grid k), _, _) = _ + ψ (loc x, _, _)
    rw [loc_per]
    rfl)

variable [WeightTheory]

theorem logWeight_jet (z : Hy PZ) :
    AllJetAt b 1 (fun y => logWeight (testMap z y) - logWeight z) 0 := by
  simp only [logWeight, add_sub_add_comm, sub_self, zero_add, ← mul_sub]
  apply AllJetAt.add
  · simpa only [mul_one] using! (ell_jet z).const_smul (Budget.Bound.const m)
  · simpa only [Real.rpow_zero] using! (ψphase_std.allJet z).sub (.const (ψphase_std.val z))

omit [WeightTheory] in
/--
Exponentiating a weight with normalized jets. All jets of the exponential
are controlled relative to its *value*, not just its global upper bound.
-/
private theorem sharp_exp (z : Hy PZ) (f : Hy RSym)
    (hp : Ev (∀ ξ, TPer fun x => f (x, ξ)))
    (hj : AllJetAt b 1 (fun y => f (testMap z y) - f z) 0) :
    Sharp z 0 (Real.exp (f z)) (fun y => Real.exp (f y)) := by
  let u : Hy RSym := fun y => Real.exp (f y - f z)
  let v : Hy Sym := Complex.ofReal ∘ u
  have us : SymOn b True (fun w => @Eq (Hy PZ) w z) 1 0 0 ⊤ u := by
    refine ⟨fun _ => hp.mono (fun hi ξ x k => congrArg (fun g => Real.exp (g - f z)) (hi ξ x k)),
      ?_⟩
    intro w hw j _; change @Eq _ @w @z at hw; subst w
    simp only [Real.rpow_zero]

    exact (hj.comp_left (.of_near Real.contDiff_exp.contDiffAt (by
      simpa only [testMap, symZoom_zero, sub_self] using Near.const (0:ℝ)))) j
  have vs : SymOn b True (fun w => @Eq (Hy PZ) w z) 1 0 0 ⊤ v := us.map Complex.ofRealCLM
  have lift (a : Hy Sym) (ha : SymOn b True (fun w => @Eq (Hy PZ) w z) 1 0 0 ⊤ a) :
      SJ z 0 (Real.exp (f z)) (Real.exp (f z) • a) := by
    have hw := ha.weaken le_rfl qt_good.nonneg
    have hs : SJ z 0 1 a :=
      ⟨hw.periodic trivial, by simpa only [one_mul] using! hw.allJetAt z rfl⟩
    simpa only [mul_one] using! hs.income (u := Real.exp (f z)) .rfl
  have he [UIdx] : (fun y => (Real.exp (f y) : ℂ)) = Real.exp (f z) • v := by
    funext y
    simp only [Pi.smul_apply, v, u, Function.comp_apply, Complex.real_smul, ←Complex.ofReal_mul,
      ←Real.exp_add, add_sub_cancel]
  rw [show @Eq (Hy Sym) (fun y => (Real.exp (f y) : ℂ)) (Real.exp (f z) • v) from
    funext (fun _ => he)]
  refine ⟨lift v vs, fun i => (lift _ ((vs.px i).cong_order (add_zero _))).congr ?_⟩
  exact .of_forall (funext fun p => by
    simp only [Pi.smul_apply, px, fderiv_const_smul_field]
    rfl)

theorem W_sharp (z : Hy PZ) : Sharp z 0 (wt z) W :=
  sharp_exp z logWeight logWeight_per (logWeight_jet z)

theorem W_inverse (z : Hy PZ) : SJ z 0 (wt z)⁻¹ W⁻¹ := by
  have hx := (sharp_exp z (fun y => -logWeight y)
    (logWeight_per.mono fun e ξ x k => congrArg Neg.neg (e ξ x k))
    (by simpa only [← neg_sub'] using! (logWeight_jet z).neg)).sj
  simp only [Real.exp_neg, Complex.ofReal_inv] at hx
  exact hx

/-! ## Positive order shifts

A possibly costly power of h times an order-m symbol; trading up
the order we gain powers of h with a favorable slope.
-/

omit [WeightTheory] in
theorem h_add (s t : ℝ) : Ev (h^(s+t) = h^s * h^t) := hp.mono fun hp => Real.rpow_add hp s t

omit [WeightTheory] in
theorem h_neg (s : ℝ) : Ev (h^(-s) = (h^s)⁻¹) := hp.mono fun hp => Real.rpow_neg hp.le s

omit [WeightTheory] in
theorem h_mono (hst : s ≤ t) : h^t ≲[b] h^s :=
  .of_le ((hpow t).mono fun h => h.le)
    (filter_all _ => Real.rpow_le_rpow_of_exponent_ge ¡hp (¡hlt).le hst)

omit [WeightTheory] [Lab] [Scene] in
theorem Bpos (z : Hy PZ) : Ev (0 < B z) := brk_ev _

omit [WeightTheory] in
theorem Bmono (z : Hy PZ) (hst : s ≤ t) : B z ^ s ≲[b] B z ^ t :=
  brk_pow_mono _ hst

omit [WeightTheory] in
theorem ell_above (z : Hy PZ) (g : ℝ) (hg : Ev (g*L ≤ ell z)) (hs : 0 ≤ s) :
    h ^ (-(g*s)) ≲[b] B z ^ s := by
  refine .of_le (.mono (hpow _) (fun h => h.le)) ?_
  exact filter_all i => by
    rw [¡(hpow_log _), Real.rpow_def_of_pos (brk_pos _)]
    rw [neg_neg, mul_right_comm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ¡hg hs)

theorem wt_shift : ∃ C : ℝ, ∀ k : ℝ, 0 ≤ k → ∀ z : Hy PZ,
    h ^ (C-gW*k) * wt z ≲[b] B z ^ (m+k) := by
  obtain ⟨D, hD⟩ := esc.upper
  refine ⟨T+D, fun k hk z => ?_⟩
  have we := wt_eq.mono fun e => e z
  by_cases lo : Ev (ell z ≤ gW*L)
  · have hl : Real.exp (ψphase z) ≲[b] h ^ (gW*k-D) := esc.low _ _ lo
    ugrow [we, hp, hl, Bmono z hk, Bpos z]
  · have hi := ell_above z gW ((ev_not.mpr lo).mono (fun h => le_of_not_ge h)) hk
    have hd : Real.exp (ψphase z) ≲[b] h ^ (-D) := hD _
    ugrow [we, hp, Bpos z, hi, hd]

theorem W_shift : ∃ C : ℝ, ∀ k : ℝ, 0 ≤ k → G (m+k) (h ^ (C-gW*k) • W) := by
  obtain ⟨C, hC⟩ := wt_shift
  exact ⟨C, fun k hk => G.of_sj fun z =>
    ((W_sharp z).sj.income .rfl).relax (by
      simpa only [Real.rpow_zero, mul_one, one_mul] using hC k hk z)⟩

theorem wt_growth : ∃ t : ℝ, ∀ z : Hy PZ, wt z ≲[b] B z ^ t := by
  obtain ⟨C, hC⟩ := wt_shift
  let k := |C|
  have hk : 0 ≤ k := abs_nonneg _
  have hg : 1 ≤ gW := by unfold gW; rarith [hq.ε.1]
  have hc : C - gW*k ≤ 0 := sub_nonpos.mpr
    ((le_abs_self C).trans (le_mul_of_one_le_left hk hg))
  refine ⟨m+k, fun z => ?_⟩
  ugrow [hp, h_mono hc, hC k hk z]

/-! ## Symbol classes with weight factor -/

def Weighted (s : ℝ) (a : Hy Sym) : Prop :=
  ∀ z : Hy PZ, SJ z s (wt z) a

theorem W_weighted : Weighted 0 W := fun z => (W_sharp z).sj

theorem Weighted.div (ha : Weighted s a) : G s (a * W⁻¹) := by
  refine G.of_sj fun z => ?_
  exact ((ha z).mul (W_inverse z)).relax (by ugrow [Bpos z])

theorem Weighted.factor (ha : Weighted s a) :
    ∃ u : Hy Sym, G s u ∧ Ev (a = u * W) :=
  ⟨_, ha.div, .of_forall (funext fun z => by simp [W_ne])⟩

theorem G.mixW (ha : G s a) (j : ℕ) : Weighted (s-j*gap) (mix j a W) := fun z =>
  by simpa only [add_zero, one_mul] using! (ha.sj z).mix (W_sharp z).sj j
theorem G.mixW' (ha : G s a) (j : ℕ) : Weighted (s-j*gap) (mix j W a) := fun z =>
  by simpa only [zero_add, mul_one] using! (W_sharp z).sj.mix (ha.sj z) j

theorem Strong.mixW (ha : Strong s a) (j : ℕ) : Weighted (s-1-j*gap) (Inner.mix (j+1) a W) :=
  fun z => by simpa only [add_zero, one_mul] using! (ha.sharp z).mix (W_sharp z) j
theorem Strong.mixW' (ha : Strong s a) (j : ℕ) : Weighted (s-1-j*gap) (Inner.mix (j+1) W a) :=
  fun z => by simpa only [zero_add, mul_one] using! (W_sharp z).mix (ha.sharp z) j

theorem G.Wmul (ha : G s a) : Weighted s (a*W) := by
  simpa only [mix, mixTermC_zero, Nat.cast_zero, zero_mul, sub_zero] using! ha.mixW 0

theorem paid_cost : ∃ Q : ℝ, ∀ {s : ℝ} {a : Hy Sym}, Weighted s a → G (s+Q) a := by
  obtain ⟨t, ht⟩ := wt_growth
  exact ⟨t, fun ha => G.of_sj fun z => (ha z).relax (by ugrow [ht z, Bpos z])⟩

theorem W_coarse : ∃ Q : ℝ, G Q W :=
  let ⟨_, h⟩ := paid_cost
  ⟨_, h W_weighted⟩

/-- Log-derivative correction in the conjugated equation. -/
def drift [UIdx] (a : Sym) := pbracketC a W * W⁻¹

theorem Strong.drift_g (ha : Strong s a) : G (s-1) (drift a) :=
  Weighted.div (fun z => by
    simpa only [add_zero, one_mul] using! (ha.sharp z).bracket (W_sharp z))

omit [WeightTheory] in
theorem drift_mul [UIdx] (a : Sym) : drift a * W = pbracketC a W :=
  funext fun _ => by simp [drift, W_ne]

omit [WeightTheory] in
theorem drift_formula [UIdx] (a : Sym) :
    Inner.mix 1 W a - Inner.mix 1 a W = Complex.I • (drift a * W) := by
  unfold Inner.mix σW
  rw [mixTermC_one_weyl, mixTermC_one_weyl, bracket_skew W, drift_mul,
    mul_inv, Complex.inv_I, smul_neg, ← neg_smul, ← sub_smul]
  congr 1; ring

end

/-! ## Phase directions -/

/-- Complexification of real symbol. -/
def cx (p : RSym) : Sym := Complex.ofReal ∘ p

section
open SmoothBranching.Extensions

def ham (p : RSym) (z : PZ) : PZ :=
  ((fun i => pξ i p z), (fun i => -px i p z))

theorem pbracket_ham {z : PZ} {p : RSym} (hp : DifferentiableAt ℝ p z) (a : Sym) :
    pbracketC (cx p) a z = fderiv ℝ a z (ham p z) := by
  have he : fderiv ℝ (cx p) z = Complex.ofRealCLM.comp (fderiv ℝ p z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hp.hasFDerivAt).fderiv
  rw [pbracketC, fderiv_phase, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ham, px, pξ, he, neg_smul, sub_eq_add_neg]
  rfl

private def line (z d : PZ) (t : ℝ) := z + t • d
private def Dir {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (z d : PZ) (f : PZ → F) (y : F) : Prop := HasDerivAt (fun t => f (line z d t)) y 0

private theorem line_zero (z d) : line z d 0 = z := by simp [line]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {z d : PZ} {f g : PZ → F} {y : F}

private theorem dir_line : HasDerivAt (line z d) d 0 :=
  by simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add z)

private theorem dir_of_fderiv {D : PZ →L[ℝ] F} (hf : HasFDerivAt f D z) :
    Dir z d f (D d) :=
  ((line_zero z d).symm ▸ hf).comp_hasDerivAt _ dir_line

private theorem Dir.congr (hf : Dir z d f y) (he : g =ᶠ[𝓝 z] f) : Dir z d g y :=
  HasDerivAt.congr_of_eventuallyEq hf (he.comp_tendsto
    (by simpa only [line_zero] using (dir_line (z:=z) (d:=d)).continuousAt.tendsto))

private theorem Dir.fderiv (hf : Dir z d f y) (h : DifferentiableAt ℝ f z) :
    fderiv ℝ f z d = y := HasDerivAt.unique (dir_of_fderiv h.hasFDerivAt) hf

private theorem Dir.cx {a : RSym} {y : ℝ} (ha : Dir z d a y) :
    Dir z d (cx a) y := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ ha

private theorem dir_x : Dir z d (·.1) d.1 := dir_of_fderiv (hasFDerivAt_fst)
private theorem dir_ξ : Dir z d (·.2) d.2 := dir_of_fderiv (hasFDerivAt_snd)

theorem B_eq (z : PZ) : B z = √(1 + z.2 ⬝ᵥ z.2) := by
  rw [B, ← Real.sqrt_sq (brk_pos z.2).le, brk_sq]; simp only [dotProduct, sq]

variable {u : X} (hd : d.2 = B z • u)
include hd

private theorem dirB : Dir z d B (B z * (nVec z ⬝ᵥ u)) := by
  have hi := HasDerivAt.dotProduct (dir_ξ (z:=z) (d:=d)) (dir_ξ (z:=z) (d:=d))
  have hj := (hi.const_add 1).sqrt

  simp only [←B_eq, line_zero] at hj
  specialize hj (by exact (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).ne')
  rw [dotProduct_comm _ z.2, hd, dotProduct_smul, smul_eq_mul] at hj
  rw [nVec, smul_dotProduct, smul_eq_mul]
  have hn : B z ≠ 0 := (brk_pos _).ne'
  rw [show B z * ((B z)⁻¹ * (z.2 ⬝ᵥ u)) =
      (B z * (z.2 ⬝ᵥ u) + B z * (z.2 ⬝ᵥ u))/(2 * B z) from by field_simp; ring]
  exact hj

private theorem direll : Dir z d ell (nVec z ⬝ᵥ u) := by
  have hi := HasDerivAt.log (dirB hd)
  simp only [line_zero, mul_div_cancel_left₀ _ (brk_pos _).ne'] at hi
  exact hi (brk_pos _).ne'

private theorem dir_inv : Dir z d (fun y => (B y)⁻¹) (-(nVec z ⬝ᵥ u)*(B z)⁻¹) := by
  have hi := HasDerivAt.inv (dirB hd)
  simp only [line_zero] at hi

  have hn : B z ≠ 0 := (brk_pos _).ne'
  rw [show -(nVec z ⬝ᵥ u)*(B z)⁻¹ = -(B z * (nVec z ⬝ᵥ u)) / B z ^2 by field_simp]
  exact hi hn

private theorem dirn : Dir z d nVec (u - (nVec z ⬝ᵥ u) • nVec z) := by
  have hi := HasDerivAt.smul (dir_inv hd) (dir_ξ (z:=z) (d:=d))
  simp only [line_zero, hd, inv_smul_smul₀ (brk_pos _).ne', mul_smul, neg_smul] at hi
  exact hi

variable [Lab] [Scene] [UIdx]

private theorem dirArg :
    Dir z d (chartArg z) (kick (nVec z) (R • d.1) u) :=
  (HasDerivAt.const_add (offset z.1) (HasDerivAt.const_smul R dir_x)).prodMk
    (HasDerivAt.prodMk (dirn hd) (direll hd))

def rayCost (z : PZ) (v f : X) : ℝ :=
  fderiv ℝ ψ (chartArg z z) (kick (nVec z) v f)

private theorem dirW (he : ψphase =ᶠ[𝓝 z] ψ ∘ chartArg z)
    (hj : DifferentiableAt ℝ ψ (chartArg z z)) :
    Dir z d W (W z * ((m * (nVec z ⬝ᵥ u) + rayCost z (R • d.1) u : ℝ):ℂ)) := by

  have hj' : HasFDerivAt ψ (fderiv ℝ ψ (chartArg z z)) (chartArg z (line z d 0)) := by
    rw [line_zero]; exact hj.hasFDerivAt
  have hp : Dir z d ψphase (rayCost z (R • d.1) u) :=
    (Dir.congr (f:=ψ ∘ chartArg z) (hj'.comp_hasDerivAt _ (f:=fun t => chartArg z (line z d t)) (dirArg hd))) he
  have hl : Dir z d logWeight (m * (nVec z ⬝ᵥ u) + rayCost z (R • d.1) u) :=
    ((HasDerivAt.const_mul m (direll hd)).const_add _).add hp
  have hw := HasDerivAt.exp hl
  rw [line_zero] at hw
  change Dir z d W (Complex.ofReal (wt z) * _)
  rw [← Complex.ofReal_mul]
  exact Dir.cx hw

omit hd

theorem rayCost_smul (z : PZ) (v f : X) (s : ℝ) :
    rayCost z (s • v) (s • f) = s * rayCost z v f := by
  rw [rayCost, rayCost, ←smul_eq_mul, ←map_smul]
  unfold kick
  rw [dotProduct_smul, smul_eq_mul, mul_smul, ← smul_sub]
  rfl

end

/-! ## Smooth sign -/

def tiltFn (x : ℝ) := 2 * Real.smoothTransition x - 1

theorem tilt_plateau {x ℓ : ℝ} (hx : 1 < ℓ * |x|) (hl : 0 < ℓ) :
    tiltFn =ᶠ[𝓝 (ℓ*x)] fun _ => |x| / x := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  rcases lt_or_gt_of_ne hx0 with h|h
  · filter_upwards [gt_mem_nhds (mul_neg_of_pos_of_neg hl h)] with y hy
    rw [tiltFn, Real.smoothTransition.zero_of_nonpos hy.le, abs_of_neg h, neg_div, div_self hx0]
    ring
  · rw [abs_of_pos h] at hx ⊢
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [tiltFn, Real.smoothTransition.one_of_one_le hy.le, div_self hx0]
    ring

variable [Lab] [Scene]

theorem jet_transition (x : Hy ℝ) :
    AllJetAt b 1 Real.smoothTransition x := by
  by_cases hlo : Ev (x < 0)
  · exact AllJetAt.zero.congr (hlo.mono fun hx =>
      (gt_mem_nhds hx).mono fun _ hy => Real.smoothTransition.zero_of_nonpos hy.le)
  by_cases hhi : Ev (1 < x)
  · exact (AllJetAt.const (c:=1) (.const _)).congr (hhi.mono fun hx =>
      (lt_mem_nhds hx).mono fun _ hy => Real.smoothTransition.one_of_one_le hy.le)
  exact .of_compact isCompact_Icc (fun _ _ => Real.smoothTransition.contDiff.contDiffAt)
    (filter_all _ => ⟨le_of_not_gt ¡(ev_not.mpr hlo), le_of_not_gt ¡(ev_not.mpr hhi)⟩)

theorem jet_tilt (x : Hy ℝ) :
    AllJetAt b 1 tiltFn x :=
  (((AllJetAt.const (c:=2) (.const _)).mul (jet_transition x)).mono (by ugrow [])).sub
    (AllJetAt.const (c:=1) (.const _))

theorem tilt_strong {u : Hy RSym} (hu : Strong 0 u) : Strong 0 (tiltFn ∘ u) := by
  refine ⟨hu.g.post (fun z _ j _ => by
    simpa only [Real.rpow_zero] using! jet_tilt (u z) j), fun i => ?_⟩
  have h : G 0 (fun z => fderiv ℝ tiltFn (u z)) :=
    hu.g.post (fun z _ j _ => by simpa only [Real.rpow_zero] using! (jet_tilt (u z)).fderiv j)
  refine ((h.bilinear (ContinuousLinearMap.id ℝ _) (hu.x i)).cong_order
    (zero_add _)).congr (hu.g.diff.mono fun hu => ?_)
  funext p
  have ht : DifferentiableAt ℝ tiltFn (u p) :=
    ((contDiff_const.mul (Real.smoothTransition.contDiff (n:=1))).sub contDiff_const).differentiable
      (by decide) _
  simp only [px, (ht.hasFDerivAt.comp p (hu p).hasFDerivAt).fderiv]
  rfl

/-! ## Equation symbols

Consider a principal and lower-order symbol with the right
high-frequency behavior along normalized characteristics.
Further down we will supply these symbols via band regularization.
The common normalization divides the operator by R.
-/

def spill : Hy RSym := fun z => 1 - pull hearth z.1

theorem spill_nn [UIdx] (z : PZ) : 0 ≤ spill z := sub_nonneg.mpr (hearth_le _)

/-- Pulled-back position mask. -/
def hint [UIdx] (c : X → ℝ) : RSym := fun z => pull c z.1

theorem Valid.hint_g {J : Hy (Set X)} {c : Hy (X → ℝ)} (hc : Valid J c) :
    G 0 (hint c) :=
  SymOn.position qt_good.nonneg (fun _ => (hc.peak 0).per)
    (fun x j _ => ⟨(hc.peak j).reg j x, (hc.peak j).bound x⟩)

theorem spill_g : G 0 spill :=
  (SymOn.const 1).sub hearth_valid.hint_g

structure Sheet where
  p : Hy RSym
  low : Hy (J → J → Sym)
  p_s : Strong 2 p
  low_g : ∀ i j : J, G 1 (low i j)

namespace Sheet

variable (d : Sheet)

def field : Hy (PZ → PZ) := fun z => (B z)⁻¹ • ham d.p z
def vel : Hy (PZ → X) := fun z => R • (d.field z).1
def force : Hy (PZ → X) := fun z => (B z)⁻¹ • (d.field z).2
def chargeLow : Hy (PZ → J → J → ℂ) := fun z i j => (B z)⁻¹ • d.low i j z

def waveRatio : Hy RSym := fun z => B z ^ (-2:ℝ) * d.p z

def Fit : Prop :=
  ∀ z : Hy PZ, Ev (loc z.1 ∈ core 4) → 1 ≺[b] B z → d.waveRatio z ≺[b] 1 →
    Probe z.1 (nVec z) (d.vel z) (d.force z) (d.chargeLow z)

def bad : Hy RSym := fun z => spill z + (B z)⁻¹ + (d.waveRatio z)^2

theorem waveRatio_g : G 0 d.waveRatio :=
  ((SymOn.brk_power le_rfl _).mul d.p_s.g).cong_order (neg_add_cancel _)

theorem bad_g : G 0 d.bad := by
  unfold bad
  simp only [sq]
  exact (spill_g.add ((Strong.of_std StdSym.invB).order (by norm_num)).g).add
    ((d.waveRatio_g.mul d.waveRatio_g).cong_order (zero_add _))

theorem bad_nn [UIdx] (z : PZ) : 0 ≤ d.bad z := by
  have := spill_nn z
  have : 0 < B z := brk_pos _
  unfold bad; positivity

variable {d}

theorem at_probe (hf : d.Fit) {z : Hy PZ} (h : d.bad z ≺[b] 1) :
    Probe z.1 (nVec z) (d.vel z) (d.force z) (d.chargeLow z) := by
  have hs : Ev (0 ≤ spill z) := .of_forall (spill_nn z)
  unfold bad at h
  refine hf z ?_ (by ugrow [h, hs, Bpos z]) (by ugrow [h, hs, Bpos z])
  have : Ev (spill z < 1) := by ugrow [h, hs, Bpos z]
  refine this.mono fun hi => of_not_not fun hx => ?_
  rw [spill, hearth_zero hx, sub_zero] at hi
  exact lt_irrefl _ hi

variable (d)

def tiltArg : Hy RSym := fun z => L * d.vel z 0
def test : Hy RSym := fun z => tiltFn (d.tiltArg z) * (B z)⁻¹

def pc : Hy Sym := cx d.p
def sc : Hy Sym := cx d.test
def dc : Hy Sym := drift d.pc

theorem tiltArg_s : Strong 0 d.tiltArg := by
  have h := ((Strong.of_std StdSym.invB).mul (d.p_s.pξ 0)).order (t:=0) (by norm_num)
  exact ((Strong.const_bound (u:=L) (by ugrow [Lsub])).mul
    ((Strong.const_bound (u:=R) (by ugrow [Rsub])).mul h)).order (by norm_num)

theorem test_s : Strong (-1) d.test :=
  ((tilt_strong d.tiltArg_s).mul (Strong.of_std StdSym.invB)).order (by norm_num)

theorem pc_s : Strong 2 d.pc := d.p_s.map Complex.ofRealCLM
theorem sc_s : Strong (-1) d.sc := d.test_s.map Complex.ofRealCLM

def transport : Hy Sym :=
  pbracketC d.pc d.sc + (2:ℂ) • (d.sc * d.dc)

def cross : Hy (J → J → Sym) := fun i j => d.sc * d.low i j

def charge : Hy (J → J → Sym) := fun i j => d.cross i j * star (d.cross i j)

/-- The symbol to test for positivity (here using an upper bound). -/
def score : Hy (J → Sym) :=
  fun i => d.transport + (∑ j, d.charge i j) + (fun _ : PZ => ((count+1:ℝ):ℂ))

theorem cross_g (i j : J) : G 0 (d.cross i j) :=
  (d.sc_s.g.mul (d.low_g i j)).cong_order (neg_add_cancel _)

theorem star_cross_g (i j : J) : G 0 (star (d.cross i j)) :=
  (d.cross_g i j).map Complex.conjCLE.toContinuousLinearMap

theorem charge_g (i j : J) : G 0 (d.charge i j) :=
  ((d.cross_g i j).mul (d.star_cross_g i j)).cong_order (zero_add _)

variable [WeightTheory]

theorem dc_g : G 1 d.dc := d.pc_s.drift_g.cong_order (by norm_num)

theorem transport_g : G 0 d.transport :=
  ((d.pc_s.bracket d.sc_s).cong_order (by norm_num)).add
    (((d.sc_s.g.mul d.dc_g).cong_order (neg_add_cancel _)).const_smul _)

theorem score_g (i : J) : G 0 (d.score i) :=
  (d.transport_g.add (.sum fun j _ => d.charge_g i j)).add (.const _)

/-! ## Transport along the normalized field -/

omit [WeightTheory] in
private theorem ham_deriv [UIdx] {z : PZ} (hp : DifferentiableAt ℝ d.p z)
    {a : Sym} (ha : DifferentiableAt ℝ a z) {u : ℂ} (hu : Dir z (d.field z) a u) :
    pbracketC d.pc a z = B z • u := by
  rw [pc, pbracket_ham hp, ←hu.fderiv ha, field, map_smul, smul_inv_smul₀ (brk_pos _).ne']

omit [WeightTheory] in
private theorem field_force [UIdx] (z : PZ) :
    (d.field z).2 = B z • d.force z := by
  rw [force, smul_inv_smul₀ (brk_pos _).ne']

def gain : Hy RSym :=
  fun z => m*(nVec z ⬝ᵥ d.force z) + rayCost z (d.vel z) (d.force z)

private theorem dc_eq (z : Hy PZ) : Ev (d.dc z = (B z * d.gain z : ℝ)) := by
  obtain ⟨_, hw⟩ := W_coarse
  filter_upwards [d.p_s.g.diff, hw.diff, ψphase_eq, (esc.reg (chartArg z z) 1).cd]
    with i hp hw he hj
  have dw : Dir z (d.field z) W (W z * d.gain z) :=
    dirW (d.field_force z) (he z) (hj.differentiableAt (by simp))
  change pbracketC _ _ z * (W z)⁻¹ = _
  rw [d.ham_deriv (hp z) (hw z) dw, Complex.real_smul, mul_comm (W z), mul_assoc,
    mul_assoc, mul_inv_cancel₀ (W_ne z), mul_one, Complex.ofReal_mul]

def sign : Hy RSym := fun z => |d.vel z 0| / d.vel z 0

/- Near a characteristic point of high frequency, the smooth sign
has plateaued. -/

omit [WeightTheory] in
private theorem plateau {z : Hy PZ}
    (pr : Probe z.1 (nVec z) (d.vel z) (d.force z) (d.chargeLow z)) :
    Ev (d.test =ᶠ[𝓝 z] fun y => d.sign z * (B y)⁻¹) := by
  obtain ⟨a, ha, h⟩ := pr.regular
  have hi : Ev (1 < L * |d.vel z 0|) := by ugrow [near_unit h ha, Lbig, Lp]
  filter_upwards [hi, Lp, d.tiltArg_s.g.continuous] with n hi hp hc
  exact ((tilt_plateau hi hp).comp_tendsto (hc.tendsto z)).mul (EventuallyEq.refl ..)

omit [WeightTheory] in
private theorem test_bracket {z : Hy PZ}
    (pr : Probe z.1 (nVec z) (d.vel z) (d.force z) (d.chargeLow z)) :
    Ev (pbracketC d.pc d.sc z = (-d.sign z * (nVec z ⬝ᵥ d.force z) : ℝ)) := by
  filter_upwards [d.plateau pr, d.p_s.g.diff, d.sc_s.g.diff] with n he hp hs
  have dv : Dir z (d.field z) d.test (d.sign z * (-(nVec z ⬝ᵥ d.force z)*(B z)⁻¹)) :=
    by apply Dir.congr _ he; exact HasDerivAt.const_mul (d.sign z) (dir_inv (d.field_force z))
  rw [d.ham_deriv (hp z) (hs z) dv.cx, Complex.real_smul, ←Complex.ofReal_mul]
  congr 1
  have : B z ≠ 0 := (brk_pos _).ne'
  field_simp

private theorem gain_upper {z : Hy PZ}
    (pr : Probe z.1 (nVec z) (d.vel z) (d.force z) (d.chargeLow z)) :
    Ev (d.sign z * (d.gain z - (nVec z ⬝ᵥ d.force z)/2) ≤ - |d.vel z 0| * S) := by
  have hi := esc.decrease _ _ _ _ _ (ell z) pr.step
  simp only [← chartArg_self, ← rayCost.eq_def, rayCost_smul, dotProduct_smul, smul_eq_mul] at hi
  refine hi.mono fun h => ?_
  unfold sign gain m
  rw [div_eq_mul_inv]
  rarith [h * (abs_nonneg (d.vel z 0))]

private theorem transport_neg {z : Hy PZ}
    (pr : Probe z.1 (nVec z) (d.vel z) (d.force z) (d.chargeLow z)) :
    Ev ((d.transport z).re ≤ -(2 * |d.vel z 0| * S)) := by
  filter_upwards [d.test_bracket pr, d.plateau pr, d.dc_eq z, d.gain_upper pr]
    with i hb he hd hi
  have hs : d.sc z = (d.sign z * (B z)⁻¹ : ℝ) :=
    congrArg Complex.ofReal he.eq_of_nhds
  have hb' : d.sc z * d.dc z = (d.sign z * d.gain z : ℝ) := by
    rw [hs, hd, ←Complex.ofReal_mul, mul_assoc, inv_mul_cancel_left₀ (brk_pos _).ne']
  simp only [transport, Pi.add_apply, hb, Pi.smul_apply, Pi.mul_apply, hb', smul_eq_mul,
    Complex.add_re, Complex.ofReal_re, two_mul]
  rarith [hi]

omit [WeightTheory] in
private theorem charge_eq {z : Hy PZ}
    (pr : Probe z.1 (nVec z) (d.vel z) (d.force z) (d.chargeLow z)) :
    Ev (∀ i j, (d.charge i j z).re = ‖d.chargeLow z i j‖^2) := by
  filter_upwards [d.plateau pr, pr.nz] with n he hz i j
  have hn : |d.sign z| = 1 := by
    rw [sign, abs_div, abs_abs, div_self (abs_ne_zero.mpr hz)]
  have hs : d.sc z = (d.sign z * (B z)⁻¹ : ℝ) :=
    congrArg Complex.ofReal he.eq_of_nhds
  have ht : d.cross i j z = d.sign z • d.chargeLow z i j := by
    rw [cross, Pi.mul_apply, hs, chargeLow, smul_smul]; rfl
  change (d.cross i j z * conj (d.cross i j z)).re = _
  rw [Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, ht, norm_smul,
    Real.norm_eq_abs, hn, one_mul]

variable {d}

theorem score_neg (hw : Wins S) (hf : d.Fit) {z : Hy PZ} (h : d.bad z ≺[b] 1) (i : J) :
    Ev ((d.score i z).re ≤ 0) := by
  have pr := at_probe hf h
  filter_upwards [d.transport_neg pr, d.charge_eq pr, pr.charge hw i]
    with n hn hc hp
  simp only [score, Pi.add_apply, Finset.sum_apply, Complex.add_re, Complex.re_sum,
    hc, Complex.ofReal_re]
  rarith [hn, hp]

theorem score_le (hw : Wins S) (hf : d.Fit) (i : J) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (∀ z, (d.score i z).re ≤ C * d.bad z) := by
  obtain ⟨C, hC, _, he⟩ := b.uniform (fun _ => True)
    (fun z => max 0 (d.score i z).re) d.bad (fun z _ => by
      by_cases h : d.bad z ≺[b] 1
      · ugrow [(score_neg hw hf h i).mono (fun e => max_eq_left e)]
      · have hr := ((d.score_g i).map Complex.reCLM).val z
        change ‖(d.score i z).re‖ ≲[b] _ at hr
        simp only [Real.norm_eq_abs, Real.rpow_zero] at hr
        exact .max (by ugrow []) (by ugrow [hr, h]))
  refine ⟨C, by ugrow [hC], he.mono fun e z => ?_⟩
  specialize e z trivial
  rw [abs_of_nonneg (d.bad_nn z)] at e
  exact (le_max_right ..).trans ((le_abs_self _).trans e)

end Sheet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Inner
