module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesPrep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Translation and dilation identities

Locality and commutation for the divergence form operator, integration by
parts, torus correlation integrals, integer dilation, and how induced
operators respect spectral support.

Two key estimates, abstracted in terms of sufficiently local convolution
kernels:

* `Osc.comm_avg`: commuting through the wave operator, on an input with
  ordinary frequency costs on its derivatives.
* `Anti.offdiag`: transferring high-frequency powers onto a coefficient.
  This is for multilinear off-diagonal estimates after finding the joint
  frequency gap in a product.

In both cases we introduce a translation parameter y. We use kernel
locality only on the resulting continuous function of y (costs growing
polynomially in the number of wavelengths translated). No pointwise kernel
identities for differentiated outputs are needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open MeasureTheory Set Micro Cyl Gauge Ultra Zoom
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Filter Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

section
open SmoothBranching.Extensions

variable {a b : Coeff} {u v : V 4 → E} {x : V 4}

lemma wave_congr (hab : a =ᶠ[𝓝 x] b) (huv : u =ᶠ[𝓝 x] v) :
    wave a u x = wave b v x := by
  rw [wave_def, wave_def]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [hab.self_of_nhds, hab.pd_eq, huv.pd_eq, (huv.pd j).pd_eq]

lemma sub_wave (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) :
    wave (a-b) u = wave a u - wave b u := by
  funext x
  rw [Pi.sub_apply, wave_def, wave_def, wave_def, ← neg_sub', ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [pd_sub (ha.differentiable (by decide) x) (hb.differentiable (by decide) x)]
  simp only [Pi.sub_apply, Matrix.sub_apply, sub_smul]
  abel

lemma wave_pd (ha : ContDiff ℝ 2 a) (hu : ContDiff ℝ 3 u) (i : Fin 4) :
    wave a (pd i u) =
    pd i (wave a u) - ∑ t : WTerm, pd i (t.coef a) • pds t.dirs u := by
  funext x
  rw [wave_terms, Pi.sub_apply, wave_terms]
  have len (t : WTerm) : (t.dirs.length : ℕ∞ω) + 1 ≤ 3 := by exact_mod_cast Nat.succ_le_succ t.len
  have cf (t : WTerm) := (t.coef_cd (n:=1) ha).differentiable (by decide) x
  have dj (t : WTerm) := (hu.pds (m:=1) t.dirs (by rw [add_comm]; exact len t)).differentiable (by decide) x
  rw [pd_sum (fun t _ => (cf t).smul (dj t)), Finset.sum_apply, Finset.sum_apply,
      ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro t _
  rw [pd_smul (cf t) (dj t), Pi.smul_apply', Pi.smul_apply',
      pds_pd_comm ((hu.of_le (len t)).contDiffAt), add_sub_cancel_left]

lemma wave_mul {z : V 4 → ℝ} (hz : ContDiff ℝ 2 z) (hu : ContDiff ℝ 2 u) :
    wave a (z • u) = z • wave a u + wave a z • u -
      ∑ i, ∑ j, (entry i j ∘ a) • (pd j z • pd i u + pd i z • pd j u) := by
  funext x
  let da := hz.differentiable (by decide)
  let du := hu.differentiable (by decide)
  have p (j) : pd j (z • u) = pd j z • u + z • pd j u :=
    funext fun y => pd_smul (da y) (du y)
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply', wave_def, Finset.sum_apply, smul_neg,
    neg_smul, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have dja := (hz.pd (m:=1) j le_rfl).differentiable (by decide) x
  have dju := (hu.pd (m:=1) j le_rfl).differentiable (by decide) x
  have ee : (entry i j ∘ a) x = a x i j := rfl
  rw [ee, p j, pd_add (dja.smul (du x)) ((da x).smul dju),
      pd_smul dja (du x), pd_smul (da x) dju, Pi.add_apply, Pi.smul_apply', Pi.smul_apply']
  module

lemma wave_mul_local {z : V 4 → ℝ} (hz : ContDiff ℝ 2 z) (hu : ContDiff ℝ 2 u)
    (e : ∀ x, z x ≠ 0 → a x = b x) :
    wave a (z • u) = z • wave b u + wave a z • u -
      ∑ i, ∑ j, (entry i j ∘ a) • (pd j z • pd i u + pd i z • pd j u) := by
  suffices h : z • wave a u = z • wave b u by rw [wave_mul hz hu, h]
  funext y
  rw [Pi.smul_apply', Pi.smul_apply']
  by_cases g : z y = 0
  · rw [g, zero_smul, zero_smul]
  have eq : a =ᶠ[𝓝 y] b := (hz.continuous.continuousAt.eventually_ne g).mono e
  rw [wave_congr eq (.refl _ _)]

end

namespace MacField

variable [Zoom] {a : Hy Coeff} {u : Hy (V 4 → E)}

lemma const (c : E) : MacField (fun _ => c) :=
  ⟨.of_forall (Reg.const (n:=0)).p, fun _ => .const (.const _)⟩

private lemma map_clm (hu : MacField u) (L : E →L[ℝ] F) : MacField (L ∘ u) :=
  ⟨((hu.tr 0).clm L).p, fun x => by
    simpa only [mul_one] using! (hu.jet x).clm_comp (L := L) (.const _)⟩

lemma wave (ha : MacField a) (hu : MacField u) : MacField (wave a u) := by
  refine ⟨(ha.per.and hu.per).mono (fun h => wave_per h.1 h.2), fun x => ?_⟩
  have g := AllJetAt.sum (s:=Finset.univ) (fun t _ =>
    ((ha.coef t).smul (hu.pds t.dirs)).jet x)
  refine g.congr (.of_forall ?_)
  intro _; apply Eventually.of_forall; intro y
  rw [wave_terms, Finset.sum_apply]

end MacField

/-! Divergence form. -/

section

variable {a : Coeff} {u : V 4 → E}

def flux (a : Coeff) (u : V 4 → E) (i j : Fin 4) : V 4 → E :=
  (entry i j ∘ a) • pd j u

lemma Reg.flux (ha : Reg 1 a) (hu : Reg 2 u) (i j : Fin 4) :
    Reg 1 (flux a u i j) :=
  (ha.clm _).smul (hu.pd j le_rfl)

lemma wave_flux (ha : Reg 1 a) (hu : Reg 2 u) (x : V 4) :
    wave a u x = - ∑ i, ∑ j, pd i (flux a u i j) x := by
  rw [wave_def]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  unfold flux
  have da := (ha.clm (entry i j)).d.differentiable (by decide) x
  have du := (hu.pd (m:=1) j le_rfl).d.differentiable (by decide) x
  have e : pd i (entry i j ∘ a) x = pd i a x i j :=
    pd_clm_comp (entry i j) (ha.d.differentiable (by decide) x)
  rw [pd_smul da du, e]
  rfl

end

/-! Correlations. -/

lemma tor_swap {f : V 4 → V 4 → E} (h : Continuous (Function.uncurry f)) :
    (∫ x, ∫ y, f x y ∂tvol ∂tvol) = ∫ y, ∫ x, f x y ∂tvol ∂tvol := by
  unfold tvol
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

def cor (L : E →L[ℝ] F →L[ℝ] G) (c : V 4 → E) (u : V 4 → F) (y : V 4) :=
  ∫ x, L (c x) (u (x+y)) ∂tvol

def avg (c : V 4 → ℝ) (u : V 4 → E) : V 4 → E :=
  cor (.lsmul ℝ ℝ) c u

lemma avg_apply (c : V 4 → ℝ) (u : V 4 → E) (y : V 4) :
    avg c u y = ∫ x, c x • u (x+y) ∂tvol := rfl

lemma avg_test (c : V 4 → ℝ) (u : V 4 → E) (y : V 4) :
    avg c u y = test c (sh y u) := by rw [test_def]; rfl

lemma sh_zero {E : Type} (u : V 4 → E) : sh 0 u = u :=
  funext fun x => congrArg _ (add_zero x)

section

variable (L : E →L[ℝ] F →L[ℝ] G) {c : V 4 → E} {u : V 4 → F}

lemma cor_smul (r : ℝ) (y : V 4) :
    cor L c (r • u) y = r • cor L c u y := by
  simp only [cor, Pi.smul_apply, map_smul, integral_smul]

lemma cor_sum {ι : Type*} {s : Finset ι} {v : ι → V 4 → F}
    (hc : Continuous c) (hv : ∀ i ∈ s, Continuous (v i)) (y : V 4) :
    cor L c (∑ i ∈ s, v i) y = ∑ i ∈ s, cor L c (v i) y := by
  simp only [cor, Finset.sum_apply, map_sum]
  exact integral_finsetSum s (fun i hi => tor_int ((L.continuous.comp hc).clm_apply
    ((hv i hi).comp (continuous_id'.add continuous_const))))

lemma reg_cor (hc : Continuous c) (hu : Reg 0 u) : Reg 0 (cor L c u) := by
  apply Reg.mk0
  · intro y n
    unfold cor
    apply integral_congr_ae; apply Eventually.of_forall; intro x
    beta_reduce; rw [← add_assoc, hu.p _ _]
  · unfold cor tvol
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    exact ((L.continuous.comp hc).comp continuous_snd).clm_apply
      (hu.c.comp (continuous_snd.add continuous_fst))

lemma reg_avg {k : V 4 → ℝ} (hk : Continuous k) (hu : Reg 0 u) : Reg 0 (avg k u) :=
  reg_cor _ hk hu

lemma cor_avg [CompleteSpace F] [CompleteSpace G] {k : V 4 → ℝ} (hk : Continuous k)
    (hc : Continuous c) (hu : Continuous u) :
    cor L c (avg k u) = avg k (cor L c u) := by
  funext y
  rw [avg_apply]
  simp only [cor, avg_apply, ← integral_smul]
  rw [tor_swap]
  · congr 1; ext a
    rw [← ContinuousLinearMap.integral_comp_comm]
    · simp only [map_smul, add_left_comm _ a y]
    · exact tor_int (hk.smul (hu.comp (continuous_id'.add continuous_const)))
  · exact (hk.comp continuous_fst).smul
      (((L.continuous.comp hc).comp continuous_snd).clm_apply
        (hu.comp (continuous_snd.add (continuous_fst.add continuous_const))))

end

/-! Integration by parts. -/

lemma tor_pd {u : V 4 → E} (hu : Reg 1 u) (i : Fin 4) :
    (∫ x, pd i u x ∂tvol) = 0 :=
  hu.p.integral_pd hu.d i

lemma Reg.one {u : V 4 → E} (hu : Reg 2 u) : Reg 1 u :=
  hu.mono (by decide)

lemma Reg.cpd {u : V 4 → E} (hu : Reg 1 u) (i : Fin 4) : Continuous (SmoothBranching.pd i u) :=
  (hu.pd (m:=0) i le_rfl).c

section

variable (L : E →L[ℝ] F →L[ℝ] G)
  {a : Coeff} {u : V 4 → E} {v : V 4 → F}

lemma ibp_pd (hu : Reg 1 u) (hv : Reg 1 v) (i : Fin 4) :
    (∫ x, L (pd i u x) (v x) ∂tvol) = - ∫ x, L (u x) (pd i v x) ∂tvol := by
  rw [eq_neg_iff_add_eq_zero, ← integral_add]
  · rw [← tor_pd (hu.bil hv L) i]
    congr 1; funext x
    exact (pd_bilinear L (hu.d.differentiable (by decide) x)
      (hv.d.differentiable (by decide) x)).symm
  · exact tor_int ((L.continuous.comp (hu.cpd i)).clm_apply hv.c)
  · exact tor_int ((L.continuous.comp hu.c).clm_apply (hv.cpd i))

lemma cor_pd (hu : Reg 1 u) (hv : Reg 1 v) (i : Fin 4) (y : V 4) :
    cor L u (pd i v) y = - cor L (pd i u) v y := by
  have h := ibp_pd L hu (hv.shift y) i
  rw [pd_sh] at h
  exact neg_eq_iff_eq_neg.mp h.symm

lemma energy_wave (ha : Reg 1 a) (hu : Reg 2 u) (hv : Reg 1 v) :
    (∫ x, L (wave a u x) (v x) ∂tvol) =
    ∑ i, ∑ j, ∫ x, a x i j • L (pd j u x) (pd i v x) ∂tvol := by
  let f (t : Fin 4 × Fin 4) := pd t.1 (flux a u t.1 t.2)
  have form (x) : L (wave a u x) (v x) = -∑ t, L (f t x) (v x) := by
    change L.flip (v x) (wave a u x) = _
    simp only [wave_flux ha hu, map_neg, map_sum, Fintype.sum_prod_type]
    rfl
  simp only [form]
  rw [integral_neg, integral_finsetSum, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  · apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    change - (∫ x, L (pd i (flux a u i j) x) (v x) ∂tvol) = _
    rw [ibp_pd L (ha.flux hu i j) hv, neg_neg]
    congr 1; funext x
    change L.flip (pd i v x) (a x i j • pd j u x) = _
    rw [map_smul]; rfl
  · intro t _
    exact tor_int ((L.continuous.comp ((ha.flux hu _ _).cpd _)).clm_apply hv.c)

lemma wave_ibp (ha : Reg 1 a) (hs : ∀ x, (a x).IsSymm)
    (hu : Reg 2 u) (hv : Reg 2 v) :
    (∫ x, L (wave a u x) (v x) ∂tvol) = ∫ x, L (u x) (wave a v x) ∂tvol := by
  change _ = ∫ x, L.flip (wave a v x) (u x) ∂tvol
  rw [energy_wave L ha hu hv.one, energy_wave L.flip ha hv hu.one, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  congr 1; funext x
  rw [(hs x).apply i j]; rfl

end

section

variable {a : Coeff} {z : V 4 → ℝ} {u : V 4 → E}

lemma test_pd (hz : Reg 1 z) (hu : Reg 1 u) (i : Fin 4) :
    test z (pd i u) = -test (pd i z) u := by
  rw [test_def, test_def]
  exact neg_eq_iff_eq_neg.mp (ibp_pd (.lsmul ℝ ℝ) hz hu i).symm

lemma test_wave (ha : Reg 1 a) (hs : ∀ x, (a x).IsSymm) (hz : Reg 2 z) (hu : Reg 2 u) :
    test z (wave a u) = test (wave a z) u := by
  rw [test_def, test_def]
  exact (wave_ibp (.lsmul ℝ ℝ) ha hs hz hu).symm

end

lemma Macro.test_wave_ev [Zoom]
    {a : Hy Coeff} {u : Hy (V 4 → E)} {z : Hy (V 4 → ℝ)}
    (ha : Macro a) (hz : TR 2 z) (hu : TR 2 u) :
    Ev (test z (wave a u) = test (wave a z) u) := by
  filter_upwards [ha.tr 1, ha.symm, hz, hu] with _ g s p q
  exact test_wave g s p q

/-! Kernels localized in space. -/

lemma norm_sum {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} [GRel R B]
    {ι : Type*} {s : Finset ι} {f : Hy (ι → E)} {A : Hy ℝ}
    (h : ∀ i ∈ s, R ‖f i‖ A) : R ‖∑ i ∈ s, f i‖ A :=
  have hg : EvValid (ofNorm (E:=E)) := .of_forall ofNorm_valid
  gbound_ofNorm_iff.mp (hg.sum fun i hi => gbound_ofNorm_iff.mpr (h i hi))

local notation "Fld(" E ")" => Hy (V 4 → E)

def Growth (B : Budget) (k : Hy ℝ) (d : ℕ) (u : Fld(E)) (A : Hy ℝ) : Prop :=
  ∀ y : Hy (V 4), ‖u y‖ ≲[B] (1+k*‖y‖)^d * A

structure LocalK (k : Hy ℝ) (K : Fld(ℝ)) : Prop where
  cont : Ev (Continuous K)
  bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Budget} {d : ℕ} {u : Fld(E)} {A : Hy ℝ}
    : TR 0 u → Growth B k d u A → Growth B k d (avg K u) A

structure Anti (k : Hy ℝ) (u : Fld(F)) (K : Hy (Fin 4 → V 4 → ℝ)) : Prop where
  loc (i : Fin 4) : LocalK k (K i)
  prim : Ev (k • u = ∑ i, pd i (avg (K i) u))
  reg : Ev (∀ i, Reg 1 (avg (K i) u))

namespace Anti

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

private lemma identity (L : E →L[ℝ] F →L[ℝ] G)
    {k : ℝ} {c : V 4 → E} {u : V 4 → F} {K : Fin 4 → V 4 → ℝ}
    (hp : k • u = ∑ i, pd i (avg (K i) u))
    (hr : ∀ i, Reg 1 (avg (K i) u)) (hk : ∀ i, Continuous (K i))
    (hc : Reg 1 c) (hu : Continuous u) (y : V 4) :
    k • cor L c u y = - ∑ i, avg (K i) (cor L (pd i c) u) y := by
  rw [← cor_smul, hp, cor_sum L hc.c (fun i _ => (hr i).cpd i), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [cor_pd L hc (hr i), cor_avg L (hk i) (hc.cpd i) hu]

variable {k : Hy ℝ} {u : Fld(F)} {K : Hy (Fin 4 → V 4 → ℝ)}
  {B : Budget} {d : ℕ} {L : Hy (E →L[ℝ] F →L[ℝ] G)}

lemma decay (g : Anti k u K) (hk : Ev (1 ≤ k)) (hu : TR 0 u)
    {A : Hy ℝ} {n : ℕ} {c : Fld(E)} (hc : TR n c)
    (h : ∀ l : List (Fin 4), l.length = n → Growth B k d (cor L (pds l c) u) A) :
    Growth B k d (cor L c u) (A / k^n) := by
  induction n generalizing c with
  | zero => simpa only [pow_zero, div_one] using! h [] rfl
  | succ n ih =>
    have grad (i) : TR n (pd i c) := hc.pd i (by simp)
    have hi (i) : Growth B k d (avg (K i) (cor L (pd i c) u)) (A / k^n) :=
      (g.loc i).bound (((grad i).c.and hu).mono fun t => reg_cor _ t.1 t.2)
        (ih (grad i) (fun l hl => by
          simpa only [pds_append] using! h (l ++ [i]) (by simp [hl])))
    have cv : Ev (∀ i, Continuous (K i)) := eventually_all.mpr fun i => (g.loc i).cont
    intro y
    have e : Ev (‖k‖ * ‖cor L c u y‖ = ‖∑ i, avg (K i) (cor L (pd i c) u) y‖) := by
      filter_upwards [g.prim, g.reg, cv, hc, hu] with _ p r q cr ur
      rw [← norm_smul, identity L p r q (cr.mono (by exact_mod_cast Nat.succ_pos n)) ur.c, norm_neg]
    have b := norm_sum (s:=Finset.univ) (fun i _ => hi i y)
    simp only [pow_succ]
    ugrow [e, b, hk]

lemma offdiag (g : Anti k u K) (hk : Ev (1 ≤ k)) (hu : TR 0 u)
    {A : Hy ℝ} {n : ℕ} {c : Fld(E)} (hc : TR n c)
    (h : ∀ l : List (Fin 4), l.length = n → Growth B k d (cor L (pds l c) u) A) :
    k^n * ‖∫ x, L (c x) (u x) ∂tvol‖ ≲[B] A := by
  have b := g.decay hk hu hc h 0
  simp only [norm_zero, mul_zero, add_zero, one_pow, one_mul, cor] at b
  ugrow [hk, b]

end Anti

/-! Convert shift commutators into multiplier commutators. -/

lemma avg_sub {K : V 4 → ℝ} {u v : V 4 → E} (hk : Continuous K)
    (hu : Continuous u) (hv : Continuous v) (y : V 4) :
    avg K (u-v) y = avg K u y - avg K v y := by
  simp only [avg_apply, Pi.sub_apply, smul_sub]
  exact integral_sub (tor_int (hk.smul (hu.comp (continuous_id'.add continuous_const))))
    (tor_int (hk.smul (hv.comp (continuous_id'.add continuous_const))))

lemma test_avg [CompleteSpace E] {K z : V 4 → ℝ} {u : V 4 → E}
    (hk : Continuous K) (hz : Continuous z) (hu : Continuous u) :
    test z (avg K u) = avg K (avg z u) 0 := by
  have h : avg z (avg K u) = avg K (avg z u) := cor_avg _ hk hz hu
  rw [← h, avg_test, sh_zero]

namespace LocalK

section

variable [FiniteDimensional ℝ E] {a : Coeff} {z K : V 4 → ℝ} {u : V 4 → E}
  (ha : Reg 1 a) (hs : ∀ x, (a x).IsSymm) (hz : Reg 2 z) (hu : Reg 2 u)
include ha hs hz hu

private lemma dual (hk : Continuous K) (hg : Reg 2 (avg K u)) :
    test z (avg K (wave a u) - wave a (avg K u)) =
      avg K (avg z (wave a u) - avg (wave a z) u) 0 := by
  have vu := ha.wave (n:=0) hu
  have vz := ha.wave (n:=0) hz
  rw [test_sub hz.c (reg_avg hk vu).c (ha.wave (n:=0) hg).c, test_wave ha hs hz hg,
      test_avg hk hz.c vu.c, test_avg hk vz.c hu.c,
      avg_sub hk (reg_avg hz.c vu).c (reg_avg vz.c hu.base).c]

omit [FiniteDimensional ℝ E] in
private lemma dual_shift (y : V 4) :
    test z (sh y (wave a u) - wave a (sh y u)) =
      (avg z (wave a u) - avg (wave a z) u) y := by
  have g := hu.shift y
  rw [test_sub hz.c ((ha.wave (n:=0) hu).shift y).c (ha.wave (n:=0) g).c,
      test_wave ha hs hz g, Pi.sub_apply, avg_test, avg_test]

end

variable [Zoom] [FiniteDimensional ℝ E]
  {a : Hy Coeff} {u : Fld(E)} {k D : Hy ℝ} {K : Fld(ℝ)}

lemma comm (g : LocalK k K) (ha : Macro a) (hu : TR 2 u)
    (hr : TR 4 (avg K u)) (hq : TR 2 (avg K (wave a u)))
    (h : ∀ y : Hy (V 4), sh y (wave a u) - wave a (sh y u)
      ≲g[subp, L2 tvol] (1+k*‖y‖) * D) :
    avg K (wave a u) - wave a (avg K u) ≲g[subp, L2 tvol] D := by
  have r : TR 2 (wave a (avg K u)) :=
    ((ha.tr 3).and hr).mono fun p => Reg.wave p.1 p.2
  apply l2_test_reg (hq.sub r)
  intro z hz b
  have tr : TR 0 (avg z (wave a u) - avg (wave a z) u) := by
    filter_upwards [hz, ha.tr_wave hu, ha.tr_wave hz, hu] with _ za wu wz ua
    exact (reg_avg za.c wu).sub (reg_avg wz.c ua.base)
  have growth : Growth subp k 1 (avg z (wave a u) - avg (wave a z) u) D := by
    intro y
    have p := test_bound b (h y)
    simp only [one_mul] at p
    simp only [pow_one]
    refine Budget.Bound.trans ?_ p
    apply Budget.Bound.of_le (.of_forall (norm_nonneg _))
    filter_upwards [ha.tr 1, ha.symm, hz, hu] with _ va vs vz vu
    rw [dual_shift va vs vz vu]
  have bd := g.bound tr growth 0
  simp only [norm_zero, mul_zero, add_zero, one_pow, one_mul] at bd
  refine Budget.Bound.trans ?_ bd
  apply Budget.Bound.of_le (.of_forall (norm_nonneg _))
  filter_upwards [ha.tr 1, ha.symm, hz, hu, g.cont, hr] with _ p s q v c f
  rw [dual p s q v c (f.mono (by decide))]

end LocalK

/-! Cost of local cutoff in any gauge closed under multiplication by macro
coefficients. -/

def Agree (a b : Hy Coeff) (c : Fld(ℝ)) :=
  Ev (∀ x, c x ≠ 0 → a x = b x)

lemma Agree.symm {a b : Hy Coeff} {c : Fld(ℝ)} (h : Agree a b c) :
    Agree b a c := Ev.mono h fun g x y => (g x y).symm

lemma Agree.refl {a : Hy Coeff} {c : Fld(ℝ)} : Agree a a c :=
  Ev.of_forall (fun _ _ => rfl)

section

variable [Zoom]
  {a b : Hy Coeff} {u : Fld(E)} {c : Fld(ℝ)} {D : Hy ℝ}

lemma cut_wave {G : Hy (Gauge (V 4 → E))}
    (og : EvValid G)
    (op : ∀ ⦃z : Fld(ℝ)⦄ ⦃v : Fld(E)⦄, MacField z → v ≲g[subp, G] D → z • v ≲g[subp, G] D)
    (ha : MacField a) (hc : MacField c) (hab : Agree a b c)
    (hu : TR 2 u) (h : u ≲g[subp, G] D) (hd : ∀ i, pd i u ≲g[subp, G] D)
    (hw : c • wave b u ≲g[subp, G] D) :
    wave a (c • u) ≲g[subp, G] D := by
  suffices g : _ by
    apply GBound.congr g
    filter_upwards [hc.cd 2, hu.d, hab] with _ p q r
    exact (wave_mul_local p q r).symm
  exact og.sub (og.add hw (op (ha.wave hc) h)) (og.sum fun i _ => og.sum fun j _ =>
    op (ha.map_clm _) (og.add (op (hc.pd j) (hd i)) (op (hc.pd i) (hd j))))

lemma MacField.mul_l2 (hc : MacField c) (h : u ≲g[subp, L2 tvol] D) :
    c • u ≲g[subp, L2 tvol] D := by
  apply h.ldom; intro x
  simp only [Pi.smul_apply', norm_smul]
  ugrow [hc.val x]

end

/-- L² cost of two derivatives (for high-band input). -/
structure Osc [Zoom] (k : Hy ℝ) (u : Fld(E)) (D : Hy ℝ) : Prop where
  one : Ev (1 ≤ k)
  reg : TR 2 u
  size : u ≲g[subp, L2 tvol] D
  oneD (i : Fin 4) : pd i u ≲g[subp, L2 tvol] k * D
  twoD (i j : Fin 4) : pd i (pd j u) ≲g[subp, L2 tvol] k^2 * D

namespace Osc

variable [Zoom]
  {a b : Hy Coeff} {u : Fld(E)} {c : Fld(ℝ)} {k D : Hy ℝ}

lemma dirs (h : Osc k u D) (t : WTerm) :
    pds t.dirs u ≲g[subp, L2 tvol] k^2 * D := by
  unfold WTerm.dirs
  split
  · exact h.twoD _ _
  · exact (h.oneD _).trans (by ugrow [h.one])

lemma rough (h : Osc k u D) (ha : MacField a) :
    wave a u ≲g[subp, L2 tvol] k^2 * D := by
  simp only [wave_terms]
  exact L_ev.sum fun t _ => (ha.coef t).mul_l2 (h.dirs t)

lemma cut (h : Osc k u D) (ha : MacField a) (hc : MacField c) (hab : Agree a b c)
    {A : Hy ℝ} (price : k*D ≲[subp] A) (cost : wave b u ≲g[subp, L2 tvol] A) :
    wave a (c • u) ≲g[subp, L2 tvol] A :=
  cut_wave L_ev (fun _ _ => MacField.mul_l2) ha hc hab h.reg
    (h.size.trans (by ugrow [h.one, price]))
    (fun i => (h.oneD i).trans price)
    (hc.mul_l2 cost)

end Osc

/-! Shift invariance. -/

lemma shift_comm_eq {a : Coeff} {u : V 4 → E} (y : V 4) :
    sh y (wave a u) - wave a (sh y u) =
    ∑ t : WTerm, (sh y (t.coef a) - t.coef a) • sh y (pds t.dirs u) := by
  funext x
  simp only [wave_terms, pds_sh]
  simp only [Pi.sub_apply, sh, Finset.sum_apply, Pi.smul_apply', sub_smul, Finset.sum_sub_distrib]

lemma shift_l2 {u : V 4 → E} (hu : Reg 0 u) (y : V 4)
    {r} (h : L2 tvol u r) : L2 tvol (sh y u) r := by
  have hp : TPer (fun x => ‖u x‖ ^ 2) := fun x m =>
    congrArg (fun z : E => ‖z‖ ^ 2) (hu.p x m)
  exact ⟨h.1, _, tor_int ((hu.shift y).c.norm.pow 2), .of_forall (fun _ => le_rfl),
    (hp.integral_comp_add y).le.trans h.lintegral_sq⟩

lemma l2_shift {R : Hy ℝ → Hy ℝ → Prop} {u : Fld(E)} {D : Hy ℝ}
    (hu : TR 0 u) (h : GBound R (L2 tvol) u D) (y : Hy (V 4)) :
    GBound R (L2 tvol) (sh y u) D :=
  h.map (hu.mono fun g _ => shift_l2 g y)

namespace Osc

variable [Zoom]
  {a : Hy Coeff} {u : Fld(E)} {k l D : Hy ℝ}

lemma comm_shift (h : Osc k u D) (ha : MacField a) (y : Hy (V 4)) :
    sh y (wave a u) - wave a (sh y u)
      ≲g[subp, L2 tvol] ‖y‖ * (k^2 * D) := by
  simp only [shift_comm_eq]
  apply L_ev.sum; intro t _
  have tr : TR 0 (pds t.dirs u) := h.reg.mono fun g => t.dirs_reg g
  apply (l2_shift tr (h.dirs t) y).lscale
  intro x
  simp only [Pi.smul_apply', norm_smul, Pi.sub_apply, sh]
  exact ((ha.coef t).lip x y).mul (.refl _)

lemma wave_shift (h : Osc k u D) (ha : MacField a)
    {A : Hy ℝ} (price : k*D ≲[subp] A) (cost : wave a u ≲g[subp, L2 tvol] A)
    (y : Hy (V 4)) :
    wave a (sh y u) ≲g[subp, L2 tvol] (1+k*‖y‖) * A := by
  have b := l2_shift (ha.tr_wave h.reg) cost y
  refine (L_ev.sub (b.trans ?_) ((h.comm_shift ha y).trans ?_)).congr
    (.of_forall (sub_sub_cancel _ _))
  · ugrow [h.one]
  · ugrow [h.one, price]

lemma comm_avg [FiniteDimensional ℝ E] (h : Osc k u D) (ha : Macro a)
    (hl : Ev (1 ≤ l)) (price : k ≲[subp] l)
    {K : Fld(ℝ)} (g : LocalK l K)
    (hr : TR 4 (avg K u)) (hq : TR 2 (avg K (wave a u))) :
    avg K (wave a u) - wave a (avg K u) ≲g[subp, L2 tvol] k * D :=
  g.comm ha h.reg hr hq fun y => (h.comm_shift ha.toMacField y).trans
    (by ugrow [price, h.one, hl])

end Osc

/-! Integer dilation of the torus. We need both the dilation and its
adjoint (periodization of an inverse dilation). -/

def Up {A : Type} (n : ℕ) (u : V 4 → A) (x : V 4) := u ((n:ℝ) • x)

lemma grid_nsmul (n : ℕ) (j : Λ 4) : grid (n • j) = (n:ℝ) • grid j := by
  ext i
  simp [grid_apply, nsmul_eq_mul]

section

variable (n : ℕ) {a : Coeff} {u : V 4 → E}

lemma per_Up {A : Type} {u : V 4 → A} (hu : TPer u) : TPer (Up n u) := by
  intro x k
  rw [Up, smul_add, ← grid_nsmul]
  exact hu _ _

lemma Reg.up {m : ℕ∞ω} (hu : Reg m u) : Reg m (Up n u) :=
  ⟨per_Up n hu.p, hu.d.comp (contDiff_id.const_smul _)⟩

lemma pd_Up (hu : Reg 1 u) (i : Fin 4) :
    pd i (Up n u) = (n:ℝ) • Up n (pd i u) := by
  funext x
  change pd i (u ∘ ((n:ℝ) • id)) x = _
  rw [pd_comp (hu.d.differentiable (by decide) _) (differentiableAt_id.const_smul _),
      pd_const_smul, pd_id, map_smul]
  rfl

lemma wave_Up (ha : Reg 1 a) (hu : Reg 2 u) :
    wave (Up n a) (Up n u) = (n:ℝ)^2 • Up n (wave a u) := by
  funext x
  change wave (Up n a) (Up n u) x = (n:ℝ)^2 • wave a u ((n:ℝ) • x)
  rw [wave_def, wave_def, smul_neg]
  simp only [Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [pd_Up n ha, pd_Up n hu.one, pd_const_smul, pd_Up n (hu.pd j le_rfl)]
  simp only [Up, Pi.smul_apply, Matrix.smul_apply]
  module

variable [NeZero n]

lemma Up_injective {A : Type} : Function.Injective (Up (A:=A) n) := by
  intro u v e
  funext x
  simpa only [Up, smul_inv_smul₀ (NeZero.ne (n:ℝ))] using congrFun e ((n:ℝ)⁻¹ • x)

lemma integral_Up [CompleteSpace E] (hu : Reg 0 u) :
    (∫ x, Up n u x ∂tvol) = ∫ x, u x ∂tvol := by
  have f (x) : (∫ y, u (x + (n:ℝ) • y) ∂tvol) = ∫ y, Up n u y ∂tvol := by
    simpa only [Up, smul_add, smul_inv_smul₀ (NeZero.ne (n:ℝ)), add_comm x]
      using (hu.up n).p.integral_comp_add ((n:ℝ)⁻¹ • x)
  have e := tor_swap (f:=fun x y => u (x + (n:ℝ) • y))
    (hu.c.comp (continuous_fst.add (continuous_snd.const_smul (n:ℝ))))
  simp only [f, hu.p.integral_comp_add] at e
  rw [integral_const, integral_const, probReal_univ, one_smul, one_smul] at e
  exact e

end

abbrev Cells (n : ℕ) := Fin 4 → ZMod n

def cellGrid {n : ℕ} (s : Cells n) : Λ 4 :=
  fun i => (ZMod.intCast_surjective (s i)).choose

def shiftCell {n : ℕ} (s : Cells n) : V 4 :=
  (n:ℝ)⁻¹ • grid (cellGrid s)

section

variable (n : ℕ) [NeZero n]

lemma sh_Up_cell {A : Type} {u : V 4 → A} (hu : TPer u) (s : Cells n) :
    sh (shiftCell s) (Up n u) = Up n u := by
  funext x
  rw [sh, Up, shiftCell, smul_add, smul_inv_smul₀ (NeZero.ne (n:ℝ))]
  exact hu _ _

def cellMass : ℝ := (Fintype.card (Cells n) : ℝ)⁻¹

def Down (u : V 4 → E) (x : V 4) :=
  cellMass n • ∑ s : Cells n, u ((n:ℝ)⁻¹ • (x + grid (cellGrid s)))

variable {u : V 4 → E}

lemma per_Down (hu : TPer u) : TPer (Down n u) := by
  intro x j
  rw [Down, Down]
  congr 1
  let k : Cells n := fun i => j i
  let e := Equiv.addLeft k
  let f (s : Cells n) := u ((n:ℝ)⁻¹ • (x + grid (cellGrid s)))
  change _ = ∑ s, f s
  rw [← Equiv.sum_comp e f]
  apply Finset.sum_congr rfl; intro s _
  have cast (a : Cells n) (i) : (cellGrid a i : ZMod n) = a i :=
    (ZMod.intCast_surjective (a i)).choose_spec
  have h (i : Fin 4) : (n : ℤ) ∣ j i + cellGrid s i - cellGrid (e s) i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_add, cast, cast]
    exact sub_self _
  choose m g using h
  have l : j + cellGrid s = cellGrid (e s) + n • m := by
    funext i
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    exact sub_eq_iff_eq_add'.mp (g i)
  rw [add_assoc, ← grid_add, l, grid_add, ← add_assoc, smul_add,
      grid_nsmul, inv_smul_smul₀ (NeZero.ne (n:ℝ))]
  exact hu _ _

lemma Reg.down {m : ℕ∞ω} (hu : Reg m u) : Reg m (Down n u) :=
  ⟨per_Down n hu.p, (ContDiff.sum fun _ _ =>
    hu.d.comp ((contDiff_id.add contDiff_const).const_smul (n:ℝ)⁻¹)).const_smul _⟩

lemma Up_Down (u : V 4 → E) :
    Up n (Down n u) = cellMass n • ∑ s : Cells n, sh (shiftCell s) u := by
  funext x
  rw [Up, Down, Pi.smul_apply, Finset.sum_apply]
  simp only [sh, shiftCell, smul_add, inv_smul_smul₀ (NeZero.ne (n:ℝ))]

lemma integral_Down [CompleteSpace E] (hu : Reg 0 u) :
    (∫ x, Down n u x ∂tvol) = ∫ x, u x ∂tvol := by
  rw [← integral_Up n (hu.down n), Up_Down]
  simp only [Pi.smul_apply, Finset.sum_apply, integral_smul]
  rw [integral_finsetSum _ (fun _ _ => tor_int (hu.shift _).c)]
  simp only [sh, hu.p.integral_comp_add, Finset.sum_const, Finset.card_univ, cellMass]
  rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀]
  positivity

lemma pair_Down [CompleteSpace G] (L : E →L[ℝ] F →L[ℝ] G) {v : V 4 → F}
    (hu : Reg 0 u) (hv : Reg 0 v) :
    (∫ x, L (u x) (Down n v x) ∂tvol) = ∫ x, L (Up n u x) (v x) ∂tvol := by
  refine Eq.trans ?_ (integral_Down n ((hu.up n).bil hv L))
  congr 1; funext x
  simp only [Down, Up, smul_inv_smul₀ (NeZero.ne (n:ℝ)), hu.p.add_grid, map_sum, map_smul]

lemma test_Down [CompleteSpace E] {z : V 4 → ℝ} (hz : Reg 0 z) (hu : Reg 0 u) :
    test z (Down n u) = test (Up n z) u := by
  rw [test_def, test_def]
  exact pair_Down n (.lsmul ℝ ℝ) hz hu

lemma test_Up [CompleteSpace E] {z : V 4 → ℝ} (hz : Reg 0 z) (hu : Reg 0 u) :
    test z (Up n u) = test (Down n z) u := by
  rw [test_def, test_def]
  exact (pair_Down n (ContinuousLinearMap.lsmul ℝ ℝ).flip hu hz).symm

end

lemma wave_sum {a : Coeff} {ι : Type*} {u : ι → V 4 → E} {s : Finset ι}
    (hu : ∀ i ∈ s, Reg 2 (u i)) :
    wave a (∑ i ∈ s, u i) = ∑ i ∈ s, wave a (u i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, wave_zero, Finset.sum_empty]
  | @insert i s h ih =>
    have g j hj := hu j (Finset.mem_insert_of_mem (s:=s) hj)
    rw [Finset.sum_insert h, Finset.sum_insert h,
        wave_add (hu _ (Finset.mem_insert_self ..)).d (Reg.sum g).d, ih g]

lemma wave_Down (n : ℕ) [NeZero n] {a : Coeff} {u : V 4 → E}
    (ha : Reg 1 a) (hu : Reg 2 u) :
    wave a (Down n u) = ((n:ℝ)^2)⁻¹ • Down n (wave (Up n a) u) := by
  rw [eq_inv_smul_iff₀ (pow_ne_zero 2 (NeZero.ne (n:ℝ)))]
  apply Up_injective n
  change (n:ℝ)^2 • Up n (wave a (Down n u)) = _
  rw [← wave_Up n ha (hu.down n), Up_Down, Up_Down, wave_smul,
      wave_sum (fun _ _ => hu.shift _)]
  congr 1
  apply Finset.sum_congr rfl; intro s _
  rw [← wave_sh, sh_Up_cell n ha.p]

lemma Up_l2 (n : ℕ) [NeZero n] {u : V 4 → E} (hu : Reg 0 u)
    {r} (h : L2 tvol u r) : L2 tvol (Up n u) r := by
  have hp : Reg 0 (fun x => ‖u x‖ ^ 2) :=
    Reg.mk0 (fun x m => congrArg (fun z : E => ‖z‖ ^ 2) (hu.p x m)) (hu.c.norm.pow _)
  exact ⟨h.1, _, tor_int ((hu.up n).c.norm.pow 2), .of_forall (fun _ => le_rfl),
    (integral_Up n hp).le.trans h.lintegral_sq⟩

section

variable (n : ℕ) {m : ℕ∞ω} {u : Fld(E)}

lemma TR.up (hu : TR m u) : TR m (Up n u) :=
  hu.mono fun g => g.up n

lemma MacField.up [Zoom] (hu : MacField u) : MacField (Up n u) := by
  refine ⟨((hu.tr 0).up n).p, fun x => (hu.jet _).comp_centered (f:=fun y => (n:ℝ) • y) ?_⟩
  have g : AllJetAt subp 1 (fun y : V 4 => y) (-x + x) :=
    .id (by simp only [neg_add_cancel]; exact .const _)
  have d := (AllJetAt.const (c:=fun [UIdx] => (n:ℝ)) (.const _)).smul (g.comp_add_left (-x))
  simpa only [mul_one, smul_sub, neg_add_eq_sub] using d

lemma Macro.up [Zoom] {a : Hy Coeff} (ha : Macro a) : Macro (Up n a) :=
  ⟨ha.toMacField.up n, ha.symm.mono fun g _ => g _⟩

variable [NeZero n]

lemma TR.down (hu : TR m u) : TR m (Down n u) :=
  hu.mono fun g => g.down n

lemma l2_up {R : Hy ℝ → Hy ℝ → Prop} {D : Hy ℝ}
    (hu : TR 0 u) (h : GBound R (L2 tvol) u D) :
    GBound R (L2 tvol) (Up n u) D :=
  h.map (hu.mono fun g _ => Up_l2 n g)

lemma l2_down [FiniteDimensional ℝ E] {B : Budget} {D : Hy ℝ}
    (hu : TR 0 u) (h : u ≲g[B, L2 tvol] D) :
    Down n u ≲g[B, L2 tvol] D := by
  apply l2_test_reg (hu.down n)
  intro z hz b
  have t := test_bound (l2_up n hz b) h
  simp only [one_mul] at t
  have e : Ev (‖test z (Down n u)‖ = ‖test (Up n z) u‖) := by
    filter_upwards [hz, hu] with _ g p
    rw [test_Down n g p]
  ugrow [e, t]

end

/-! Behavior of spectral support. -/

section

variable {u : V 4 → E} (L : E →L[ℝ] ℝ)

def complexRay := Complex.ofRealCLM.comp L

lemma ray_eq (u : V 4 → E) :
    rayAnalyze L u = analyze (complexRay L ∘ u) := rfl

lemma ray_sh (hu : Reg 0 u) (y : V 4) (j : Λ 4) :
    rayAnalyze L (sh y u) j = osc j y * rayAnalyze L u j :=
  have g := hu.clm (complexRay L)
  g.p.analyze_comp_add (tor_int g.c) y j

lemma ray_pd (hu : Reg 1 u) (i : Fin 4) :
    rayAnalyze L (pd i u) = diffOp i (rayAnalyze L u) := by
  have g := hu.clm (complexRay L)
  rw [ray_eq, ray_eq, ← analyze_pd g.p g.d]
  congr 1; funext x
  exact (pd_clm_comp (complexRay L) (hu.d.differentiable (by decide) x)).symm

variable {C k : ℝ}

lemma Band.shift (hu : Band C k u) (y : V 4) : Band C k (sh y u) := by
  have g := hu.reg.shift y
  refine ⟨g.p, g.d, fun L j h => hu.band L ?_⟩
  intro z
  exact h (by rw [ray_sh L hu.reg.base, z, mul_zero])

lemma Band.pd (hu : Band C k u) (i : Fin 4) : Band C k (pd i u) := by
  have g := hu.reg.pd (m:=∞) i le_rfl
  refine ⟨g.p, g.d, fun L j h => hu.band L ?_⟩
  intro z
  exact h (by rw [ray_pd L (hu.reg.mono (by decide)), diffOp_apply, z, mul_zero])

lemma Band.pds (hu : Band C k u) (l : List (Fin 4)) : Band C k (pds l u) := by
  induction l with
  | nil => exact hu
  | cons i _ ih => exact ih.pd i

end

section

variable (n : ℕ)

lemma freq_nsmul (j : Λ 4) : freq (n • j) = (n:ℝ) • freq j := by
  rw [freq_grid, grid_nsmul, smul_comm, ← freq_grid]

lemma Up_osc (j : Λ 4) : Up n (osc j) = osc (n • j) := by
  funext x
  rw [Up, osc, osc, freq_nsmul, smul_dotProduct, dotProduct_smul]

lemma reg_osc {m : ℕ∞ω} (j : Λ 4) : Reg m (osc j) := ⟨tper_osc _, contDiff_osc _⟩

variable [NeZero n] {f : V 4 → ℂ}

lemma analyze_Up (hf : Reg 0 f) (j : Λ 4) :
    analyze (Up n f) (n • j) = analyze f j := by
  rw [analyze_eq (tor_int (hf.up n).c), analyze_eq (tor_int hf.c), ← smul_neg,
      ← Up_osc]
  exact integral_Up n ((reg_osc _).bil hf (.mul ℝ ℂ))

lemma analyze_Down (hf : Reg 0 f) (j : Λ 4) :
    analyze (Down n f) j = analyze f (n • j) := by
  rw [analyze_eq (tor_int (hf.down n).c), analyze_eq (tor_int hf.c), ← smul_neg,
      ← Up_osc]
  exact pair_Down n (.mul ℝ ℂ) (reg_osc _) hf

lemma Down_clm (L : E →L[ℝ] F) (u : V 4 → E) :
    Down n (L ∘ u) = L ∘ Down n u := by
  funext x
  simp only [Down, Function.comp_apply, map_smul, map_sum]

lemma analyze_Up_support (hf : Reg 0 f) {j : Λ 4} (h : analyze (Up n f) j ≠ 0) :
    ∃ i, n • i = j := by
  have nn := NeZero.ne (n:ℝ)
  have g (k : Λ 4) : osc j ((n:ℝ)⁻¹ • grid k) = 1 := by
    let y := (n:ℝ)⁻¹ • grid k
    have e : (fun x => Up n f (x+y)) = Up n f := by
      funext x
      unfold y
      rw [Up, smul_add, smul_inv_smul₀ nn]
      exact hf.p _ _
    apply mul_right_cancel₀ h
    rw [one_mul, ← (hf.up n).p.analyze_comp_add (tor_int (hf.up n).c), e]
  have s (i : Fin 4) : ∃ m : ℤ, (n:ℤ) * m = j i := by
    have eg : grid (Pi.single i 1) = Pi.single i 1 := by
      ext t; simp [grid_apply, Pi.single_apply]
    have x := g (Pi.single i 1)
    rw [eg, osc, cis_eq_one_iff, dotProduct_smul, dotProduct_single, mul_one, freq_apply,
        smul_eq_mul] at x
    obtain ⟨m, hm⟩ := x
    have p := (inv_mul_eq_iff_eq_mul₀ nn).mp hm
    rw [mul_left_comm (n:ℝ)] at p
    exact ⟨m, by exact_mod_cast (mul_left_cancel₀ (by positivity) p).symm⟩
  choose a b using s
  refine ⟨a, ?_⟩
  funext i; rw [Pi.smul_apply, nsmul_eq_mul]; exact b i

private lemma freq_scale {C k : ℝ} {i j : Λ 4} {r : ℝ}
    (h : i ∈ freqSet C k) (e : freq j = r • freq i)
    (hr : 0 < r) (a : r ≤ n) (b : r⁻¹ ≤ n) : j ∈ freqSet (n*C) k := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  constructor
  · rw [mul_comm (n:ℝ), ← div_div, div_le_iff₀ (by positivity), mul_comm]
    have p := brk_smul_le hn ((abs_of_pos (inv_pos.mpr hr)).trans_le b) (freq j)
    rw [e, inv_smul_smul₀ hr.ne'] at p
    rw [e]; exact h.1.trans p
  · rw [e, mul_assoc]
    exact (brk_smul_le hn ((abs_of_pos hr).trans_le a) _).trans
      (mul_le_mul_of_nonneg_left h.2 (by positivity))

variable {u : V 4 → E} {C k : ℝ}

lemma Band.up (hu : Band C k u) : Band (n*C) k (Up n u) := by
  have g := hu.reg.up n
  refine ⟨g.p, g.d, fun L j h => ?_⟩
  have hr := hu.reg.base.clm (complexRay L)
  change analyze (Up n (complexRay L ∘ u)) j ≠ 0 at h
  obtain ⟨i, rfl⟩ := analyze_Up_support n hr h
  rw [analyze_Up n hr] at h
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  exact freq_scale n (hu.band L h) (freq_nsmul n i) (by positivity) le_rfl
    ((inv_le_one_of_one_le₀ hn).trans hn)

lemma Band.down (hu : Band C k u) : Band (n*C) k (Down n u) := by
  have g := hu.reg.down n
  refine ⟨g.p, g.d, fun L j h => ?_⟩
  change rayAnalyze L (Down n u) j ≠ 0 at h
  rw [ray_eq, ← Down_clm, analyze_Down n (hu.reg.base.clm _)] at h
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have e : freq j = (n:ℝ)⁻¹ • freq (n • j) := by
    rw [freq_nsmul, inv_smul_smul₀ (NeZero.ne (n:ℝ))]
  exact freq_scale n (hu.band L h) e (by positivity)
    ((inv_le_one_of_one_le₀ hn).trans hn) (by rw [inv_inv])

end

namespace AtomBd

variable [Zoom] (n : ℕ) [NeZero n]
  {a : Hy Coeff} {u : Fld(E)} {C : ℝ} {k m D : Hy ℝ}

lemma up (ha : MacField a) (hu : AtomBd a C k m u D) :
    AtomBd (Up n a) (n*C) k m (Up n u) D := by
  have tr := (TR.of_band hu.band).lower (m:=2) (by decide)
  refine ⟨hu.m1, hu.mle, hu.band.mono (fun g => g.up n), l2_up n tr.base hu.size, ?_⟩
  have b := l2_up n (ha.tr_wave tr) hu.waveSize
  refine ((L_ev.smul (.const ((n:ℝ)^2)) b).trans ?_).congr ?_
  · ugrow []
  · exact ((ha.tr 1).and tr).mono fun h => (wave_Up n h.1 h.2).symm

lemma down [FiniteDimensional ℝ E]
    (ha : MacField a) (hu : AtomBd (Up n a) C k m u D) :
    AtomBd a (n*C) k m (Down n u) D := by
  have tr := (TR.of_band hu.band).lower (m:=2) (by decide)
  refine ⟨hu.m1, hu.mle, hu.band.mono (fun g => g.down n), l2_down n tr.base hu.size, ?_⟩
  have b := l2_down n ((ha.up n).tr_wave tr) hu.waveSize
  refine ((L_ev.smul (.const (((n:ℝ)^2)⁻¹)) b).trans ?_).congr ?_
  · ugrow []
  · exact ((ha.tr 1).and tr).mono fun h => (wave_Down n h.1 h.2).symm

end AtomBd

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces
