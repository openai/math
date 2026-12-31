module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.GlassAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Cx
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds

/-!
# Velocity for the low frame

[EPacket.Symbol] Positive branch left symbols, step 1: velocity `V` for displacement,
as a Riccati graph on a large semiclassical disk. Applies to all three waves.

* `Rig.Geo.graded`: natural bounds on lower order differential coefficients.
* `Rule`: which wave. `rho = -i H` root, `sigma` shift, `den` inverse root gap.
  `a0`, `a1`: acceleration symbols; at zero semiclassical parameter
  `(rho - a1) * rho = a0`.
* `Scope.velocity`: Picard solution in this symbol class. `Node.ric`: Riccati.
* `Node.has_vel_prime`: through the linear term, in terms of `Wave.gen`.

We go between ordinary pointwise formulas (typically namespace `Glass`/`Rule`),
construction of actual symbols (`Scope`), algebra on pages at fixed data (`Node`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

public section
noncomputable section

open ER PS Pad
open scoped Matrix.Norms.Elementwise

@[expose] section
open scoped Est PD Pad.Q Price

variable {S : Scope} {P : Patch S} {m d : ℝ}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Graded coefficient bounds on jets

On boxes with poses. The full jet need not be bounded, but scale out `K^slot` per
weight, so the normalized jet is power close to its bottom piece at the center.
-/

def Glass.input (G : Glass) := G.fr.input G.g

def Scope.normal (S : Scope) [Cur] (G : Glass) (x : X 4) : Inp ℝ :=
  (G.input x).scale (S.K.val ^ (-S.slot))

namespace Rig.Geo
open scoped Dominance

variable {R : Rig P} {g : ℋ (ℝ → Glass)} (hg : R.Geo g)
include hg

theorem metric : R.Field 0 (fun t => (g t).g) := hg.film.fst.fst

theorem input (i : IdI) :
    R.Field (P.d * i.weight) (fun t x => (g t).input x i) := by
  cases i with
  | g i => simpa [IdI.weight] using! hg.metric.eval i
  | p k i => simpa [IdI.weight] using! (hg.metric.pd k).eval i
  | q k l i => simpa [IdI.weight, mul_two] using! ((hg.metric.pd l).pd k).eval i
  | data i =>
    cases i with
    | a i =>
      exact (hg.film.snd.fst.eval i).mono
        (by simp only [IdI.weight, IdD.weight]; price [P.nonneg])
    | da k i =>
      exact ((hg.film.snd.fst.pd k).eval i).mono
        (by simp only [IdI.weight, IdD.weight]; price [P.nonneg])
    | lam =>
      exact hg.film.snd.snd.fst.mono
        (by simp only [IdI.weight, IdD.weight]; price [P.nonneg])
    | f i =>
      exact (hg.film.snd.snd.snd.eval i).mono
        (by simp only [IdI.weight, IdD.weight]; price [P.nonneg])

theorem normal_i (i : IdI) :
    R.Field ((P.d - S.slot) * i.weight) (fun t x => S.normal (g t) x i) := by
  have hc : S.K.Bd (-S.slot * i.weight) ((S.K.val ^ (-S.slot)) ^ i.weight) := by dominance
  simpa only [sub_mul, neg_mul, neg_add_eq_sub] using! (hg.input i).scale hc

theorem normal : R.Field 0 (fun t => S.normal (g t)) := by
  have h : P.d - S.slot ≤ 0 := by unfold Scope.slot; price [P.pos, P.small]
  exact Field.pi fun i => (hg.normal_i i).mono
    (mul_nonpos_of_nonpos_of_nonneg h (by positivity))

omit hg in
def bottom (v : Ten ℝ) : Inp ℝ := Inp.mk v 0 0 0

omit hg in
theorem bottom_ca : Continuous bottom :=
  continuous_pi fun i => by
    cases i
    · exact continuous_apply _
    all_goals exact continuous_const

omit hg [NormedSpace ℝ E] in
theorem fine_little {K : Scale} {z : ℋ E} (hz : K.Bd d z) (hd : d < 0) :
    K.Fine 0 z := by unfold Scale.Fine; dominance

theorem smooth {f : Inp ℝ → E}
    (hf : ∀ j : Inp ℝ, Temporal (unpack j.g) → CAt ⊤ f j) :
    R.Field 0 (fun t x => f (S.normal (g t) x)) := by
  let a : ℋ (ℝ → X 4 → Inp ℝ) := fun t x => S.normal (g t) (x + (R.pose t).v)
  have ha : P.mat.Line 0 a := hg.normal.line
  let y : ℋ (Inp ℝ) := bottom ((g 0).g (P.z.1 + (R.pose 0).v))
  obtain ⟨s, hc, hs⟩ := (hg.arc.fits 0 (by dominance)).valid
  have hc' : Cv y (bottom s.1.1) := bottom_ca.continuousAt.tendsto.comp hc.fst_nhds.fst_nhds
  have hfc := hf (bottom s.1.1) hs.metric
  obtain ⟨δ, hδ, hcl⟩ := hg.arc.close
  let e := max (-δ) (-0.005 * S.r)
  have hnear (t : ℋ ℝ) (ht : S.K.Bd 0 t) (x : ℋ (X 4)) (hx : P.mat.cell x) :
      S.K.Bd e (a t x - y) := by
    refine .pi fun i => ?_
    have hh (hw : 1 ≤ i.weight) : S.K.Bd e (a t x i) :=
      (((hg.normal_i i).line.ok t ht).cost _ hx).mono (calc
        _ ≤ (P.d - S.slot) * 1 := mul_le_mul_of_nonpos_left (by exact_mod_cast hw)
          (by unfold Scope.slot; price [P.pos, P.small])
        _ ≤ _ := by dsimp [e, Scope.slot]; price [P.pos, P.small])
    cases i with
    | g i =>
      have hx := ((hg.arc.fits t ht).spread hx).mono (show _ ≤ e by dsimp [e]; price [P.pos])
      have hu := hx.add ((hcl t ht).mono (le_max_left ..))
      simp only [sub_add_sub_cancel] at hu
      simpa only [Pi.sub_apply, a, Scope.normal, Inp.scale, IdI.weight, pow_zero, one_mul]
        using! hu.fst.coord i
    | p _ _ => exact (hh le_rfl).sub .zero
    | q _ _ _ => exact (hh (by exact Nat.le_succ _)).sub .zero
    | data i =>
      exact (hh (by cases i <;> simp [IdI.weight, IdD.weight])).sub .zero
  have he : e < 0 := by dsimp [e]; price [P.pos]
  constructor
  · intro t ht x hx
    exact Patch.asym_cv (ha.ok t ht x hx)
      (hc'.perturb_bd (hnear t ht x hx) he) hfc
  · intro x hx
    exact Patch.plot_cv (ha.plot x hx) hc'
      (fun t ht => fine_little (hnear t ht x hx) he) hfc

/-- Bounds on any smooth coefficient homogeneous jointly in the graded inputs. -/
theorem graded {f : Inp ℝ → E} (k : ℕ)
    (hf : ∀ j : Inp ℝ, Temporal (unpack j.g) → CAt ⊤ f j)
    (hs : ∀ (s : ℝ) (j : Inp ℝ), f (j.scale s) = (s ^ k) • f j) :
    R.Field (S.slot * k) (fun t x => f ((g t).input x)) := by
  have hc : S.K.Bd (S.slot * k) ((S.K.val ^ S.slot) ^ k) := by dominance
  have hl := (hg.smooth hf).scale hc
  rw [add_zero] at hl
  refine hl.line.congr ?_
  intro t _ x _
  evt []
  rw [Scope.normal, hs, smul_smul, ← mul_pow, ← Real.rpow_add S.K.pos, add_neg_cancel,
      Real.rpow_zero, one_pow, one_smul]

end Rig.Geo

/-- The reduced E, constraint, and gauge wave operators, treated in parallel. -/
structure Rule (ι : Type) [Fintype ι] where
  coeff : Inp ℝ → Wave.Coeff ι
  p (j) : (coeff j).p = wp j.g
  scale (j s) : coeff (j.scale s) = rescale s (coeff j)
  smooth {j : Inp ℝ} : Temporal (unpack j.g) → CAt ⊤ coeff j

namespace Rule

def e : Rule IdS := ⟨Inp.eCoeff, fun _ => rfl, Inp.eCoeff_scale, Inp.eCoeff_cAt⟩
def c : Rule (Fin 4) := ⟨Inp.cCoeff, fun _ => rfl, Inp.cCoeff_scale, Inp.cCoeff_cAt⟩
def x : Rule (Fin 4) := ⟨Inp.xCoeff, fun _ => rfl, Inp.xCoeff_scale, Inp.xCoeff_cAt⟩

def wave {ι : Type} [Fintype ι] (L : Rule ι) (G : Glass) : Wave.LinearEq ι :=
  fun y => L.coeff (G.input y)

end Rule

variable {ι κ : Type} [Fintype ι] [Fintype κ] {R : Rig P} {g : ℋ (ℝ → Glass)}

/-- Lower order coefficients (index `none` = multiplication part). -/
def Rule.b (L : Rule ι) (i : Option (Fin 4)) (G : Glass) (y : X 4) : Mx ι ι :=
  cx (Matrix.of ((L.wave G y).low i))

namespace Rig.Geo

theorem wp (hg : R.Geo g) (L : Rule ι) :
    R.Field 0 (fun t x => (L.wave (g t) x).p) := by
  simpa using! hg.graded (f := fun j => (L.coeff j).p) 0
    (fun _ hj => (L.smooth hj).fst)
    (fun s j => by rw [L.scale, pow_zero, one_smul]; rfl)

theorem wave (hg : R.Geo g) (L : Rule ι) :
    R.Field (0.024 * S.r) (fun t => L.wave (g t)) := by
  have ha : R.Field (0.024 * S.r) (fun t x => (L.wave (g t) x).low) := by
    apply Field.pi
    intro i
    let k := if i = none then 2 else 1
    have hc := hg.graded (f := fun j => (L.coeff j).low i) k
      (fun _ hj => CAt.clm ((L.smooth hj).snd) (.proj i))
      (fun s j => by
        rw [L.scale]
        cases i
        · rfl
        · rw [show k = 1 from rfl, pow_one]
          rfl)
    exact hc.mono (by dsimp [k]; split <;> cash P)
  exact ((hg.wp L).mono (by cash P)).prod ha

theorem b (hg : R.Geo g) (L : Rule ι) (i : Option (Fin 4)) :
    R.Field (0.024 * S.r) (fun t => L.b i (g t)) := by
  exact Field.clm ((hg.wave L).snd.eval i) cxL

end Rig.Geo

/-! ## Principal scalar symbols and acceleration -/

namespace Glass

def prin (G : Glass) (x : X 4) := wp (G.g x)
def beta (G : Glass) (z : Z4) := (G.prin z.1).d ⬝ᵥ z.2
def rho (G : Glass) (z : Z4) := -Complex.I * (G.ham z : ℂ)
def sigma (G : Glass) (z : Z4) := Complex.I * ↑(2 * G.beta z)
def den (G : Glass) (z : Z4) := (G.rho z + G.rho z - G.sigma z)⁻¹

def s (G : Glass) (z : Z4) := (G.prin z.1).ell.mv (G.cov z) 0

namespace Good

variable {G : Glass} {z : Z4} (h : G.Good z)
include h

theorem waveCov : Wave.cov (G.prin z.1) true z.2 = G.cov z := by
  unfold Wave.cov prin wp; erw [h.metric.root_wpOf]; rfl

theorem principal : (G.prin z.1).Good := h.metric.wpOf_good

theorem s_ne : s G z ≠ 0 := by
  rw [s, ← h.waveCov]
  refine h.principal.speed_ne true (fun he => ?_)
  simpa [n, he] using h.cone

omit h in
theorem s_eq : s G z = -G.ham z - G.beta z := by
  rw [s, Wave.WP.mv_zero]; rfl

omit h in
theorem gap :
    G.rho z + G.rho z - G.sigma z = 2 * Complex.I * (s G z : ℂ) := by
  rw [rho, sigma, s_eq]; push_cast; ring

theorem gap_ne : G.rho z + G.rho z - G.sigma z ≠ 0 := by
  rw [gap]
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by exact_mod_cast h.s_ne)

omit h in
theorem wp_quad (q : Wave.WP) (ξ : X 3) :
    q.quad ξ = (∑ i, ∑ j, q.c i j * ξ i * ξ j) + (q.d ⬝ᵥ ξ) ^ 2 := by
  simp only [Wave.WP.quad, Wave.WP.a, add_mul, Finset.sum_add_distrib, dotProduct,
    pow_two, Finset.sum_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem factor : (G.rho z - G.sigma z) * G.rho z =
    ↑(-(∑ i, ∑ j, (G.prin z.1).c i j * z.2 i * z.2 j)) := by
  have hz := h.principal.null true z.2
  rw [h.waveCov, Wave.WP.bil_ell, wp_quad] at hz
  change (-G.ham z - G.beta z) ^ 2 - ((∑ i, ∑ j, (G.prin z.1).c i j * z.2 i * z.2 j) +
    (G.beta z) ^ 2) = 0 at hz
  rw [rho, sigma]
  have hc := congrArg Complex.ofReal hz
  push_cast at hc ⊢
  linear_combination -hc + ((G.ham z : ℂ) + 2 * (G.beta z : ℂ)) * (G.ham z : ℂ) * Complex.I_sq

end Good

theorem beta_ofPoint : OfPoint 1 beta where
  raw := rfl
  reg {s} hs :=
    CAt.Rules.dot ((wp_cAt hs.metric).comp s contDiffAt_fst.fst).snd contDiffAt_snd
  dil _ _ := by simp [beta, dotProduct_smul]

theorem OfPoint.clm {f : Glass → Z4 → E} (h : OfPoint m f) (A : E →L[ℝ] F) :
    OfPoint m (fun G z => A (f G z)) where
  raw := congrArg A h.raw
  reg hs := (h.reg hs).clm _
  dil hs _ ht := by rw [h.dil hs ht, map_smul]

theorem rho_ofPoint : OfPoint 1 rho :=
  ham_ofPoint.clm (-Complex.I • Complex.ofRealCLM)

theorem sigma_ofPoint : OfPoint 1 sigma :=
  beta_ofPoint.clm (Complex.I • Complex.ofRealCLM.comp ((2 : ℝ) • .id ℝ ℝ))

theorem den_ofPoint : OfPoint (-1) den where
  raw := rfl
  reg hs := (((rho_ofPoint.reg hs).add (rho_ofPoint.reg hs)).sub (sigma_ofPoint.reg hs)).inv
    hs.gap_ne
  dil hs _ ht := by
    rw [den, rho_ofPoint.dil hs ht, sigma_ofPoint.dil hs ht, ← smul_add, ← smul_sub,
        Real.rpow_neg ht.le, den, Complex.real_smul, mul_inv, Complex.real_smul,
        Complex.ofReal_inv]

/-- Spatial derivative symbol. -/
def xi (i : Fin 3) (z : Z4) := Complex.I * (z.2 i : ℂ)

theorem xi_ofPoint (i : Fin 3) : OfPoint 1 (fun _ => xi i) := by
  have h : OfPoint 1 (fun _ z => z.2) :=
    ⟨rfl, fun _ => contDiffAt_snd, fun _ _ => by simp⟩
  exact h.clm (Complex.I • Complex.ofRealCLM.comp (.proj i))

end Glass

namespace Node

variable (N : Node P)

theorem reg {z : ℋ Z4} (hz : P.pad.cell z) : Ev (N.g.Reg z) := (N.fits.atBox hz).reg

theorem geo : (Rig.id P).Geo (fun _ => N.g) := Rig.Geo.id_iff.mpr N.fits.arc

def rho : Ink P.pad P.ℓ ℂ :=
  ⟨N.g.rho, by simpa using! N.fits.sym_ofPoint Glass.rho_ofPoint⟩

def sigma : Ink P.pad P.ℓ ℂ :=
  ⟨N.g.sigma, by simpa using! N.fits.sym_ofPoint Glass.sigma_ofPoint⟩

def den : Ink P.pad (-P.ℓ) ℂ :=
  ⟨N.g.den, by simpa using! N.fits.sym_ofPoint Glass.den_ofPoint⟩

def xi (i : Fin 3) : Ink P.pad P.ℓ ℂ :=
  ⟨Glass.xi i, by simpa using! N.fits.sym_ofPoint (Glass.xi_ofPoint i)⟩

def b (L : Rule ι) (i : Option (Fin 4)) : Ink P.pad (0.024 * S.r) (Mx ι ι) :=
  ⟨fun z => L.b i N.g z.1, (N.geo.b L i).okPad⟩

end Node

namespace Rule

variable [DecidableEq ι] (L : Rule ι) (G : Glass) (h : ℝ)

-- Write principal acceleration in factored form.

def a0 (z : Z4) : Mx ι ι :=
  (G.rho z - G.sigma z) • (G.rho z • 1) +
    h • ((∑ i, Glass.xi i z • L.b (some i.succ) G z.1) + h • L.b none G z.1)

def a1 (z : Z4) : Mx ι ι :=
  G.sigma z • 1 + h • L.b (some 0) G z.1

end Rule

namespace Rig.Geo

variable [DecidableEq ι] (hg : R.Geo g) (L : Rule ι) {h : ℋ (ℝ → ℝ)}
include hg

theorem a0 (hh : R.Step S.outer h) :
    R.Bold 2 (2 * P.ℓ) (fun t => L.a0 (g t) (h t)) := by
  unfold Rule.a0
  est [hh.bold, hg.point Glass.rho_ofPoint, hg.point Glass.sigma_ofPoint,
    fun i => hg.point (Glass.xi_ofPoint i), fun i => (hg.b L i).bold] <;> cash P

theorem a1 (hh : R.Step S.outer h) :
    R.Bold 1 P.ℓ (fun t => L.a1 (g t) (h t)) := by
  unfold Rule.a1
  est [hh.bold, hg.point Glass.sigma_ofPoint, (hg.b L (some 0)).bold] <;> cash P

end Rig.Geo

variable [DecidableEq ι]

/-! ## Riccati iteration -/

namespace Scope

/-- Riccati residual, with the principal root already removed in the
input. Everything uses left symbols. -/
def residual (S : Scope) [Cur] (L : Rule ι) (G : Glass) (h : ℝ) (u : Symbol ι ι)
    (z : Z4) : Mx ι ι :=
  let v := fun z => G.rho z • 1 + u z
  h • pd (.inl 0) v z + S.slim.prod h (fun z => v z - L.a1 G h z) v z - L.a0 G h z

def vIter (S : Scope) [Cur] (L : Rule ι) (G : Glass) (h : ℝ) (u : Symbol ι ι)
    (z : Z4) : Mx ι ι :=
  u z - G.den z • S.residual L G h u z

end Scope

namespace Node

variable (N : Node P) (L : Rule ι) (c : Coin P)

def root (ι : Type) [Fintype ι] [DecidableEq ι] : P.pad.Q (Mx ι ι) :=
  N.rho.q ⋅₀ unitMx _ ι

@[est] theorem bd_root : (N.root ι).Bd P.ℓ := by unfold root; est; price

-- From here on, let `est` infer representatives up to a final equality goal.

@[est_weaken]
theorem has_weak {K : Scale} {X j : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Axes X j] [Fintype j] {R : Pad K X j}
    {u : R.Q E} {f g : ℋ (X → E)} (h : u.Has f)
    (he : ∀ [Cur], f = g) : u.Has g := by
  simp only [← he]; exact h

@[est] theorem has_root : (N.root ι).Has (fun z => N.g.rho z • 1) := by
  unfold root; est; intro; rfl

def a0 : P.pad.Q (Mx ι ι) :=
  (N.rho.q - N.sigma.q) ⋅₀ N.root ι +
    c.push ((∑ i, (N.xi i).q ⋅₀ (N.b L (some i.succ)).q) + c.push (N.b L none).q)

def a1 : P.pad.Q (Mx ι ι) :=
  N.sigma.q ⋅₀ unitMx _ ι + c.push (N.b L (some 0)).q

@[est] theorem bd_a0 : (N.a0 L c).Bd (2 * P.ℓ) := by unfold a0; est; cash P

@[est] theorem bd_a1 : (N.a1 L c).Bd P.ℓ := by unfold a1; est; cash P

@[est] theorem has_a0 : (N.a0 L c).Has (L.a0 N.g c.val) := by
  unfold a0; est; intro; rfl

@[est] theorem has_a1 : (N.a1 L c).Has (L.a1 N.g c.val) := by
  unfold a1; est; intro; rfl

def vIter (u : P.pad.Q (Mx ι ι)) :=
  let v := N.root ι + u
  u - N.den.q ⋅₀ (c.push (Q.D (.inl 0) v) + (v - N.a1 L c) ⋆[c] v - N.a0 L c)

theorem has_vIter {u : P.pad.Q (Mx ι ι)} {f : ℋ (Symbol ι ι)} (hu : u.Has f) :
    (N.vIter L c u).Has (S.vIter L N.g c.val f) := by
  dsimp only [vIter]; est; intro; rfl

private theorem cancel_gap {r s : ℂ} (h : r + r - s ≠ 0) (x : Mx ι ι) :
    x - (r + r - s)⁻¹ •
      ((r • 1 + x - s • 1) * (r • 1 + x) - (r - s) • (r • 1)) =
    - ((r + r - s)⁻¹ • (x * x)) := by
  rw [show (r • 1 + x - s • 1) * (r • 1 + x) - (r - s) • (r • 1) =
    (r + r - s) • x + x * x from by
      simp only [add_mul, mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module,
    smul_add, inv_smul_smul₀ h]
  abel

/-- Pointwise at zero: the iteration for the correction has just a quadratic remainder. -/
theorem bare_vIter (u : P.pad.Q (Mx ι ι)) :
    N.vIter L 0 u = -(N.den.q ⋅₀ (u ⋅₀ u)) := by
  simp only [vIter, a0, a1, Coin.push_zero, Coin.zero_star, zero_add, add_zero]
  pages
  apply Like.of_eq
  intro z hz
  evt [N.reg hz] with h
  exact cancel_gap h.gap_ne (u.get z)

end Node

namespace Scope

def vPic (S : Scope) (L : Rule ι) : Picard S 1 (Mx ι ι) where
  run := S.vIter L
  margin := .full
  closure {P _ _ _ _} hg hh hu := by
    change Rig.Step _ S.outer _ at hh
    unfold vIter residual
    dsimp only
    est [hg.point Glass.rho_ofPoint, hg.point Glass.den_ofPoint, hg.a0 L hh,
      hg.a1 L hh, hh.bold] <;> cash P
  bare {P g u _} hg _ hu := by
    let N : Node P := ⟨g, hg⟩
    let I : Ink P.pad _ (Mx ι ι) := ⟨_, hu⟩
    apply (N.has_vIter L 0 I.has).ok
    rw [Node.bare_vIter]
    est; cash P

/-- Positive-branch velocity symbol, order one. -/
def velocity (S : Scope) (L : Rule ι) : Pen S 1 (Mx ι ι) where
  margin := (S.vPic L).fix.margin
  fn G h z := G.rho z • 1 + (S.vPic L).fix.fn G h z
  law {P _ _ _} hg hh := by
    est [hg.point Glass.rho_ofPoint, (S.vPic L).fix.law hg hh] <;> cash P

end Scope

namespace Node

variable (N : Node P) (L : Rule ι)

def vel : Mark P P.ℓ (Mx ι ι) where
  rep := (S.velocity L).fn N.g
  disk := by simpa only [one_mul] using (S.velocity L).disk N.fits

theorem vel_eq (c : Coin P) :
    N.vel L c = N.root ι + (S.vPic L).fix.q N c := by leafwise; rfl

theorem vel_zero : N.vel L 0 = N.root ι := by
  rw [vel_eq, Picard.fix_zero, add_zero]

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]

theorem den_gap (x : P.pad.Q A) :
    N.den.q ⋅₀ ((N.rho.q + N.rho.q - N.sigma.q) ⋅₀ x) = x := by
  pages; apply Like.of_eq; intro z hz
  evt [N.reg hz] with h
  exact inv_smul_smul₀ h.gap_ne (x.get z)

theorem gap_den (x : P.pad.Q A) :
    (N.rho.q + N.rho.q - N.sigma.q) ⋅₀ (N.den.q ⋅₀ x) = x := by
  pages; apply Like.of_eq; intro z hz
  evt [N.reg hz] with h
  exact smul_inv_smul₀ h.gap_ne (x.get z)

/-- Riccati in left symbols. -/
theorem ric (c : Coin P) :
    c.push (Q.D (.inl 0) (N.vel L c)) +
      (N.vel L c - N.a1 L c) ⋆[c] (N.vel L c) = N.a0 L c := by
  have hu := (S.vPic L).fix.has_q N c
  have he := (hu.eq (N.has_vIter L c hu) ((S.vPic L).fixed N.fits c.ok)).symm
  simp only [vIter, ← vel_eq, sub_eq_self] at he
  apply sub_eq_zero.mp
  rw [← N.gap_den (_ - _), he, Pairing.zero_right]

end Node

namespace Rule

variable (L : Rule ι) (G : Glass) (h : ℝ) {z : Z4}

omit [DecidableEq ι] in
theorem prin (y : X 4) : (L.wave G y).p = G.prin y := L.p _

theorem a1_eq : L.a1 G h = accel1 (L.wave G) h := by
  ext w i j
  simp only [a1, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Complex.real_smul, mul_ite, mul_one, mul_zero, accel1, Matrix.of_apply, prin]
  rfl

theorem a0_eq (hg : G.Good z) : L.a0 G h z = accel0 (L.wave G) h z := by
  ext i j
  rw [a0, smul_smul, hg.factor]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply,
    smul_eq_mul, Complex.real_smul, mul_ite, mul_one, mul_zero, accel0, Matrix.of_apply, prin]
  rw [pow_two, mul_assoc (h : ℂ) h, mul_add, add_assoc]
  refine congrArg₂ _ rfl (congrArg₂ _ ?_ rfl)
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  simp only [b, Glass.xi, cx, Matrix.of_apply, Complex.ofReal_mul]
  ring

end Rule

namespace Node

variable (N : Node P) (L : Rule ι) (c : Coin P)

theorem has_accel0 : (N.a0 L c).Has (accel0 (L.wave N.g) c.val) := by
  apply (N.has_a0 L c).congr
  intro z hz
  evt [N.reg hz] with h
  exact L.a0_eq _ _ h.toGood

theorem has_accel1 : (N.a1 L c).Has (accel1 (L.wave N.g) c.val) := by
  simp only [← Rule.a1_eq]; est

attribute [local est high] Coin.has_one has_accel0 has_accel1

theorem ric_raw : P.pad.Like
    (fun z => pd (.inl 0) ((S.velocity L).fn N.g 1) z +
      S.plan.prod 1 ((S.velocity L).fn N.g 1) ((S.velocity L).fn N.g 1) z)
    (fun z => accel0 (L.wave N.g) 1 z +
      S.plan.prod 1 (accel1 (L.wave N.g) 1) ((S.velocity L).fn N.g 1) z) := by
  have h := N.ric L 1
  rw [Coin.push_one, Pairing.sub_left, ← add_sub_assoc, sub_eq_iff_eq_add] at h
  pages at h
  exact h

end Node

/-! ## Subprincipal Riccati identity

An algebraic derivation of the left coefficient, including the cross-derivative
correction relating it to half-density transport (compare the Weyl computation
for the Cauchy problem).

First work pointwise. Compare two drift corrections for the wave. One
(from `Wave.gen`) involves derivatives of the principal tensor q. The
other (from Riccati through first order) involves derivatives of the
roots. `Reg.scalar` proves they agree up to a divergence term, precisely
the left → Weyl correction.
-/

namespace Glass

def q (G : Glass) (z : Z4) := (G.prin z.1).ell

def v (G : Glass) (z : Z4) := (G.q z).mv (G.cov z)

/-- Spatial transport velocity, including unit time component. -/
def tau (G : Glass) (a : Fin 4) (z : Z4) := G.v z a / G.s z

namespace Reg

variable {G : Glass} {z : Z4} (h : G.Reg z)
include h

theorem prinDiff : DifferentiableAt ℝ G.prin z.1 :=
  ((wp_cAt h.metric).diff le_top).comp _ ((h.reg.diff le_rfl).fst)

theorem qDiff : DifferentiableAt ℝ G.q z :=
  ((Wave.WP.cAt_ell _).diff le_top).comp z (h.prinDiff.comp z differentiableAt_fst)

theorem qSymm : (G.q z).Symm := h.principal.ell_symm

theorem covDiff : DifferentiableAt ℝ G.cov z := (cov_ofPoint.cAt_one h).diff le_rfl

theorem vDiff : DifferentiableAt ℝ G.v z := by
  unfold v
  exact (Mat.smooth_mv.differentiable (by simp) _).comp z (h.qDiff.prodMk h.covDiff)

theorem sDiff : DifferentiableAt ℝ G.s z := differentiableAt_pi.mp h.vDiff 0

theorem tauDiff (a : Fin 4) : DifferentiableAt ℝ (G.tau a) z := by
  unfold tau; simp only [div_eq_mul_inv]
  exact (differentiableAt_pi.mp h.vDiff a).mul (h.sDiff.inv h.s_ne)

theorem null : (G.q z).bil (G.cov z) (G.cov z) = 0 := by
  rw [← h.waveCov]; exact h.principal.null true z.2

open Topology

theorem null_pd (i : Fin 4 ⊕ Fin 3) :
    (pd i G.q z).bil (G.cov z) (G.cov z) = -2 * (pd i G.cov z ⬝ᵥ G.v z) := by
  have he : (fun w => (G.q w).bil (G.cov w) (G.cov w)) =ᶠ[𝓝 z] fun _ => 0 :=
    h.eventually.mono fun _ hw => hw.null
  have hd := pd_congr i he
  rw [pd_bil i h.qDiff h.covDiff h.covDiff, pd_const, h.qSymm.bil (G.cov z),
    (G.q z).bil_eq_dot] at hd
  unfold v
  linear_combination hd

theorem cov_pd (i : Fin 4 ⊕ Fin 3) : pd i G.cov z 0 = -pd i G.ham z := by
  rw [← pd_apply i h.covDiff]
  exact pd_neg i

theorem cov_spatial (a : Fin 4 ⊕ Fin 3) (j : Fin 3) :
    pd a G.cov z j.succ = (axis Z4 a).2 j := by
  rw [← pd_apply _ h.covDiff]
  change pd a (fun x : Z4 => x.2 j) _ = _
  pdiff
  rfl

theorem cov_left (a : Fin 4) (j : Fin 3) : pd (.inl a) G.cov z j.succ = 0 :=
  h.cov_spatial _ _

theorem cov_right (i j : Fin 3) : pd (.inr i) G.cov z j.succ = (Pi.single i 1 : X 3) j :=
  h.cov_spatial _ _

theorem null_left (a : Fin 4) :
    (pd (.inl a) G.q z).bil (G.cov z) (G.cov z) =
      2 * pd (.inl a) G.ham z * G.s z := by
  rw [h.null_pd, dotProduct, Fin.sum_univ_succ]
  simp only [h.cov_left, h.cov_pd, zero_mul, Finset.sum_const_zero, add_zero]
  change -2 * (-_ * G.s z) = _
  ring

theorem tau_succ (i : Fin 3) : G.tau i.succ z = pd (.inr i) G.ham z := by
  have hq : pd (.inr i) G.q z = 0 := by
    rw [pd_inr i (x := z.2) (y := z.1) h.qDiff]; simp [q, pd_const]
  have hd := h.null_pd (.inr i)
  rw [hq, Mat.zero_bil, dotProduct, Fin.sum_univ_succ] at hd
  simp only [h.cov_right, h.cov_pd, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hd
  rw [tau, div_eq_iff h.s_ne]
  change _ = _ * G.v z 0
  linear_combination hd / 2

theorem tau_zero : G.tau 0 z = 1 := div_self h.s_ne

theorem div_eq : G.div z = ∑ a : Fin 4, pd (.inl a) (G.tau a) z := by
  have hz : G.tau 0 =ᶠ[𝓝 z] fun _ => 1 :=
    h.eventually.mono fun _ hw => hw.tau_zero
  rw [Fin.sum_univ_succ, pd_congr _ hz, pd_const, zero_add, div]
  exact Finset.sum_congr rfl fun i _ => pd_congr _
    (h.eventually.mono fun _ hw => (hw.tau_succ i).symm)

theorem v_left (a b : Fin 4) :
    pd (.inl a) G.v z b =
      (pd (.inl a) G.q z).mv (G.cov z) b -
        pd (.inl a) G.ham z * G.q z 0 b := by
  unfold v; rw [pd_mv _ h.qDiff h.covDiff, Pi.add_apply]
  have he : (G.q z).mv (pd (.inl a) G.cov z) b =
      G.q z 0 b * -pd (.inl a) G.ham z := by
    rw [Mat.mv, Fin.sum_univ_succ]
    simp [h.cov_pd, h.cov_left, h.qSymm b 0]
  rw [he]; ring

theorem s_left (a : Fin 4) :
    pd (.inl a) G.s z = (pd (.inl a) G.q z).mv (G.cov z) 0 -
      pd (.inl a) G.ham z := by
  change pd _ (fun w => G.v w 0) _ = _
  rw [pd_apply _ h.vDiff, h.v_left, show G.q z 0 0 = 1 from rfl, mul_one]

-- A summand of dv − speedDer. First write v = s τ.

theorem summand (a : Fin 4) :
    (pd (.inl a) G.q z).mv (G.cov z) a -
      (G.v z a * (pd (.inl a) G.q z).mv (G.cov z) 0 -
        G.q z 0 a * (pd (.inl a) G.q z).bil (G.cov z) (G.cov z) / 2) / G.s z =
    G.s z * pd (.inl a) (G.tau a) z +
      (2 * G.q z 0 a - G.tau a z) * pd (.inl a) G.ham z := by
  have he : (fun w => G.v w a) =ᶠ[𝓝 z] fun w => G.s w * G.tau a w := by
    filter_upwards [h.eventually] with w hw
    simp [tau, mul_div_cancel₀ _ hw.s_ne]
  have hd := pd_congr (.inl a) he
  rw [pd_apply _ h.vDiff, h.v_left, pd_mul _ h.sDiff (h.tauDiff a), h.s_left] at hd
  rw [h.null_left, show G.v z a = G.s z * G.tau a z from he.self_of_nhds, sub_div,
    mul_assoc, mul_div_cancel_left₀ _ h.s_ne]
  have hx (q p : ℝ) : q * (2 * p * G.s z) / 2 / G.s z = q * p := by
    rw [div_eq_iff h.s_ne]; ring
  rw [hx]
  linear_combination hd

end Reg

/-- Scalar rate in left transport numerator. -/
def rate (G : Glass) (z : Z4) :=
  pd (.inl 0) G.ham z -
    ∑ i, (pd (.inr i) G.ham z + 2 * (G.prin z.1).d i) * pd (.inl i.succ) G.ham z

theorem Reg.scalar {G : Glass} {z : Z4} (h : G.Reg z) :
    (∑ a, (Wave.ellDer G.prin a z.1).mv (G.cov z) a) -
      Wave.speedDer G.prin z.1 (G.cov z) = G.s z * G.div z + G.rate z := by
  have he (a) : Wave.ellDer G.prin a z.1 = pd (.inl a) G.q z :=
    (pd_inl a (x := z.1) (y := z.2) h.qDiff).symm
  have hr : G.rate z = ∑ a, (2 * G.q z 0 a - G.tau a z) * pd (.inl a) G.ham z := by
    rw [Fin.sum_univ_succ, h.tau_zero, show G.q z 0 0 = 1 from rfl,
      show (2 : ℝ) * 1 - 1 = 1 by norm_num, one_mul, rate, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [h.tau_succ, show G.q z 0 i.succ = -(G.prin z.1).d i from rfl]
    ring
  simp only [Wave.speedDer, he, Finset.sum_div]
  rw [hr, h.div_eq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => h.summand a

end Glass

namespace Glass.Reg

variable {G : Glass} {z : Z4} (h : G.Reg z)
include h

theorem rhoDiff : DifferentiableAt ℝ G.rho z := (rho_ofPoint.cAt_one h).diff le_rfl

theorem sigmaDiff : DifferentiableAt ℝ G.sigma z := (sigma_ofPoint.cAt_one h).diff le_rfl

theorem pd_rho (i : Fin 4 ⊕ Fin 3) :
    pd i G.rho z = -Complex.I * ↑(pd i G.ham z) :=
  pd_clm i (-Complex.I • Complex.ofRealCLM) (h.clear.ham_diff)

theorem pd_beta (i : Fin 3) :
    pd (.inr i) G.beta z = (G.prin z.1).d i := by
  rw [pd_inr i (x := z.2) (y := z.1) ((beta_ofPoint.cAt_one h).diff le_rfl)]
  change pd i (fun x => (G.prin z.1).d ⬝ᵥ x) _ = _
  pdiff
  rw [zero_dotProduct, zero_add]
  exact dotProduct_single_one _ _

theorem pd_sigma (i : Fin 3) :
    pd (.inr i) G.sigma z = Complex.I * ↑(2 * (G.prin z.1).d i) := by
  rw [← h.pd_beta]
  exact pd_clm _ (Complex.I • Complex.ofRealCLM.comp ((2 : ℝ) • .id ℝ ℝ))
    ((beta_ofPoint.cAt_one h).diff le_rfl)

theorem rate_eq :
    -pd (.inl 0) G.rho z - -Complex.I *
      (∑ i, pd (.inr i) (fun z => G.rho z - G.sigma z) z *
        pd (.inl i.succ) G.rho z) =
    Complex.I * (G.rate z : ℂ) := by
  rw [rate, Complex.ofReal_sub, Complex.ofReal_sum, mul_sub, h.pd_rho, neg_mul, neg_neg]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [pd_sub _ h.rhoDiff h.sigmaDiff, h.pd_rho, h.pd_rho, h.pd_sigma]
  push_cast
  linear_combination
    -Complex.I * ((↑(pd (.inr i) G.ham z) : ℂ) + 2 * ((G.prin z.1).d i : ℂ)) *
      (↑(pd (.inl i.succ) G.ham z) : ℂ) * Complex.I_sq

end Glass.Reg

def Rule.sub (L : Rule ι) (G : Glass) (z : Z4) :=
  Wave.gen (L.wave G) z.1 (G.cov z) - (G.div z / 2) • 1

theorem Rule.sub_gap (L : Rule ι) {G : Glass} {z : Z4} (h : G.Reg z) :
    (2 * G.s z) • L.sub G z =
      G.rate z • 1 + ∑ a, G.cov z a • (L.wave G z.1).b a := by
  have hp : (L.wave G).prin = G.prin := funext (L.prin G)
  simp only [sub, Wave.gen, hp, L.prin, h.scalar]
  rw [smul_sub, show (G.prin z.1).ell.mv (G.cov z) 0 = G.s z from rfl,
    smul_inv_smul₀ (mul_ne_zero (by norm_num) h.s_ne), smul_smul,
    show 2 * G.s z * (G.div z / 2) = G.s z * G.div z by ring, add_smul]
  abel

theorem Rule.sub_complex (L : Rule ι) {G : Glass} {z : Z4} (h : G.Reg z) :
    (G.rho z + G.rho z - G.sigma z) • cx (L.sub G z) =
      (∑ i, Glass.xi i z • L.b (some i.succ) G z.1) +
        G.rho z • L.b (some 0) G z.1 + (Complex.I * (G.rate z : ℂ)) • 1 := by
  have he := congrArg cx (L.sub_gap h)
  simp only [cx_add, cx_smul, cx_sum, cx_one] at he
  rw [Glass.Good.gap,
    show 2 * Complex.I * (G.s z : ℂ) = Complex.I * ↑(2 * G.s z) from by push_cast; ring,
    mul_smul, he, smul_add, Fin.sum_univ_succ, smul_add, Finset.smul_sum]
  simp only [smul_smul, show G.cov z 0 = -G.ham z from rfl, Complex.ofReal_neg, mul_neg,
    Glass.rho, neg_mul]
  rw [add_comm, add_comm (_ • cx _)]
  rfl

/-! ### Back on pages
Differentiate Riccati and isolate the velocity prime term.
Match against the pointwise calculation.
-/

namespace Node

variable (N : Node P) (L : Rule ι)

/-- Scalar left correction. -/
def rate :=
  - Q.D (.inl 0) N.rho.q - leftTerm (N.rho.q - N.sigma.q) N.rho.q

theorem vel_prime :
    (N.vel L).prime = N.den.q ⋅₀
      ((∑ i, (N.xi i).q ⋅₀ (N.b L (some i.succ)).q) +
       N.rho.q ⋅₀ (N.b L (some 0)).q + N.rate ⋅₀ unitMx _ ι) := by
  have he := fun r => N.ric L (Coin.down P r)
  unfold a0 a1 at he
  have hd := (Track.eq (by est) (by est) he).2
  simp only [zero_add, add_zero, vel_zero, root, D_scalarUnit] at hd
  rw [point_scalarUnit, ← Pairing.sub_left Q.point (c := unitMx _ ι),
      scalarUnit_point, both_scalarUnit] at hd
  rw [← N.den_gap ((N.vel L).prime)]
  congr 1
  rw [← hd]
  simp only [rate, Pairing.add_left, Pairing.sub_left, Pairing.neg_left, Pairing.sub_right]
  abel

theorem has_rate : N.rate.Has (fun z => Complex.I * (N.g.rate z : ℂ)) := by
  unfold rate leftTerm
  apply Q.Has.congr (by est)
  intro z hz
  evt [N.reg hz] with h
  exact h.rate_eq

/-- Left subprincipal part. -/
theorem has_vel_prime : (N.vel L).prime.Has (fun z => cx (L.sub N.g z)) := by
  rw [vel_prime]
  apply Q.Has.congr (by est [N.has_rate])
  intro z hz
  evt [N.reg hz] with h
  exact (congrArg ((N.g.den z) • ·) (L.sub_complex h).symm).trans (inv_smul_smul₀ h.gap_ne _)

end Node

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
