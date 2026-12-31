module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density.Gas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.ReductionAnchor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density.Restore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.DensitySimilarity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Center
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionNormalization
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereHarmonic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereIBP
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin.CalcSphereSpin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Conclusion of the mode density proof

Angular approximation and assembly:

* `Mask.kernel`: a polynomial-kernel color.
* `blur_target`: kernel average sits inside a colored `Target`.
* `Can.target`: convert `respond` to density in strip norm
  (approximating the target fields together with minus their divergence;
  separately free to add a gauge).
* `Ctx.dense`: via two more approximations,
  kernel (`blur_frost`) and center (`Red.center`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density

set_option autoImplicit false
set_option synthInstance.maxSize 512

open scoped Accelerate FastAdditive FastGear

/-! ## Spin kernel colors

At each polynomial degree use ordered tensor coefficients as parameters.
No need to quotient by polynomial relations, nor to decompose into
irreducibles. -/

open Set Filter Topology Function Red

abbrev Two := ℝ × ℝ

def quarter : Two →L[ℝ] Two := (-ContinuousLinearMap.snd ..).prod (.fst ..)

theorem quarter_apply (v) : quarter v = (-v.2, v.1) := rfl

def oneR : Two := (1, 0)
def oneI : Two := (0, 1)

/-- A pair of kernels parametrized linearly by colors. Rotation acts on that
family by the right substitution law, and J by quarter turn. -/
structure Mask (c : Color) where
  atQ : X 4 → (c.V →L[ℝ] Two)
  reg {n : ℕ∞} : Reg n atQ
  imag (q v) : atQ q (c.J v) = quarter (atQ q v)
  spin {r : X 4} (hr : len r = 1) (q v) :
    atQ q (c.act r v) = atQ (Spin.mul q (Spin.conj r)) v

namespace Mask

def base (ω : ℝ) : Color where
  ω := ω
  V := Two
  J := quarter
  sq _ := Prod.ext rfl rfl
  act _ := .id ℝ _
  smooth_act := contDiff_const
  one _ := rfl
  mul _ _ _ := rfl
  comm _ _ := rfl

def baseMask (ω) : Mask (base ω) where
  atQ _ := ContinuousLinearMap.id ℝ Two
  reg := contDiff_const
  imag _ _ := rfl
  spin _ _ _ := rfl

def slot (r : X 4) : (ℝ × X 4) →L[ℝ] (ℝ × X 4) :=
  (.id ℝ ℝ : ℝ →L[ℝ] ℝ).prodMap (Spin.rightL (Spin.conj r))

theorem slot_apply (r z) : slot r z = (z.1, Spin.mul z.2 (Spin.conj r)) := rfl

theorem slot_one (z) : slot Spin.one z = z := by
  rw [slot_apply, Spin.conj_one', Spin.mul_one']

theorem slot_mul (p q z) : slot (Spin.mul p q) z = slot p (slot q z) := by
  simp only [slot_apply, Spin.conj_mul', Spin.mul_assoc']

theorem slot_reg (z) {n} : Reg n (fun r => slot r z) := by
  simp only [slot_apply]
  exact contDiff_const.prodMk ((Spin.leftL z.2).contDiff.comp Spin.smooth_conj)

open ContinuousLinearMap

/-- Accept one more argument (slot) at which we will plug `(1, q)`. -/
def succ (c : Color) : Color where
  ω := c.ω
  V := (ℝ × X 4) →L[ℝ] c.V
  J := c.J.postcomp _
  act r := ((c.act r).postcomp (σ := RingHom.id ℝ) _).comp ((slot r).precomp c.V)
  sq _ := ContinuousLinearMap.ext fun _ => c.sq _
  one v := ContinuousLinearMap.ext fun z => by
    change c.act _ (v (slot _ _)) = _
    rw [slot_one, c.one]
  mul hp hq v := ContinuousLinearMap.ext fun z => by
    change c.act _ (v (slot _ _)) = _
    rw [slot_mul, c.mul hp hq]
    rfl
  comm hq _ := ContinuousLinearMap.ext fun _ => c.comm hq _
  smooth_act := regL fun v => regL fun z => c.smooth_act.clm_apply
    (v.contDiff.comp (slot_reg z))

def next {c} (m : Mask c) : Mask (succ c) where
  atQ q := (m.atQ q).comp (apply ℝ _ (1, q))
  reg := regL fun (v : (ℝ × X 4) →L[ℝ] c.V) =>
    m.reg.clm_apply (v.contDiff.comp (contDiff_const.prodMk contDiff_id))
  imag _ _ := m.imag ..
  spin hr _ _ := m.spin hr ..

def seed : (ℝ × X 4) →L[ℝ] ℝ := .fst .. + (proj 0).comp (.snd ..)

theorem seed_apply (q) : seed (1, q) = 1 + Spin.one ⬝ᵥ q := by
  rw [Spin.one_eq_axis, axis_dot]
  rfl

theorem powers (ω : ℝ) (k : ℕ) :
    ∃ (c : Color) (m : Mask c) (v : c.V), c.ω = ω ∧
      ∀ q, m.atQ q v = (1 + Spin.one ⬝ᵥ q)^k • oneR := by
  induction k with
  | zero =>
    exact ⟨base ω, baseMask ω, oneR, rfl, fun _ => by rw [pow_zero, one_smul]; rfl⟩
  | succ k ih =>
    obtain ⟨c, m, v, e, p⟩ := ih
    refine ⟨succ c, m.next, seed.smulRight v, e, fun q => ?_⟩
    change m.atQ q (seed (1, q) • v) = _
    rw [seed_apply, map_smul, p, smul_smul, pow_succ']

/-- Includes the approximate identity pair. -/
theorem kernel (ω : ℝ) (k : ℕ) :
    ∃ (c : Color) (m : Mask c) (v : c.V), c.ω = ω ∧
      (∀ q, m.atQ q v = Harm.kernel k Spin.one q • oneR) ∧
      (∀ q, m.atQ q (c.J v) = Harm.kernel k Spin.one q • oneI) := by
  obtain ⟨c, m, v, e, p⟩ := powers ω k
  have h q : m.atQ q (Harm.factor 4 k • v) = Harm.kernel k Spin.one q • oneR := by
    rw [map_smul, p, smul_smul]; rfl
  refine ⟨c, m, _, e, h, fun q => ?_⟩
  rw [m.imag, h, map_smul]
  rw [show quarter oneR = oneI from Prod.ext neg_zero rfl]

end Mask

/-! ## Averaging tools -/

open MeasureTheory

def total (u : X 4 → Met) : Met := fun x => ∫ q, u q x ∂(area 4)

theorem total_zero {u : X 4 → Met} {x}
    (h : ∀ q : X 4, len q = 1 → u q x = 0) :
    total u x = 0 := (integral_congr_ae ((ae_area 4).mono h)).trans (integral_zero ..)

theorem integral_symm {f : X 4 → Mat 4} {m}
    (hi : HasIntegral (area 4) f m)
    (hf : ∀ q, len q = 1 → (f q).Symm) : m.Symm := by
  intro i j
  have h i j : HasIntegral (area 4) (fun q => f q i j) (m i j) :=
    (hi.clm (.proj i)).clm (.proj j)
  exact (h i j).unique ((h j i).congr ((ae_area 4).mono fun q hq => hf q hq ..))

theorem D_total (g : Met) {u : X 4 → Met} {x}
    (hu : ∀ q : X 4, len q = 1 → CAt 1 (fun z : X 4 × X 4 => u z.2 z.1) (x, q)) :
    D g (total u) x = ∫ q, D g (u q) x ∂(area 4) := by
  have j := intJet_area (f := fun x q => u q x) hu
  have m : HasIntegral (area 4) (fun q => u q x) (total u x) :=
    j.has_pds [] (by decide)
  have e (f : Met) : Red.C f x = len x • ∑ i, pd i f x i := by
    funext k
    rw [Red.C, Pi.smul_apply, Finset.sum_apply]
    rfl
  have c : HasIntegral (area 4) (fun q => Red.C (u q) x) (Red.C (total u) x) := by
    simp only [e]
    exact .smul _ (.sum fun i _ => (j.has_pd le_rfl i).clm (.proj i))
  rw [D_drift (f := total u) _ (fun _ => j.reg)]
  symm
  exact ((c.add (m.clm (drift g x))).congr ((ae_area 4).mono fun q hq =>
    (D_drift g (fun _ => (hu q hq).left)).symm)).eq

theorem kernel_smooth (k) {n} : Reg n (Harm.kernel k Spin.one) := by
  unfold Reg Harm.kernel dotProduct
  fun_prop

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Use the kernel with values in `C(K,E)` for a compact neighborhood `K`. -/
theorem mean_cv (f : X 4 → X 4 → E)
    (hf : ∀ {x q : X 4}, x ≠ 0 → len q = 1 → ContinuousAt (uncurry f) (x, q))
    {x : ℋ (X 4)} {x₀ : X 4} (h : x₀ ≠ 0) (cx : Cv x x₀) :
    Cv (Harm.mean Cur.n (f x) Spin.one) (f x₀ Spin.one) := by
  obtain ⟨K, nb, sub, cp⟩ := LocallyCompactSpace.local_compact_nhds _ _ (eventually_ne_nhds h)
  have := isCompact_iff_compactSpace.mp cp
  let lift (q : X 4) : C(K, E) :=
    ContinuousMap.mkD (K.domRestrict (fun x => f x q)) 0
  have cont : ContinuousOn lift (StableAttractors.shell 4) :=
    ContinuousMap.continuousOn_mkD_restrict_of_uncurry _ _ (fun z p =>
      ((hf (sub p.2) p.1).comp (f := Prod.swap) (x := z)
        continuous_swap.continuousAt).continuousWithinAt)
  have app (y : K) {q} (hq : len q = 1) : lift q y = f y q := by
    have cf : ContinuousOn (fun x => f x q) K := fun x hx =>
      ((hf (sub hx) hq).comp (f := fun x => (x, q))
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    unfold lift
    rw [ContinuousMap.mkD_of_continuousOn cf]; rfl

  -- Evaluate at the moving point y in K.
  have step : Ev (∃ y : K, x = y.val) := (cx.ev nb).mono fun hx => ⟨⟨_, hx⟩, rfl⟩
  obtain ⟨y, e⟩ := Ev.exists_iff.mp step
  let y₀ : K := ⟨x₀, mem_of_mem_nhds nb⟩
  have cy : Cv y y₀ := tendsto_subtype_rng.mpr (cx.congr_ev e)
  have cm : Cv (Harm.mean Cur.n lift Spin.one) (lift Spin.one) :=
    (Harm.mean_tendsto Spin.one_mem cont).comp follows_n
  change Cv _ (f y₀ Spin.one)
  rw [← app y₀ Spin.len_one]
  refine Cv.congr_ev (cm.eval cy) ?_
  evt [e]
  rw [Harm.mean, e, ContinuousMap.integral_apply]
  · refine integral_congr_ae ((ae_area 4).mono fun q hq => ?_)
    exact congrArg (Harm.kernel Cur.n Spin.one q • ·) (app y hq)
  · exact integrable_area
      ((kernel_smooth _ (n := 0)).continuous.continuousOn.smul cont)

/-- Convergence also with derivatives on compacta. -/
theorem mean_frost (f : X 4 → X 4 → E) {n}
    (hf : ∀ {x q : X 4}, x ≠ 0 → len q = 1 → CAt n (uncurry f) (x, q)) :
    Frost n (fun x => Harm.mean Cur.n (f x) Spin.one) (fun x => uncurry f (x, Spin.one)) := by
  have j k {x} (hx : x ≠ 0) :=
    intJet_area (f := fun x q => Harm.kernel k Spin.one q • f x q)
      (fun _ hq => ((kernel_smooth k).comp contDiff_snd).contDiffAt.smul (hf hx hq))
  intro x₀ hx x cx
  have hz := cx.ev (eventually_ne_nhds hx)
  refine ⟨fun _ h => hz.mono fun hd => (j _ hd).reg.lower h,
    (hf hx Spin.len_one).left, fun w hw => ?_⟩
  rw [pds_left w ((hf hx Spin.len_one).lower hw)]
  refine (mean_cv (fun x q => pds (w.map Sum.inl) (uncurry f) (x, q))
    (fun hx hq => ((hf hx hq).pds (l := 0) _ (by simpa using hw)).continuousAt) hx cx).congr_ev ?_
  evt [hz]
  refine (integral_congr_ae ((ae_area 4).mono fun q hq => ?_)).trans ((j _ hz).has_pds w hw).eq
  dsimp only
  rw [← pds_left w ((hf hz hq).lower hw)]
  exact (pds_clm (Harm.kernel Cur.n Spin.one q • ContinuousLinearMap.id ℝ E) w
    ((hf hz hq).lower hw).left).symm

end

/-! ## Averaging rotations of stress -/

open Similarity Mat

def spin (q : X 4) (f : Met) := pullG (R q) f

theorem spin_apply (q f x) : spin q f x = (f (Spin.actT q x)).pull (rot q) := by
  rw [spin, pullG, rot_mv]

theorem spin_one (f) : spin Spin.one f = f := by
  funext x
  rw [spin_apply, Spin.actT_one, rot_one, pull_one]

theorem spin_mul (p q f) : spin (Spin.mul p q) f = spin q (spin p f) := by
  funext x
  rw [spin_apply, spin_apply, spin_apply, Spin.actT_mul, rot_mul, pull_mm]

theorem spin_reg {n} {f : Met} (hf : Gear.C n f) {x q : X 4}
    (hx : x ≠ 0) (hq : len q = 1) :
    CAt n (fun z : X 4 × X 4 => spin z.2 f z.1) (x, q) := by
  simp only [spin_apply]
  exact CAt.pull ((hf.2 _ (Ctx.act_ne hq hx)).comp (x, q)
    (Spin.smooth_actT.comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt)
    (smooth_rot.comp contDiff_snd).contDiffAt

/-- Spherical kernel applied in the Spin variable. -/
def blur (f : Met) (k : ℕ) : Met :=
  fun x => Harm.mean k (fun q => spin q f x) Spin.one

theorem blur_frost {f : Met} {n} (hf : Gear.C n f) :
    Frost n (blur f Cur.n) f := by
  simpa only [uncurry, spin_one] using! mean_frost (fun x q => spin q f x) (spin_reg hf)

namespace Ctx
variable (s : Ctx) {q x : X 4} {f : Met}

theorem D_spin (hq : len q = 1) (hp : x ∈ through) :
    D s.g (spin q f) x = (rot q).tp.mv (D s.g f (Spin.actT q x)) := by
  by_cases hx : x = 0
  · rw [hx, D_zero, Spin.actT_zero, D_zero, mv_zero]
  rw [← rot_mv, ← D_pull (Similarity.spin hq) ((s.metric (rot_ne hq hx)).lower (s.low 1 _))]
  have e := s.air_pull_g hq hp hx
  have c : christ (pullG (R q) s.g) x = christ s.g x :=
    congrArg (fun z k i j => ∑ l, z.1.inv k l *
      (z.2 i j l + z.2 j i l - z.2 l i j) / 2) e
  unfold D Red.div spin
  rw [c]

/-! ### A colored target -/

/-- Target stress with center already taken care of. -/
structure Centered (a : ℝ) (f : Met) : Prop where
  symm : f.Symm
  reg : Gear.C (s.k 6) f
  quiet {x : X 4} : x ∈ s.past a → f x = 0
  conserved : D s.g f = 0

variable {s} {a : ℝ} {g : Met}

theorem Centered.div {q : X 4} (hf : s.Centered a f) (hq : len q = 1)
    (hp : x ∈ through) : D s.g (spin q f) x = 0 := by
  rw [s.D_spin hq hp, hf.conserved, Pi.zero_apply, mv_zero]

variable {c : Color} (m : Mask c)

def piece (f g : Met) (v : c.V) (q : X 4) : Met :=
  (m.atQ q v).1 • spin q f + (m.atQ q v).2 • spin q g

/-- Average the input pair against the mask to get a colored family. -/
def blend (f g : Met) : c.Field :=
  fun v => total (piece m f g v)

theorem piece_spin {r : X 4} (hr : len r = 1) (f g v q x) :
    (piece m f g v q (Spin.actT r x)).pull (rot r) =
      piece m f g (c.act r v) (Spin.mul q r) x := by
  simp only [piece, m.spin hr, Spin.mul_assoc', Spin.mul_conj_of_mem hr, Spin.mul_one',
    Pi.add_apply, Pi.smul_apply, add_pull, smul_pull, spin_mul, spin_apply]

theorem piece_scale (h : Gear.Mode c.ω f g) (r v q x) :
    piece m f g v q (Real.exp (-r) • x) = piece m f g (c.phase r v) q x := by
  have e (f : Met) : f (Spin.actT q (Real.exp (-r) • x)) =
      Gear.scale (Real.exp (-r)) f (Spin.actT q x) := by rw [Spin.actT_smul]; rfl
  obtain ⟨F, G⟩ := h _ (Real.exp_pos (-r))
  simp only [piece, Pi.add_apply, Pi.smul_apply, spin_apply, e, F, G, Pi.sub_apply,
    Real.log_exp, mul_neg, Real.cos_neg, Real.sin_neg,
    add_pull, sub_pull, smul_pull, c.phase_apply, map_add, map_smul, m.imag,
    quarter_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  module

variable (hf : s.Centered a f) (hg : s.Centered a g)
include hf hg

theorem piece_reg (hx : x ≠ 0) (hq : len q = 1) (v) :
    CAt (s.k 6) (fun z : X 4 × X 4 => piece m f g v z.2 z.1) (x, q) := by
  have e : CAt (s.k 6) (fun z : X 4 × X 4 => m.atQ z.2 v) (x, q) :=
    ((m.reg.comp contDiff_snd).clm_apply contDiff_const).contDiffAt
  exact (e.fst.smul (spin_reg hf.reg hx hq)).add (e.snd.smul (spin_reg hg.reg hx hq))

theorem piece_zero (hp : x ∈ s.past a) (hq : len q = 1) (v) :
    piece m f g v q x = 0 := by
  have P := (s.act_past hq).mpr hp
  simp [piece, spin_apply, hf.quiet P, hg.quiet P, zero_pull]

theorem blend_integral (v x) :
    HasIntegral (area 4) (fun q => piece m f g v q x) (blend m f g v x) := by
  refine ⟨integrable_area ?_, rfl⟩
  by_cases hx : x = 0
  · have hp : x ∈ s.past a := by subst x; simp [past]
    exact continuousOn_const.congr (fun _ hq => piece_zero m hf hg hp hq v)
  exact fun q hq => (piece_reg m hf hg hx hq v).right.continuousAt.continuousWithinAt

theorem blend_spin {r : X 4} (hr : len r = 1) (v x) :
    (blend m f g v (Spin.actT r x)).pull (rot r) = blend m f g (c.act r v) x := by
  let pl := cl (fun z : Mat 4 => z.pull (rot r))
    (by intro u v a b; dsimp; rw [add_pull, smul_pull, smul_pull])
  have i := (blend_integral m hf hg v (Spin.actT r x)).clm pl
  change pl _ = total _ _
  rw [← i.eq, total, ← integral_area_comp (Spin.rightL r)
    (fun _ => by rw [Spin.rightL_apply, Spin.len_mul, hr, mul_one])
    (fun q => piece m f g (c.act r v) q x)]
  exact integral_congr_ae (Eventually.of_forall fun q => piece_spin m hr ..)

theorem blend_target (h : Gear.Mode c.ω f g) :
    s.Target a (blend m f g) where
  quiet := fun _ hx v => total_zero (fun _ hq => piece_zero m hf hg hx hq v)
  conserved v x hp := by
    by_cases hx : x = 0
    · rw [hx, D_zero]
    rw [blend, D_total _ (fun _ hq => (piece_reg m hf hg hx hq v).lower (s.low 1 _))]
    refine (integral_congr_ae ((ae_area 4).mono fun q hq => ?_)).trans (integral_zero ..)
    rw [piece, D_lin _ _
      (fun hx => (spin_reg hf.reg hx hq).left.lower (s.low 1 _))
      (fun hx => (spin_reg hg.reg hx hq).left.lower (s.low 1 _)),
      hf.div hq hp, hg.div hq hp, smul_zero, smul_zero, add_zero]
  reg := {
    reg v _ hx := cAt_integral_area (f := fun x q => piece m f g v q x)
      (fun _ hq => piece_reg m hf hg hx hq v)
    rotates := fun hq _ v => blend_spin m hf hg hq v _
    scale := fun _ _ _ => integral_congr_ae (.of_forall fun _ => piece_scale m h ..)
    zero := fun v => total_zero (fun _ hq => piece_zero m hf hg (by simp [past]) hq v)
    symm := fun v x => integral_symm (blend_integral m hf hg v x) (fun q _ => by
      rw [piece, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, spin_apply, spin_apply]
      exact (((hf.symm _).pull _).smul _).add (((hg.symm _).pull _).smul _))
    lin := fun u v a b => funext fun x => by
      refine (blend_integral m hf hg _ x).unique
        ((((blend_integral m hf hg u x).smul a).add
          ((blend_integral m hf hg v x).smul b)).congr (Eventually.of_forall fun q => ?_))
      simp only [piece, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      module }

/-- For a centered pair at one frequency, the blurred pair (any kernel
degree) sits in a colored target family. -/
theorem blur_target {ω} (h : Gear.Mode ω f g) (k : ℕ) :
    ∃ (c : Color) (M : c.Field) (v : c.V), c.ω = ω ∧ s.Target a M ∧
      M v = blur f k ∧ M (c.J v) = blur g k := by
  obtain ⟨c, m, v, e, h₁, h₂⟩ := Mask.kernel ω k
  refine ⟨c, blend m f g, v, e, blend_target m hf hg (e.symm ▸ h), ?_, ?_⟩
  all_goals
    funext x
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp [piece, h₁, h₂, oneR, oneI]

end Ctx

/-! ## Extending quiet to a fixed past set -/

namespace Ctx
variable (s : Ctx)

theorem center_band {P : X 4 → Prop}
    (h : ∀ᶠ x in 𝓝 (X.cons (-1) 0), P x) :
    ∃ a, ∀ x ∈ s.past a, len x = 1 → P x := by
  by_contra! no
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp (Ev.all (no (-bigSeq)))
  obtain ⟨x₀, h₀, cx⟩ := exists_cv_mem (isCompact_shell 4) (hx.mono fun w => w.2.1)
  change len x₀ = 1 at h₀
  have p (b) : x₀ ∈ s.past b := by
    apply cx.mem_closed (s.closed_past b)
    evt [hx, bigSeq_lim.ev (eventually_ge_atTop (-b))] with hx ge
    exact s.past_mono (neg_le.mp ge) hx.1
  have tail : x₀.tail = 0 := by
    by_contra hn
    exact (sub_lt_self _ zero_lt_one).not_ge ((s.past_iff hn).mp (p _))
  rw [len_center tail, abs_of_nonpos ((s.past_center tail).mp (p 0))] at h₀
  have e : x₀ = X.cons (-1) 0 := by
    rw [← X.cons_tail x₀, tail, neg_eq_iff_eq_neg.mp h₀]
  exact Ev.not_iff.mp (hx.mono fun w => w.2.2) ((e ▸ cx : Cv x _).ev h)

theorem centered_pair {ω} {f g : Met} (hm : Gear.Mode ω f g)
    (hf : Gear.C (s.k 6) f) (hg : Gear.C (s.k 6) g)
    (sf : f.Symm) (sg : g.Symm)
    (cf : D s.g f = 0) (cg : D s.g g = 0)
    (h : ∀ᶠ x in 𝓝 (X.cons (-1) 0), f x = 0 ∧ g x = 0) :
    ∃ a, s.Centered a f ∧ s.Centered a g := by
  obtain ⟨a, p⟩ := s.center_band h
  have e (x) (hx : x ∈ s.past a) : f x = 0 ∧ g x = 0 := by
    by_cases hn : x = 0
    · subst x; exact ⟨hf.1, hg.1⟩
    have hz := len_pos.mpr hn
    have hp : ang x ∈ s.past a := by rw [← s.smul_past hz, len_smul_ang]; exact hx
    obtain ⟨f0, g0⟩ := p (ang x) hp (len_ang hn)
    rw [← len_smul_ang x]
    change Gear.scale _ f _ = 0 ∧ Gear.scale _ g _ = 0
    rw [(hm _ hz).1, (hm _ hz).2]
    simp [f0, g0]
  exact ⟨a, ⟨sf, hf, fun hx => (e _ hx).1, cf⟩, ⟨sg, hg, fun hx => (e _ hx).2, cg⟩⟩

end Ctx

/-! ## Strip estimates -/

/-- Regular, with strip norm (order 0, strip 0) within budget. -/
structure Fits {E : Type} [Gear E] (r : ℝ) (f : E) : Prop where
  reg : Gear.C 0 f
  le : Gear.strip 0 0 f ≤ r

namespace Fits

variable {E F : Type} [Gear E] [Gear F] {a b : ℝ} {f g : E}

theorem pair (h : Fits a f) {v : F} (hv : Fits a v) : Fits a (f, v) :=
  ⟨h.reg.prod hv.reg, max_le h.le hv.le⟩

variable [AddCommGroup E] [Module ℝ E] [Gear.Lawful E]

theorem has (h : Fits a f) : Gear.Has 0 0 f := by simpa using h.reg.punc (n := 0)

theorem zero (ha : 0 ≤ a) : Fits a (0 : E) :=
  ⟨Gear.c_zero, by rwa [Gear.strip_zero]⟩

theorem sub (h : Fits a f) (k : Fits b g) : Fits (a + b) (f - g) :=
  ⟨h.reg.sub k.reg, (h.has.strip_sub k.has _).trans (add_le_add h.le k.le)⟩

end Fits

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} {f : ℋ (X d → E)} {a : ℝ}

theorem fits_of_frost {g : X d → E} {n : ℕ} (h : Frost n f g)
    (hf : Ev (Gear.C 0 f)) (hg : Gear.C 0 g)
    (ha : 0 < a) : Ev (Fits a (f - g)) := by
  have l : Gear.StripLim 0 f g := h.stripLim (by simp)
  have e : Ev (Gear.strip 0 0 (f - g) < a) := (l 0).eventually (gt_mem_nhds ha)
  evt [hf, e]
  exact ⟨hf.sub hg, e.le⟩

theorem LocalTiny.fits (h : LocalTiny f)
    (hf : Ev (Gear.C 0 f)) (ha : 0 < a) : Ev (Fits a f) := by
  have hfrost : Frost 0 f 0 := by
    intro y hy x cx
    refine ⟨fun _ le => ?_, contDiffAt_const, fun w le => ?_⟩
    · evt [hf, cx.ev (eventually_ne_nhds hy)] with hf n
      exact (hf.2 _ n).lower le
    · have : w = [] := by simpa using le
      subst w; exact h x hy cx
  simpa only [sub_zero] using fits_of_frost (n := 0) hfrost hf Gear.c_zero ha

end

/-! ## Regularity for strip estimates -/

namespace Ctx
variable (s : Ctx)

theorem frost₁ : Frost 1 s.g s.g := s.frost (s.low 1 _)

theorem S_frost : Frost 0 s.S s.S := by
  have b := (s.b_reg.lower zero_le).thaw.mom (s.frost zero_le) s.temporal_all
  exact frost_const.mpr fun x hx => (s.E_reg hx).sub (frost_const.mp b x hx)

theorem dD_reg {f : Met} (hf : Gear.C 1 f) :
    Gear.C 0 (dD s.g f s.S) :=
  ⟨dD_zero, frost_const.mp
    (Frost.dD s.frost₁ s.temporal_all (frost_const.mpr hf.2) s.S_frost)⟩

theorem D_reg {f : Met} (hf : Gear.C 1 f) :
    Gear.C 0 (D s.g f) :=
  ⟨D_zero, frost_const.mp (Frost.D s.frost₁ s.temporal_all (frost_const.mpr hf.2))⟩

theorem Z_reg {f : Vec} (hf : Gear.C 1 f) :
    Gear.C 0 (Z s.g f) :=
  ⟨Z_zero _, frost_const.mp (Frost.Z s.frost₁ s.temporal_all (frost_const.mpr hf.2))⟩

end Ctx

theorem C_good {n} {f : Met} (hf : Gear.C (n+1) f) : Gear.C n (Red.C f) :=
  ⟨C_zero, frost_const.mp (Frost.C (frost_const.mpr hf.2))⟩

theorem RegularGas.pack {d w} {k} {f : X d → X 3 → ℝ} (hf : RegularGas k w f) :
    Gear.C k (pack f) :=
  hf.toRepGas.glaze.mp hf.reg

/-! ## Mode fields of the frame -/

theorem color_mode {c : Color} {E : Type} [Gear E] [AddCommGroup E] [Module ℝ E]
    {f : c.V → E} (hf : Linear f)
    (h : ∀ v r, Gear.scale (Real.exp (-r)) (f v) = f (c.phase r v))
    (v) : Gear.Mode c.ω (f v) (f (c.J v)) := by
  intro t ht
  obtain ⟨r, rfl⟩ : ∃ r, t = Real.exp (-r) := ⟨-Real.log t, by rw [neg_neg, Real.exp_log ht]⟩
  rw [h, h, c.phase_apply, c.phase_apply, c.sq, hf, smul_neg, ← neg_smul, hf]
  simp [Real.log_exp, add_comm]

theorem gauge_mode {c : Color} {f : c.Field} (hf : c.IsField 1 f)
    {y z : Vec} (hm : Gear.Mode c.ω y z) (v) :
    Gear.Mode c.ω (Red.C (f v) - y) (Red.C (f (c.J v)) - z) := by
  have h : Gear.Mode c.ω (Red.C (f v)) (Red.C (f (c.J v))) := by
    refine color_mode (f := fun v => Red.C (f v)) ?_ ?_ v
    · intro u v a b
      dsimp only
      rw [hf.lin]
      exact funext fun _ => C_lin _ _ (hf.reg u) (hf.reg v)
    · intro u r
      rw [← C_scale (Real.exp_pos _), hf.dilation]
  intro t ht
  have e (f g : Vec) : Gear.scale t (f - g) = Gear.scale t f - Gear.scale t g := rfl
  rw [e, e, (h t ht).1, (h t ht).2, (hm t ht).1, (hm t ht).2]
  constructor <;> module

namespace Ctx

/-- Frame about which we vary. -/
@[expose] public def frame (s : Ctx) : Frame := ((s.g, s.β, Red.C s.g, s.S), s.b)

variable {s : Ctx} {c : Color} {a r : ℝ}

/-- Metric/launch, gauge, cap stress and gas variation. -/
def drive (h : c.Field) (f : c.Spectrum 4) (u : c.Spectrum 3)
    (Δ : c.Field) (v : c.V) (y : Vec) : Frame :=
  ((h v, c.test u v, Red.C (h v) - y, Δ v), c.test f v)

/-- Admissible regular variation. -/
structure Drive (s : Ctx) (w : Frame) : Prop where
  allowed : w.Allowed false lip
  reg : Gear.C s.n w

namespace SetUp
variable {h : c.Field} {f : c.Spectrum 4} {u : c.Spectrum 3} {Δ : c.Field}
    (p : s.SetUp a r h f u Δ)
include p

theorem mode {y z} (hm : Gear.Mode c.ω y z) (v : c.V) :
    Gear.Mode c.ω (drive h f u Δ v y) (drive h f u Δ (c.J v) z) :=
  ((color_mode p.metric.lin p.metric.dilation v).prod
    ((color_mode (Color.test_lin u)
      (fun v t => funext fun x => funext (p.launch.dilation v t x)) v).prod
      ((gauge_mode (p.metric.lower (s.low 1 _)) hm v).prod
        (color_mode p.cap.lin p.cap.dilation v)))).prod
    (color_mode (Color.test_lin f) p.gas.gear v)

theorem valid {y : Vec} (hy : Gear.C s.n y) (v) :
    s.Drive (drive h f u Δ v y) where
  allowed := by
    refine ⟨⟨p.metric.symm v, p.cap.symm v, ?_, by simp⟩, by simp⟩
    intro x hx
    change lip * len x ≤ x 0
    exact le_of_not_gt fun gt =>
      hx (p.support (by rw [← s.through_eq]; exact gt.le) v)
  reg := by
    have b := (p.gas.lower (s.le 0 _)).regular v
    have g := (p.launch.lower (s.le 0 _)).regular v
    have d := (p.metric.lower (s.le 1 _)).good v
    exact ⟨⟨d.lower (s.le 0 1), ⟨g.toRepGas, g.pack.2⟩, (C_good d).sub hy,
      (p.cap.lower (s.le 0 _)).good v⟩, b.toRepGas, b.pack.2⟩

theorem exact_launch (v) :
    pack (initial (c.test f v) - 2 * s.β * c.test u v) = 0 := by
  have e : initial (c.test f v) = 2 * s.β * c.test u v := by
    funext x q
    rw [initial, Color.test, p.launch_eq, smul_apply, smul_eq_mul]
    rfl
  rw [e, sub_self]; funext x
  simp [pack]

/-- Translate to the frame equations. In particular, gauge error
`C(h) - (C(h) - y)` is `y`, contributing `Z(y)`. -/
theorem response (v y) :
    s.frame.response s.g (drive h f u Δ v y) =
      (s.defect h f v - Δ v + Z s.g y,
        dD s.g (h v) s.S + D s.g (Δ v),
        c.test (s.residual h f) v, 0) := by
  rw [← p.exact_launch v, s.test_residual p.metric p.gas]
  conv => rhs; lhs; rhs; arg 2; rw [← sub_sub_cancel (Red.C (h v)) y]
  rfl

end SetUp

/-! ## Assembly -/

/-- Desired response: stress + gauge, minus stress divergence, zero gas errors. -/
def goal (s : Ctx) (m : Met) (y : Vec) : Frame.Resp :=
  (m + Z s.g y, -D s.g m, 0, 0)

/-- Closure of the responses in strip norm, for a pair at fixed frequency. -/
def Can (s : Ctx) (ω : ℝ) (F G : Frame.Resp) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A B : Frame,
    Gear.Mode ω A B ∧ s.Drive A ∧ s.Drive B ∧
    Fits ε (s.frame.response s.g A - F) ∧
    Fits ε (s.frame.response s.g B - G)

theorem Can.closed {ω} {F G : Frame.Resp}
    (h : ∀ δ : ℝ, 0 < δ → ∃ F' G', s.Can ω F' G' ∧ Fits δ (F - F') ∧ Fits δ (G - G')) :
    s.Can ω F G := by
  intro ε he
  obtain ⟨_, _, h', x, y⟩ := h _ (half_pos he)
  obtain ⟨A, B, e, a, b, r, t⟩ := h' _ (half_pos he)
  exact ⟨A, B, e, a, b,
    by simpa only [add_halves, sub_sub_sub_cancel_right] using r.sub x,
    by simpa only [add_halves, sub_sub_sub_cancel_right] using t.sub y⟩

theorem gas_fits
    {h : ℋ c.Field} {f : ℋ (c.Spectrum 4)} {u : ℋ (c.Spectrum 3)}
    (p : Ev (s.Ready a smallSeq h f u)) (v : c.V)
    {ε} (he : 0 < ε) : Ev (Fits ε (c.test (s.residual h f) v)) := by
  have t := test_pack_tiny (f := s.residual h f)
    (fun z => Switchboard.Tiny.of_le smallSeq_tiny (p.mono fun k => k.cost z)) v
  have r : Ev (RegularGas 0 4 (c.test (s.residual h f) v)) :=
    p.mono fun k => ((s.residual_reg k.metric k.gas).lower zero_le).regular v
  have F := t.fits (r.mono fun k => k.pack) he
  evt [r, F]
  exact ⟨⟨r.toRepGas, F.reg.2⟩, F.le⟩

variable {ω : ℝ} {y z : Vec}

/-- Colored target attainable, via `respond`, converting errors locally
tending to zero into smallness in strip. -/
theorem Can.target {m : c.Field} (hm : s.Target a m)
    (e : Gear.Mode c.ω y z) (hy : Gear.C s.n y) (hz : Gear.C s.n z) (v) :
    s.Can c.ω (s.goal (m v) y) (s.goal (m (c.J v)) z) := by
  intro ε he
  obtain ⟨h, f, u, Δ, p, t⟩ := s.respond hm
  have H v y : Ev (Fits ε (s.frame.response s.g (drive h f u Δ v y) - s.goal (m v) y)) := by
    have R := (t v).1.fits (by
      evt [p]
      exact ((((p.reg.good v).sub (p.cap.good v)).sub (hm.reg.good v)).lower zero_le)) he
    have T := (t v).2.fits (by
      evt [p]
      exact ((s.dD_reg ((p.metric.good v).lower (s.low 1 _))).add
        (s.D_reg ((p.cap.good v).lower (s.low 1 _)))).add
        (s.D_reg ((hm.reg.good v).lower (s.low 1 _)))) he
    have G := gas_fits (p.mono fun k => k.toReady) v he
    evt [p, R, T, G]
    rw [p.response, goal]
    simp only [Prod.mk_sub_mk, add_sub_add_right_eq_sub, sub_neg_eq_add, sub_zero]
    exact R.pair (T.pair (G.pair (Fits.zero he.le)))
  apply Ev.const_iff.mp
  evt [p, H v y, H (c.J v) z] with p Y Z
  exact ⟨_, _, p.mode e v, p.valid hy v, p.valid hz _, Y, Z⟩

variable {f g : Met}

theorem goal_blur (s : Ctx) (hf : Gear.C 1 f)
    (hb : ∀ k, Gear.C 1 (blur f k))
    (y : Vec) {ε} (he : 0 < ε) :
    Ev (Fits ε (s.goal f y - s.goal (blur f Cur.n) y)) := by
  have j := blur_frost hf
  have R := fits_of_frost (n := 1) j (.all ((hb _).lower zero_le)) (hf.lower zero_le) he
  have T := fits_of_frost (n := 0) (Frost.D s.frost₁ s.temporal_all j)
    (.all (s.D_reg (hb _))) (s.D_reg hf) he
  evt [R, T]
  have i : Fits ε (f - blur f Cur.n) := by
    simpa only [zero_add, zero_sub, neg_sub] using (Fits.zero le_rfl).sub R
  simp only [goal, Prod.mk_sub_mk, add_sub_add_right_eq_sub, neg_sub_neg, sub_zero]
  exact i.pair (T.pair ((Fits.zero he.le).pair (Fits.zero he.le)))

/-- Take the limit of the angular averages. -/
theorem Can.centered (hf : s.Centered a f) (hg : s.Centered a g)
    (h : Gear.Mode ω f g) (e : Gear.Mode ω y z) (hy : Gear.C s.n y) (hz : Gear.C s.n z) :
    s.Can ω (s.goal f y) (s.goal g z) := by
  have b (k) : s.Can ω (s.goal (blur f k) y) (s.goal (blur g k) z) ∧
      Gear.C 1 (blur f k) ∧ Gear.C 1 (blur g k) := by
    obtain ⟨c, M, v, rfl, t, r, u⟩ := blur_target hf hg h k
    rw [← r, ← u]
    exact ⟨target t e hy hz v, (t.reg.good _).lower (s.low 1 _), (t.reg.good _).lower (s.low 1 _)⟩
  refine closed (fun ε he => Ev.const_iff.mp ?_)
  evt [s.goal_blur (hf.reg.lower (s.low 1 _)) (fun k => (b k).2.1) y he,
       s.goal_blur (hg.reg.lower (s.low 1 _)) (fun k => (b k).2.2) z he] with x y
  exact ⟨_, _, (b Cur.n).1, x, y⟩

theorem Centered.goal {m} (hm : s.Centered a m)
    {ε} (he : 0 < ε) (hf : Gear.C ⊤ f) (hy : Gear.C (s.k 7) y)
    (h : Gear.strip 0 0 (f - Z s.g y - m) ≤ ε) :
    Fits ε ((f, 0) - s.goal m y) := by
  have r : Fits ε (f - Z s.g y - m) :=
    ⟨((hf.lower le_top).sub (s.Z_reg (hy.lower (s.low 1 _)))).sub (hm.reg.lower zero_le), h⟩
  rw [Ctx.goal, hm.conserved, neg_zero]
  change Fits ε (f - (m + Z s.g y), (0 : Frame.AuxError) - 0)
  rw [sub_add_eq_sub_sub_swap, sub_zero]
  exact r.pair (Fits.zero he.le)

/-- Approximate arbitrary smooth forcing via the center theorem. -/
theorem Can.smooth (hp : Pole s.g)
    (h : Gear.Mode ω f g) (sf : f.Symm) (sg : g.Symm)
    (hf : Gear.C ⊤ f) (hg : Gear.C ⊤ g) :
    s.Can ω (f, 0) (g, 0) := by
  refine closed (fun ε he => ?_)
  have big := s.big
  have hc : Gear.CSS s.g := fun _ ha => funext fun x => s.g_css x ha
  have fuel : Red.fuel (s.n + 6 + 10) ≤ s.reg := by
    apply le_trans _ s.ample
    unfold Red.fuel; omega
  obtain ⟨y, z, m, l, e, q, hy, hz, r₁, r₂, s₁, s₂, d₁, d₂, i, j, k⟩ :=
    Red.center (n := s.n + 6) (by omega)
      ⟨s.g_zero, fun _ hx => (s.temporal hx).smooth.lower (Nat.cast_le.mpr fuel)⟩
      hc s.temporal_all hp h sf sg hf hg he
  obtain ⟨a, M, L⟩ := s.centered_pair q r₁ r₂ s₁ s₂ d₁ d₂ i
  exact ⟨_, _, centered M L q e (hy.lower (s.le 0 7)) (hz.lower (s.le 0 7)),
    M.goal he hf hy j, L.goal he hg hz k⟩

/-- Mode density at this background. -/
public theorem dense (s : Ctx) (hp : Pole s.g) : s.frame.DenseModes s.n := by
  intro ω f g h sf sg hf hg ε he
  obtain ⟨A, B, e, a, b, r, t⟩ := Can.smooth hp h sf sg hf hg ε he
  exact ⟨A, B, e, a.allowed, b.allowed, a.reg, b.reg, r.le, t.le⟩

end Ctx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density
