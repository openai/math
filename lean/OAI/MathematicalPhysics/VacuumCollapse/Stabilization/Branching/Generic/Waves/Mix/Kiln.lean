module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Mix.Symbol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.March
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Mix

/-!
# Mixed wave equation: demodulation

Cd3, Cf, Hj2. The pointwise demodulation formula for a mixed
corrector. We include auxiliary parameters, which will let us vary
the state.

* `bounce`: nonlinear source, scaled, with perfect zero-scale limit.
* `spin`: remainder, also smooth at zero scale.
* `Cast`: input phases, state and physical waves (fields).
* `Cast.turn`: Picard improvement of a mixed physical wave, by
  dividing its residual by the principal wave symbol and subtracting.
* Demodulated `turn` is exactly `bounce + K⁻¹ • spin`.
* `Right`: a solution at a hyperpoint; `solve`: solver in a region,
  returning echoing supported waves (`Fired`).
* In the second part, retune to treat collective variations.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open _root_.Set _root_.Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ EAlg.Reduced Test SmoothBranching.CVec SmoothBranching.Generic.Waves.Focus
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed WaveFast

sb_fix_matrix

local notation "X" => V 4
local notation "H" => Ten ℂ

section

/-! ## Modulated scaled jets -/

def fire (t : ℝ) (ξ : Cov) (j : Jet2 H) : Jet2 H :=
  ((j.1.1, t • j.1.2 + Complex.I • modGrad ξ.1 j.1.1),
    (t^2 • j.2 + t • Complex.I • (crossJet ξ j.1).2) - topHess ξ.1 j.1.1)

lemma fire_zero (ξ j) : fire 0 ξ j = plane ξ.1 j.1.1 := by
  simp [fire, plane]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma fire_cd {x : E} {t : E → ℝ} {ξ : E → Cov} {j : E → Jet2 H}
    (ht : ContDiffAt ℝ ∞ t x) (hξ : ContDiffAt ℝ ∞ ξ x) (hj : ContDiffAt ℝ ∞ j x) :
    ContDiffAt ℝ ∞ (fun y => fire (t y) (ξ y) (j y)) x :=
  (hj.fst.fst.prodMk ((ht.smul hj.fst.snd).add
    ((cd_modGrad hξ.fst hj.fst.fst).const_smul _))).prodMk
    ((((ht.pow 2).smul hj.snd).add
      (ht.smul ((cd_crossJet hξ hj.fst).snd.const_smul _))).sub
      (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun k =>
        ((contDiffAt_pi.mp hξ.fst i).mul (contDiffAt_pi.mp hξ.fst k)).smul hj.fst.fst))

section
variable [UIdx]

private lemma iK_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (x : V) : K⁻¹ • iK • x = Complex.I • x := by
  rw [iK, mul_smul, Complex.coe_smul, inv_smul_smul₀ (ne_of_gt K_pos)]

private lemma iK2_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (x : V) : (K⁻¹)^2 • iK^2 • x = -x := by
  rw [iK, mul_pow, ← Complex.ofReal_pow, mul_smul, Complex.coe_smul,
    inv_pow, inv_smul_smul₀ (pow_ne_zero _ (ne_of_gt K_pos)), Complex.I_sq, neg_one_smul]

private lemma fire_scale (ξ : Cov) (j : Jet2 H) :
    scale K⁻¹ (j + iK • crossJet ξ j.1 +
      iK^2 • ((0, topHess ξ.1 j.1.1) : Jet2 H)) =
    fire K⁻¹ ξ j := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  all_goals simp only [scale_eq, scaleJ, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, fire, smul_zero, add_zero, smul_add]
  · simp [crossJet]
  · rw [iK_smul]; rfl
  · rw [iK2_smul, pow_two, mul_smul _ _ (iK • _), iK_smul, sub_eq_add_neg]

lemma fire_apply {x : X} {φ : X → ℝ} {a : X → H}
    (hp : ContDiffAt ℝ 2 φ x) (ha : ContDiffAt ℝ 2 a x) :
    scale K⁻¹ (j2 (modulate φ a) x) =
      tone (φ x) • fire K⁻¹ (jCov φ x) (j2 a x) := by
  rw [j2_modulate hp ha, scale_smul, ← fire_scale]
  rfl

end

/-! ## The smooth division functions -/

def slant {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (ξ : Cov) : Jet2 F →L[ℝ] Jet2 F :=
  LinearMap.toContinuousLinearMap {
    toFun := fun j => crossJet ξ j.1
    map_add' u v := by
      ext
      all_goals simp [crossJet, modGrad]
      abel
    map_smul' r j := by
      ext
      all_goals simp [crossJet, modGrad, smul_comm _ r] }

lemma slant_cd : ContDiff ℝ ∞ (slant (F := H)) :=
  contDiff_clm_apply_iff.mpr fun _ =>
    contDiff_iff_contDiffAt.mpr fun _ => cd_crossJet contDiffAt_id contDiffAt_const

def run (z : State) : Jet2 H →L[ℝ] H :=
  First.liftResid (form.lin z)

lemma run_cd {z} (h : Good (readU z)) : ContDiffAt ℝ ∞ run z :=
  (First.liftResid (I := SymIx)).contDiff.contDiffAt.comp z (lin_cd h)

/-- Frozen parameters of a mixed interaction. -/
abbrev Bake := State × Cov × Cov
def skew (b : Bake) : Cov := b.2.1 + b.2.2
def denom (b : Bake) : ℝ := symb (psym (readU b.1)) (skew b).1

structure Live (b : Bake) : Prop where
  good : Good (readU b.1)
  ne : denom b ≠ 0

lemma skew_cd : ContDiff ℝ ∞ skew :=
  contDiff_snd.fst.add contDiff_snd.snd

lemma Live.cd {b} (h : Live b) : ContDiffAt ℝ ∞ denom b :=
  cd_symb (psym_cd (readU.contDiff.contDiffAt.comp b contDiffAt_fst) h.good)
    skew_cd.fst.contDiffAt

lemma Live.eventually {b} (h : Live b) : ∀ᶠ c in 𝓝 b, Live c :=
  ((readU.continuous.comp continuous_fst).continuousAt.eventually (isOpen_good.mem_nhds h.good)).mp
    ((h.cd.continuousAt.eventually_ne h.ne).mono fun _ hn hg => ⟨hg, hn⟩)

def spin (s : ℝ × Bake) : Jet2 H →L[ℝ] H :=
  (-(denom s.2)⁻¹) •
    (s.1 • run s.2.1 + Complex.I • (run s.2.1).comp (slant (skew s.2)))

lemma Live.spin_cd {s} (h : Live s.2) : ContDiffAt ℝ ∞ spin s :=
  let r := (run_cd h.good).fun_comp s contDiffAt_snd.fst
  (((h.cd.inv h.ne).neg).fun_comp s contDiffAt_snd).smul
    ((contDiffAt_fst.smul r).add ((r.clm_comp
      ((slant_cd.comp skew_cd).contDiffAt.fun_comp s contDiffAt_snd)).const_smul _))

abbrev Pack := (ℝ × Bake) × Jet2 H × Jet2 H

def bounce (s : Pack) : H :=
  let b := s.1.2
  let t := s.1.1
  (-(denom b)⁻¹) •
    charge t b.1 (fire t b.2.1 s.2.1) (fire t b.2.2 s.2.2)

lemma Live.bounce_cd {s : Pack} (h : Live s.1.2) : ContDiffAt ℝ ∞ bounce s := by
  have b : ContDiffAt ℝ ∞ (fun x => x.1.2) s := contDiffAt_fst.snd
  have t : ContDiffAt ℝ ∞ (fun x => x.1.1) s := contDiffAt_fst.fst
  exact (((h.cd.inv h.ne).neg).fun_comp s b).smul
    (zipper.cd _ ((tax_cd h.good _).fun_comp s (t.prodMk b.fst))
      (fire_cd t b.snd.fst contDiffAt_snd.fst)
      (fire_cd t b.snd.snd contDiffAt_snd.snd))

lemma Live.bounce_zero [ReducedAPI] {b} (h : Live b) (j k) :
    bounce ((0, b), j, k) =
      crossC (readU b.1) b.2.1.1 b.2.2.1 j.1.1 k.1.1 := by
  simp only [bounce, fire_zero]
  exact charge_cross h.good _ _ _ _

section
variable [UIdx] {x : X} {φ ψ : X → ℝ} {u v : X → H} {b : Bake}

lemma Live.bounce_apply [ReducedAPI] (h : Live b) (hξ : jCov φ x = b.2.1)
    (hη : jCov ψ x = b.2.2) (hp : ContDiffAt ℝ 2 φ x) (hq : ContDiffAt ℝ 2 ψ x)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    (-(denom b)⁻¹) • K⁻¹^2 • untone (φ x + ψ x) •
        bill b.1 (j2 (modulate φ u) x) (j2 (modulate ψ v) x) =
      bounce ((K⁻¹, b), j2 u x, j2 v x) := by
  rw [smul_comm (K⁻¹^2) (untone _), ← charge_scale h.good,
    fire_apply hp hu, fire_apply hq hv, hξ, hη, charge,
    zipper.smul_left, zipper.smul_right, smul_smul (tone _) (tone _),
    ← tone_add, smul_smul (untone _), untone_mul_tone, one_smul]
  rfl

lemma Live.spin_apply (h : Live b) (hξ : jCov φ x = skew b)
    (hp : ContDiffAt ℝ 2 φ x) (hu : ContDiffAt ℝ 2 u x) :
    u x + (-(denom b)⁻¹) • K⁻¹^2 • untone (φ x) •
        run b.1 (j2 (modulate φ u) x) =
      K⁻¹ • spin (K⁻¹, b) (j2 u x) := by
  have hg : symb (form.lin b.1).toComplex.a (grad φ x) = denom b := by
    rw [denom, ← hξ]; rfl
  rw [run, First.liftResid_apply, resid_modulate hp hu,
    smul_smul (untone _), untone_mul_tone, one_smul, hξ, hg,
    smul_sub, iK2_smul, sub_neg_eq_add,
    smul_add (-(denom b)⁻¹), neg_smul _ (denom b • _), inv_smul_smul₀ h.ne,
    add_comm _ (-u x), add_neg_cancel_left, pow_two, mul_smul,
    smul_add K⁻¹ _ (iK • _), iK_smul, smul_comm (-(denom b)⁻¹) K⁻¹]
  rfl

end

/-! ## Auxiliary parameters and slice jets -/

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma jCov_add {φ ψ : X → ℝ} {x}
    (h : ContDiffAt ℝ 2 φ x) (k : ContDiffAt ℝ 2 ψ x) :
    jCov (φ + ψ) x = jCov φ x + jCov ψ x :=
  Prod.ext
    (funext fun _ => pd_add (h.differentiableAt (by decide)) (k.differentiableAt (by decide)))
    (funext fun i => funext fun j => pds_add (l := [i, j]) h k)

lemma j2_sub {u v : X → F} {x} (h : ContDiffAt ℝ 2 u x) (k : ContDiffAt ℝ 2 v x) :
    j2 (u-v) x = j2 u x - j2 v x :=
  Prod.ext (Prod.ext rfl
    (funext fun _ => pd_sub (h.differentiableAt (by decide)) (k.differentiableAt (by decide))))
    (funext fun i => funext fun j => pds_sub (l := [i, j]) h k)

abbrev slice {A B : Type} (f : A × X → B) (p : A × X) :=
  fun x => f (p.1, x)

def jp (i : Fin 4) (f : E × X → F) (p : E × X) := pd i (slice f p) p.2

def joint (f : E × X → F) (p : E × X) := j2 (slice f p) p.2

def phaseJ (φ : E × X → ℝ) (p : E × X) := jCov (slice φ p) p.2

lemma slice_cd {f : E × X → F} {p} {n : ℕ∞ω} (h : ContDiffAt ℝ n f p) :
    ContDiffAt ℝ n (slice f p) p.2 :=
  h.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)

lemma jp_eq {f : E × X → F} {p} (h : DifferentiableAt ℝ f p) (i : Fin 4) :
    jp i f p = fderiv ℝ f p (0, Pi.single i 1) :=
  DFunLike.congr_fun (h.hasFDerivAt.comp p.2 (f := fun x => (p.1, x))
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id ..))).fderiv _

variable {b : Budget} {A : Hy ℝ} {f : Hy (E × X → F)} {p : Hy (E × X)}

lemma jp_all (h : AllJetAt b A f p) (i : Fin 4) : AllJetAt b A (jp i f) p := by
  refine (h.fderiv.map (ContinuousLinearMap.apply ℝ _ (0, Pi.single i 1))).congr ?_
  filter_upwards [(h 1).cd] with _ hp
  filter_upwards [hp.eventually (by decide)] with q hq using jp_eq (hq.differentiableAt (by decide)) i

lemma joint_all (h : AllJetAt b A f p) : AllJetAt b A (joint f) p :=
  AllJetAt.prodMk (h.prodMk (.pi fun i => jp_all h i))
    (.pi fun i => .pi fun j => jp_all (jp_all h j) i)

lemma phaseJ_all {φ : Hy (E × X → ℝ)} (h : AllJetAt b A φ p) : AllJetAt b A (phaseJ φ) p :=
  (joint_all h).fst.snd.prodMk (joint_all h).snd

end

/-! ## Turning the corner -/

abbrev Tune (E : Type) := E × X → H

structure Cast (E : Type) where
  φ : E × X → ℝ
  ψ : E × X → ℝ
  z : E × X → State
  f : Tune E
  g : Tune E

namespace Cast

variable (c : Cast E)

def χ := c.φ + c.ψ

def bake (p : E × X) : Bake := (c.z p, phaseJ c.φ p, phaseJ c.ψ p)

def d := denom ∘ c.bake

def res (m : Tune E) (p : E × X) : H :=
  run (c.z p) (joint m p) + bill (c.z p) (joint c.f p) (joint c.g p)

section
variable [UIdx]

abbrev A := demod c.φ c.f
abbrev B := demod c.ψ c.g
abbrev lift := demod c.χ (F := H)

def press (p : E × X) : ℝ × Bake := (K⁻¹, c.bake p)

def pack (p : E × X) : Pack := (c.press p, joint c.A p, joint c.B p)

def turn (m : Tune E) (p : E × X) : H :=
  m p + (-(c.d p)⁻¹) • K⁻¹^2 • c.res m p

def recoil (a : Tune E) (p : E × X) : H :=
  K⁻¹ • spin (c.press p) (joint a p)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma replay (φ : E × X → ℝ) (u : Tune E) (p) :
    modulate (slice φ p) (slice (demod φ u) p) = slice u p :=
  modulate_demod _ _

variable {c} {p : E × X} {m : Tune E}

lemma recoil_sub {a b : Tune E} (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p) :
    c.recoil a p - c.recoil b p = c.recoil (a-b) p := by
  rw [recoil, recoil, recoil, ← smul_sub, ← map_sub,
    show joint (a-b) p = joint a p - joint b p from j2_sub (slice_cd ha) (slice_cd hb)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma turn_eq :
    c.lift (c.turn m) p =
      c.lift m p + (-(c.d p)⁻¹) • K⁻¹^2 • c.lift (c.res m) p := by
  rw [lift, demod, turn, smul_add, smul_comm (untone _) (-_), smul_comm (untone _) (K⁻¹^2)]
  rfl

lemma turn_apply [ReducedAPI] (h : Live (c.bake p))
    (hp : ContDiffAt ℝ 2 c.φ p) (hq : ContDiffAt ℝ 2 c.ψ p)
    (ha : ContDiffAt ℝ 2 c.A p) (hb : ContDiffAt ℝ 2 c.B p)
    (hm : ContDiffAt ℝ 2 (c.lift m) p) :
    c.lift (c.turn m) p =
      bounce (c.pack p) + c.recoil (c.lift m) p := by
  have f := h.bounce_apply rfl rfl (slice_cd hp) (slice_cd hq) (slice_cd ha) (slice_cd hb)
  have e : jCov (slice c.χ p) p.2 = skew (c.bake p) := jCov_add (slice_cd hp) (slice_cd hq)
  have t := h.spin_apply e (slice_cd (hp.add hq)) (slice_cd hm)
  rw [A, B, replay, replay] at f
  rw [lift, replay] at t
  rw [turn_eq]
  conv_lhs => rhs; rhs; rhs; rw [lift, demod, res]
  rw [smul_add, smul_add, smul_add, ← add_assoc, add_comm]
  exact congrArg₂ (·+·) f t

end

end Cast

/-! ## Joint estimates -/

lemma limit {F : Type} [NormedAddCommGroup F] [ProperSpace F] {x : Hy F}
    (h : ‖x‖ ≲[.base] 1) : ∃ y, Near (𝓝 y) x := by
  obtain ⟨C, _, h⟩ := Budget.bound_base.mp h
  refine exists_near_of_norm_le (C := C) ?_
  simpa using h

lemma wavelength : Near (𝓝 0) K⁻¹ :=
  (near_atTop.mpr fun (y : ℝ) => (huge_K y (.const _)).mono fun h => h.le).map tendsto_inv_atTop_zero

lemma wave_cost {b : Budget} : K⁻¹ ≲[b] 1 :=
  .of_le (.of_forall (inv_nonneg.mpr K_pos.le)) (.of_forall (inv_le_one_of_one_le₀ one_le_K))

lemma cd_ev {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : Hy E}
    {b : Budget} {A : Hy ℝ} {u : Hy (E → F)} (h : AllJetAt b A u p) (k : ℕ) :
    Ev (∀ᶠ q in 𝓝 p, ContDiffAt ℝ k u q) :=
  (h k).cd.mono fun hq => hq.eventually (by simp)

structure Heat (c : Hy (Cast E)) (p : Hy (E × X)) : Prop where
  phase : AllJetAt .base 1 c.φ p
  pitch : AllJetAt .base 1 c.ψ p
  state : AllJetAt .base 1 c.z p
  live : ∃ b, Near (𝓝 b) (c.bake p) ∧ Live b

namespace Heat

variable {c : Hy (Cast E)} {p : Hy (E × X)} (h : Heat c p)
include h

lemma key : AllJetAt .base 1 c.χ p := h.phase.add h.pitch

lemma bake : AllJetAt .base 1 c.bake p :=
  h.state.prodMk ((phaseJ_all h.phase).prodMk (phaseJ_all h.pitch))

lemma d : AllJetAt .base 1 c.d p :=
  let ⟨_, hp, l⟩ := h.live
  h.bake.comp_left (.of_near l.cd hp)

lemma inv : AllJetAt .base 1 (fun y => (c.d y)⁻¹) p :=
  let ⟨_, hp, l⟩ := h.live
  h.bake.comp_left (.of_near (l.cd.inv l.ne) hp)

lemma eventuallyLive : Ev (∀ᶠ q in 𝓝 p, Live (c.bake q)) := by
  obtain ⟨b, hp, l⟩ := h.live
  filter_upwards [hp.ev l.eventually, (h.bake 0).cd] with _ l hb
  exact hb.continuousAt.eventually l.eventually

lemma press : AllJetAt .base 1 c.press p := by
  refine AllJetAt.prodMk (.const ?_) h.bake
  apply Budget.bound_base.mpr
  simpa [Bound] using Budget.bound_base.mp wave_cost

lemma runner : AllJetAt .base 1 (spin ∘ c.press) p :=
  let ⟨_, hp, l⟩ := h.live
  h.press.comp_left (.of_near l.spin_cd (wavelength.prodMk hp))

end Heat

structure Fit (c : Hy (Cast E)) (p : Hy (E × X)) : Prop extends Heat c p where
  left : AllJetAt .base 1 c.A p
  right : AllJetAt .base 1 c.B p

namespace Fit

variable {c : Hy (Cast E)} {p : Hy (E × X)} (h : Fit c p)
include h

lemma pack : AllJetAt .base 1 c.pack p :=
  h.press.prodMk ((joint_all h.left).prodMk (joint_all h.right))

lemma hot : ∃ s : Pack, Near (𝓝 s) (c.pack p) ∧ Live s.1.2 ∧ s.1.1 = 0 := by
  obtain ⟨b, hp, l⟩ := h.live
  obtain ⟨a, ha⟩ := limit h.pack.snd.val
  exact ⟨_, (wavelength.prodMk hp).prodMk ha, l, rfl⟩

lemma source : AllJetAt .base 1 (bounce ∘ c.pack) p :=
  let ⟨_, hs, l, _⟩ := h.hot
  h.pack.comp_left (.of_near l.bounce_cd hs)

variable {A : Hy ℝ} {m : Hy (Tune E)}

lemma recoil (hm : AllJetAt .base A m p) :
    AllJetAt .base (K⁻¹ * A) (c.recoil m) p :=
  ((h.runner.clm_apply (joint_all hm)).mono (.mul_left .rfl .rfl)).const_smul .rfl

lemma turn [ReducedAPI] (hm : AllJetAt .base A (c.lift m) p) :
    Ev (c.lift (c.turn m) =ᶠ[𝓝 p] bounce ∘ c.pack + c.recoil (c.lift m)) := by
  filter_upwards [h.eventuallyLive, cd_ev h.phase 2, cd_ev h.pitch 2,
    cd_ev h.left 2, cd_ev h.right 2, cd_ev hm 2] with _ a b d f g j
  filter_upwards [a, b, d, f, g, j] with _ a b d f g j using Cast.turn_apply a b d f g j

lemma turn_all [ReducedAPI] (hm : AllJetAt .base 1 (c.lift m) p) :
    AllJetAt .base 1 (c.lift (c.turn m)) p :=
  (h.source.add ((h.recoil hm).mono (.mul_left wave_cost .rfl))).congr (h.turn hm)

lemma approach [ReducedAPI] (hm : AllJetAt .base 1 (c.lift m) p) :
    AllJetAt .base K⁻¹ (c.lift (c.turn m) - bounce ∘ c.pack) p := by
  have r := h.recoil hm
  simp only [mul_one] at r
  refine r.congr ?_
  filter_upwards [h.turn hm] with _ e
  filter_upwards [e] with q eq
  rw [Pi.sub_apply, eq, Pi.add_apply, add_sub_cancel_left]

lemma contract [ReducedAPI] {m' : Hy (Tune E)}
    (hm : AllJetAt .base 1 (c.lift m) p)
    (hm' : AllJetAt .base 1 (c.lift m') p)
    (hs : AllJetAt .base A (c.lift m - c.lift m') p) :
    AllJetAt .base (K⁻¹ * A) (c.lift (c.turn m) - c.lift (c.turn m')) p := by
  refine (h.recoil hs).congr ?_
  filter_upwards [h.turn hm, h.turn hm', cd_ev hm 2, cd_ev hm' 2] with _ e e' ha hb
  filter_upwards [e, e', ha, hb] with q e e' a b
  rw [Pi.sub_apply, e, e', Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]
  exact Cast.recoil_sub a b

end Fit

/-! ## Picard iteration -/

def Cast.step [UIdx] (c : Cast E) : ℕ → Tune E
  | 0 => 0
  | n+1 => c.turn (c.step n)

def Cast.gap [UIdx] (c : Cast E) (m : Tune E) := c.lift (c.turn m) - c.lift m

section
variable [ReducedAPI] {c : Hy (Cast E)} {p : Hy (E × X)} (h : Fit c p)
include h

lemma Fit.step (n : ℕ) : AllJetAt .base 1 (c.lift (c.step n)) p := by
  induction n with
  | zero =>
    refine AllJetAt.zero.congr (.of_forall <| Eventually.of_forall fun _ => ?_)
    rw [Cast.step, Cast.lift, demod, Pi.zero_apply, smul_zero]
  | succ n ih =>
    simp only [Cast.step]
    exact h.turn_all ih

lemma Fit.gap (n : ℕ) : AllJetAt .base (K⁻¹ ^ n) (c.gap (c.step n)) p := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact (h.turn_all (h.step 0)).sub (h.step 0)
  | succ n ih =>
    simp only [pow_succ', Cast.step]
    exact h.contract (h.turn_all (h.step n)) (h.step n) ih

end

/-- All orders, at one hyperpoint. -/
structure Right (c : Hy (Cast E)) (m : Hy (Tune E)) (p : Hy (E × X)) : Prop extends Fit c p where
  amp : AllJetAt .base 1 (c.lift m) p
  quick : ∃ a : Hy ℝ, a ≺[poly] 1 ∧ AllJetAt poly a (c.res m) p

variable {c : Hy (Cast E)} {p : Hy (E × X)} {m : Hy (Tune E)}

lemma restore {A : Hy ℝ} {φ : Hy (E × X → ℝ)}
    (h : AllJetAt .base 1 φ p) (ha : AllJetAt poly A (demod φ m) p) :
    AllJetAt poly A m p := by
  simpa only [modulate_demod] using modulate_all (h.mono_budget poly.base_le) ha

lemma Right.tune (h : Right c m p) : AllJetAt poly 1 m p :=
  restore h.toFit.key (h.amp.mono_budget poly.base_le)

lemma Fit.res_of_gap (h : Fit c p) {a : Hy ℝ} (g : AllJetAt poly a (c.gap m) p) :
    AllJetAt poly a (c.res m) p := by
  refine restore h.key ?_
  have d := h.d.mono_budget poly.base_le
  have sq : K^2 ≲[poly] 1 := (Budget.PowClosed.const 2) K_poly
  refine (((d.neg.smul g).mono (.mul_left .rfl .rfl)).const_smul sq
    |>.mono (.mul_left .rfl .rfl)).congr ?_
  filter_upwards [h.eventuallyLive] with _ l
  filter_upwards [l] with q l
  have dn : c.d q ≠ 0 := l.ne
  rw [Cast.gap, Pi.sub_apply, Cast.turn_eq, add_sub_cancel_left,
    ← inv_neg, smul_inv_smul₀ (neg_ne_zero.mpr dn),
    inv_pow, smul_inv_smul₀ (pow_ne_zero _ K_pos.ne')]

/-! ## Passing to infinite accuracy -/

private def test (n : ℕ) (a : ℝ) (f : Tune E) (p : E × X) :=
  ContDiffAt ℝ n f p ∧ jnorm n f p ≤ |a|

private lemma test_finite {a : Hy ℝ} (h : AllJetAt .base a m p) (n : ℕ) :
    Ev (test n (March.loss*a) m p) := by
  obtain ⟨_, _, g⟩ := Budget.bound_base.mp (h n).bound
  filter_upwards [g, (h n).cd, March.loss_huge _ (.const _)] with _ g d l
  refine ⟨d, (le_abs_self _).trans (g.trans ?_)⟩
  rw [abs_mul, abs_of_pos March.loss_pos]
  gcongr

private lemma test_limit {a : Hy ℝ} {n : Hy ℕ} (hn : Near atTop n)
    (h : Ev (test n a m p)) : AllJetAt .base a m p :=
  fun k => (JetAt.of_bound (.abs (.refl _)) h).of_le (near_atTop.mp hn k)

/-- A relevant mixed point through the cap. -/
def On (U : Set X) (x : Hy X) := Ev (x ∈ U) ∧ x 0 ≲ 1

private def grade [UIdx] (c : Cast E) (n : ℕ) (x : X) :=
  let m := c.step n
  test n March.blur (c.lift m - bounce ∘ c.pack) (0, x) ∧
  test n (March.error n) (c.gap m) (0, x)

private lemma Fit.limit {n : Hy ℕ} {x : Hy X}
    (h : Fit c (0, x)) (hn : Near atTop n)
    (g : Ev (grade c n x)) : Right c (c.step n) (0, x) := by
  refine ⟨h, ?_, March.error n, March.error_tiny hn,
    h.res_of_gap ((test_limit hn g.right).mono_budget poly.base_le)⟩
  have a := test_limit hn g.left
  have b : March.blur ≲[.base] 1 := Budget.bound_base.mpr March.blur_small.bound
  refine ((a.mono b).add h.source).congr (.of_forall <| Eventually.of_forall fun q => ?_)
  simp only [Pi.sub_apply, sub_add_cancel]

theorem step_right [ReducedAPI] (U : Set X) (h : ∀ x : Hy X, On U x → Fit c (0, x)) :
    ∃ n : Hy ℕ, ∀ x : Hy X, On U x → Right c (c.step n) (0, x) := by
  have tr (n : ℕ) : Ev (∀ x : X, x ∈ U ∧ |x 0| ≤ n → grade c (n+1) x) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have b : x 0 ≲ 1 := by
      refine ⟨n+1, by positivity, ?_⟩
      filter_upwards [hx] with _ i
      rw [abs_one, mul_one]
      exact i.2.trans (le_add_of_nonneg_right zero_le_one)
    have f := h x ⟨hx.left, b⟩
    have a := f.approach (f.step n)
    simp only [← Cast.step.eq_2] at a
    exact (test_finite a _).and (test_finite (f.gap (n+1)) _)
  obtain ⟨n, hn, hg⟩ := overspill
    (fun n => ∀ x : X, x ∈ U ∧ |x 0| ≤ n → grade c (n+1) x) tr
  have t : Near atTop (n+1) :=
    near_atTop.mpr fun _ => (near_atTop.mp hn _).mono fun k => Nat.le_succ_of_le k
  refine ⟨n+1, fun x hx => (h x hx).limit t ?_⟩
  obtain ⟨C, _, b⟩ := hx.2
  obtain ⟨m, hm⟩ := exists_nat_gt C
  filter_upwards [hg, hx.1, b, near_atTop.mp hn m] with _ i e b k
  rw [abs_one, mul_one] at b
  exact i _ ⟨e, b.trans (hm.le.trans (by exact_mod_cast k))⟩

/-! ## Locality and echoes -/

def Rings {F : Type} (t : X) (L : E → E) (f : E × X → F) : Prop :=
  ∀ s x, f (s, x+t) = f (L s, x)

section
omit [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma jet_eq {u v : X → F} {x} (h : u =ᶠ[𝓝 x] v) :
    j2 u x = j2 v x :=
  Prod.ext (Prod.ext h.self_of_nhds (funext fun _ => h.pd_eq))
    (funext fun i => funext fun j => h.pds_eq (l := [i, j]))

lemma jet_zero {u : X → F} {x} (h : u =ᶠ[𝓝 x] 0) : j2 u x = 0 :=
  (jet_eq h).trans <| Prod.ext (Prod.ext rfl (funext fun _ => pd_zero))
    (funext fun i => funext fun j => pds_zero (l := [i, j]))

lemma jet_shift (u : X → F) (x t) :
    j2 (fun y => u (y+t)) x = j2 u (x+t) := by
  have e (v : X → F) i : pd i (fun y => v (y+t)) = fun y => pd i v (y+t) :=
    funext fun _ => DFunLike.congr_fun (fderiv_comp_add_right t) _
  refine Prod.ext (Prod.ext rfl (funext fun _ => congrFun (e ..) _))
    (funext fun i => funext fun j => ?_)
  change pd i (pd j (fun y => u (y+t))) x = pd i (pd j u) (x+t)
  rw [e, e]

variable {t : X} {L : E → E}

lemma Rings.joint {f : E × X → F} (h : Rings t L f) : Rings t L (joint f) := by
  intro s x
  change j2 (fun y => f (s, y)) (x+t) = j2 (fun y => f (L s, y)) x
  rw [← jet_shift, funext (h s)]

lemma Rings.phase {φ : E × X → ℝ} (h : Rings t L φ) : Rings t L (phaseJ φ) :=
  fun s x => congrArg (fun j => (j.1.2, j.2)) (h.joint s x)

structure Echoes (t : X) (L : E → E) (d : Cast E) : Prop where
  z : Rings t L d.z
  φ : Rings t L d.φ
  ψ : Rings t L d.ψ
  f : Rings t L d.f
  g : Rings t L d.g

lemma Echoes.step [UIdx] {d : Cast E} (h : Echoes t L d) (n : ℕ) : Rings t L (d.step n) := by
  induction n with
  | zero =>
    rw [Cast.step]
    exact fun _ _ => rfl
  | succ n ih =>
    rw [Cast.step]
    intro s x
    simp only [Cast.turn, Cast.res, Cast.d, Function.comp_apply, Cast.bake]
    rw [ih s x, h.z s x, h.φ.phase s x, h.ψ.phase s x, ih.joint s x, h.f.joint s x, h.g.joint s x]

end

lemma bill_zero {j k} (z : State) (h : j = 0 ∨ k = 0) : bill z j k = 0 := by
  unfold bill
  rcases h with rfl | rfl
  · rw [← zero_smul ℂ (0 : Jet2 H), zipper.smul_left, zero_smul]
  · rw [← zero_smul ℂ (0 : Jet2 H), zipper.smul_right, zero_smul]

section
omit [NormedAddCommGroup E] [NormedSpace ℝ E]

def Apart (d : Cast E) (s : E) (x : X) :=
  (fun y => d.f (s, y)) =ᶠ[𝓝 x] 0 ∨ (fun y => d.g (s, y)) =ᶠ[𝓝 x] 0

lemma Apart.eventually {d : Cast E} {s x} (h : Apart d s x) :
    ∀ᶠ y in 𝓝 x, Apart d s y := by
  rcases h with h | h
  · exact h.eventually_nhds.mono fun _ => Or.inl
  · exact h.eventually_nhds.mono fun _ => Or.inr

lemma Apart.step [UIdx] {d : Cast E} {s x} (h : Apart d s x) (n : ℕ) :
    d.step n (s, x) = 0 := by
  induction n generalizing x with
  | zero => rw [Cast.step, Pi.zero_apply]
  | succ n ih =>
    have e : joint (d.step n) (s, x) = 0 := jet_zero (h.eventually.mono fun _ => ih)
    rw [Cast.step, Cast.turn, ih h, Cast.res, e, map_zero, bill_zero, zero_add, zero_add,
      smul_zero, smul_zero]
    exact h.imp jet_zero jet_zero

end

lemma Right.congr {m' : Hy (Tune E)} (h : Right c m p) (e : Ev (m' =ᶠ[𝓝 p] m)) :
    Right c m' p := by
  obtain ⟨a, t, r⟩ := h.quick
  refine ⟨h.toFit, h.amp.congr ?_, a, t, r.congr ?_⟩
  · filter_upwards [e] with _ e
    filter_upwards [e] with q eq
    rw [Cast.lift, demod, demod, eq]
  · filter_upwards [e] with _ e
    filter_upwards [e.eventually_nhds] with q eq
    have j : joint m' q = joint m q :=
      jet_eq ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually eq)
    rw [Cast.res, Cast.res, j]

/-- Output of the complex mixed solver, supported in `S` and with
equation in `U`. -/
structure Fired (t : X) (L : E → E) (U S : Set X)
    (c : Hy (Cast E)) (m : Hy (Tune E)) : Prop where
  rings : Ev (Rings t L m)
  support : Ev (∀ x ∉ S, ∀ s, m (s, x) = 0)
  right : ∀ x : Hy X, On U x → Right c m (0, x)

theorem solve [ReducedAPI] {t : X} {L : E → E} {U S D : Set X}
    (echo : Ev (Echoes t L c)) (sigma : ∀ x, x+t ∈ S ↔ x ∈ S)
    (openD : IsOpen D) (sub : U ⊆ D)
    (apart : Ev (∀ x ∈ D, x ∉ S → ∀ s, Apart c s x))
    (fit : ∀ x : Hy X, On U x → Fit c (0, x)) :
    ∃ m : Hy (Tune E), Fired t L U S c m := by
  classical
  obtain ⟨n, hn⟩ := step_right U fit
  refine ⟨fun q => if q.2 ∈ S then c.step n q else 0, ?_, ?_, ?_⟩
  · filter_upwards [echo] with _ e s x
    simp only [sigma, e.step n s x]
  · exact .of_forall (fun _ h _ => ite_eq_right h)
  · intro x hx
    refine (hn x hx).congr ?_
    filter_upwards [apart, hx.1] with _ a xU
    filter_upwards [continuous_snd.continuousAt.eventually (openD.mem_nhds (sub xU))]
      with q qD
    by_cases h : q.2 ∈ S
    · exact ite_eq_left h
    · exact (ite_eq_right h).trans ((a _ qD h q.1).step n).symm

/-! ## Leading interaction, zeroth order -/

lemma Heat.error (h : Heat c p)
    (q : ∃ a : Hy ℝ, a ≺[poly] 1 ∧ AllJetAt poly a (c.res m) p) :
    AllJetAt .base K⁻¹ (c.gap m) p := by
  obtain ⟨a, t, r⟩ := q
  have y : AllJetAt .base 1 (c.lift (c.res m)) p := by
    intro k
    have j := demod_all (h.key.mono_budget poly.base_le) r k
    have b : jnorm k (c.lift (c.res m)) p ≺[poly] 1 := fun e => t (e.trans j.bound)
    exact ⟨j.cd, Budget.bound_base.mpr b.strict.bound⟩
  have sq : K⁻¹^2 ≲[.base] K⁻¹ := by
    simp only [pow_two]
    exact .mul_left wave_cost .rfl
  have j := y.const_smul sq
  simp only [mul_one] at j
  refine ((h.inv.neg.smul j).mono (.mul_left .rfl .rfl)).congr ?_
  exact .of_forall <| Eventually.of_forall fun _ => by
    rw [Cast.gap, Pi.sub_apply, Cast.turn_eq, add_sub_cancel_left]

variable [ReducedAPI]

lemma Right.approach (h : Right c m p) :
    AllJetAt .base K⁻¹ (c.lift m - bounce ∘ c.pack) p :=
  ((h.toFit.approach h.amp).sub (h.error h.quick)).congr
    (.of_forall <| Eventually.of_forall fun _ => by simp [Cast.gap])

lemma Right.leading (h : Right c m p)
    {u ξ η a b}
    (hz : Near (𝓝 u) (readU (c.z p)))
    (hξ : Near (𝓝 ξ) (phaseJ c.φ p).1) (hη : Near (𝓝 η) (phaseJ c.ψ p).1)
    (ha : Near (𝓝 a) (c.A p)) (hb : Near (𝓝 b) (c.B p)) :
    Near (𝓝 (crossC u ξ η a b)) (c.lift m p) := by
  obtain ⟨⟨⟨t, g⟩, j, k⟩, hs, l, rfl⟩ := h.hot
  rw [hz.unique (hs.fst.snd.fst.map readU.continuous.continuousAt),
    hξ.unique hs.fst.snd.snd.fst.fst, hη.unique hs.fst.snd.snd.snd.fst,
    ha.unique hs.snd.fst.fst.fst, hb.unique hs.snd.snd.fst.fst,
    ← l.bounce_zero]
  have e : Near (𝓝 0) ((c.lift m - bounce ∘ c.pack) p) := by
    simp only [near_nhds_iff, dist_zero_right]
    exact (Budget.bound_base.mp h.approach.val).trans_strict (near_zero_iff.mp wavelength)
  simpa only [zero_add, Pi.sub_apply, Function.comp_apply, sub_add_cancel]
    using e.add (hs.map l.bounce_cd.continuousAt)

end

/-!
# The collective variation of a mixed packet

Cd3-4, Cf, Hj2. For the mode test the sum of the tags is read in
terms of differentiation of carrier waves. To propagate this to a
mixed packet:

* restrict the solver's auxiliary parameters to a **line**, with
  direction of size K;
* **retune**: demodulate with the phases displayed by the carriers,
  which now move.
* Read off the mixed amplitude and its tangent from demodulation.

The tangent needs to be bounded smoothly in spacetime. We get a
crude bound with an extra factor K. But the demodulation formula
still holds with the new phases. By carrier display the two input
demodulations have bounded tangents. So the smooth interaction term
has a bounded tangent too, and the correction term carries an extra
1/K, hence also has bounded tangent. This boosts the crude estimate.
Applying the formula again yields even the leading interaction,
through first order.

Here we work locally with one cast (one of the two possible phases).
-/

open Branching.Wedge SmoothBranching.Wedge

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Lines and tangent jets -/

abbrev bend {G : Type} (f : Sample → G) := fun s x => f (s, x)

def ray (e : E) (p : Sample) := (p.1 • e, p.2)

lemma origin (e : E) (x : X) : ray e (0, x) = (0, x) :=
  Prod.ext (zero_smul _ _) rfl

variable {b : Budget} {a w : Hy ℝ} {x : Hy X}

lemma center (p : Hy E) : AllJetAt b 1 (fun y => y-p) p := by
  simp only [sub_eq_neg_add]
  refine AllJetAt.comp_add_left (f := fun y => y) (-p) (.id ?_)
  simp only [neg_add_cancel, norm_zero]
  exact .zero

lemma ray_tan {e : Hy E} {f : Hy (E × X → F)}
    (he : ‖e‖ ≲[b] w) (h : AllJetAt b a f (0, x)) :
    TJetAt b w a (bend (f ∘ ray e)) x := by
  refine TJetAt.comp_centered (f := bend (ray e)) (.stationary ?_) ?_
  · simpa only [bend, origin]
  simp only [bend, ray, zero_smul, Prod.mk_sub_mk, sub_zero]
  refine TJetAt.prodMk ?_ (.stationary (center x))
  have k : AllJetAt b (w*1) (fun _ => e) x := by
    simp only [mul_one]
    exact .const he
  simpa only [zero_add] using TJetAt.linearize .zero k

lemma ray_all {e : Hy E} {f : Hy (E × X → F)}
    (he : ‖e‖ ≲[b] 1) (h : AllJetAt b a f (0, x)) :
    AllJetAt b a (f ∘ ray e) (0, x) := by
  refine AllJetAt.comp_centered (f := ray e) (by simpa only [origin]) ?_
  simp only [ray, zero_smul, Prod.mk_sub_mk, sub_zero]
  have k := center (b := b) ((0 : ℝ), x)
  have k' := k.fst
  simp only [Prod.fst_sub, sub_zero] at k'
  exact ((k'.smul (.const he)).mono (.mul_left .rfl .rfl)).prodMk k.snd

lemma tangent {f : Hy (Sample → F)} (h : AllJetAt b a f (0, x)) :
    TJetAt b 1 a (bend f) x := by
  have idn (y : Sample) : ray (1 : ℝ) y = y := by simp [ray]
  simpa only [Function.comp_def, idn] using ray_tan (e := 1) (.const _) h

lemma oneK : 1 ≲[b] K := .of_le (.of_forall zero_le_one) (.of_forall one_le_K)

lemma drift {φ : Hy (Sample → ℝ)} (h : AllJetAt .base 1 φ (0, x))
    (z : Ev (bend φ 0 =ᶠ[𝓝 x] 0)) :
    TJetAt .base K 1 (bend (tone ∘ φ)) x := by
  have k := h.const_smul (c := K) .rfl
  simp only [mul_one, smul_eq_mul] at k
  have d := tangent k
  have a : TJetAt .base K 1 (bend (fun y => K * φ y)) x := by
    refine ⟨d.cd, AllJetAt.zero.congr ?_, ?_⟩
    · filter_upwards [z] with _ e
      filter_upwards [e] with y he
      change K * bend φ 0 y = 0
      rw [he, Pi.zero_apply, mul_zero]
    · simpa only [one_mul, mul_one] using d.tan
  obtain ⟨y, hy⟩ := limit a.base.val
  exact a.smooth
    ((Complex.ofRealCLM.contDiff.mul (contDiff_const (c := Complex.I))).cexp.contDiffAt) hy

/-! ## The tangent bootstrap -/

structure High (c : Hy (Cast ℝ)) (m : Hy (Tune ℝ)) (x : Hy X) : Prop
    extends Heat c (0, x) where
  left : TJetAt .base 1 1 (bend c.A) x
  right : TJetAt .base 1 1 (bend c.B) x
  coarse : TJetAt .base K 1 (bend (c.lift m)) x
  quick : ∃ a : Hy ℝ, a ≺[poly] 1 ∧ AllJetAt poly a (c.res m) (0, x)

namespace High

variable {c : Hy (Cast ℝ)} {m : Hy (Tune ℝ)}
  (h : High c m x)
include h

lemma pack : TJetAt .base 1 1 (bend c.pack) x :=
  (tangent h.press).prodMk (h.left.j2.prodMk h.right.j2)

lemma hot : ∃ s : Pack, Near (𝓝 s) (c.pack (0, x)) ∧ Live s.1.2 ∧ s.1.1 = 0 := by
  obtain ⟨_, hp, l⟩ := h.live
  obtain ⟨_, ha⟩ := limit h.pack.snd.base.val
  exact ⟨_, (wavelength.prodMk hp).prodMk ha, l, rfl⟩

lemma source : TJetAt .base 1 1 (bend (bounce ∘ c.pack)) x :=
  let ⟨_, hs, l, _⟩ := h.hot
  h.pack.smooth l.bounce_cd hs

variable [ReducedAPI]

lemma improve (hw : 1 ≲[.base] w)
    (hm : TJetAt .base w 1 (bend (c.lift m)) x) :
    TJetAt .base w K⁻¹ (bend (c.lift m - bounce ∘ c.pack)) x := by
  have r := ((tangent h.runner).mono_w hw).clm_apply hm.j2
  have k : TJetAt .base w K⁻¹ (fun _ _ => (K : ℝ)⁻¹) x := .const (.abs .rfl)
  have j := k.smul r
  simp only [mul_one] at j
  change TJetAt _ _ _ (bend (c.recoil (c.lift m))) x at j
  refine (j.sub ((tangent (h.error h.quick)).mono_w hw)).congr ?_
  filter_upwards [h.eventuallyLive, cd_ev h.phase 2, cd_ev h.pitch 2,
    h.left.cd 2, h.right.cd 2, hm.cd 2] with _ a b d f g v
  filter_upwards [a, b, d, f.eventually (by decide), g.eventually (by decide),
    v.eventually (by decide)] with q a b d f g v
  change c.lift m q - bounce (c.pack q) = c.recoil (c.lift m) q - c.gap m q
  rw [Cast.gap, Pi.sub_apply, Cast.turn_apply a b d f g v]
  abel

lemma amp : TJetAt .base 1 1 (bend (c.lift m)) x := by
  have r := h.improve oneK h.coarse
  have s : TJetAt .base 1 1 (bend (c.lift m - bounce ∘ c.pack)) x :=
    ⟨r.cd, r.base.mono wave_cost, r.tan.mono <| by
      have e [UIdx] : K * K⁻¹ = 1 := mul_inv_cancel₀ K_pos.ne'
      simp only [e, mul_one]
      exact .rfl⟩
  refine (s.add h.source).congr (.of_forall <| Eventually.of_forall fun _ => ?_)
  simp only [Function.uncurry, bend, Pi.sub_apply, sub_add_cancel]

lemma principal : TJetAt .base 1 K⁻¹ (bend (c.lift m - bounce ∘ c.pack)) x :=
  h.improve .rfl h.amp

end High

/-! ## Retuning along a line -/

def Same {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (y : X)
    (u v : Sample → G) :=
  Teq (fun s => u (s, y)) (fun s => v (s, y))

lemma Same.modulate [UIdx] {u v : Tune ℝ} {y} (h : Same y u v)
    {φ : Sample → ℝ} (hp : DifferentiableAt ℝ φ (0, y)) :
    Same y (modulate φ u) (modulate φ v) :=
  let d := (tone_cd (n := 1)).differentiable (by decide) _ |>.comp 0
    (hasDerivAt_delta (f := bend φ) hp).differentiableAt
  (Teq.refl d).bilinear (ContinuousLinearMap.lsmul ℝ ℂ) h

lemma Same.demod [UIdx] {u v : Tune ℝ} {y} (h : Same y u v)
    {φ : Sample → ℝ} (hp : DifferentiableAt ℝ φ (0, y)) :
    Same y (demod φ u) (demod φ v) := by
  rw [demod_eq, demod_eq]
  exact h.modulate hp.neg

structure Key where
  φ : Sample → ℝ
  A : Tune ℝ

abbrev Key.wave [UIdx] (k : Key) := modulate k.φ k.A

structure Display (e : Hy E) (φ : Hy (E × X → ℝ)) (f : Hy (Tune E)) (k : Hy Key) (x : Hy X) :
    Prop where
  pitch : AllJetAt .base 1 k.φ (0, x)
  amp : AllJetAt .base 1 k.A (0, x)
  angle : Ev (bend k.φ 0 =ᶠ[𝓝 x] fun y => φ (0, y))
  tune : Ev (∀ᶠ y in 𝓝 x, Same y (f ∘ ray e) k.wave)

variable {e : Hy E} {k l : Hy Key}

section
variable {φ : Hy (E × X → ℝ)} {f : Hy (Tune E)} (h : Display e φ f k x)
include h

lemma Display.same :
    Ev (∀ᶠ y in 𝓝 x, Same y (demod k.φ (f ∘ ray e)) k.A) := by
  filter_upwards [h.tune, (tangent h.pitch).ediff] with _ t p
  filter_upwards [t, p] with y t p
  simpa only [Key.wave, demod_modulate] using t.demod (φ := k.φ) p

lemma Display.tan (hf : AllJetAt poly 1 f (0, x)) (he : ‖e‖ ≲[poly] 1) :
    TJetAt .base 1 1 (bend (demod k.φ (f ∘ ray e))) x :=
  (tangent h.amp).congr_teq (fun n =>
    (demod_all (h.pitch.mono_budget poly.base_le) (ray_all he hf) n).cd) h.same

lemma Display.cov : Ev (phaseJ k.φ (0, x) = phaseJ φ (0, x)) :=
  h.angle.mono fun h => congrArg (fun j => (j.1.2, j.2)) (jet_eq h)

end

def Cast.retune (c : Cast E) (e : E) (k l : Key) : Cast ℝ where
  z := c.z ∘ ray e
  f := c.f ∘ ray e
  g := c.g ∘ ray e
  φ := k.φ
  ψ := l.φ

structure Tuneup (c : Hy (Cast E)) (e : Hy E) (k l : Hy Key) (x : Hy X) : Prop where
  size : ‖e‖ ≲[.base] K
  left : Display e c.φ c.f k x
  right : Display e c.ψ c.g l x
  state : AllJetAt .base 1 (c.z ∘ ray e) (0, x)
  fixed : AllJetAt .base 1 (c.χ ∘ ray e) (0, x)

variable {c : Hy (Cast E)} {m : Hy (Tune E)}

namespace Tuneup

variable (t : Tuneup c e k l x)
include t

lemma heat (h : Fit c (0, x)) : Heat (c.retune e k l) (0, x) := by
  obtain ⟨_, n, g⟩ := h.live
  refine ⟨t.left.pitch, t.right.pitch, t.state, _, n.congr ?_, g⟩
  filter_upwards [t.left.cov, t.right.cov] with _ a b
  exact Prod.ext (congrArg c.z (origin e x).symm) (Prod.ext a.symm b.symm)

lemma coarse (h : Right c m (0, x)) :
    TJetAt .base K 1 (bend ((c.retune e k l).lift (m ∘ ray e))) x := by
  have a := ray_tan t.size h.amp
  have z : Ev (bend (c.χ ∘ ray e - (k.φ + l.φ)) 0 =ᶠ[𝓝 x] 0) := by
    filter_upwards [t.left.angle, t.right.angle] with _ f g
    filter_upwards [f, g] with y u v
    change c.χ (ray e (0, y)) - (bend k.φ 0 y + bend l.φ 0 y) = 0
    rw [origin, u, v]
    exact sub_self _
  have b := drift (t.fixed.sub (t.left.pitch.add t.right.pitch)) z
  refine ((b.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) a).mono
    (.mul_left .rfl .rfl)).congr ?_
  refine .of_forall <| Eventually.of_forall fun y => ?_
  change _ = tone (c.χ (ray e y) - (k.φ+l.φ) y) • demod c.χ m (ray e y)
  rw [demod, smul_smul, ← tone_neg, ← tone_add, sub_eq_add_neg,
    add_comm (c.χ _), add_neg_cancel_right, tone_neg]
  rfl

lemma high (h : Right c m (0, x)) : High (c.retune e k l) (m ∘ ray e) x := by
  have he := (poly.of_bound (Budget.bound_base.mp t.size)).trans K_poly
  obtain ⟨_, g, r⟩ := h.quick
  exact ⟨t.heat h.toFit,
    t.left.tan (restore h.phase (h.left.mono_budget poly.base_le)) he,
    t.right.tan (restore h.pitch (h.right.mono_budget poly.base_le)) he,
    t.coarse h, _, g, ray_all he r⟩

end Tuneup

/-! ## Through first derivatives -/

abbrev Cast.front (c : Cast ℝ) := fun y => (phaseJ c.φ y).1
abbrev Cast.rear (c : Cast ℝ) := fun y => (phaseJ c.ψ y).1

def Cast.crossing [UIdx] (c : Cast ℝ) : Tune ℝ := fun y =>
  crossC (readU (c.z y)) (c.front y) (c.rear y) (c.A y) (c.B y)

def Cast.thin [UIdx] (c : Cast ℝ) (y) := (((0 : ℝ), c.bake y), (c.pack y).2)

set_option synthInstance.maxSize 512 in -- finite dimensionality of Pack
lemma High.limit_src [ReducedAPI] {c : Hy (Cast ℝ)} {m : Hy (Tune ℝ)}
    (h : High c m x) :
    TJetAt .base 1 K⁻¹ (bend (bounce ∘ c.pack - c.crossing)) x := by
  have q : TJetAt .base 1 1 (bend c.thin) x :=
    (.prodMk (.prodMk .zero (tangent h.bake)) h.pack.snd)
  have k : TJetAt .base 1 K⁻¹ (bend (c.pack - c.thin)) x := by
    have j : TJetAt .base 1 K⁻¹ (fun _ _ => K⁻¹) x := .const (.abs .rfl)
    refine ((j.prodMk (E := ℝ) (.zero (E := Bake))).prodMk (.zero (E := Jet2 H × Jet2 H))).congr ?_
    exact .of_forall <| Eventually.of_forall fun y => Prod.ext
      (Prod.ext (sub_zero _) (sub_self _)) (sub_self _)
  obtain ⟨⟨⟨_, _⟩, _⟩, hs, l, rfl⟩ := h.hot
  refine (h.pack.smooth_sub (ψ := bounce) q k hs
    (((Near.const _).prodMk hs.fst.snd).prodMk hs.snd) ?_).congr ?_
  · exact (continuous_fst.snd.continuousAt.eventually l.eventually).mono fun _ hy => hy.bounce_cd
  · filter_upwards [h.eventuallyLive] with _ g
    filter_upwards [g] with y gy
    exact congrArg (bounce (c.pack y) - ·)
      (gy.bounce_zero (joint c.A y) (joint c.B y)).symm

lemma High.cross [ReducedAPI] {c : Hy (Cast ℝ)} {m : Hy (Tune ℝ)}
    (h : High c m x) :
    TJetAt .base 1 K⁻¹ (bend (c.lift m - c.crossing)) x :=
  (h.principal.add h.limit_src).congr (.of_forall <| Eventually.of_forall
    fun _ => (sub_add_sub_cancel ..).symm)

/-! ## Reading out the first jet -/

section

/-- Tangent-linear representative. -/
def draft (f : Sample → F) (q : Sample) :=
  f (0, q.2) + q.1 • Wedge.delta (bend f) q.2

lemma draft_same {f : Sample → F} {y} (h : DifferentiableAt ℝ f (0, y)) :
    Same y (draft f) f :=
  let d := hasDerivAt_delta (f := bend f) h
  let g : HasDerivAt (fun t => draft f (t, y)) _ 0 :=
    (hasDerivAt_const _ (f (0, y))).add ((hasDerivAt_id' (0:ℝ)).smul_const (Wedge.delta (bend f) y))
  Teq.of_hasDeriv g d (by simp [draft]) (by simp)

lemma draft_jet {f : Hy (Sample → F)} (h : TJetAt b 1 a (bend f) x)
    {s : Hy ℝ} (hs : ‖s‖ ≲[b] 1) :
    AllJetAt b a (draft f) (s, x) := by
  have j := center (b := b) (s, x)
  have snd := j.snd
  have fst : AllJetAt b 1 Prod.fst (s, x) := by
    simpa only [Prod.fst_sub, sub_add_cancel] using j.fst.add (.const hs)
  exact (h.base.comp_centered (f := Prod.snd) snd).add
    ((fst.smul (h.tan.comp_centered (f := Prod.snd) snd)).mono
      (.mul_left .rfl (.mul_left .rfl .rfl)))

lemma joint_fderiv {f : Sample → F} {y} (h : DifferentiableAt ℝ f (0, y)) (s : ℝ) (v : X) :
    fderiv ℝ f (0, y) (s, v) =
      s • Wedge.delta (bend f) y + fderiv ℝ (bend f 0) y v := by
  have d : Wedge.delta (bend f) y = fderiv ℝ f (0, y) (1, 0) := Wedge.delta_eq h
  have g : fderiv ℝ (bend f 0) y v = fderiv ℝ f (0, y) (0, v) :=
    DFunLike.congr_fun (h.hasFDerivAt.comp y (f := fun x => (0, x))
      ((hasFDerivAt_const 0 y).prodMk (hasFDerivAt_id ..))).fderiv v
  rw [d, g, ← map_smul, ← map_add]
  simp

lemma same_fderiv {f g : Sample → F} {y} (hf : DifferentiableAt ℝ f (0, y))
    (hg : DifferentiableAt ℝ g (0, y)) (h : ∀ᶠ z in 𝓝 y, Same z f g) :
    fderiv ℝ f (0, y) = fderiv ℝ g (0, y) := by
  have d : Wedge.delta (bend f) y = Wedge.delta (bend g) y :=
    Teq.deriv h.self_of_nhds
  have b : bend f 0 =ᶠ[𝓝 y] bend g 0 := h.mono fun _ hz => Teq.eq hz
  exact DFunLike.ext _ _ fun ⟨s, v⟩ => by
    rw [joint_fderiv hf, joint_fderiv hg, d, b.fderiv_eq]

/-- First order limit at the event. -/
abbrev Lit (y : X) (f : Hy (Sample → F)) (f₀ : Sample → F) :=
  NearJet 1 f f₀ (0, y) (0, y)

variable {y : X} {f g : Hy (Sample → F)} {g₀ : Sample → F}

lemma lit (hf : Ev (ContDiffAt ℝ 1 f (0, y))) (hg : ContDiffAt ℝ 1 g₀ (0, y))
    (hn : Near (𝓝 (g₀ (0, y))) (f (0, y)))
    (hd : Near (𝓝 (fderiv ℝ g₀ (0, y))) (fderiv ℝ f (0, y))) :
    Lit y f g₀ :=
  .succ hn hf hg (.zero (.const _) hd (hf.mono fun j => j.fderiv_right (by decide))
    (hg.fderiv_right (by decide)))

lemma lit_same (h : Lit y g g₀) (hf : Ev (ContDiffAt ℝ 1 f (0, y)))
    (hs : Ev (∀ᶠ z in 𝓝 y, Same z f g)) :
    Lit y f g₀ := by
  refine lit hf h.cd₀ (h.near.congr (hs.mono fun j => (Teq.eq j.self_of_nhds).symm))
    ((h.near_fderiv le_rfl).congr ?_)
  filter_upwards [hf, h.cd, hs] with _ a b s
  exact (same_fderiv (a.differentiableAt (by decide)) (b.differentiableAt (by decide)) s).symm

lemma lit_dark (h : TJetAt .base 1 K⁻¹ (bend f) y) :
    Lit y f 0 := by
  have j := draft_jet h (s := 0) (.const _) 1
  refine lit_same (.of_jnorm (.const _) j.cd ?_) (h.cd 1) ?_
  · exact near_zero_iff.mpr ((Budget.bound_base.mp j.bound).trans_strict (near_zero_iff.mp wavelength))
  · filter_upwards [h.ediff] with _ s
    filter_upwards [s] with _ d using Teq.symm (draft_same d)

lemma lit_draft (h : Lit y f g₀) (j : TJetAt .base 1 1 (bend f) y) :
    Lit y (draft f) g₀ := by
  refine lit_same h (draft_jet j (.const _) 1).cd ?_
  filter_upwards [j.ediff] with _ s
  filter_upwards [s] with _ d using draft_same d

end

lemma High.lit [ReducedAPI] {y : X} {c : Hy (Cast ℝ)} {m : Hy (Tune ℝ)}
    (h : High c m y)
    {z₀ ξ η a d}
    (hz : Lit y (readU ∘ c.z) z₀)
    (hp : Lit y c.front ξ) (hq : Lit y c.rear η)
    (ha : Lit y c.A a) (hd : Lit y c.B d) :
    Lit y (c.lift m)
      (fun v => crossC (z₀ v) (ξ v) (η v) (a v) (d v)) := by
  obtain ⟨_, hb, l⟩ := h.live
  have eu := hz.near.unique (hb.fst.map readU.continuous.continuousAt)
  have ep := hp.near.unique hb.snd.fst.fst
  have eq := hq.near.unique hb.snd.snd.fst
  have j : Lit y c.crossing
      (fun v => crossC (z₀ v) (ξ v) (η v) (a v) (d v)) := by
    refine ((hz.prodMk (hp.prodMk hq)).prodMk (ha.prodMk hd)).post
      (crossC_cd contDiffAt_fst.fst contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd
        contDiffAt_snd.fst contDiffAt_snd.snd ?_ ?_)
    · simpa only [eu] using l.good
    · simpa only [eu, ep, eq, ← symb_bil] using! l.ne
  simpa only [Pi.zero_apply, zero_add, Pi.sub_apply, sub_add_cancel] using
    (lit_dark h.cross).add j

/-! ## The displayed mixed amplitude -/

def crown [UIdx] (e : E) (k l : Key) (m : Tune E) : Tune ℝ :=
  draft (demod (k.φ + l.φ) (m ∘ ray e))

section
variable [ReducedAPI]

lemma Tuneup.crown_jet (t : Tuneup c e k l x) (h : Right c m (0, x))
    {s : Hy ℝ} (hs : ‖s‖ ≲[.base] 1) :
    AllJetAt .base 1 (crown e k l m) (s, x) :=
  draft_jet (t.high h).amp hs

lemma Tuneup.spark {y : X} (t : Tuneup c e k l y) (h : Right c m (0, y))
    {z₀ ξ η a d}
    (hz : Lit y (readU ∘ c.z ∘ ray e) z₀)
    (hp : Lit y (fun v => (phaseJ k.φ v).1) ξ)
    (hq : Lit y (fun v => (phaseJ l.φ v).1) η)
    (ha : Lit y k.A a) (hd : Lit y l.A d) :
    Lit y (crown e k l m)
      (fun v => crossC (z₀ v) (ξ v) (η v) (a v) (d v)) :=
  let g := t.high h
  lit_draft (g.lit hz hp hq
    (lit_same ha (g.left.cd 1) t.left.same)
    (lit_same hd (g.right.cd 1) t.right.same)) g.amp

end

private lemma draft_cd {f : Sample → F} {y} (h : ContDiffAt ℝ 2 f (0, y)) :
    ContDiffAt ℝ 1 (draft f) (0, y) := by
  have d := (h.fderiv_right (m := 1) (by decide)).clm_apply
    (contDiffAt_const (c := (1, 0)))
  have i : ContDiffAt ℝ 1 (fun q : Sample => ((0:ℝ), q.2)) (0, y) :=
    contDiffAt_const.prodMk contDiffAt_snd
  refine ((h.of_le (by decide)).fun_comp (0, y) (f := fun q : Sample => (0, q.2)) i).add
    (contDiffAt_fst.smul ((d.fun_comp (0, y) (f := fun q : Sample => (0, q.2)) i).congr_of_eventuallyEq ?_))
  filter_upwards [i.continuousAt.eventually (h.eventually (by decide))] with q hq
  exact Wedge.delta_eq (hq.differentiableAt (by decide))

lemma ray_cd (e : E) {n : ℕ∞ω} : ContDiff ℝ n (ray e) :=
  (contDiff_fst.smul contDiff_const).prodMk contDiff_snd

lemma crown_same [UIdx] (e : E) {y k l} {m : Tune E}
    (hp : ContDiffAt ℝ 2 (k.φ + l.φ) (0, y))
    (h : ContDiffAt ℝ 2 m (0, y)) :
    DifferentiableAt ℝ (modulate (k.φ + l.φ) (crown e k l m)) (0, y) ∧
    Same y (modulate (k.φ + l.φ) (crown e k l m)) (m ∘ ray e) := by
  rw [← origin e y] at h
  have d := demod_cd hp (h.comp _ (ray_cd e).contDiffAt)
  refine ⟨(modulate_cd (hp.of_le (by decide)) (draft_cd d)).differentiableAt (by decide), ?_⟩
  simpa only [modulate_demod, crown] using
    (draft_same (d.differentiableAt (by decide))).modulate (hp.differentiableAt (by decide))

lemma crown_zero [UIdx] (e : E) (k l : Key) {m : Tune E} {q : Sample}
    (h : ∀ s, m (s, q.2) = 0) : crown e k l m q = 0 := by
  simp [crown, draft, demod, Wedge.delta, bend, ray, h]

/-! ## Keys displayed by a carrier -/

def key (C : Carrier) (r : ℕ) (i : Fin 2) : Hy Key :=
  ⟨C.phase ∘ resize r, C.amp i⟩

lemma clock (r : ℕ) : Near (𝓝 ((0 : ℝ)^r)) (K⁻¹^r) := wavelength.pow _

lemma resize_eq (r : ℕ) [UIdx] :
    (resize r : Sample → Sample) = fun y => (K⁻¹^r * y.1, y.2) := by
  funext y
  simp [resize, div_eq_mul_inv, inv_pow, mul_comm]

lemma resize_zero (r : ℕ) [UIdx] (y : X) : resize r (0, y) = (0, y) := by
  simp [resize]

lemma freeze_eq (r : ℕ) : freeze r = fun y => (0^r * y.1, y.2) := by
  funext y
  by_cases h : r = 0
  · simp [freeze, h]
  · simp [freeze, h, zero_pow h]

lemma freeze_zero (r : ℕ) (y : X) : freeze r (0, y) = (0, y) := by
  rw [freeze_eq]
  simp

lemma resize_cd [UIdx] (r : ℕ) {n : ℕ∞ω} : ContDiff ℝ n (resize r : Sample → Sample) := by
  rw [resize_eq]
  exact (contDiff_const.mul contDiff_fst).prodMk contDiff_snd

lemma lit_resize (y : X) (r : ℕ) : Lit y (resize r) (freeze r) := by
  simp only [resize_eq, freeze_eq]
  have h := NearJet.id (n := 1) (.const ((0 : ℝ), y))
  exact ((NearJet.const (clock r) h.point).mul h.fst).prodMk h.snd

lemma bounded {v : Hy E} {v₀} (h : Near (𝓝 v₀) v) : ‖v‖ ≲[b] 1 :=
  (AllJetAt.of_near contDiffAt_id h).val

lemma resize_jet (r : ℕ) {q : Hy Sample} (h : ‖q‖ ≲[.base] 1) :
    AllJetAt .base 1 (resize r) q := by
  have j := AllJetAt.id h
  simp only [resize_eq]
  exact (((AllJetAt.const (bounded (clock r))).mul j.fst).mono
    (.mul_left .rfl .rfl)).prodMk j.snd

section
variable {C : Carrier} {y : X} (h : C.Active y)
include h

lemma key_pitch (r : ℕ) (i : Fin 2) (n : Near (𝓝 y) x) :
    AllJetAt .base 1 (key C r i).φ (0, x) := by
  have n' := (Near.const (0 : ℝ)).prodMk n
  refine (resize_jet r (bounded n')).comp_left (.of_near h.phase.self_of_nhds ?_)
  simpa only [resize_zero]

lemma key_amp (r : ℕ) (i : Fin 2) (n : Near (𝓝 y) x) :
    AllJetAt .base 1 (key C r i).A (0, x) :=
  let ⟨_, w, j⟩ := h.amp i
  j _ (((Near.const _).prodMk n).mem w)

lemma key_cd [UIdx] (r : ℕ) (i : Fin 2) {a : ℕ} :
    ContDiffAt ℝ a (key C r i).φ (0, y) := by
  refine ContDiffAt.comp (0, y) (g := C.phase) ?_ (resize_cd r).contDiffAt
  rw [resize_zero]
  exact h.phase.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)

lemma cd_k : ContDiffAt ℝ 1 C.k (0, y) := by
  refine contDiffAt_pi.mpr fun i => ?_
  have a := h.phase.self_of_nhds.fderiv_right (m := 1) (by decide)
  refine (a.clm_apply (contDiffAt_const (c := (0, Pi.single i 1)))).congr_of_eventuallyEq ?_
  exact h.phase.mono fun _ p => jp_eq (p.differentiableAt (by decide)) i

lemma lit_pitch (r : ℕ) (i : Fin 2) :
    Lit y (fun v => (phaseJ (key C r i).φ v).1) (C.k ∘ freeze r) :=
  (lit_resize y r).post (g := C.k) (by rw [freeze_zero]; exact cd_k h)

lemma lit_amp {r g m fr} (j : C.Flash r g m y fr) (i : Fin 2) :
    Lit y (key C r i).A (C.lead r i) := by
  have r₀ := (lit_resize y r).cd₀
  have k : ContDiffAt ℝ 1 (fun v => C.L (freeze r v)) (0, y) :=
    ContDiffAt.comp _ (g := C.L) (by rw [freeze_zero]; exact j.cd) r₀
  have p := k.matrix_mul (contDiffAt_const (c := C.B))
  refine NearJet.of_jnorm_sub (.const _) (key_amp h r i (.const y) 1).cd ?_
    (near_zero_iff.mpr (j.lead i))
  refine contDiffAt_pi.mpr fun t => ?_
  have R := Complex.ofRealCLM.contDiff (n := 1) (𝕜 := ℝ)

  exact (R.contDiffAt.comp _ (contDiffAt_matrix.mp k t i)).add
    (((R.contDiffAt.comp _ contDiffAt_fst).mul contDiffAt_const).mul
      (R.contDiffAt.comp _ (contDiffAt_matrix.mp p t i)))

end

/-! ## Conjugation -/

def mirror : H →L[ℝ] H := fanout Complex.conjCLE.toContinuousLinearMap

lemma mirror_smul (c : ℂ) (v) : mirror (c • v) = star c • mirror v :=
  star_smul c v

lemma tone_mirror [UIdx] (t) : tone (-t) = star (tone t) := by
  simp [tone, ← Complex.exp_conj]

lemma modulate_mirror {G : Type} [UIdx] (φ : G → ℝ) (u : G → H) :
    modulate (-φ) (mirror ∘ u) = mirror ∘ modulate φ u := by
  funext v
  simp only [modulate, Function.comp_apply, Pi.neg_apply, tone_mirror, mirror_smul]

lemma demod_mirror {G : Type} [UIdx] (φ : G → ℝ) (u : G → H) :
    demod (-φ) (mirror ∘ u) = mirror ∘ demod φ u := by
  rw [demod_eq, demod_eq, modulate_mirror]

def Key.reverse (a : Key) : Key := ⟨-a.φ, mirror ∘ a.A⟩

lemma Display.reverse {φ : Hy (E × X → ℝ)} {f : Hy (Tune E)}
    (h : Display e φ f k x) :
    Display e (-φ) (mirror ∘ f) k.reverse x where
  pitch := h.pitch.neg
  amp := h.amp.map _
  angle := h.angle.mono fun a => a.neg
  tune := h.tune.mono fun a => a.mono fun _ u => by
    rw [show k.reverse.wave = mirror ∘ k.wave from modulate_mirror ..]
    exact Teq.map mirror u

lemma phaseJ_neg {G : Type} (φ : G × X → ℝ) (p) :
    phaseJ (-φ) p = -phaseJ φ p :=
  Prod.ext (funext fun _ => pd_neg) (funext fun i => funext fun j => pds_neg (l := [i, j]))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Mix
