module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts

/-!
# Varying a spherical seed

Interface between the solver of individual modes (V.C6) and the
spacetime retraction (via the gas renderer). We use physical
variables in the local solver, but normalized seed variations
and stress densities for global hypotheses and conclusions.

The main conversion here is a formula for `stressLin`, as
a sum of linearized Ricci, a local (order zero) term, and
a moment of the brightness variation. Also here are conservation
identities and angular properties via symmetry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open Cyl Render
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-- Normalized brightness variation about the given stage. -/
def deltaU (S : Stage) (e : Seed) : Light :=
  (Gas.dOutput 1 S.seed e).1

/-- Zeroth-order correction to the physical equation. First term
varies `paint` on the gravitational density (equal to the matter
density). Second term varies the matter kernel holding brightness fixed. -/
def localStress (S : Stage) (x : V 4) : EAlg.Ten ℝ →L[ℝ] M :=
  let G := S.g x
  let U := (S.root x) ^ 2
  (fderiv ℝ (fun v => paint (fun _ => v) x (Gas.stressTen G U)) G) +
    (paint S.g x).comp (∫ p, U p • Gas.dKernelTen G p)

class VaryAPI : Prop where
  /-- Conservation in an arbitrary chart. -/
  cons_pull {n : ℕ} {S : Stage} (h : BaseShot n S)
    {T : Tensor} (ht : IsCd 1 T)
    {φ : V 4 → V 4} {z : V 4} (hφ : ContDiffAt ℝ 2 φ z)
    (hj : (jacmat φ z).det ≠ 0) (hx : φ z ≠ 0)
    (hc : divert S.g T (φ z) = 0) :
    let g := Coord.pullback φ (met S.g)
    let H := Coord.pullback φ (painted S T)
    Coord.div g (fun y => H y - (((g y)⁻¹ * H y).trace / 2) • g y) z = 0
  /-- Conservation for the linearized equation. -/
  stress_cons {n : ℕ} {S : Stage} (h : BaseShot n S) (hn : 100 ≤ n)
    {e : Seed} (he : (Gas.srcG 1 100).mem e) (x) (hx : x ∈ lease) :
    divert S.g (stressLin S.seed e) x = 0
  physical {n : ℕ} {S : Stage} (h : BaseShot n S) (hn : 100 ≤ n)
    {e : Seed} (he : (Gas.srcG 1 100).mem e) (x) (hx : x ∈ lease) :
    painted S (stressLin S.seed e) x =
      Coord.linRic (met S.g) (met e.1) x - localStress S x (e.1 x) -
        Gas.tensor (met S.g x) (Gas.phys (deltaU S e) x)
  localStress_cd {n k : ℕ} (hk : 100+k ≤ n)
    {F : ℝ → Stage} {a : ℝ} (h : Stage.SmoothAt n F a)
    (hb : ∀ᶠ p in 𝓝 a, BaseShot n (F p)) {x : V 4} (hx : x ∈ lease) :
    ContDiffAt ℝ k (fun z : ℝ × V 4 => localStress (F z.1) z.2) (a, x)
  deltaU_zero {n : ℕ} {S : Stage} (h : BaseShot n S) (hn : 100 ≤ n)
    {e : Seed} (he : (Gas.srcG 1 100).mem e)
    (x p) (hx : x ∈ lease) (hp : S.root x p = 0) :
    deltaU S e x p = 0
  response_poly {m n : ℕ} {S : Stage} (h : BaseShot n S) (hn : 100 ≤ n)
    {w : ℝ} {H : Duo Seed} (hh : PolySeed 100 m w H)
    (i) (x) (hx : x ∈ lease) :
    APoly m (orbit (painted S (stressLin S.seed (H i))) x) ∧
    ∀ p, APoly m (fun g => deltaU S (H i) (SO.spin g *ᵥ x) (g.1 *ᵥ p))
  paint_direct {n : ℕ} {S : Stage} (h : BaseShot n S) (hn : 100 ≤ n)
    {B : Launch} (hb : (Gas.phaseGauge 2 100).mem B) (x) (hx : x ∈ lease) :
    painted S (Gas.stressField S.g B) x =
      Gas.tensor (met S.g x) (Gas.phys (Gas.light S.g B) x)
  source_direct {k m n : ℕ} {S : Stage} (h : BaseShot n S) (hn : 100+k ≤ n)
    {B : Launch} (hb : Gas.IsPhase 2 ((100+k : ℕ) : ℕ∞ω) B)
    (hc : IsCSS B) (hp : LaunchPoly m B) :
    Source k m 0 S (fun _ => Gas.stressField S.g B)

/-! ## Linearity and frequency lemmas

A few consequences of `Gas.CoreAPI` and the basic gravity facts;
then package for use with `VaryAPI`.
-/

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Linearity on the space of controlled inputs. -/
structure GaugeLin (q : SmoothBranching.Gauge E) (f : E → F) : Prop where
  valid : q.Valid
  add ⦃x y⦄ : q.mem x → q.mem y → f (x+y) = f x + f y
  smul ⦃x⦄ : q.mem x → ∀ c : ℝ, f (c • x) = c • f x

namespace GaugeLin

variable {q : SmoothBranching.Gauge E} {f : E → F}

lemma zero (h : GaugeLin q f) : f 0 = 0 := by simpa using h.smul h.valid.zero_mem 0

lemma extends_linear (h : GaugeLin q f) :
    ∃ L : E →ₗ[ℝ] F, ∀ x, q.mem x → L x = f x := by
  let U : Submodule ℝ E := {
    carrier := {x | q.mem x}
    zero_mem' := h.valid.zero_mem
    add_mem' := h.valid.add_mem
    smul_mem' := fun c _ => h.valid.smul_mem c }
  let f₀ : U →ₗ[ℝ] F := {
    toFun := fun x => f x
    map_add' x y := h.add x.2 y.2
    map_smul' c x := h.smul x.2 c }
  obtain ⟨L,hL⟩ := LinearMap.exists_extend f₀
  exact ⟨L, fun x hx => DFunLike.congr_fun hL ⟨x,hx⟩⟩

lemma poly (h : GaugeLin q f) {u : SO → E} {m : ℕ} (hu : ∀ g, q.mem (u g))
    (hp : APoly m u) : APoly m (fun g => f (u g)) := by
  obtain ⟨L,hL⟩ := h.extends_linear
  exact (hp.map L).congr fun g => hL _ (hu g)

lemma wave [Dilate E] [Dilate F] (h : GaugeLin q f) {u : Duo E} {w : ℝ}
    (hd : ∀ {a : ℝ}, 0 < a → ∀ {x}, q.mem x → dilate a (f x) = f (dilate a x))
    (hu : ∀ i, q.mem (u i)) (hw : Wave w u) :
    Wave w (fun i => f (u i)) := by
  intro t i
  rw [hd (Real.exp_pos t) (hu i), hw]
  simp only [spin_sum, Fin.sum_univ_two]
  rw [h.add (h.valid.smul_mem _ (hu _)) (h.valid.smul_mem _ (hu _)),
    h.smul (hu _), h.smul (hu _)]

end GaugeLin

end

variable {n m k ℓ j : ℕ} {w : ℝ} {S : Stage} {e : Seed} {H : Duo Seed}

lemma src_seedC {c : Mode} (he : (seedC c k).mem e) : (Gas.srcG 1 k).mem e := by
  rw [mem_seedC, mem_launchC] at he
  exact Gas.srcG_mem.mpr ⟨he.1,he.2.2⟩

lemma src_lower (he : (Gas.srcG ℓ k).mem e) (hj : j ≤ k) : (Gas.srcG ℓ j).mem e :=
  he.imp fun _ h => Gas.srcG_lower hj h

lemma src_cd (he : (Gas.srcG ℓ k).mem e) : IsCd k e.1 :=
  let ⟨_,h⟩ := he
  h.1.1

lemma ModeSeed.src (hh : ModeSeed k w H) (i) : (Gas.srcG 1 k).mem (H i) :=
  src_seedC (hh.mem 0 i)

namespace BaseShot

lemma src (h : BaseShot n S) : (Gas.srcG 1 n).mem S.seed :=
  Gas.srcG_mem.mpr ⟨h.valid.seedAt.fst.mem, h.valid.seedAt.snd.mem one_ne_zero⟩

lemma isCd (h : BaseShot n S) : IsCd n S.g :=
  src_cd h.src

lemma good (h : BaseShot n S) : Good S.g := h.valid.base.good

variable [Gas.CoreAPI]

lemma sound (h : BaseShot n S) (hn : 8 ≤ n) : Gas.Sound n S.g :=
  Gas.sound_of_echo hn Nat.one_pos (h.valid.css_g.loops 1).echo
    (h.isCd.of_le (by exact_mod_cast hn)) h.gentle

lemma law (h : BaseShot n S) (hn : 8 ≤ n) : Gas.OutputLaw n 1 S.seed :=
  (h.sound hn).law₁ (Gas.srcG_mem.mp (src_lower h.src hn)).2

lemma deltaU_linear (h : BaseShot n S) (hn : 8 ≤ n) :
    GaugeLin (Gas.srcG 1 8) (deltaU S) where
  valid := Gas.srcG_valid
  add _ _ he hf := congrArg Prod.fst ((h.law hn).add he hf)
  smul _ he c := congrArg Prod.fst ((h.law hn).smul he c)

lemma dStress_linear (h : BaseShot n S) (hn : 8 ≤ n) :
    GaugeLin (Gas.srcG 1 8) (Gas.dStressSeed S.seed) where
  valid := Gas.srcG_valid
  add _ _ he hf := congrArg Prod.snd ((h.law hn).add he hf)
  smul _ he c := congrArg Prod.snd ((h.law hn).smul he c)

lemma stress_linear (h : BaseShot n S) (hn : 8 ≤ n) :
    GaugeLin (Gas.srcG 1 8) (stressLin S.seed) where
  valid := Gas.srcG_valid
  add _ _ he hf := by
    simp only [stressLin, Prod.fst_add]
    rw [(gravLin_linear _).add ((src_cd he).of_le (by decide)) ((src_cd hf).of_le (by decide)),
      (h.dStress_linear hn).add he hf, add_sub_add_comm]
  smul _ he c := by
    simp only [stressLin, Prod.smul_fst]
    rw [(gravLin_linear _).smul, (h.dStress_linear hn).smul he, smul_sub]

lemma dOutput_dilate (h : BaseShot n S) (hn : 8 ≤ n) {a : ℝ} (ha : 0 < a)
    (he : (Gas.srcG 1 8).mem e) :
    dilate a (Gas.dOutput 1 S.seed e) = Gas.dOutput 1 S.seed (dilate a e) := by
  rw [(h.law hn).dilate_dOutput ha he, h.valid.css_seed a ha]

lemma deltaU_dilate (h : BaseShot n S) (hn : 8 ≤ n) {a : ℝ} (ha : 0 < a)
    (he : (Gas.srcG 1 8).mem e) :
    dilate a (deltaU S e) = deltaU S (dilate a e) :=
  congrArg Prod.fst (h.dOutput_dilate hn ha he)

lemma stress_dilate (h : BaseShot n S) (hn : 8 ≤ n) {a : ℝ} (ha : 0 < a)
    (he : (Gas.srcG 1 8).mem e) :
    dilate a (stressLin S.seed e) = stressLin S.seed (dilate a e) := by
  rw [stressLin, stressLin, dilate_fst, map_sub, ← gravLin_dilate ha,
    show dilate a S.seed.1 = S.seed.1 from h.valid.css_g a ha]
  exact congrArg (_ - ·) (congrArg Prod.snd (h.dOutput_dilate hn ha he))

lemma deltaU_sol (h : BaseShot n S) (hn : 8 ≤ n) (he : (Gas.srcG 1 8).mem e) :
    Gas.SolWith S.g ((2 : ℝ) • (S.launch * e.2))
      (Gas.dForceLight S.g (Gas.light S.g (S.launch ^ 2)) e.1) (deltaU S e) :=
  (h.law hn).linearization he

lemma dStress_cd (h : BaseShot n S) (hn : 8+k ≤ n)
    (he : (Gas.srcG 1 (8+k)).mem e) :
    IsCd k (Gas.dStressSeed S.seed e) := by
  obtain ⟨_, hr⟩ := (h.law (by omega)).d_reg (src_lower he (by omega))
    (j := k) (by omega) (src_lower h.src (by omega)) (src_lower he (by omega))
  exact hr.2.1

lemma stress_cd (h : BaseShot n S) (hn : 8+k ≤ n)
    (he : (Gas.srcG 1 (8+k)).mem e) :
    IsCd k (stressLin S.seed e) := by
  rw [stressLin]
  have hn' : (k : ℕ∞ω) + 2 ≤ n := by exact_mod_cast (by omega : k+2 ≤ n)
  have hk : (k : ℕ∞ω) + 2 ≤ (8+k : ℕ) := by exact_mod_cast (by omega : k+2 ≤ 8+k)
  exact (gravLin_isCd h.good (h.isCd.of_le hn') ((src_cd he).of_le hk)).sub (h.dStress_cd hn he)

end BaseShot

section

variable [Gas.CoreAPI]

lemma ModeSeed.deltaU_wave (hh : ModeSeed k w H) (hk : 8 ≤ k)
    (h : BaseShot n S) (hn : 8 ≤ n) :
    Wave w (fun i => deltaU S (H i)) :=
  (h.deltaU_linear hn).wave (fun ha => h.deltaU_dilate hn ha) (hh.of_le hk).src hh.wave

lemma ModeSeed.stress_wave (hh : ModeSeed k w H) (hk : 8 ≤ k)
    (h : BaseShot n S) (hn : 8 ≤ n) :
    Wave w (fun i => stressLin S.seed (H i)) :=
  (h.stress_linear hn).wave (fun ha => h.stress_dilate hn ha) (hh.of_le hk).src hh.wave

lemma PolySeed.source [VaryAPI] (hh : PolySeed (100+k) m w H)
    (h : BaseShot n S) (hn : 100+k ≤ n) :
    Source k m w S (fun i => stressLin S.seed (H i)) where
  cd i := h.stress_cd (by omega) (src_lower (hh.src i) (by omega))
  wave := hh.stress_wave (by omega) h (by omega)
  cons i := VaryAPI.stress_cons h (by omega) (src_lower (hh.src i) (by omega))
  poly i x hx := (VaryAPI.response_poly h (by omega) (hh.of_le (by omega)) i x hx).1

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear
