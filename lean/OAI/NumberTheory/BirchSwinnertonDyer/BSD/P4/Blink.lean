module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Springlet.Rays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aural
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Represents
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameRules


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

variable {τ : ℕ}

namespace BSD.P4

open Common Hodge P3 P2 _root_.MeasureTheory MeasureTheory
open BirchSwinnertonDyer.MeasureTheory.SimpleFunc (matrix_ext evalRingHom mapRingHom)
open scoped _root_.Matrix

namespace Reflex

variable {R S ι κ : Type*} [Ring R] [Ring S]

def vy (f : R →+* S) : (ι → R) →+ (ι → S) where
  toFun x := f ∘ x
  map_add' _ _ := funext fun _ => map_add ..
  map_zero' := funext fun _ => map_zero _

lemma vy_mulVec (f : R →+* S) [Fintype κ] (M : Matrix ι κ R) (x : κ → R) :
    vy f (M *ᵥ x) = M.map f *ᵥ vy f x :=
  funext (f.map_mulVec M x)

lemma sf_ext {Ω : Type*} [MeasurableSpace Ω] {v w : ι → SimpleFunc Ω R}
    (h : ∀ θ, vy (evalRingHom θ) v = vy (evalRingHom θ) w) : v = w :=
  funext fun i => SimpleFunc.ext fun θ => congrFun (h θ) i

abbrev Glint (p : Nat.Primes) (n : ℕ) := SimpleFunc (Phase p) (WInt p n)

end Reflex

open Reflex

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {c d : ℝ} {j : ℤ} {N : ℕ}

namespace MatRep

variable (X : LocalRep p ι)

/-- Put a cut-frequency column in phase frames at c. For
c on the corresponding grid, ae the original column. For c
strictly higher we can also transfer period identities on the nose. -/
def glance (j : ℤ) (c : ℝ) (x : ι → AInf p) : ι → Mist p :=
  fun i => (freq p c).map fun k => (X.tau j k *ᵥ x) i

lemma glance_eval (θ : Phase p) (x : ι → AInf p) :
    vy (evalRingHom θ) (X.glance j c x) = X.tau j (freq p c θ) *ᵥ x := rfl

variable {X}

namespace DRWeights
variable (w : X.DRWeights 0 τ)
include w

lemma tau_glance (h : ∀ θ, j ≤ freq p c θ) (cd : c ≤ d) (x) :
    X.phaseTau c d *ᵥ X.glance j c x = X.glance j d x := by
  refine sf_ext fun θ => ?_
  rw [vy_mulVec, phaseTau_eval, glance_eval, glance_eval, Matrix.mulVec_mulVec,
    w.tau_trans (h _) (freq_mono θ cd)]

lemma shines_glance (h : ∀ θ, j ≤ freq p c θ) {x v}
    (r : X.Represents j (X.frame j) N v x) :
    X.Shines c N v (X.glance j c x) :=
  fun _ => r.transition (w.isDR.isFrame _) (w.map_tau (h _))

lemma phaseTau_phaseShoot (cd : c ≤ d) :
    X.phaseTau c d * X.phaseShoot c = X.phaseShoot d := by
  refine matrix_ext fun θ => ?_
  rw [Matrix.map_mul, phaseTau_eval, phaseShoot_eval, phaseShoot_eval]
  exact w.tau_shoot (freq_mono θ cd)

end DRWeights

end MatRep

namespace Springlet

variable {X : LocalRep p ι} (s : Springlet X)

/-- Framed injection over phase space. -/
def veil (c : ℝ) : Matrix (ι ⊕ Unit) ι (Mist p) :=
  X.phaseRefract s.E c (.fromRows 1 0)

/-- Framed retraction. -/
def ken (c : ℝ) : Matrix ι (ι ⊕ Unit) (Mist p) :=
  s.E.phaseRefract X c (.fromCols 1 0)

lemma veil_eval (θ : Phase p) :
    (s.veil c).map (evalRingHom θ) = s.screen (freq p c θ) := rfl

lemma ken_eval (θ : Phase p) :
    (s.ken c).map (evalRingHom θ) = s.left (freq p c θ) := rfl

/-- Take a lift corresponding to the chosen étale tag for each phase. -/
def flash (n : ℕ) : ι ⊕ Unit → Glint p n :=
  have hg : Measurable (fun θ : Phase p ↦ θ.rep.g) :=
    TimeType.continuous_g.measurable.comp Phase.measurable_rep
  fun i => WInt.simpleComp n ((continuous_apply i).comp s.continuous_ta) hg

lemma flash_eval (n) (θ : Phase p) :
    vy (evalRingHom θ) (s.flash n) = vy (algebraMap _ _) (s.ta θ.rep.g) := rfl

lemma flash_reduce {m n : ℕ} (h : m ≤ n) :
    vy (mapRingHom (WInt.reduce h)) (s.flash n) = s.flash m :=
  sf_ext fun _ => funext fun _ => WInt.reduce_algebraMap h _

lemma flash_last (n) : s.flash n (.inr ()) = 1 := by
  ext θ
  change algebraMap _ _ (s.ta _ (.inr ())) = 1
  rw [ta_last, map_one]

/-- Correcting column: difference between standard lift and tagged lift. -/
def wink (c : ℝ) (n : ℕ) : ι → Glint p n :=
  - ((X.phaseShoot c).map (Mist.red p n) *ᵥ (s.flash n ∘ Sum.inl))

/-- Corrected kernel column. -/
def blink (j : ℤ) (c : ℝ) (P : ℕ) (x : ι → AInf p) (n : ℕ) : ι → Glint p n :=
  p.val ^ P • s.wink c n + vy (Mist.red p n) (X.glance j c x)

/-- Form the phase probe extension column by moving up the scalar one. -/
def beam (j : ℤ) (c : ℝ) (P : ℕ) (x : ι → AInf p) : ι ⊕ Unit → Mist p :=
  s.E.glance j c (s.loan j P x)

lemma wink_reduce {m n : ℕ} (h : m ≤ n) :
    vy (mapRingHom (WInt.reduce h)) (s.wink c n) = s.wink c m := by
  rw [wink, wink, map_neg, vy_mulVec]
  congr 2
  · exact Matrix.ext fun _ _ => Mist.reduce_red h _
  · exact congrArg (· ∘ Sum.inl) (s.flash_reduce h)

section

variable (wx : X.DRWeights 0 τ)
include wx

lemma tau_wink (cd : c ≤ d) (n) :
    (X.phaseTau c d).map (Mist.red p n) *ᵥ s.wink c n = s.wink d n := by
  rw [wink, wink, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.map_mul,
    wx.phaseTau_phaseShoot cd]

lemma tau_blink (h : ∀ θ, j ≤ freq p c θ) (cd : c ≤ d) (P x n) :
    (X.phaseTau c d).map (Mist.red p n) *ᵥ s.blink j c P x n =
      s.blink j d P x n := by
  rw [blink, blink, Matrix.mulVec_add, Matrix.mulVec_smul, s.tau_wink wx cd,
    ← vy_mulVec, wx.tau_glance h cd]

variable (we : s.E.DRWeights 0 τ)
include we

lemma prism_veil :
    X.Prism s.E c c (.fromRows 1 0) (s.veil c) :=
  s.inj.prism_phaseRefract wx.isDR we.isDR c

lemma prism_ken :
    s.E.Prism X c c (.fromCols 1 0) (s.ken c) :=
  fun _ => s.focus_left wx we _

lemma ken_veil :
    s.ken c * s.veil c = 1 :=
  ((s.prism_ken wx we).mul (s.prism_veil wx we)).eq .one
    (Matrix.Splitting.standard ..).ri

lemma tau_veil (cd : c ≤ d) :
    s.E.phaseTau c d * s.veil c = s.veil d * X.phaseTau c d :=
  ((we.prism_phaseTau cd).mul (s.prism_veil wx we)).eq
    ((s.prism_veil wx we).mul (wx.prism_phaseTau cd)) (by simp)

lemma ken_shoot :
    s.ken c * s.E.phaseShoot c =
      X.phaseShoot c * (Matrix.fromCols 1 0).map (algebraMap ℤ_[p] (Mist p)) :=
  (s.prism_ken wx we).shoot we wx

lemma tau_loan {k : ℤ} (h : j ≤ k) (P x) :
    s.E.tau j k *ᵥ s.loan j P x =
      s.loan k P (X.tau j k *ᵥ x) := by
  simp only [loan, iris, screen, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    we.tau_shoot h, s.inj.tau_refract wx we h]

lemma beam_eq (h : ∀ θ, j ≤ freq p c θ) (P x) :
    s.beam j c P x = s.veil c *ᵥ X.glance j c x +
      p.val^P • (s.E.phaseShoot c *ᵥ vy (algebraMap ℤ_[p] _) s.lift) := by
  refine sf_ext fun θ => ?_
  rw [beam, MatRep.glance_eval, s.tau_loan wx we (h θ), map_add, map_nsmul, vy_mulVec,
    vy_mulVec, MatRep.phaseShoot_eval, veil_eval, MatRep.glance_eval]
  rfl

lemma veil_shoot :
    s.veil c * X.phaseShoot c =
      s.E.phaseShoot c * Matrix.fromRows 1 0 := by
  rw [(s.prism_veil wx we).shoot wx we, Matrix.fromRows_map, Matrix.map_one _ (map_zero _)
    (map_one _), Matrix.map_zero _ (map_zero _)]

lemma veil_wink (n) :
    (s.veil c).map (Mist.red p n) *ᵥ s.wink c n +
        (s.E.phaseShoot c).map (Mist.red p n) *ᵥ s.flash n =
      vy (Mist.red p n) (s.E.phaseShoot c *ᵥ vy (algebraMap ℤ_[p] _) s.lift) := by
  rw [wink, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.map_mul, s.veil_shoot wx we,
    Matrix.map_mul, Matrix.fromRows_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _), ← Matrix.mulVec_mulVec, Matrix.fromRows_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec, vy_mulVec, ← Matrix.mulVec_neg, ← Matrix.mulVec_add]
  congr 1
  funext i
  rcases i with a|⟨⟩
  · change -s.flash n _ + s.flash n _ = Mist.red p n (algebraMap _ _ (s.lift _))
    simp [lift]
  · change -0 + s.flash n _ = Mist.red p n (algebraMap _ _ (s.lift _))
    simpa [lift] using s.flash_last n

/-- Bridge between corrected kernel column and the horizontal column. -/
lemma beam_red (h : ∀ θ, j ≤ freq p c θ) (P x n) :
    vy (Mist.red p n) (s.beam j c P x) =
      (s.veil c).map (Mist.red p n) *ᵥ s.blink j c P x n +
      p.val ^ P • ((s.E.phaseShoot c).map (Mist.red p n) *ᵥ s.flash n) := by
  rw [blink, Matrix.mulVec_add, Matrix.mulVec_smul, s.beam_eq wx we h, map_add, map_nsmul,
    ← s.veil_wink wx we, vy_mulVec, smul_add]
  abel

end

lemma Hit.shines {P x} (t : s.Hit j N P x) (w : s.E.DRWeights 0 τ)
    (h : ∀ θ, j ≤ freq p c θ) :
    ∃ d : s.E.DC, Cris.phi (base p) _ d = d ∧ s.E.Shines c N d (s.beam j c P x) :=
  let ⟨d, pd, r⟩ := t
  ⟨d, pd, w.shines_glance h r⟩

lemma tau_beam (w : s.E.DRWeights 0 τ) (h : ∀ θ, j ≤ freq p c θ) (cd : c ≤ d) (P x) :
    s.E.phaseTau c d *ᵥ s.beam j c P x = s.beam j d P x :=
  w.tau_glance h cd _

end Springlet

end BSD.P4

/-!
## Root color labels in the probe comparison

The tag-lift's ambient differential at root/leaf tags, in root
coordinates, depends at finite precision only on root place plus
a locally-constant function of relative color. On a piece for color
`h`, give the root-place function and its formula in phase coordinates.
-/

namespace BSD.P4

open Common Hodge P3 P2 _root_.MeasureTheory MeasureTheory Reflex
open BirchSwinnertonDyer.MeasureTheory.SimpleFunc (evalRingHom mapRingHom)
open scoped _root_.Matrix
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Reflex

lemma lc_pi_red {α κ : Type*} [TopologicalSpace α] [Finite κ] (n : ℕ)
    {f : α → κ → ℤ_[p]} (hf : Continuous f) :
    IsLocallyConstant (fun x => vy (PadicInt.toZModPow n) (f x)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  simp only [funext_iff, Filter.eventually_all]
  exact fun i => (IsLocallyConstant.iff_eventually_eq _).mp
    ((PadicInt.lc_toZModPow n).comp_continuous ((continuous_apply i).comp hf)) x

lemma lc_curry {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [CompactSpace β]
    {f : α × β → γ} (h : IsLocallyConstant f) :
    IsLocallyConstant (fun a b => f (a, b)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro a
  have hoop : IsOpen {x : α × β | f x = f (a, x.2)} :=
    h.prodMk (h.comp_continuous (continuous_const.prodMk continuous_snd)) {x | x.1=x.2}

  obtain ⟨u, v, hu, _, ua, vtop, hle⟩ :=
    generalized_tube_lemma (s := {a}) isCompact_singleton isCompact_univ hoop
      (by rintro ⟨a, b⟩ ⟨rfl, -⟩; rfl)
  filter_upwards [hu.mem_nhds (ua rfl)] with a ha
  exact funext fun b => hle ⟨ha, vtop (Set.mem_univ b)⟩

lemma red_toW (n : ℕ) (x : ℤ_[p]) :
    algebraMap _ (WInt p n) (PadicInt.toZModPow n x) =
      algebraMap _ _ x :=
  PadicInt.map_toZModPow ..

end Reflex

namespace Springlet

section

variable {X : LocalRep p ι} (s : Springlet X)

/-- Relative color test. -/
def tone (n : ℕ) (h : GQ) :=
  fun g => vy (PadicInt.toZModPow n) (s.ta (h*g))

lemma lc_tone (n : ℕ) : IsLocallyConstant (s.tone n) :=
  lc_curry (lc_pi_red n (s.continuous_ta.comp continuous_mul))

/-- Tag lift from the leaf, computed locally using a relative color. -/
def gleam (n : ℕ) (h : GQ) : ι ⊕ Unit → Glint p n :=
  have hg : Measurable (fun θ : Phase p ↦ h * θ.rep.g) :=
    measurable_const.mul (TimeType.continuous_g.measurable.comp Phase.measurable_rep)
  fun i => WInt.simpleComp n ((continuous_apply i).comp s.continuous_ta) hg

lemma gleam_eval (n h) (θ : Phase p) :
    vy (evalRingHom θ) (s.gleam n h) =
      vy (algebraMap _ _) (s.ta (h * θ.rep.g)) := rfl

open Surf

private def ray (n : ℕ) (h : GQ) :
    SimpleFunc (Phase p) (ι ⊕ Unit → Salt p n) where
  toFun θ := s.tone n h θ.rep.g
  measurableSet_fiber' z := by
    have l : IsLocallyConstant (s.tone n h) :=
      lc_pi_red n (s.continuous_ta.comp (continuous_const.mul continuous_id))
    exact (TimeType.continuous_g.measurable.comp Phase.measurable_rep)
      ((l.isOpen_fiber z).measurableSet)
  finite_range' := Set.toFinite _

private lemma act_flash {n h} (z : PhasePair p) (w : WeilGroup p)
    (e : s.tone n (Phase.label z w).g⁻¹ = s.tone n h) :
    (s.E.clip n).act (WeilGroup.gal w) *ᵥ s.ray n 1 z.2 =
      s.ray n h z.1 := by
  change _ *ᵥ s.tone n 1 z.2.rep.g = s.tone n h z.1.rep.g
  rw [←e, MatRep.clip_act]
  unfold tone
  have eq : (Phase.label z w).g⁻¹ * z.1.rep.g =
      z.2.rep.g * (ratPlace p).loc (WeilGroup.gal w)⁻¹ := by
    simp [div_eq_mul_inv, mul_assoc]
  rw [one_mul, ← vy_mulVec, eq, s.ta_mul, inv_inv]
  rfl

private lemma ray_eq (n h c) :
    s.E.localShoot c (s.ray n h) =
      (s.E.phaseShoot c).map (Mist.red p n) *ᵥ s.gleam n h := by
  rw [MatRep.localShoot]
  congr 1
  exact funext fun i => SimpleFunc.ext fun θ => red_toW n (s.ta (h*θ.rep.g) i)

lemma gleam_one (n) : s.gleam n 1 = s.flash n :=
  sf_ext fun θ => by rw [gleam_eval, one_mul, flash_eval]

lemma glaze {n h} (E : Seam)
    (mono : ∀ z, 0 < E z → s.tone n z.g⁻¹ = s.tone n h) (d c) :
    (⟨s.E, .toX, d, c⟩ : Job p (ι ⊕ Unit)).Glaze E Set.univ
      ((s.E.phaseShoot d).map (Mist.red p n) *ᵥ s.gleam n h)
      ((s.E.phaseShoot c).map (Mist.red p n) *ᵥ s.flash n) := by
  rw [←gleam_one, ←ray_eq, ←ray_eq]
  exact Job.glaze_localShoot _ _ fun z _ w hw =>
    s.act_flash z w (mono _ ((E.density_pos z w).mp hw))

/-- Root minus leaf, sign for our normalized edge. -/
def tinge (x y : GQ) : ι → ℤ_[p] :=
  s.aural.1 ![y, x]

lemma tinge_inj (x y) :
    Matrix.fromRows 1 0 *ᵥ s.tinge x y = s.ta x - s.ta y :=
  s.aural_ta ![y, x]

lemma tinge_apply (x y i) :
    s.tinge x y i = s.ta x (.inl i) - s.ta y (.inl i) :=
  s.aural_apply ![y, x] i

lemma tinge_swap (x y) :
    s.tinge y x = -s.tinge x y :=
  funext fun i => by rw [Pi.neg_apply, tinge_apply, tinge_apply, neg_sub]

lemma tinge_equiv (x y : GQ) (g : GalAbs ℚ_[p]) :
    s.tinge (x * (ratPlace p).loc g) (y * (ratPlace p).loc g) =
      X.act g⁻¹ *ᵥ s.tinge x y := by
  rw [tinge, show ![y * (ratPlace p).loc g, x * (ratPlace p).loc g] =
      (fun i => ![y, x] i * (ratPlace p).loc g) by funext i; fin_cases i <;> rfl]
  exact CRep.Amb.equivariance s.aural ![y, x] g

lemma continuous_tinge :
    Continuous (fun a : GQ × GQ => s.tinge a.1 a.2) := by
  simp only [continuous_pi_iff, tinge_apply]
  exact fun i => (((continuous_apply _).comp s.continuous_ta).comp continuous_fst).sub
    (((continuous_apply _).comp s.continuous_ta).comp continuous_snd)

lemma tinge_tone {n h} {x y : GQ} (e : s.tone n (y/x) = s.tone n h) :
    vy (PadicInt.toZModPow n) (s.tinge x y) =
      vy (PadicInt.toZModPow n) (s.tinge x (h*x)) := by
  have : vy (PadicInt.toZModPow n) (s.ta y) =
      vy (PadicInt.toZModPow n) (s.ta (h*x)) :=
    (by simpa [tone] using congrFun e x)
  funext i
  change PadicInt.toZModPow n _ = PadicInt.toZModPow n _
  rw [tinge_apply, tinge_apply, map_sub, map_sub]
  exact congrArg (_ - ·) (congrFun this (.inl i))

end

variable {G : MatRep ℤ_[p] GQ ι} (s : Springlet (G.res (ratPlace p).loc))

/-- Root-place formula at a fixed relative color. -/
def shadow (h x : GQ) : ι → ℤ_[p] :=
  G.act x *ᵥ s.tinge x (h*x)

lemma continuous_shadow (h) : Continuous (s.shadow h) := by
  unfold shadow
  apply G.continuous_act.matrix_mulVec
  change Continuous ((fun a : GQ × GQ => s.tinge a.1 a.2) ∘ (fun x => (x, h*x)))
  exact s.continuous_tinge.comp (continuous_id.prodMk (continuous_const.mul continuous_id))

lemma shadow_loc (h x : GQ) (g : GalAbs ℚ_[p]) :
    s.shadow h (x * (ratPlace p).loc g) = s.shadow h x := by
  rw [shadow, shadow, ← mul_assoc, tinge_equiv, Matrix.mulVec_mulVec]
  change (G.act _ * G.act ((ratPlace p).loc g⁻¹)) *ᵥ _ = _
  rw [←map_mul, map_inv (ratPlace p).loc, mul_inv_cancel_right]

def shade (n : ℕ) (h x : GQ) : ι → ZMod (p.val^n) :=
  vy (PadicInt.toZModPow n) (s.shadow h x)

lemma lc_shade (n h) : IsLocallyConstant (s.shade n h) :=
  lc_pi_red n (s.continuous_shadow h)

lemma shade_tone {n h} {x y : GQ} (e : s.tone n (y/x) = s.tone n h) :
    vy (PadicInt.toZModPow n) (G.act x *ᵥ s.tinge x y) = s.shade n h x := by
  rw [shade, shadow, vy_mulVec, vy_mulVec, s.tinge_tone e]

/-- Phasewise use of the root-place formula. -/
def silhouette (n : ℕ) (h : GQ) : ι → Glint p n :=
  have hg : Measurable (fun θ : Phase p ↦ θ.rep.g) :=
    TimeType.continuous_g.measurable.comp Phase.measurable_rep
  fun i => WInt.simpleComp n ((continuous_apply i).comp (s.continuous_shadow h)) hg

lemma silhouette_eval (n h) (θ : Phase p) :
    vy (evalRingHom θ) (s.silhouette n h) =
      vy (algebraMap _ _) (s.shadow h θ.rep.g) := rfl

lemma silhouette_shade (n h) (θ : Phase p) :
    vy (evalRingHom θ) (s.silhouette n h) =
      vy (algebraMap _ _) (s.shade n h θ.rep.g) :=
  funext fun _ => (red_toW n _).symm

lemma silhouette_eq (n h) :
    s.silhouette n h =
      (G.phaseLabel n).val *ᵥ ((s.flash n - s.gleam n h) ∘ Sum.inl) := by
  refine sf_ext fun θ => ?_
  rw [silhouette_eval, vy_mulVec, shadow, vy_mulVec]
  change _ = (G.act θ.rep.g).map (algebraMap _ (WInt p n)) *ᵥ _
  congr 1
  funext i
  change algebraMap _ _ _ = _
  rw [tinge_apply, map_sub]
  rfl

lemma shoot_silhouette (c n h) :
    G.globalShoot n c *ᵥ s.silhouette n h =
      ((G.res (ratPlace p).loc).phaseShoot c).map (Mist.red p n) *ᵥ
        ((s.flash n - s.gleam n h) ∘ Sum.inl) := by
  rw [silhouette_eq, Matrix.mulVec_mulVec, MatRep.globalShoot, Matrix.mul_assoc,
    MIso.inv_val, Matrix.mul_one]

lemma silhouette_fee (wx : (G.res (ratPlace p).loc).DRWeights 0 τ)
    (we : s.E.DRWeights 0 τ) (c n h) :
    (s.ken c).map (Mist.red p n) *ᵥ
        ((s.E.phaseShoot c).map (Mist.red p n) *ᵥ (s.flash n - s.gleam n h)) =
      G.globalShoot n c *ᵥ s.silhouette n h := by
  rw [shoot_silhouette, Matrix.mulVec_mulVec, ← Matrix.map_mul, s.ken_shoot wx we]
  simp only [Matrix.map_mul, Matrix.fromCols_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _)]
  rw [← Matrix.mulVec_mulVec, Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
    add_zero]

end Springlet

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
