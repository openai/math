module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEBall
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMove
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleCut
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRExtend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport

/-!
# Filming the cylinder

Apply our path spaces to the cylinder used in rendering. Think of taking a
frame (the spatial slice at one time), then filming all the frames over time.

* `frame`, `encode`: pass from a field given on the closed unit ball (resp.
  the closed solid cylinder) to its projected Fourier representation.
* `decode`: get an actual field by synthesizing the **real part**. Applying
  to `encode` produces a preferred extension (`decode_encode`); sliced form
  `widen`.
* Transfers `Scene` ↔ `reel`, with losses: see `Scene.enc` and `Room.Has.scene_decode`.
  `Scenes` ↔ `reel` convergence, similarly.
* `Mixed.cAt`: triangular regularity implies joint regularity.
* `smooth_cycle`: density of smooth paths in our periodic spaces over Hilbert
  scales.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render

noncomputable section
open StableAttractors.Extensions
set_option autoImplicit false

open scoped Topology Accelerate FastAdditive

section
open Set Torus Wave Cyl

/-- Inverse of `slice`. -/
def merge {E : Type} (u : ℝ → X 3 → E) (x : X 4) : E := u (x 0) (X.tail x)

theorem slice_merge {E : Type} (u : ℝ → X 3 → E) : slice (merge u) = u := rfl

theorem merge_slice {E : Type} (u : X 4 → E) : merge (slice u) = u := by
  funext x; simp only [merge, slice, X.cons_tail]

/-- Drum for the unit ball. -/
abbrev frameDrum (L : ℝ) : Drum where
  L := L
  d := ball 1
  c := cylCover (ball 1)
  b := 0

variable {ι : Type} [Fintype ι]

theorem Drum.nullCorrection (D : Drum) : D.Correction (ι := ι) 0 where
  accel _ _ := rfl
  bar _ _ _ := (HScale.bar_zero _).symm
  period _ _ := rfl
  smooth _ _ _ := ⟨fun _ => 0, contDiff_const, fun _ _ => rfl⟩

theorem frame_cover : (cylCover (ball 1)).Valid (ball 1) := unit_cylDomain.cover

abbrev frameBand {L : ℝ} (hL : 0 < L) {N} (h : (frameDrum L).Correction (ι := ι) N) : Band ι where
  toDrum := frameDrum L
  N := N
  corr := h
  pos := hL
  cover := frame_cover

/-- For using just the period-independent projection; dummy period 1, zero correction. -/
abbrev unitBand (ι : Type) [Fintype ι] : Band ι := frameBand zero_lt_one (Drum.nullCorrection _)

/-! ## Framing and encoding -/

/-- Decode a Reel into a real field. -/
def decode (u : Reel ι) : X 4 → ι → ℝ := merge (synrPi ∘ u)

/-- Characterizing the frame: a projected Fourier field (at least H² for synthesis)
representing f on the closed ball. -/
structure Framed (f : X 3 → ι → ℝ) (u : Strip ι) : Prop where
  has : (Sbox 2).Has u
  fixed : (unitBand ι).cap u = u
  eq : EqOn (synrPi u) f (ball 1)

/-- Projected Fourier representative, when it exists. -/
def frame (f : X 3 → ι → ℝ) : Strip ι := Classical.epsilon (Framed f)

/-- Frame slice-by-slice. -/
def encode (f : X 4 → ι → ℝ) : Reel ι := frame ∘ slice f

/-- Preferred spatial extension to the torus. -/
def widen (f : X 4 → ι → ℝ) : ℝ → X 3 → ι → ℝ := synrPi ∘ encode f

theorem closedBall_eq : closure (interior (ball 1)) = ball 1 :=
  unit_cylDomain.lip.closure_interior.trans unit_cylDomain.compact.isClosed.closure_eq

private theorem extend_fc_eq {f g : X 3 → ℂ} (pf : Per f) (cf : Continuous f)
    (pg : Per g) (cg : Continuous g) :
    (cylCover (ball 1)).extend (ball 1) (fc f) = (cylCover (ball 1)).extend (ball 1) (fc g)
      ↔ EqOn f g (ball 1) := by
  have h := eqIn_fc_cont_iff (s := ball 1) pf cf pg cg
  refine ⟨fun he => ?_, fun he => frame_cover.extend_congr (slow_fc _) (slow_fc _)
    (h.mpr (he.mono interior_subset))⟩
  rw [← closedBall_eq]
  refine (h.mp ?_).closure cf cg
  refine (frame_cover.eqIn_extend (slow_fc f)).symm.trans ?_
  rw [he]; exact frame_cover.eqIn_extend (slow_fc g)

variable {u v : Strip ι} {f g : X 3 → ι → ℝ}

/-- Two inputs project to the same thing iff their real parts agree on the ball.
Hence the uniqueness in `Framed`. -/
theorem cap_eq_iff (hu : (Sbox 2).Has u) (hv : (Sbox 2).Has v) :
    (unitBand ι).cap u = (unitBand ι).cap v ↔ EqOn (synrPi u) (synrPi v) (ball 1) := by
  change (fun i => (cylCover _).extend _ ((Wave.Acc ι).re u i)) =
    (fun i => (cylCover _).extend _ ((Wave.Acc ι).re v i)) ↔ _
  rw [HScale.box_has] at hu hv
  have ht := embed3 le_rfl
  rw [← hu.fcrPi_synrPi ht, ← hv.fcrPi_synrPi ht, funext_iff]
  let part (f : X 3 → ι → ℝ) i x : ℂ := f x i
  have cp {f : X 3 → ι → ℝ} (hf : Has 2 f) i :
      Per (part f i) ∧ Continuous (part f i) :=
    ⟨fun x z => congrArg (fun v => (v i : ℂ)) (hf.per x z),
      Complex.continuous_ofReal.comp ((continuous_apply i).comp hf.cont)⟩
  have h i := extend_fc_eq (cp (hu.synrPi ht) i).1 (cp (hu.synrPi ht) i).2
    (cp (hv.synrPi ht) i).1 (cp (hv.synrPi ht) i).2
  exact ⟨fun he _ hx => funext fun i => Complex.ofReal_injective ((h i).mp (he i) hx),
    fun he i => (h i).mpr fun _ hx => congrArg (fun v => (v i : ℂ)) (he hx)⟩

namespace Framed

theorem cong (h : Framed f u) (e : EqOn f g (ball 1)) : Framed g u :=
  ⟨h.has, h.fixed, h.eq.trans e⟩

theorem unique (h : Framed f u) (h' : Framed f v) : u = v :=
  h.fixed.symm.trans (((cap_eq_iff h.has h'.has).mpr (h.eq.trans h'.eq.symm)).trans h'.fixed)

theorem frame_eq (h : Framed f u) : frame f = u :=
  unique (Classical.epsilon_spec (p := Framed f) ⟨_, h⟩) h

theorem cap (hu : (Sbox 2).Has u) : Framed (synrPi u) ((unitBand ι).cap u) :=
  have h := ((unitBand ι).cap_lin 2).has hu
  have e := (unitBand ι).cap_cap (HScale.box_has.mp hu)
  ⟨h, e, (cap_eq_iff h hu).mp e⟩

/-- Analysis followed by the projection gives a frame for any function agreeing
on the ball with a global H² function. -/
theorem fourier (hg : Has 2 g) (e : EqOn g f (ball 1)) :
    Framed f ((unitBand ι).cap (fcrPi g)) :=
  (cap (HScale.box_has.mpr hg.fcrPi)).cong (by rwa [hg.synrPi_fcrPi (embed3 le_rfl)])

theorem add (h : Framed f u) (j : Framed g v) : Framed (f+g) (u+v) where
  has := h.has.add j.has
  fixed := by rw [((unitBand ι).cap_lin 2).map_add h.has j.has, h.fixed, j.fixed]
  eq := by
    rw [(syn_lin ι le_rfl).map_add h.has j.has]
    exact fun _ hx => congrArg₂ (· + ·) (h.eq hx) (j.eq hx)

theorem smul (h : Framed f u) (z : ℝ) : Framed (z • f) (z • u) where
  has := h.has.smul z
  fixed := by rw [((unitBand ι).cap_lin 2).map_smul h.has, h.fixed]
  eq := by
    rw [(syn_lin ι le_rfl).map_smul h.has]
    exact fun _ hx => congrArg (z • ·) (h.eq hx)

theorem sub (h : Framed f u) (j : Framed g v) : Framed (f-g) (u-v) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using h.add (j.smul (-1))

end Framed

variable {k : ℕ}

theorem ball_cube : ball 1 ⊆ cube 3 := unit_cylDomain.cube.trans interior_subset

theorem cube_two {x : X 3} (hx : ‖x‖ ≤ 2) : x ∈ cube 3 :=
  mem_cube_of_lt (hx.trans_lt (lt_trans (by norm_num) Real.pi_gt_three))

/-!
### Existence and estimate

For Cᵏ functions we can get a frame in Hᵏ (k ≥ 2) with a bound.
First torify (`rolled_bound`): extend by CK extension (support stays
in the cube), roll up, pass from Cᵏ bounds to Hᵏ. Then take Fourier
coefficients and project (`frame_bound`).
-/

variable (ι k) in
private theorem rolled_bound : ∃ C : ℝ, ∀ {M : ℝ} {f : X 3 → ι → ℝ},
    CKBd k f (ball 1) M → ∃ g, Bd (k : ℝ) g (C*M) ∧ EqOn g f (ball 1) := by
  obtain ⟨r, hr⟩ := unit_cylDomain.lip.ckCones unit_cylDomain.compact.isBounded
  obtain ⟨A, _, ha⟩ := cBd_roll (E := ι → ℝ) 3 (isBounded_cube _)
  obtain ⟨B, _, hb⟩ := torus_bd_contDiff (ι → ℝ) 3 k
  refine ⟨B * (A * (ckC 3 k * r⁻¹^(k+3) * r⁻¹^k)), fun {M f} hf => ?_⟩
  let g := ckExtend (ball 1) univ r r f
  have supp : Function.support g ⊆ cube 3 := by
    intro x hx
    apply cube_two
    by_contra! he
    apply hx
    refine hr.ckExtend_vanish (fun y hy => ?_) f
    have : ‖y‖ ≤ 1 := (norm_le_len y).trans hy
    linarith only [this, he, hr.rle, norm_sub_norm_le x y, dist_eq_norm_sub x y, dist_comm x y]
  have ht := ha supp (hr.ckExtend_cb hf)
  refine ⟨roll g, ?_, fun x hx => (roll_eqOn_cube supp (ball_cube hx)).trans
    (hr.ckExtend_eqOn f (subset_closure hx))⟩
  convert hb (per_roll g) ht.reg (fun w hw x _ => ht.bound w hw x) using 1
  ring

variable (ι) in
private theorem frame_bound (hk : 2 ≤ k) :
    ∃ C : ℝ, ∀ {M : ℝ} {f : X 3 → ι → ℝ}, CKBd k f (ball 1) M →
      Framed f (frame f) ∧ (Sbox (k:ℝ)).Has (frame f) ∧
      ‖(Sbox (k:ℝ)).pack (frame f)‖ ≤ C * M := by
  obtain ⟨A, ha⟩ := rolled_bound ι k
  have l := (fcr_lin ι k).trans ((unitBand ι).cap_lin k)
  refine ⟨‖l.clm‖*A, fun {M f} hf => ?_⟩
  obtain ⟨g, hg, e⟩ := ha hf
  have hg' := fbox_has.mpr hg.has
  have ht : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h := Framed.fourier (hg.has.lower ht) e
  rw [h.frame_eq]
  refine ⟨h, l.has hg', ?_⟩
  rw [mul_assoc, l.pack hg']
  refine (l.clm.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply (Fld.bd_iff _ _).mp
  rw [show ((Fbox _ _).pack g : Fld 3 k _).val = g from hg'.val]
  exact hg

/-- Frame at matching regularity. -/
theorem frame_regular (hk : 2 ≤ k) (hf : COn k f (ball 1)) :
    Framed f (frame f) ∧ (Sbox (k:ℝ)).Has (frame f) := by
  have he : CKOn k f (ball 1) :=
    CKOn.of_cOn (by rw [closedBall_eq]; exact unit_cylDomain.compact)
      (by rw [closedBall_eq]; exact hf)
  obtain ⟨C, hc⟩ := frame_bound ι hk
  have h := hc ((ckRep k f (ball 1)).ckBd.congr he.rep)
  exact ⟨h.1, h.2.1⟩

open _root_.Filter

/-- Convergence of frames, assuming jet convergence at converging points of the ball.
Use `frame_bound` on the difference and compactness to get uniform smallness. -/
theorem frame_con (hk : 2 ≤ k) {g : ℋ (X 3 → ι → ℝ)}
    (h : ∀ x : ℋ (X 3), Ev (x ∈ ball 1) → ∀ y, Cv x y → CvJet k g x f y) :
    (Sbox (k:ℝ)).Con (frame g) (frame f) := by
  have hf : COn k f (ball 1) := fun _ hx => (h _ (Ev.all hx) _ cv_const).reg
  have hg : Ev (COn k g (ball 1)) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨y, _, hc⟩ := exists_cv_mem unit_cylDomain.compact hx
    exact (h x hx y hc).uc k le_rfl
  obtain ⟨f1, f2⟩ := frame_regular hk hf
  refine ⟨f2, hg.mono fun he => (frame_regular hk he).2, ?_⟩
  obtain ⟨C, hC⟩ := frame_bound ι hk
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ, hδ, hle⟩ := exists_pos_mul_lt he C
  have he : Ev (∀ w, w.length ≤ k → ∀ x ∈ ball 1, ‖pds w (g-f) x‖ ≤ δ) := by
    refine Ev.forall_words fun w hw => Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨y, hy, hc⟩ := exists_cv_mem unit_cylDomain.compact hx
    have hs := ((h x hx y hc).sub (CvJet.fixed (hf _ hy) hc)).cv w (by exact_mod_cast hw)
    simp only [sub_self, pds_zero] at hs
    exact hs.norm.eventually (ge_mem_nhds (by simpa))
  refine (hg.and he).mono fun ⟨hh, hb⟩ => ?_
  obtain ⟨g1, g2⟩ := frame_regular hk hh
  rw [dist_eq_norm, ← g2.pack_sub f2, ← (g1.sub f1).frame_eq]
  refine lt_of_le_of_lt (hC ?_).2.2 hle
  refine CKBd.of_cOn hδ.le ?_ fun w hw x hx => hb w hw x (interior_subset hx)
  rw [closedBall_eq]
  exact fun _ hx => (hh _ hx).sub (hf _ hx)

/-! ### Time derivatives -/

variable {s : ℝ}

theorem field_eval (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : 2 ≤ s) (x : X 3) :
    (Fbox E s).Lin (Room.full E) (fun u => u x) :=
  ⟨Fld.eval (embed3 hs) x, fun _ => Fld.eval_apply (embed3 hs) _ _⟩

variable (ι) in
theorem strip_eval (hs : 2 ≤ s) (x : X 3) :
    (Sbox s).Lin (Room.full (ι → ℝ)) (fun u => synrPi u x) :=
  (syn_lin ι hs).trans (field_eval _ hs x)

/-- Given continuity of the proposed derivative, we can check time differentiation
pointwise after real synthesis on the ball. Use separating probes: these evaluations
together with the off-projection component (which is just zero on frames). -/
theorem framed_derivative (hs : 2 ≤ s) {f g : ℝ → X 3 → ι → ℝ}
    {a b : ℝ → (Sbox (ι := ι) s).B}
    (hf : ∀ t, Framed (f t) ((Sbox s).val (a t)))
    (hg : ∀ t, Framed (g t) ((Sbox s).val (b t))) (hb : Continuous b)
    (hd : ∀ t x, x ∈ ball 1 → HasDerivAt (fun y => f y x) (g t x) t) (t) :
    HasDerivAt a (b t) t := by
  have c := (unitBand ι).cap_lin s
  let r := ContinuousLinearMap.id ℝ _ - c.clm
  let p (x : ball 1) := (strip_eval ι hs x).clm.prod r
  refine hasDerivAt_of_probes (g := b) p ?_
    (Eventually.of_forall fun _ => hb.continuousAt) (Eventually.of_forall fun y x => ?_)
  · intro u v he
    have hw (w) := ((Wave.Acc ι).box_lower hs).has ((Sbox s).has w)
    have e : c.clm u = c.clm v := by
      apply (Sbox _).inj
      rw [c.val, c.val]
      refine (cap_eq_iff (hw u) (hw v)).mpr fun x hx => ?_
      rw [← (strip_eval ι hs x).val, ← (strip_eval ι hs x).val]
      exact congrArg _ (congrArg Prod.fst (he ⟨x, hx⟩))
    have h : u - c.clm u = v - c.clm v :=
      congrArg Prod.snd (he ⟨0, by simp [ball]⟩)
    rw [e] at h
    exact sub_left_inj.mp h
  · have hw {w z} (h : Framed z ((Sbox s).val w)) : p x w = (z x, 0) := by
      have e : c.clm w = w := (Sbox _).inj ((c.val w).trans h.fixed)
      exact Prod.ext ((strip_eval ι hs x).val w |>.trans (h.eq x.property))
        (sub_eq_zero.mpr e.symm)
    rw [hw (hg _), show (fun z => p x (a z)) = _ from funext fun z => hw (hf z)]
    exact (hd y x x.property).prodMk (hasDerivAt_const _ _)

end

/-!
## Scenes

Start with a Cⁿ field on the cylinder. We want regularity of its encoding.
Pick k ≥ 2 spatial derivatives to reserve: the frames are in Hᵏ and vary
continuously in that space. Encoding respects time differentiation; we get
path regularity by induction, using remaining derivatives in time.

Alongside membership we prove convergence, using jet convergence in the
hypotheses.
-/

section
open Set _root_.Filter Cyl Torus Wave

variable {L : ℝ} {n m : ℕ∞}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X 4 → E} {φ : ℋ (X 4 → E)}

/-- The regularity and periodicity of a field before encoding. -/
structure Scene (L : ℝ) (n : ℕ∞) (f : X 4 → E) : Prop where
  per : Periodic f L
  reg : COn n f (Cyl.tube 1)

/-- Convergence of scenes, tested by jet convergence in the cylinder. -/
structure Scenes (L : ℝ) (n : ℕ∞) (φ : ℋ (X 4 → E)) (f : X 4 → E) : Prop where
  scene : Scene L n f
  ev : Ev (Scene L n φ)
  cv : TubeCv n φ f

namespace Scene

variable (h : Scene L n f)
include h

theorem lower (hm : m ≤ n) : Scene L m f :=
  ⟨h.per, fun x hx => (h.reg x hx).lower hm⟩

theorem at_cons (t : ℝ) {x} (hx : x ∈ ball 1) : CAt n f (X.cons t x) :=
  h.reg _ (tube_mem_cons.mpr hx)

theorem cOn_slice (t : ℝ) : COn n (slice f t) (ball 1) :=
  fun _ hx => cAt_slice (h.at_cons t hx)

theorem fixed : Scenes L n f f :=
  ⟨h, Ev.all h, fun _ _ hc hx => CvJet.fixed (h.reg _ (hc.mem_closed (tube_closed _) hx)) hc⟩

theorem partial_scene (i : Fin 4) (hm : m + 1 ≤ n) : Scene L m (pd i f) where
  per := Function.Periodic.pd h.per i
  reg _ hx := (h.reg _ hx).pd i hm

end Scene

theorem Scenes.lower (h : Scenes L n φ f) (hm : m ≤ n) : Scenes L m φ f :=
  ⟨h.scene.lower hm, h.ev.mono (·.lower hm), h.cv.mono hm⟩

theorem Scenes.partial_scene (h : Scenes L n φ f) (i : Fin 4) (hm : m+1 ≤ n) :
    Scenes L m (pd i φ) (pd i f) :=
  ⟨h.scene.partial_scene i hm, h.ev.mono (·.partial_scene i hm),
    fun x y hc hx => (h.cv x y hc hx).pd i hm⟩

end

variable {ι : Type} [Fintype ι] {f g : X 4 → ι → ℝ} {φ : ℋ (X 4 → ι → ℝ)}
    {k j : ℕ}

theorem Scenes.con_slice (h : Scenes L k φ f) (hk : 2 ≤ k)
    {t : ℋ ℝ} {t₀} (ht : Cv t t₀) :
    (Sbox (k:ℝ)).Con (encode φ t) (encode f t₀) := by
  refine frame_con hk fun x hx y hc => ?_
  have a : CvJet k (X.cons t) x (X.cons t₀) y :=
    ((CvJet.const ht).prodMk (CvJet.id hc)).smooth X.contDiff_cons.contDiffAt
  exact (h.cv _ _ a.val (hx.mono fun e => tube_mem_cons.mpr e)).comp a

theorem Scene.reg_slice (h : Scene L k f) (hk : 2 ≤ k) (t) :
    Framed (slice f t) (encode f t) ∧ (Sbox (k:ℝ)).Has (encode f t) :=
  frame_regular hk (h.cOn_slice t)

namespace Scene

private theorem val_framed (h : Scene L k f) (hk : 2 ≤ k) (t) :
    Framed (slice f t) ((Sbox (k:ℝ)).val ((Sbox (k:ℝ)).pack (encode f t))) := by
  obtain ⟨a, b⟩ := h.reg_slice hk t
  rw [b.val]; exact a

private theorem cont_enc (h : Scene L k f) (hk : 2 ≤ k) :
    Continuous (fun t => (Sbox (k:ℝ)).pack (encode f t)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    tendsto_of_follows fun _ ht => (h.fixed.con_slice hk ht).cv

private theorem enc0 (h : Scene L k f) (hL : 0 < L) (hk : 2 ≤ k) :
    (reel L 0 (k:ℝ)).Has (encode f) :=
  Room.Has.base hL (fun t => congrArg frame (funext (h.per.cons t)))
    (fun t => (h.reg_slice hk t).2) (h.cont_enc hk)

private theorem d_enc (h : Scene L (k+1) f) (hk : 2 ≤ k) (t) :
    (Sbox (k:ℝ)).Slope (encode f) (encode (pd 0 f) t) t := by
  have hp := h.partial_scene 0 le_rfl
  have hf := h.lower (m := k) le_self_add
  refine ⟨_, _, framed_derivative (by exact_mod_cast hk)
    (hf.val_framed hk) (hp.val_framed hk) (hp.cont_enc hk) ?_ t,
    Eventually.of_forall fun r => (hf.reg_slice hk r).2.val, (hp.reg_slice hk t).2.val⟩
  exact fun t _ hx => hasDerivAt_slice ((h.at_cons t hx).diff le_add_self)

theorem dot_encode (h : Scene L 3 f) : dot (encode f) = encode (pd 0 f) :=
  (Room.slope_dOn (h.d_enc (k := 2) le_rfl)).dot

end Scene

private theorem Scenes.enc0 (h : Scenes L k φ f) (hL : 0 < L) (hk : 2 ≤ k) :
    (reel L 0 (k:ℝ)).Con (encode φ) (encode f) :=
  Room.Con.base hL (h.scene.enc0 hL hk) (h.ev.mono (·.enc0 hL hk))
    fun _ _ => h.con_slice hk

/-- Encoding respects convergence (with k ≥ 2 spatial derivatives and j time
derivatives, given total regularity ≥ k+j). -/
theorem Scenes.enc (h : Scenes L n φ f) (hL : 0 < L) (hk : 2 ≤ k) (hn : k+j ≤ n) :
    (reel L j (k:ℝ)).Con (encode φ) (encode f) := by
  induction j generalizing f φ n with
  | zero => exact (h.lower (le_self_add.trans hn)).enc0 hL hk
  | succ j ih =>
    have a := h.lower (m := k) (le_self_add.trans hn)
    rw [Nat.cast_succ, ← add_assoc] at hn
    have b := h.lower ((add_le_add_left le_self_add 1).trans hn)
    exact Room.Con.step hL (a.enc0 hL hk)
      (ih (h.partial_scene 0 hn) le_rfl) (b.ev.mono (·.d_enc hk)) (b.scene.d_enc hk)

/-- Encoding lands in the indicated room. -/
theorem Scene.enc (h : Scene L n f) (hL : 0 < L) (hk : 2 ≤ k) (hn : k+j ≤ n) :
    (reel L j (k:ℝ)).Has (encode f) := (h.fixed.enc hL hk hn).has

theorem Scenes.wide (h : Scenes L n φ f) (hL : 0 < L) (hk : 2 ≤ k) (hn : k+j ≤ n) :
    (fields _ L j (k:ℝ)).Con (widen φ) (widen f) :=
  ((syn_lin ι (by exact_mod_cast hk)).arc L j).con (h.enc hL hk hn)

theorem Scene.wide (h : Scene L n f) (hL : 0 < L) (hk : 2 ≤ k) (hn : k+j ≤ n) :
    (fields _ L j (k:ℝ)).Has (widen f) := (h.fixed.wide hL hk hn).has

theorem framed_encode (h : COn 2 f (Cyl.tube 1)) (t) :
    Framed (slice f t) (encode f t) :=
  (frame_regular (k := 2) le_rfl (fun _ hx => cAt_slice (h _ (tube_mem_cons.mpr hx)))).1

theorem cut_encode (h : COn 2 f (Cyl.tube 1)) : (unitBand ι).cut (encode f) = encode f :=
  funext fun t => (framed_encode h t).fixed

theorem encode_eq {u : Reel ι} (h : ∀ t, Framed (slice f t) (u t)) :
    encode f = u := funext fun t => (h t).frame_eq

theorem decode_encode (h : COn 2 f (Cyl.tube 1)) :
    EqOn (decode (encode f)) f (Cyl.tube 1) :=
  fun x hx => ((framed_encode h (x 0)).eq (show X.tail x ∈ ball 1 from hx)).trans
    (congrArg f (X.cons_tail x))

theorem encode_add (h : COn 2 f (Cyl.tube 1)) (j : COn 2 g (Cyl.tube 1)) :
    encode (f+g) = encode f + encode g :=
  encode_eq fun t => (framed_encode h t).add (framed_encode j t)

theorem encode_sub (h : COn 2 f (Cyl.tube 1)) (j : COn 2 g (Cyl.tube 1)) :
    encode (f-g) = encode f - encode g :=
  encode_eq fun t => (framed_encode h t).sub (framed_encode j t)

theorem encode_smul (h : COn 2 f (Cyl.tube 1)) (z : ℝ) :
    encode (z • f) = z • encode f :=
  encode_eq fun t => (framed_encode h t).smul z

theorem encode_of_eq {u : Reel ι} (hu : ∀ t, (Sbox 2).Has (u t))
    (e : EqOn (decode u) f (Cyl.tube 1)) : encode f = (unitBand ι).cut u :=
  encode_eq fun t => (Framed.cap (hu t)).cong (fun x hx =>
    have h : slice (decode u) t x = _ := e (tube_mem_cons.mpr hx)
    by rw [decode, slice_merge] at h; exact h)

theorem widen_eq (h : COn 2 f (Cyl.tube 1)) :
    EqOn (merge (widen f)) f (Cyl.tube 1) := decode_encode h

theorem widen_add (h : COn 2 f (Cyl.tube 1)) (j : COn 2 g (Cyl.tube 1)) :
    widen (f+g) = widen f + widen g := by
  unfold widen
  rw [encode_add h j]
  exact funext fun t => (syn_lin ι le_rfl).map_add (framed_encode h t).has (framed_encode j t).has

end

/-!
## Joint regularity and decoding

For `fields` (paths of actual spatial fields), triangular regularity `Mixed L k`
implies joint Cᵏ on spacetime. Induct using `sweep` (derivatives in any of
the four directions), which preserves triangular regularity at the expense
of one level. Use rectangular regularity for the convergence version and
the version with an extra parameter.

Specialize to decodings of reels by applying to the real synthesis.
-/

section
open Set _root_.Filter Cyl Torus Wave
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k j : ℕ} {L s : ℝ} {f : ℝ → X 3 → E} {φ : ℋ (ℝ → X 3 → E)}

private theorem deriv_line {g : ℝ → E} {d t} (h : HasDerivAt g d t) :
    HasDerivAt (fun z => g (t+z)) d 0 :=
  HasDerivAt.comp_const_add _ _ (by simpa only [add_zero])

private theorem line_succ {A I : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Axes A I] [Fintype I] {g : A → E} (d : I → A → E)
    (hd : ∀ i x, HasLineDerivAt ℝ g (d i x) x (axis _ i)) (h : ∀ i x, CAt k (d i) x) (x) :
    CAt (k+1 : ℕ) g x := by
  have df y := hasFDeriv_of_line (fun i => Eventually.of_forall (hd i))
    (fun i => (h i y).continuousAt)
  exact CAt.succ_of_hasFDerivAt (Eventually.of_forall df) <|
    ContDiffAt.sum fun i _ => (h i x).clm (columnL A E i)

private theorem cAt_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {g : A → E} (h : ∀ x : ℋ A, ∀ y, Cv x y → Cv (g x) (g y)) (x) :
    CAt (0 : ℕ) g x :=
  ContDiff.contDiffAt (contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun y =>
    tendsto_of_follows fun x => h x y))

private theorem level {b : ℕ} (hb : b ≤ k) (hs : k+2 ≤ s) : b+2 ≤ s :=
  (add_le_add_left (Nat.cast_le.mpr hb) _).trans hs

/-- Slice form of a partial derivative. -/
def sweep : Fin 4 → (ℝ → X 3 → E) → ℝ → X 3 → E :=
  Fin.cases (fun f t x => deriv (fun r => f r x) t) (fun i f => pd i ∘ f)

variable (E L k) in
theorem sweep_time (hs : 2 ≤ s) :
    (fields E L (k+1) s).Lin (fields E L k s) (sweep 0) :=
  ⟨PC.d, fun f => funext fun t => funext fun x =>
    ((field_eval E hs x).slope (Room.arc_slope f t)).full.deriv.symm⟩

theorem Room.Has.sweep_time (h : (fields E L (k+1) s).Has f) (hs : 2 ≤ s) (t) (x) :
    HasDerivAt (fun r => f r x) (sweep 0 f t x) t := by
  obtain ⟨u, rfl⟩ := h
  exact ((field_eval E hs x).slope (Room.arc_slope u t)).full.differentiableAt.hasDerivAt

variable [FiniteDimensional ℝ E]

/-- Triangular regularity, allowing a fixed budget to be spent between
time derivatives and spatial derivatives. -/
def Mixed (L : ℝ) (k : ℕ) (f : ℝ → X 3 → E) : Prop :=
  ∀ j l : ℕ, j+l ≤ k → (fields E L j (l+2)).Has f

variable (E L) in
private theorem sweep_mix (j l : ℕ) (i) :
    ∃ a b : ℕ, a ≤ j+1 ∧ b ≤ l+1 ∧ a+b ≤ j+l+1 ∧
      (fields E L a (b+2)).Lin (fields E L j (l+2)) (sweep i) := by
  cases i using Fin.cases with
  | zero =>
    exact ⟨j+1, l, le_rfl, Nat.le_succ _, by omega, sweep_time _ _ _ (by linarith)⟩
  | succ i =>
    refine ⟨j, l+1, Nat.le_succ _, le_rfl, by omega, ?_⟩
    rw [sweep, Fin.cases_succ]
    have hs : ((3:ℕ):ℝ) / 2 + 1 < (l+1 : ℕ)+2 := by push_cast; linarith
    have ht : (l:ℝ)+2 ≤ (l+1 : ℕ)+2 - 1 := by push_cast; linarith
    have h : (Fbox E ((l+1 : ℕ)+2)).Lin (Fbox E (l+2)) (pd i) :=
      ⟨Fld.partialOp hs ht i, Fld.val_partialOp hs ht i⟩
    exact h.arc L j

theorem Mixed.swept (h : Mixed L (k+1) f) (i) : Mixed L k (sweep i f) := by
  intro j l hj
  obtain ⟨a, b, _, _, _, t⟩ := sweep_mix E L j l i
  exact t.has (h a b (by omega))

theorem Mixed.line (h : Mixed L (k+1) f) (i) (x) :
    HasLineDerivAt ℝ (merge f) (merge (sweep i f) x) x (axis _ i) := by
  rw [← X.cons_tail x]
  generalize x 0 = t
  generalize X.tail x = y
  unfold HasLineDerivAt
  cases i using Fin.cases with
  | zero =>
    rw [axis_zero]
    simp_rw [← X.cons_smul, ← X.cons_add, smul_zero, add_zero, mul_one]
    exact deriv_line ((h 1 0 (by omega)).sweep_time (by norm_num) t y)
  | succ i =>
    rw [axis_succ, sweep, Fin.cases_succ]
    simp_rw [← X.cons_smul, ← X.cons_add, mul_zero, add_zero]
    change HasLineDerivAt ℝ (f t) (pd i (f t) y) y (axis _ i)
    obtain ⟨v, hv⟩ := (h 0 1 (by omega)).slice t
    rw [← hv]
    have a := Fld.contDiff (k := 1) v (by norm_num)
    exact ((a.differentiable (by norm_num)) y).along_line _

omit [FiniteDimensional ℝ E] in
theorem Room.Con.fbox_val {g : ℋ (X 3 → E)} {g₀} (h : (Fbox E s).Con g g₀)
    (hs : 2 ≤ s) {x : ℋ (X 3)} {y} (hx : Cv x y) : Cv (g x) (g₀ y) := by
  have ht := embed3 hs
  have he {f} (h : (Fbox E s).Has f) t :
      Fld.eval ht t ((Fbox E s).pack f) = f t :=
    (Fld.eval_apply ..).trans (congrFun h.val t)
  refine (cv_apply (Fld.eval ht x) (Ev.all (Fld.norm_eval_le ht x)) h.cv ?_).congr_ev ?_
  · simp_rw [he h.has]
    exact hx.post (fbox_has.mp h.has).cont.continuousAt
  · exact h.ev.mono fun h => he h x

omit [FiniteDimensional ℝ E] in
theorem Room.Con.merge_val (h : (fields E L k s).Con φ f) (hs : 2 ≤ s)
    {x : ℋ (X 4)} {y} (hx : Cv x y) : Cv (merge φ x) (merge f y) :=
  (h.slice (hx.post (continuous_apply _).continuousAt)).fbox_val hs hx.xtail

/-- Triangular regularity gives joint regularity. -/
theorem Mixed.cAt (h : Mixed L k f) (x : X 4) : CAt k (merge f) x := by
  induction k generalizing f x with
  | zero => exact cAt_zero (fun _ _ => (h 0 0 le_rfl).const.merge_val (by norm_num)) x
  | succ k ih => exact line_succ _ h.line (fun i => ih (h.swept i)) x

theorem Mixed.pd_merge (h : Mixed L (k+1) f) (i) :
    pd i (merge f) = merge (sweep i f) :=
  funext fun x => (((h.cAt x).diff (by simp)).hasFDerivAt.hasLineDerivAt _).unique (h.line i x)

omit [FiniteDimensional ℝ E] in
theorem Room.Has.mixed (h : (fields E L j s).Has f) (hj : k ≤ j) (hs : k+2 ≤ s) :
    Mixed L k f :=
  fun _ _ _ => (fields_lower L E (by omega) (level (by omega) hs)).has h

theorem sweep_lin (hj : k+1 ≤ j) (hs : (k+1 : ℕ)+2 ≤ s) (i) :
    (fields E L j s).Lin (fields E L k (k+2)) (sweep i) := by
  obtain ⟨a, b, ha, hb, _, h⟩ := sweep_mix E L k k i
  exact (fields_lower L E (ha.trans hj) (level hb hs)).trans h

private theorem at_least_two (hs : k+2 ≤ s) : 2 ≤ s :=
  (le_add_of_nonneg_left (Nat.cast_nonneg k)).trans hs

theorem Room.Con.merge_jet (h : (fields E L j s).Con φ f)
    (hj : k ≤ j) (hs : k+2 ≤ s)
    {x : ℋ (X 4)} {y} (hx : Cv x y) : CvJet k (merge φ) x (merge f) y := by
  induction k generalizing f φ j s
  all_goals
    have a := h.has.mixed hj hs
    have b := h.ev.mono (·.mixed hj hs)
    have uc := UCAt.of_ev (b.mono (·.cAt x))
    have v := h.merge_val (at_least_two hs) hx
  case zero => exact CvJet.of_zero uc (a.cAt y) v
  case succ k ih =>
    refine CvJet.of_pd (k := k) uc (a.cAt y) v fun i => ?_
    have c := ih ((sweep_lin hj hs i).con h) le_rfl le_rfl
    exact c.congr (b.mono fun t => Eventually.of_forall (congrFun (t.pd_merge i)))
      (Eventually.of_forall (congrFun (a.pd_merge i)))

omit [FiniteDimensional ℝ E] in
theorem Room.Has.per_merge (h : (fields E L j s).Has f) : Periodic (merge f) L := by
  intro x
  rw [← X.cons_tail x, ← X.cons_add, add_zero]
  exact congrFun (h.per _) _

theorem Room.Has.scene (h : (fields E L j s).Has f)
    (hj : k ≤ j) (hs : k+2 ≤ s) : Scene L k (merge f) :=
  ⟨h.per_merge, fun x _ => (h.mixed hj hs).cAt x⟩

theorem Room.Con.scenes (h : (fields E L j s).Con φ f)
    (hj : k ≤ j) (hs : k+2 ≤ s) : Scenes L k (merge φ) (merge f) :=
  ⟨h.has.scene hj hs, h.ev.mono (·.scene hj hs), fun _ _ hx _ => h.merge_jet hj hs hx⟩

omit [FiniteDimensional ℝ E] in
theorem merge_eval (hs : 2 ≤ s) (x : X 4) :
    (fields E L j s).Lin (Room.full E) (fun u => merge u x) :=
  ((Fbox E s).time L j (x 0)).trans (field_eval E hs (X.tail x))

/-- Parameter and spacetime joint regularity. -/
theorem Room.Regular.joint {g : ℝ → ℝ → X 3 → E} (hf : (fields E L j s).Regular g)
    (hj : k ≤ j) (hs : k+2 ≤ s) (x : ℝ × X 4) :
    CAt k (fun z => merge (g z.1) z.2) x := by
  induction k generalizing g j s x with
  | zero =>
    refine cAt_zero (fun _ _ hy => ?_) x
    exact (hf.con hy.fst_nhds).merge_val (at_least_two hs) hy.snd_nhds
  | succ k ih =>
    obtain ⟨v, hv, hd⟩ := hf.tangent
    let d (i : Unit ⊕ Fin 4) (z : ℝ × X 4) : E :=
      i.elim (fun _ => merge (v z.1) z.2) (fun i => merge (sweep i (g z.1)) z.2)
    refine line_succ d ?_ ?_ x
    · intro i z
      rcases i with _ | i
      · simpa only [HasLineDerivAt, axis_inl, axis_real, Prod.smul_mk, smul_eq_mul, mul_one,
          smul_zero, Prod.fst_add, Prod.snd_add, add_zero, Sum.elim_inl, d] using
          deriv_line ((merge_eval (at_least_two hs) z.2).slope (hd z.1)).full
      · simpa only [HasLineDerivAt, axis_inr, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.fst_add,
          add_zero, Prod.snd_add, Sum.elim_inr, d] using ((hf.has z.1).mixed hj hs).line i z.2
    rintro (_ | i)
    · exact ih hv (Nat.le_of_succ_le hj) (level (Nat.le_succ k) hs)
    · exact ih ((sweep_lin hj hs i).smooth.regular hf) le_rfl le_rfl

variable {ι : Type} [Fintype ι] {u : Reel ι} {v : ℋ (Reel ι)}

variable (ι L j) in
theorem syn_reel (hs : 2 ≤ s) :
    (reel (ι := ι) L j s).Lin (fields _ L j s) (fun u => synrPi ∘ u) :=
  (syn_lin _ hs).arc L j

namespace Room

/-- Regularity after decoding: total order k for k time derivatives and k+2 spatial. -/
theorem Has.scene_decode (h : (reel L j s).Has u)
    (hj : k ≤ j) (hs : k+2 ≤ s) : Scene L k (decode u) :=
  ((syn_reel _ _ _ (at_least_two hs)).has h).scene hj hs

theorem Has.cAt_decode (h : (reel L j s).Has u)
    (hj : k ≤ j) (hs : k+2 ≤ s) (x) : CAt k (decode u) x :=
  (((syn_reel _ _ _ (at_least_two hs)).has h).mixed hj hs).cAt x

theorem Con.scenes_decode (h : (reel L j s).Con v u)
    (hj : k ≤ j) (hs : k+2 ≤ s) : Scenes L k (decode v) (decode u) :=
  ((syn_reel _ _ _ (at_least_two hs)).con h).scenes hj hs

theorem Con.jet_decode (h : (reel L j s).Con v u)
    (hj : k ≤ j) (hs : k+2 ≤ s)
    {x : ℋ (X 4)} {y} (hx : Cv x y) : CvJet k (decode v) x (decode u) y :=
  ((syn_reel _ _ _ (at_least_two hs)).con h).merge_jet hj hs hx

end Room

variable (L ι j) in
theorem decode_eval (hs : 2 ≤ s) (x : X 4) :
    (reel (ι := ι) L j s).Lin (Room.full _) (fun u => decode u x) :=
  ((Sbox s).time L j (x 0)).trans (strip_eval _ hs (X.tail x))

variable {u₂ : Reel ι}

theorem Room.Has.decode_add (hu : (reel L j s).Has u) (hu₂ : (reel L j s).Has u₂) (hs : 2 ≤ s) :
    decode (u+u₂) = decode u + decode u₂ :=
  funext fun _ => (decode_eval _ _ _ hs _).map_add hu hu₂

theorem Room.Has.decode_sub (hu : (reel L j s).Has u) (hu₂ : (reel L j s).Has u₂) (hs : 2 ≤ s) :
    decode (u-u₂) = decode u - decode u₂ :=
  funext fun _ => (decode_eval _ _ _ hs _).map_sub hu hu₂

theorem Room.Has.decode_smul (hu : (reel L j s).Has u) (hs : 2 ≤ s) (z : ℝ) :
    decode (z • u) = z • decode u :=
  funext fun _ => (decode_eval _ _ _ hs _).map_smul hu z

theorem decode_zero : decode (0 : Reel ι) = 0 :=
  funext fun _ => (decode_eval 0 0 ι le_rfl _).zero

theorem encode_zero : encode (0 : X 4 → ι → ℝ) = 0 := by
  have h : COn 2 (0 : X 4 → ι → ℝ) (Cyl.tube 1) := fun _ _ => contDiffAt_const
  simpa using encode_sub h h

theorem Room.Has.decode_dot (h : (reel L j s).Has u) (hj : 1 ≤ j) (hs : 3 ≤ s) :
    decode (Render.dot u) = pd 0 (decode u) := by
  funext x
  rw [← X.cons_tail x]
  exact ((strip_eval ι ((by norm_num : (2:ℝ) ≤ 3).trans hs) _).slope
    ((h.lower hj le_rfl).slope _)).full.unique
    (hasDerivAt_slice ((h.cAt_decode hj (by norm_num; assumption) _).diff (by decide)))

end

/-!
## Density

To upgrade time regularity to smooth for x in PC:

* The PC-valued function of increments, giving a time translation of x,
  is continuous (`shift`). Mollify it. At increment zero, we get something
  converging to x in PC.
* By point evaluation, this is just x mollified in time. Hence smooth.

Then for Hilbert scales we follow this by a cutoff for spatial regularity.
-/

open Set _root_.Filter _root_.Function MeasureTheory
open scoped _root_.ContDiff Convolution

namespace PC

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : ℝ} (hL : 0 < L) {k : ℕ}

include hL

private theorem cv_map_id (A : ℋ (E →L[ℝ] E))
    (h : ∀ x : ℋ E, ∀ y, Cv x y → Cv (A x) y)
    {x : ℋ (PC L k E)} {y} (hx : Cv x y) : Cv (map A x) y := by
  induction k with
  | zero => exact cv_base hL (fun _ _ ht => h _ _ (cv_path hx ht))
  | succ k ih =>
    have a (M : E →L[ℝ] E) (z : PC L (k+1) E) : d (map M z) = map M (d z) :=
      ext fun t => (deriv _ _).unique (M.hasFDerivAt.comp_hasDerivAt _ (deriv z t))
    refine cv_succ hL (fun _ _ ht => h _ _ (cv_path hx ht)) ?_
    simp_rw [a]
    exact ih (hx.post d.continuous.continuousAt)

private theorem shift (x : PC L k E) :
    ∃ y : ℝ → PC L k E, Continuous y ∧ ∀ t r, (y t).path r = x.path (t+r) := by
  choose y he using fun t => of_smooth hL k (f := fun r => x.path (t+r))
    (fun r => by dsimp; rw [← add_assoc, x.per]) (x.smooth.comp (contDiff_const.add contDiff_id))
  refine ⟨y, continuous_iff_continuousAt.mpr fun s => tendsto_of_follows fun t ht => ?_,
    fun t => congrFun (he t)⟩
  change Cv (y t) (y s)
  induction k
  all_goals
    have h (r : ℋ ℝ) a (hr : Cv r a) : Cv ((y t).path r) ((y s).path a) := by
      simp_rw [he]
      exact x.continuous.continuousAt.tendsto.comp (ht.add hr)
  case zero => exact cv_base hL h
  case succ k ih =>
    refine cv_succ hL h (ih (d x) (fun t => d (y t)) fun t => funext fun r => ?_)
    apply (deriv (y t) r).unique
    rw [he]
    exact (deriv x _).comp_const_add _ _

theorem approximate [CompleteSpace E] (x : PC L k E) :
    ∃ z : ℋ (PC L k E), Cv z x ∧ Ev (ContDiff ℝ ∞ z.path) := by
  obtain ⟨y, hc, he⟩ := shift hL x
  let r : ℋ ℝ := 1 / (Cur.n + 1 : ℝ)
  have hr : Cv r 0 := tendsto_one_div_add_atTop_nhds_zero_nat.comp follows_n
  let φ : ℋ (ContDiffBump (0:ℝ)) := ⟨r/2, r, by unfold r; positivity,
    half_lt_self (by unfold r; positivity)⟩
  refine ⟨(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] y) 0, ?_, Ev.all ?_⟩
  · rw [← show y 0 = x from ext fun t => by rw [he, zero_add]]
    exact ContDiffBump.convolution_tendsto_right_of_continuous (φ := @φ) hr hc 0
  intro c
  suffices e : ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] y) 0).path =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] x.path) from
    e.symm ▸ φ.hasCompactSupport_normed.contDiff_convolution_left _
      φ.contDiff_normed x.continuous.locallyIntegrable
  funext t
  change ev t _ = _
  unfold convolution
  have hi := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume) φ.continuous_normed hc.locallyIntegrable 0
  rw [← (ev t).integral_comp_comm hi]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  change ev t (φ.normed volume a • y (0-a)) = φ.normed volume a • x.path (t-a)
  rw [map_smul]
  change φ.normed volume a • (y _).path t = _
  rw [he, show 0-a+t = t-a by ring]

end PC
open HScale

variable {E : Type} [AddCommGroup E] [Module ℂ E] (S : HScale E)
    {L s : ℝ} (hL : 0 < L) {k : ℕ}

include hL in
/-- Smooth paths (all time and spatial orders) are dense in each `cycle`. -/
theorem smooth_cycle {u : ℝ → E} (hu : (S.cycle L k s).Has u) :
    ∃ w : ℋ (ℝ → E), (S.cycle L k s).Con w u ∧ Ev (∀ j t, (S.cycle L j t).Has w) := by
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨z, hz, he⟩ := PC.approximate hL x
  let A : ℋ (S.Space s →L[ℝ] S.Space s) := (S.op_cut s Cur.n).clm.restrictScalars ℝ
  refine ⟨_, (S.cycle L k s).con (PC.cv_map_id hL A ?_ hz), he.mono ?_⟩
  · intro v y hv
    refine cv_apply A (C := S.cost s) (Ev.all (S.op_cut _ _).norm_clm_le) hv ?_
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_eq_norm]
    exact y.property.tendsto_cut.comp (tendsto_natCast_atTop_atTop.comp follows_n)
  · intro _ h j t
    apply (S.cycle_lower L le_rfl (le_max_right s t)).has
    let B := (S.op_cut_up (Nat.cast_nonneg Cur.n) (le_max_left s t)).clm.restrictScalars ℝ
    obtain ⟨v, hv⟩ := PC.of_smooth hL j (z.per.comp B)
      (B.contDiff.comp (h.of_le (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))))
    refine ⟨v, funext fun p => ?_⟩
    exact congrArg Space.val (congrFun hv p)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render
