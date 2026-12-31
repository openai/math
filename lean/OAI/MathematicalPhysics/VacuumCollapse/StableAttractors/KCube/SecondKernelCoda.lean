module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube.SecondKernelCircuit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Finite
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube.SecondKernelArc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelDynamics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube.SecondKernelEnsemble
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Conclusion of forward cube estimates

For the forward signals there is an extra requirement in case of probes
that fade on the tail. Here we prove that estimate (`Circuit.tail`).
Then we show how the forward solutions give an `Ensemble`; in combination
we get all the forward estimates (`Circuit.front_music`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube

set_option autoImplicit false
open Filter Set
open scoped Topology

noncomputable section

open scoped Accelerate FastAdditive Aug.SpectralMemo

section
open scoped Dominance Est
open Station Beat Wedge Ray Cyl Source ER Listening Gauge

/-!
For a cube as in `Piano`, we use a fixed polynomial rescaling to obtain
a cost exponent independent of momentum order in the Decaying conclusion.
(We pick the enlargement in `Circuit.tail` using `Circuit.loud`,
`inflatable`, so its exponent may be taken arbitrarily large.)

The idea for the transport error:

* The `Fades` hypothesis says metric differences are negligible throughout
  a tail tube. We translate this into bounds on the compactified Hamiltonian,
  first with depth weights. Recall we already have substantial unweighted
  bounds (`Piano.quadratic`); in conjunction, we get negligible Hamiltonian
  differences. Use interpolation, so these estimates pass to velocities.
* Now we compare two transport operators on a compactified incoming
  solution, using that `tuck` is common and smooth at any finite time and
  we've quantified the smallness of the mismatch in velocities.
  Differences of the `reed` sources themselves have the needed all-order
  bounds in momentum, which transfer to the beat.

Names:

* `Mute` is an extra condition on the monad where we want small mismatch.
* `buzz` is normalized mismatch at one corner.
* `quatre` combines the four real mixed differences.
-/

variable {K : Scale} {δ : ℋ ℝ} {hs : IsStep K δ} {a : ℝ}

/-! ## Difference estimates -/

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : ℋ (Cube F)} {y : F}

lemma all_steps (hs : IsStep K δ) (hc : Cv (u none none) y)
    (h : ∀ i j, (i ≠ none ∨ j ≠ none) → K.Negl (Cube.diff δ u i j)) (b) :
    Chime (inflate hs b) u y := by
  intro i j
  by_cases ho : i ≠ none ∨ j ≠ none
  · simp only [inflate, diff_resize, base_off _ ho, cv_zero_iff]
    dominance only [h i j ho]
  · push Not at ho; obtain ⟨rfl, rfl⟩ := ho; exact hc

lemma of_all_steps (a) (h : ∀ b, Chime (inflate hs b) u y) {i j}
    (ho : i ≠ none ∨ j ≠ none) :
    K.Negl (Cube.diff (inflate hs a).ε u i j) := by
  intro b
  have hd := Cv.dom (h (a + min b 0) i j)
  simp only [inflate, diff_resize] at hd ⊢
  dominance only [hd, count_pos ho, min_le_left b 0, min_le_right b 0]

lemma of_reports (h : ∀ k : ℝ, ∃ y, Chime (inflate hs a) (fun i j => K.val ^ k • u i j) y)
    (i j) :
    K.Negl (Cube.diff δ u i j) := by
  intro b
  obtain ⟨_, hy⟩ := h (a * count i j - b)
  have hd := Cv.dom (hy i j)
  simp only [inflate, diff_resize, Cube.diff_smul] at hd
  dominance only [hd]

end

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {y : ℋ E}

/-- Derivative is negligible by interpolation. -/
lemma faint_deriv {f : ℋ (E → F)}
    (lo : ∀ z : ℋ E, Cv z x → K.Negl (f z))
    (hi : ∀ z : ℋ E, Cv z x → K.g.Sym 2 f z 1 1)
    (hy : Cv y x) :
    K.Negl (fderiv ℝ f y) := by
  intro b
  obtain ⟨e, he⟩ := exists_gt (max 0 (-b))
  obtain ⟨he, hb⟩ := max_lt_iff.mp he
  have h : K.g.Sym 1 f y 1 (1 * K.val⁻¹ ^ e) :=
    interp_fin (l := 2*e) (h := 0) hy (show 1 ≤ 2 by decide) he
      (by push_cast; linarith only) (by simp) (Ev.all (inv_pos.mpr K.pos))
      (by dominance only)
      (fun z hz => by dominance only [lo z hz])
      (fun z hz => by simpa using hi z hz)
  dominance only [h.drift.d1_one le_rfl, hb]

/-- If a chord has negligible differences in values (throughout a monad),
reference derivative minus corner derivatives, scaled by any moderate factor,
form a chime at zero. -/
lemma Chord.faint {τ : Gap} {f : ℋ (Cube (E → F))} {g : E → F}
    (h : Chord τ 2 f x g) (hc : Ev (f none none = g))
    (lo : ∀ {i j}, (i ≠ none ∨ j ≠ none) → ∀ z : ℋ E, Cv z x → K.Negl (Cube.diff τ.ε f i j z))
    (hy : Cv y x) {r : ℋ ℝ} (hr : K.Modt r) :
    Chime τ (fun i j => r • (fderiv ℝ g y - fderiv ℝ (f i j) y)) 0 := by
  intro i j
  rw [base_zero]
  by_cases ho : i ≠ none ∨ j ≠ none
  · simp only [Cube.diff_smul, Cube.diff_sub, diff_const, base_off _ ho, zero_sub, cv_zero_iff]
    have hz := faint_deriv (lo ho) (fun z hg => (h i j z hg).sym.of_ordinary) hy
    have hd := hz.congr ((cubeAll fun p q =>
      (h.corner p q y hy).uc.diff (by norm_num)).mono fun g => (diff_fderiv _ g i j).fderiv)
    dominance! only [hd, hr]
  · push Not at ho; obtain ⟨rfl, rfl⟩ := ho
    exact cv_const.congr_ev (hc.mono fun e => by rw [← e]; simp [Cube.diff, Cube.diff1])

end

variable {c : Config} {s : Station c} {p : Key c} {u : ℋ (Cube (Key c))}
  {R : ℝ} {x : Tip} {z : ℋ Z}

/-! ## From metric to Hamiltonian -/

/-- Metric differences are negligible throughout a compact-coordinate monad. -/
def Mute (K : Scale) (δ : ℋ ℝ) (s : Station c) (u : ℋ (Cube (Key c))) (x : Tip) : Prop :=
  ∀ z : ℋ Z, Cv (tuck s z) x → ∀ i j : Slot, (i ≠ none ∨ j ≠ none) →
    K.Negl (Cube.diff δ (fun i j => (u i j).s.orbit.pull) i j z.1)

/-- Growth-normalized phase, even at the past endpoint. -/
def mask (s : Station c) (x : Tip) := hood s (x.1 ^ expo c) (1, x.2)

variable [c.Ready]

lemma mask_ne (hg : s.Good) (hx : Safe s x) : (mask s x).2 ≠ 0 := by
  rcases hx with ⟨z, rfl, hn⟩ | ⟨hp, _, hn⟩
  · exact hood_ne s hn _
  · have h := zoom_patch hg hp (x := (1, x.2)) one_pos
    rw [show patch x.1 (1, x.2) = x by simp [patch]] at h
    intro e
    apply hn
    unfold mask at e
    simpa [e] using congrArg (fun y => y.2.2) h

lemma mask_compact (hg : s.Good) (hv : p.s.v = s.v) (hp : 0 < x.1) :
    (freq s * x.1 ^ (expo c + 2)) • compact false p x =
      blow s.v false (x.1, (p.s.glass (showZ s x).1, 0), mask s x) := by
  have e : patch x.1 (1, x.2) = x := by simp [patch]
  have h := compact_patch hg hv hp (x := (1, x.2)) one_pos false
  have h' := zoom_patch hg hp (x := (1, x.2)) one_pos
  rw [e] at h h'
  rw [smul_eq_mul, mul_assoc, h, cone, showZ, h']
  dsimp
  rw [mul_one, mul_div_cancel₀ _ (positive hg).ne']
  rfl

namespace Piano
variable (P : Piano (inflate hs a) p R u) (hx : Loft p R x)
include P hx

lemma flying (hz : Cv (tuck p.s z) x) : Ev (Flying p.s z) := by
  evt [P.shine hx hz none none, P.center] with h e
  rw [e] at h
  exact h.flying P.good P.lobby

variable (hm : Mute K δ p.s u x)
include hm

lemma glass (hz : Cv (tuck p.s z) x) :
    ∃ g, Temporal g ∧ ∀ b, Chime (inflate hs b) (fun i j => (u i j).s.glass z.1) g := by
  obtain ⟨g, hg, ht⟩ := (glass_low P.good ((P.flying hx hz).mono fun h =>
    clear_subset_tube (h.clear P.good))).1
  refine ⟨g, ht, all_steps hs (hg.congr_ev (P.center.mono fun e => by rw [e])) ?_⟩
  intro i j ho k
  change K.Bd k (Cube.diff δ (fun i j => unpackCLM ((u i j).s.orbit.pull z.1)) i j)
  simp only [diff_clm, Cube.diff_apply]
  exact .of_dom ((hm _ hz i j ho k).dom.clm _)

lemma masked {y : ℋ Tip} (hy : Cv y x) (hp : Ev (0 < y.1)) :
    ∃ r, ∀ b, Chime (inflate hs b) (fun i j =>
      (freq p.s * y.1 ^ (expo c + 2)) • compact false (u i j) y) r := by
  have hz : Cv (tuck p.s (showZ p.s y)) x :=
    hy.congr_ev (hp.mono fun h => (tuck_show P.good h).symm)
  obtain ⟨g, ht, hg⟩ := P.glass hx hm hz
  have hc : Cv (mask p.s y) (mask p.s x) :=
    (hood_burst P.good (hy.fst_nhds.rpow_const (.inr (expo_pos c).le)) _ _
      (tendsto_const_nhds.prodMk_nhds hy.snd_nhds)).val
  refine ⟨_, fun b => (((Chime.flat hy.fst_nhds).prod
    (((hg b).prod (.fixed 0)).prod (.flat hc))).post
      ((blow_reg p.s.v false ht (mask_ne P.good (P.safe hx))).lower le_top)).congr fun i j => ?_⟩
  evt [hp, P.corner i j] with hp g
  exact mask_compact P.good g.2 hp

/-- Remove the depth weight paid in `masked`. -/
lemma faint {i j} (ho : i ≠ none ∨ j ≠ none) (y : ℋ Tip) (hy : Cv y x) :
    K.Negl (sheetOp (inflate hs a) u false i j y) := by
  by_cases hp : Ev (0 < y.1)
  · obtain ⟨_, h⟩ := P.masked hx hm hy hp
    have hd := of_all_steps a h ho
    have hq := P.quadratic (P.safe hx) false hy i j
    simp only [Cube.diff_smul] at hd
    simp only [sheetOp, ← Cube.diff_apply] at hq ⊢
    dominance! only [hp, hd, hq, positive P.good, expo_pos c]
  · exact Scale.Negl.zero.congr ((Ev.not_iff.mpr hp).mono fun h => by
      simp only [sheetOp, ← Cube.diff_apply, compact, ite_eq_right h, diff_const, base_zero])

end Piano

/-- Compact wind mismatch (reference minus corner). -/
def gustErr (p q : Key c) (x : Tip) :=
  wind p x.1 x.2 - wind q x.1 x.2

lemma Piano.gust (P : Piano (inflate hs a) p R u) (hx : Loft p R x)
    (hm : Mute K δ p.s u x) {y : ℋ Tip} (hy : Cv y x) {r : ℋ ℝ} (hr : K.Modt r) :
    Chime (inflate hs a) (fun i j => r • gustErr p (u i j) y) 0 := by
  have h := (P.sheet (P.safe hx) false).lower (show (2:ℕ∞) ≤ 40 by norm_num)
  have hv := h.faint (P.center.mono fun e => by rw [e]) (P.faint hx hm) hy hr
  have hd := fun i j => (h.corner i j y hy).uc.diff (by norm_num)
  rw [← map_zero curl]
  refine (hv.clm curl).congr fun i j => ?_
  evt [hd none none, hd i j, P.center] with h g e
  rw [e] at h
  unfold gustErr wind
  rw [map_smul, map_sub, curl_eq h, curl_eq g]

/-! ## The transport equation -/

def rise (s : Station c) (z : Z) : Tip :=
  (tick s z.time, z.phase)

omit [c.Ready] in
lemma rise_moving (s : Station c) (z) :
    rise s (moving s z) = tuck s z := by simp [rise, moving, tuck]

/-- Source in comoving coordinates. -/
def reed (s : Station c) (p : Key c) (z : Z) :=
  cone s (rise s z) * compact true p (rise s z)

lemma reed_sends (hg : p.s.Good) (hl : p.s.Lobby R) (hv : p.s.v = s.v)
    {z : Z} (hz : ForwardSky p.s R z) :
    CAt ⊤ (reed s p) (moving s z) ∧
    fderiv ℝ p.y z (z.ray p.s.glass) = reed s p (moving s z) := by
  let d := D p.s.orbit.pull p.y
  have eq {w} (h : ForwardSky p.s R w) :
      d w = cone s (tuck p.s w) * compact true p (tuck p.s w) := by
    have hr := ((hg.rayFields hl).forward_valid p.x h).eqn
    rw [show cone s = cone p.s by unfold cone freq; rw [hv],
      ← source_varH hg (h.flying hg hl)]
    exact Weak.WEq.fixed (f := d) (g := -varH p.s.orbit.pull (p.s.unstableField p.x)) hr
  let f := showZ p.s ∘ rise s
  have e : f (moving s z) = z := by
    unfold f
    rw [Function.comp_apply, rise_moving, ← tuck_of hv, show_tuck hg]
  constructor
  · have hc : CAt ⊤ f (moving s z) :=
      CAt.thenPost (by unfold rise tick Z.time Z.phase; est) (show_reg (tick_pos ..))
    let : Weak.Tick := ⟨0⟩
    have hd : CAt ⊤ d z := ((hg.rayFields hl).forward_valid p.x hz).eqn.left.smooth
    refine (hc.thenPost (e.symm ▸ hd)).congr_of_eventuallyEq ?_
    refine (hc.continuousAt.eventually (e.symm ▸ hz.near hg hl)).mono fun w h => ?_
    beta_reduce
    rw [eq h, show tuck p.s (f w) = rise s w from tuck_show hg (tick_pos ..)]
    rfl
  · rw [reed, rise_moving, ← tuck_of hv]
    exact eq hz

/-- Normalized transport error of an incoming solution, using a
different station's transport operator. -/
def buzz (s : Station c) (q : Key c) (z : Z) :=
  (tick s z.time)⁻¹ • (fderiv ℝ q.y z (z.ray s.glass) - reed s q (moving s z))

lemma ray_good (hg : s.Good) {z : Z} (hf : Flying s z) :
    Ray.Good s.glass 0 z.time z.phase := by
  simpa using (hf.can_lt hg (hf.gt hg)).seg.flows.good

lemma buzz_eq (hs : p.s.Good) {z : Z} (hf : Flying p.s z)
    {q : Key c} (hg : q.s.Good) (hl : q.s.Lobby R) (hv : q.s.v = p.s.v)
    (hz : ForwardSky q.s R z)
    (hy : q.y =ᶠ[𝓝 z] song q ∘ tuck p.s)
    (hd : DifferentiableAt ℝ (song q) (tuck p.s z)) :
    let x := tuck p.s z
    buzz p.s q z = freq p.s • fderiv ℝ (song q) x (0, gustErr p q x) := by
  have d := dtuck hg (ray_good hg (hz.flying hg hl))
  rw [tuck_of hv, show cone q.s = cone p.s by unfold cone freq; rw [hv]] at d
  intro x
  rw [buzz, ← (reed_sends hg hl hv hz).2, ← map_sub, hy.fderiv_eq,
    fderiv_comp z hd ((tuck_reg _ _).diff le_top), ContinuousLinearMap.comp_apply,
    map_sub, dtuck hs (ray_good hs hf), d, ← smul_sub, map_smul, smul_smul]
  rw [cone, show (tuck p.s z).1 = tick p.s z.time from rfl,
    mul_comm (freq p.s), inv_mul_cancel_left₀ (tick_pos ..).ne', Prod.mk_sub_mk, sub_self]
  rfl

namespace Piano
variable (P : Piano (inflate hs a) p R u) (hx : Loft p R x) (hz : Cv (tuck p.s z) x)
include P hx hz

lemma smooth (i j) :
    Ev (CAt ⊤ (u i j).y z ∧ CAt ⊤ (reed p.s (u i j)) (moving p.s z)) := by
  evt [P.corner i j, P.audience i j, P.shine hx hz i j] with g l h
  exact ⟨(g.1.rayFields l).forward_smooth _ h, (reed_sends g.1 l g.2 h).1⟩

lemma quiet (hm : Mute K δ p.s u x) (i j) :
    K.Negl (Cube.diff δ (fun i j => buzz p.s (u i j) z) i j) := by
  refine of_reports (hs := hs) (a := a) (fun k => ?_) _ _
  have hv := P.gust hx hm hz (r := K.val ^ k * freq p.s) (by dominance only)
  have hy := P.sings (P.path hx).1
  have hd := (hy.fderiv' (l := 11) le_rfl).eval hz
  refine ⟨_, (hd.apply ((Chime.fixed (0:ℝ)).prod hv)).congr fun i j => ?_⟩
  evt [P.flying hx hz, P.corner i j, P.audience i j, P.shine hx hz i j,
    P.played_germ hx hz i j, (hy.corner i j _ hz).uc.diff (by norm_num)] with f g l h e d
  rw [buzz_eq P.good f g.1 l g.2 h e d, smul_smul, ← map_smul, Prod.smul_mk, smul_zero]

omit hz in
lemma source_sym {w : ℋ Z} (hw : Cv (rise p.s w) x) (i j) :
    K.g.Sym ⊤
      (fun r => Cube.diff δ (fun i j => reed p.s (u i j)) (some i) (some j) (w.1, r))
      w.2 1 (tick p.s w.time * K.val ^ (2*a)) := by
  have h := P.momentum (P.safe hx) true hw (Ev.all (tick_pos ..)) (some i) (some j)
  let b : ℋ ℝ := cone p.s (rise p.s w) / (K.val ^ (-a)) ^ 2
  refine (((Sym.const (a := b) .refl).smul h.of_ordinary).mono ?_).congr ?_
  · unfold b cone rise; dsimp; dominance only
  · refine Ev.all (Eventually.of_forall fun r => ?_)
    beta_reduce
    rw [sheetOp, ← Cube.diff_apply, ← Cube.diff_apply]
    simp only [reed, ← smul_eq_mul, inflate, diff_resize]
    rw [Cube.diff_smul, smul_smul]
    dsimp [b, count]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (Real.rpow_pos_of_pos K.pos _).ne')]
    rfl

end Piano

/-! ## Forming the complex beat -/

open ContinuousLinearMap

/-- Combining the four actual mixed differences. -/
def quatre : (Bool × Bool → ℝ) →L[ℝ] ℂ :=
  let l i j : (Bool × Bool → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (proj (i, j))
  let l' i := l i false + Complex.I • l i true
  l' false + Complex.I • l' true

def ringOut (t : ℝ) (f : Cube (Z → ℝ)) (z : Z) :=
  quatre (fun ij => Cube.diff t f (some ij.1) (some ij.2) z)

lemma ringOut_eq (t : ℝ) (f : Cube (Z → ℝ)) :
    Cube.beat t (fun i j z => Complex.ofReal (f i j z)) = ringOut t f := by
  funext z
  change Cube.beat t (fun i j z => Complex.ofRealCLM (f i j z)) z = _
  simp only [Cube.beat_eq, Pi.add_apply, Pi.smul_apply, ringOut, ← Cube.diff_apply, diff_clm,
    quatre, add_apply, comp_apply, proj_apply, smul_apply]

lemma ring_reg (t : ℝ) {f : Cube (Z → ℝ)} {z}
    (h : ∀ i j, CAt ⊤ (f i j) z) : CAt ⊤ (ringOut t f) z :=
  CAt.thenPost (CAt.pi_iff.mpr fun _ => diff_reg t h _ _) quatre.contDiff.contDiffAt

lemma ring_limit (t : ℝ) {f : Cube (Z → ℝ)} {γ : ℝ → Z}
    (h : ∀ i j, Tendsto (f i j ∘ γ) atBot (𝓝 0)) :
    Tendsto (ringOut t f ∘ γ) atBot (𝓝 0) := by
  have hf (i j) : Tendsto (Cube.diff t f i j ∘ γ) atBot (𝓝 0) :=
    diff_rel (v := f) (fun u _ => Tendsto (u ∘ γ) atBot (𝓝 0))
      (fun ha hb c => by
        simpa only [sub_self, smul_zero] using! (ha.sub hb).const_smul c)
      h i j
  rw [← map_zero quatre]
  exact (quatre.continuous.tendsto _).comp (tendsto_pi_nhds.mpr fun _ => hf _ _)

def playOut (t : ℝ) (u : Cube (Key c)) :=
  ringOut t (fun i j => (u i j).y)

def strike (s : Station c) (t : ℝ) (u : Cube (Key c)) :=
  ringOut t (fun i j => reed s (u i j))

omit [c.Ready] in
lemma ring_error (s : Station c) (t : ℝ) (u : Cube (Key c)) {z}
    (h : ∀ i j, CAt ⊤ (u i j).y z) :
    tailError s (playOut t u) (strike s t u) z / tick s z.time =
      quatre (fun ij => Cube.diff t (fun i j => buzz s (u i j) z) (some ij.1) (some ij.2)) := by
  have hd := quatre.hasFDerivAt.comp z (hasFDerivAt_pi.mpr fun ij =>
    diff_fderiv t (fun i j => (h i j).diff le_top) (some ij.1) (some ij.2))
  change HasFDerivAt (playOut t u) _ _ at hd
  rw [tailError, hd.fderiv, comp_apply, strike, ringOut, div_eq_inv_mul, ← Complex.ofReal_inv,
    ← Complex.real_smul, ← map_sub, ← map_smul]
  refine congrArg quatre (funext fun ij => ?_)
  simp only [buzz, Cube.diff_smul, Cube.diff_sub]
  rfl

lemma quatre_negl {f : ℋ (Bool × Bool → ℝ)} (h : ∀ ij, K.Negl (f ij)) :
    K.Negl (quatre f) :=
  fun b => .of_dom ((Dom.pi (fun ij => (h ij b).dom)).clm quatre)

/-- Tail estimates on a tube whose closure (in compact coordinates)
is lofted and muted. -/
lemma Piano.decaying (P : Piano (inflate hs a) p R u) {U : Set Z} {t : ℝ}
    (hc : IsCompact U) (hu : ∀ z ∈ U, ForwardSky p.s R z)
    (hv : ∀ z : ℋ Z, Ev (z ∈ tailTube p.s U t) →
      ∃ x, Loft p R x ∧ Cv (tuck p.s z) x ∧ Mute K δ p.s u x) :
    Decaying p.s K U t (freq p.s) (2*a) (playOut δ u) (strike p.s δ u) := by
  constructor
  · have h : Ev (∀ z ∈ tailTube p.s U t, CAt ⊤ (playOut δ u) z ∧
        CAt ⊤ (strike p.s δ u) (moving p.s z)) := by
      refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
      obtain ⟨x, hx, hz, _⟩ := hv z hz
      evt [cubeAll (P.smooth hx hz)] with h
      exact ⟨ring_reg _ (fun i j => (h i j).1), ring_reg _ (fun i j => (h i j).2)⟩
    exact h.mono fun h => ⟨fun z hz => (h z hz).1, by rintro _ ⟨z, hz, rfl⟩; exact (h z hz).2⟩
  · exact (cubeAll (P.limits hc hu)).mono fun h z hz => ring_limit _ (fun i j => h i j z hz)
  · intro w hw
    obtain ⟨z, hz⟩ := Ev.exists_iff.mp hw
    obtain ⟨x, hx, ht, _⟩ := hv z (Ev.and_iff.mp hz).1
    have hr : Cv (rise p.s w) x := ht.congr_ev (hz.mono (by intro _ h; rw [← h.2, rise_moving]))
    unfold strike ringOut
    apply Sym.clm _ quatre
    exact Sym.pi (fun ij => P.source_sym hx hr ij.1 ij.2)
  · intro z hz
    obtain ⟨x, hx, ht, hm⟩ := hv z hz
    refine (quatre_negl (fun ij => P.quiet hx ht hm (some ij.1) (some ij.2))).congr ?_
    evt [cubeAll (P.smooth hx ht)] with h
    exact (ring_error _ _ _ (fun i j => (h i j).1)).symm

/-- Front transform after identifying mode coordinates. -/
def front (s r : Station c) (d : s.U) := r.forward (up s r d)

/-- Decay modulo negligible error for the mixed incoming phase. -/
theorem Circuit.tail {D : Drum} {q : ℋ (Cube (Station c))} (C : Circuit s D R K δ q)
    {b : ℋ (Cube s.U)} (hb : CubeModt K δ b) {d : s.U} (hd : Ev (b none none = d))
    {z : Z} (hz : ForwardSky s R z) (hf : Fades s K δ q z) :
    TailOK s K δ (fun i j => front s (q i j) (b i j)) z := by
  have hcv : Cv (b none none) d := cv_const.congr_ev (hd.mono Eq.symm)
  obtain ⟨a, ha, hb⟩ := (C.loud.and (inflatable C.step hb hcv)).exists
  have P := C.piano ha hb hd
  obtain ⟨U, hu, r, hf⟩ := hf
  obtain ⟨t, ht⟩ := exists_lt (min r z.time)
  obtain ⟨hr, ht⟩ := lt_min_iff.mp ht
  have h : {w | w ∈ interior U ∧ ForwardSky s R w ∧ t < w.time} ∈ 𝓝 z :=
    Eventually.and (interior_mem_nhds.mpr hu) ((hz.near C.good P.lobby).and
      ((show ContinuousAt Z.time z by unfold Z.time; fun_prop).eventually (lt_mem_nhds ht)))
  obtain ⟨S, ⟨hi, hc⟩, hs⟩ := (compact_basis_nhds z).mem_iff.mp h
  refine ⟨S, hi, t, _, _, positive C.good, _, _, ?_,
    P.decaying hc (fun w hw => (hs hw).2.1) ?_⟩
  · exact Ev.all (fun [_] => ringOut_eq _ _)
  · intro w hw
    obtain ⟨x, hx, ht, hv⟩ := P.tail hc (fun w hw => (hs hw).2)
      (fun _ hw => (hs hw).1) hr hw
    exact ⟨x, hx, ht, fun v hy => hf v (hv v hy)⟩

end

/-! ## Forward conclusion

Single-station tests come from `rayTests`. To get the Whisper estimates
on common patches we even have pointwise estimates: for the field from
the branch estimates (`Circuit.fields`), for the transform by the compact
arc argument (`Piano.melody`).
-/

open Station Beat Wedge Ray Cyl Weak ER Source

variable {c : Config} {s : Station c} {D : Drum} {R : ℝ} {K : Scale}
  {δ : ℋ ℝ} {q : ℋ (Cube (Station c))}

def frontW (s : Station c) (R : ℝ) (r : Station c) :=
  (r.inDark R).comap (up s r).toLinearMap

variable [c.Ready]

lemma front_base (hg : s.Good) : frontW s R s = s.inDark R := by
  ext x
  change up s s x ∈ s.inDark R ↔ _
  rw [up_self hg]

lemma front_audition (hd : s.Deck D) (hl : s.Lobby R) :
    Audition D R s (ForwardSky s R) s.forward (s.inDark R) True where
  sky _ hz := by
    obtain ⟨hn, hi⟩ := flying_iff.mp (ForwardSky.flying hz hd.good hl)
    exact ⟨interior_mono inter_subset_left (hd.air_inside hi), hn⟩
  reads hz x := ((hd.good.rayFields hl).forward_valid x hz).toReads
  vac hz _ x := (hd.good.rayFields hl).forward_vac x (ForwardSky.inside hz hd.good hl)
  lobby hz hr x := (hd.good.rayFields hl).forward_linear (b := x) hz hr
  linear _ hz := (hd.rayTests hl).incoming_linear hz
  criterion := (hd.rayTests hl).forward

namespace Circuit
open scoped Source.Config
variable (C : Circuit s D R K δ q)
include C

lemma day {z} (hz : ForwardSky s R z) :
    Across z (fun w => ∀ i j, ForwardSky (q i j) R w) := by
  obtain ⟨r⟩ := resting C.step
  have P := C.piano (C.soft r) (Chime.fixed 0) (Ev.all rfl)
  exact Spillover.uniform _ fun w hw => cubeAll fun i j =>
    P.shine (P.loft hz) (Cv.post hw (tuck_reg s z).continuousAt) i j

lemma front_ensemble :
    Ensemble C (fun r => ForwardSky r R) (front s) (frontW s R) (fun _ => True) where
  metric _ _ := rfl
  audition {a} hd hl := ((front_audition hd hl).comap (E := s.U) (up s a).toLinearMap :)
  patch z hz := by
    obtain ⟨S, hs, h⟩ := C.day hz
    have h' := h.mono fun g i j w hw => g w hw i j
    have hs' := C.base_sub (P := fun r => ForwardSky r R) h'
    refine ⟨S, hs, h', fun r {b x} hx hb => ?_⟩
    have P := C.piano (C.soft r) hb hx
    have := IsAxesVolume.haar (X 4)
    have := IsAxesVolume.haar Z
    constructor
    · refine Whisper.actual
        (u := fun i j => (q i j).unstableField (up s (q i j) (b i j))) ?_ ?_
      · evt [h, C.corners] with f g
        rintro i j _ ⟨w, hw, rfl⟩
        have hd := (g i j).1.good
        have hl := (g i j).2.1
        exact (hd.rayFields hl).unstable_smooth _ _ ((f w hw i j).inside hd hl)
      · rintro y _ ⟨w, hw, rfl⟩ hy
        have hy₀ := C.good.airGap_tube (ForwardSky.inside (hs' hw) C.good C.base.2).le
        exact ⟨_, (C.fields (C.soft r) hb hy₀
          (l := 1) (by budget c [])).snd.eval hy⟩
    · refine Whisper.actual (u := fun i j => (octaves s q b i j).y)
        ?_ (fun y w hw hy => ⟨_, (P.melody (hs' hw)).eval hy⟩)
      evt [h, C.corners] with f g
      exact fun i j w hw =>
        ((g i j).1.good.rayFields (g i j).2.1).forward_smooth _ (f w hw i j)

public theorem front_music : FrontMusic s R K δ q := by
  have : FiniteDimensional ℝ s.U := C.good.host.dynamics.finite
  refine ⟨(fun i j => frontW s R (q i j)), ?_, fun x b hb hx =>
    ⟨play (front s) q b, Ev.all rfl, fun z hz => ?_⟩⟩
  · rw [← front_base C.good]
    exact C.front_ensemble.stringing (cubeAll fun i j =>
      (C.joined i j).mono fun h => comap_rank h.equiv.toLinearEquiv _)
  · rw [show s.forward x = front s s x by rw [front, up_self C.good]]
    obtain ⟨h, g⟩ := C.front_ensemble.signal (Ev.all (fun _ _ => trivial)) hb hx hz
    exact ⟨h, g, C.tail hb (hx.mono And.left) hz⟩

end Circuit

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube
