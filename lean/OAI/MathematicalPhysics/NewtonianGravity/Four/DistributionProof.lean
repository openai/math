module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Sample
import OAI.MathematicalPhysics.NewtonianGravity.Normalization
import OAI.MathematicalPhysics.NewtonianGravity.LevelLab
import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal
import OAI.MathematicalPhysics.NewtonianGravity.Disintegration
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Symmetry

/-!
# Proof of Theorem 13.1

Use the sampler from Sample, then feasibility at each centered joint.
Integrate over angular momentum to get the shell dichotomy without the
line variable. Average over rotations to include one line. Then conclude
for all the volumes in the theorem.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Four
open MeasureTheory Filter Set OAI.MathematicalPhysics.NewtonianGravity.One One.Dilation
open scoped ENNReal
namespace Prescribing

variable {n d : ℕ}

/-! ## Shell target before including the line -/

/-- Statistic without the line. -/
def raw (m : Mass (Fin n)) (k : Kinds) (x : Phase (Fin n) d) :=
  (powers m k x, Dilation.lifetimes m x)

def Rect (s : Set Times) : Prop :=
  ∃ p q : Set ℝ, MeasurableSet p ∧ MeasurableSet q ∧ s = p ×ˢ q

def Shell (m : Mass (Fin n)) (k : Kinds) (ν : Measure Powers)
    (F : Set (Phase (Fin n) d)) : Prop :=
  ∀ B : Set (Powers × Times), MeasurableSet B →
    let P := fun E => m.vol (.energy E) (F ∩ raw m k ⁻¹' B) = ν.prod (timesLaw k) B * ∞
    (∀ᵐ E, P E) ∧ ((Double k → ∀ y, Rect (Prod.mk y ⁻¹' B)) → ∀ E, E ≠ 0 → P E)

/-- Invariance and shell dichotomy needed here. -/
structure Good (m : Mass (Fin n)) (k : Kinds) (ν : Measure Powers)
    (F : Set (Phase (Fin n) d)) : Prop where
  setup : Setup m d
  meas : MeasurableSet F
  central : m.centralPhase ⁻¹' F = F
  realizes : ∀ x ∈ F, Realizes m k x
  rotate (R : V d ≃ₗᵢ[ℝ] V d) :
    rotatePhase R.toContinuousLinearEquiv.toContinuousLinearMap ⁻¹' F = F
  shell : Shell m k ν F

public instance (k : Kinds) (s : Side) : SigmaFinite (timeLaw k s) := by
  rw [timeLaw]
  split <;> infer_instance

public instance (k : Kinds) : SigmaFinite (timesLaw k) := by
  unfold timesLaw
  infer_instance

lemma measurable_powers (m : Mass (Fin n)) (k : Kinds) :
    Measurable (powers (d := d) m k) := by
  refine Measurable.of_eval fun i => ?_
  unfold powers
  simp only
  split_ifs
  · exact measurable_const
  · exact m.measurable_upperPower _
  · exact m.measurable_lowerPower _

lemma measurable_raw (m : Mass (Fin n)) (k : Kinds) :
    Measurable (raw (d := d) m k) :=
  (measurable_powers m k).prodMk (((m.vf d).measurable_life _).ennreal_toReal.prodMk
    ((m.vf d).measurable_life _).ennreal_toReal)

section

variable {m : Mass (Fin n)} {k : Kinds} {ν : Measure Powers} {F : Set (Phase (Fin n) d)}
    {s : Side} {x y : Phase (Fin n) d}

lemma raw_eq (k : Kinds) (h : ∀ s, m.SameEnd s y s x) :
    raw m k y = raw m k x := by
  simp only [raw, Dilation.lifetimes, (h _).life]
  congr 1
  funext i
  simp only [powers, (h _).lowerPower, (h _).upperPower]

public lemma Realizes.ordinary (h : Realizes m k x) :
    x ∈ OAI.MathematicalPhysics.NewtonianGravity.ordinary := by
  have := h .past
  match k .past, this with
  | none, h => exact h.1
  | some _, h => exact h.1.ordinary

public lemma Realizes.line (h : Realizes m k x) (hs : k s ≠ none) : m.HasLine s x := by
  have := h s
  cases he : k s with
  | none => exact (hs he).elim
  | some _ => rw [he] at this; exact this.2

end

section

/-! ## A fixed power fiber -/

structure Assumptions (m : Mass (Fin n)) (d : ℕ) : Prop extends Setup m d where
  bodies : 5 ≤ n
  feasible : Feasibility

variable {m : Mass (Fin n)} {k : Kinds} {y : Powers} {l : Level d}
  {x z : Phase (Fin n) d} {s : Side}

/-- In the eventual family we'll take y given by the generator at the joint. -/
def fiber (m : Mass (Fin n)) (k : Kinds) (y : Powers) : Set (Phase (Fin n) d) :=
  {x | Realizes m k x ∧ powers m k x = y}

lemma Realizes.explosive (h : Realizes m k x) (hs : k s = some .expl) :
    m.Explosive s x := by
  have := h s
  rw [hs] at this
  exact this.1

lemma measurable_realizes (hm : m.Pos) (k : Kinds) :
    MeasurableSet {x : Phase (Fin n) d | Realizes m k x} := by
  unfold Realizes
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun s => ?_
  match k s with
  | none => exact m.measurableSet_normal s
  | some t => exact t.measurableSet_has.inter (measurableSet_hasLine hm s)

lemma move_double (hk : Double k)
    (hx : x ∈ fiber m k y)
    (he : ∀ s, m.Explosive s z ↔ m.Explosive s x)
    (hl : ∀ s, m.HasLine s z ↔ m.HasLine s x)
    (hr : ∀ s, Rescaled m s z x) :
    z ∈ fiber m k y := by
  constructor
  · intro s
    have := hx.1 s
    rw [hk s] at this ⊢
    exact ⟨(he s).mpr this.1, (hl s).mpr this.2⟩
  · refine Eq.trans ?_ hx.2
    funext i
    have h := (hr (whichSide i.1)).powers (.inr (hx.1.explosive (hk _)))
    simp only [powers, h.1, h.2]

lemma invariant_fiber (hm : m.Pos) (hk : Double k) :
    Invariant m (fiber (d := d) m k y) where
  meas := (measurable_realizes hm k).inter
    (measurableSet_eq_fun (measurable_powers m k) measurable_const)
  expl _ hx _ := hx.1.explosive (hk _)
  shift _ _ hx ht :=
    move_double hk hx (fun _ => Mass.explosive_flow ht) (fun _ => hasLine_flow ht)
      (fun _ => rescaled_shift (hx.1.explosive (hk _)) ht)
  scale _ _ hx ha :=
    move_double hk hx (fun _ => Mass.explosive_similarity ha) (fun _ => hasLine_similarity ha)
      (fun _ => rescaled_similarity ha)

/-! ## Windows at the one-joint level -/

abbrev time (m : Mass (Fin n)) (s : Side) (x : Phase (Fin n) d) :=
  ((m.vf d).life s x).toReal

lemma Realizes.time_pos (hx : Realizes m k x) (hs : k s = some .expl) :
    0 < time m s x :=
  ENNReal.toReal_pos ((m.vf d).life_pos s hx.ordinary).ne' (hx.explosive hs).2.1

lemma Realizes.time_zero (hx : Realizes m k x) (hs : k s ≠ some .expl) :
    time m s x = 0 := by
  suffices (m.vf d).life s x = ∞ by rw [time, this, ENNReal.toReal_top]
  have := hx s
  match k s, hs, this with
  | none, _, h => exact h.2.1
  | some .super, _, h => exact h.1.2.1
  | some .expl, g, _ => exact (g rfl).elim

lemma Realizes.ae_time (hm : m.Pos) {P : Set ℝ} (hP : timeLaw k s P = 0) :
    ∀ᵐ x ∂m.vol l, Realizes m k x → time m s x ∉ P := by
  rw [timeLaw] at hP
  split at hP <;> rename_i he
  · rw [Measure.restrict_apply' measurableSet_Ioi] at hP
    filter_upwards [compl_mem_ae_iff.mpr (hm.life_null l hP s)] with x hx
    exact fun h hp => hx ⟨(h.explosive he).2.1, hp, h.time_pos he⟩
  · refine Eventually.of_forall fun x hx => ?_
    rw [hx.time_zero he]
    simpa using hP

lemma choose_window {P : Set ℝ} (hP : MeasurableSet P) (h : timeLaw k s P ≠ 0) :
    ∃ W ⊆ Ioi (0:ℝ), MeasurableSet W ∧ 0 < volume W ∧
      ∀ x : Phase (Fin n) d, Realizes m k x →
        ((m.vf d).life s x ≠ ∞ → time m s x ∈ W) → time m s x ∈ P := by
  rw [timeLaw] at h
  split at h <;> rename_i he
  · rw [Measure.restrict_apply' measurableSet_Ioi] at h
    exact ⟨_, inter_subset_right, hP.inter measurableSet_Ioi, pos_iff_ne_zero.mpr h,
      fun _ hx hw => (hw (hx.explosive he).2.1).1⟩
  · refine ⟨_, subset_rfl, measurableSet_Ioi, by simp, fun x hx _ => ?_⟩
    rw [hx.time_zero he]
    simpa using h

def goal (k : Kinds) (y : Powers) (s : Side) : GoalLaw :=
  match k s with
  | none => .normal
  | some t => .powers t (lo y s) (hi y s)

lemma attains_fiber {W : Side → Set ℝ} {N : Normalization l}
    (hy : Allowed n d k y)
    (hx : ∀ s, Attains (goal k y s) (W s) m N s x) :
    x ∈ fiber m k y := by
  constructor
  · intro s
    have := hx s
    unfold goal at this
    match k s, this with
    | none, h => exact h.1
    | some _, h => exact ⟨h.1.1, h.2.2 (by simp)⟩
  · suffices ∀ s, lo (powers m k x) s = lo y s ∧ hi (powers m k x) s = hi y s by
      funext ⟨i, b⟩
      have h := this (whichSide i)
      simp only [lo, hi, Equiv.symm_apply_apply] at h
      cases b
      · exact h.1
      · exact h.2
    intro s
    have r := hx s
    have a := hy s
    unfold goal at r
    simp only [lo, hi, powers, Equiv.apply_symm_apply]
    match k s, r, a with
    | none, _, a => exact ⟨a.1.symm, a.2.symm⟩
    | some _, r, _ => exact r.1.2

/-- Suitable to use the two end prescriptions from y in the feasibility theorem. -/
structure Suitable (m : Mass (Fin n)) (k : Kinds) (y : Powers) (l : Level d) : Prop
    extends Assumptions m d where
  allowed : Allowed n d k y
  ready : Ready (volumeOracle m l) k y

lemma Suitable.windows (h : Suitable m k y l)
    (P : Side → Set ℝ) (hm : ∀ s, MeasurableSet (P s)) (hp : ∀ s, timeLaw k s (P s) ≠ 0) :
    m.vol l (fiber m k y ∩ lifetimes m ⁻¹' (P .past ×ˢ P .future)) = ∞ := by
  choose W sub meas pos enters using fun s => choose_window (m := m) (d := d) (hm s) (hp s)
  have hf (s) : (goal k y s).Feasible m l := by
    have := h.allowed s
    unfold goal
    cases hs : k s with
    | none => trivial
    | some t => rw [hs] at this; exact ⟨this, h.ready _ _ hs⟩
  obtain ⟨N⟩ := Normalization.nonempty h.dim l
  have high := (h.feasible h.toSetup h.bodies l N).sufficient _ W hf
    (fun s => ⟨sub s, meas s, pos s⟩)
  refine top_unique (high.ge.trans (measure_mono fun x hx => ?_))
  have hx' := attains_fiber h.allowed hx
  exact ⟨hx', enters _ _ hx'.1 (hx _).2.1, enters _ _ hx'.1 (hx _).2.1⟩

/-- Time dichotomy without the line. We'll prove it at suitable levels;
for general double-explosion targets, at almost every dilate. -/
def LawAt (m : Mass (Fin n)) (k : Kinds) (y : Powers) (l : Level d) (A : Set Times) :=
  m.vol l (fiber m k y ∩ lifetimes m ⁻¹' A) = timesLaw k A * ∞

variable {A : Set Times}

lemma Suitable.rectangle (h : Suitable m k y l) (hr : Rect A) : LawAt m k y l A := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := hr
  rw [LawAt, timesLaw, Measure.prod_prod]
  by_cases hz : timeLaw k .past P * timeLaw k .future Q = 0
  · rw [hz, zero_mul, ← compl_mem_ae_iff]
    rcases mul_eq_zero.mp hz with h0 | h0 <;>
      filter_upwards [Realizes.ae_time (l := l) h.pos h0] with x hx
    · exact fun bad => hx bad.1.1 bad.2.1
    · exact fun bad => hx bad.1.1 bad.2.2
  · rw [ENNReal.mul_top hz]
    let sets : Side → Set ℝ := fun | .past => P | .future => Q
    apply h.windows sets
    · exact fun | .past => hP | .future => hQ
    · obtain ⟨a, b⟩ := mul_ne_zero_iff.mp hz
      exact fun | .past => a | .future => b

lemma Suitable.exact (h : Suitable m k y l) (hA : MeasurableSet A)
    (hr : Double k → Rect A) : LawAt m k y l A := by
  by_cases hk : Double k
  · exact h.rectangle (hr hk)
  -- Replace A by an exact rectangle on the relevant axis.
  have reduce {g : Times → Times} (rect : Rect (g ⁻¹' A))
      (fix : ∀ x ∈ fiber m k y, g (lifetimes (d := d) m x) = lifetimes m x)
      (ae : ∀ᵐ t ∂timesLaw k, g t = t) : LawAt m k y l A := by
    have ev : fiber m k y ∩ lifetimes (d := d) m ⁻¹' g ⁻¹' A =
        fiber m k y ∩ lifetimes m ⁻¹' A := by
      ext x
      simp only [mem_inter_iff, mem_preimage]
      exact and_congr_right fun hx => by rw [fix _ hx]
    have mass : timesLaw k (g ⁻¹' A) = timesLaw k A :=
      measure_congr (ae.mono fun t ht => congrArg (· ∈ A) ht)
    simpa only [LawAt, ev, mass] using h.rectangle rect
  obtain ⟨s, hs⟩ := not_forall.mp hk
  have ae : ∀ᵐ t ∂timeLaw k s, t = 0 := by rw [timeLaw, ite_eq_right hs]; simp
  cases s with
  | past =>
    apply reduce (g := fun t => (0, t.2))
    · exact ⟨univ, Prod.mk 0 ⁻¹' A, .univ, hA.preimage (by fun_prop), by ext; simp⟩
    · exact fun _ hx => Prod.ext (hx.1.time_zero hs).symm rfl
    · exact (Measure.quasiMeasurePreserving_fst.ae ae).mono fun _ ht => Prod.ext ht.symm rfl
  | future =>
    apply reduce (g := fun t => (t.1, 0))
    · exact ⟨(fun t => (t, 0)) ⁻¹' A, univ, hA.preimage (by fun_prop), .univ, by ext; simp⟩
    · exact fun _ hx => Prod.ext rfl (hx.1.time_zero hs).symm
    · exact (Measure.quasiMeasurePreserving_snd.ae ae).mono fun _ ht => Prod.ext rfl ht.symm

lemma Suitable.squares (h : Suitable m k y l) (hk : Double k) :
    Squares m l (fiber m k y) := by
  intro I hI sub hp
  refine h.windows (fun _ => I) (fun _ => hI) (fun s => ?_)
  rw [timeLaw, ite_eq_left (hk _), Measure.restrict_apply hI, inter_eq_left.mpr sub]
  exact hp.ne'

lemma Suitable.dilate (h : Suitable m k y l) (hk : Double k) (hA : MeasurableSet A) :
    ∀ᵐ a : ℝ, 0 < a → LawAt m k y (l.scale a) A := by
  let Q : Set Times := Ioi 0 ×ˢ Ioi 0
  have hQ : MeasurableSet Q := measurableSet_Ioi.prod measurableSet_Ioi
  filter_upwards [Dilation.dilate h.pos (invariant_fiber h.pos hk) (hA.inter hQ)
    inter_subset_right l (fun _ => h.squares hk)] with a ha
  intro hp
  have tm : timesLaw k A = volume (A ∩ Q) := by
    rw [timesLaw, timeLaw, timeLaw, ite_eq_left (hk _), ite_eq_left (hk _),
      Measure.prod_restrict, Measure.restrict_apply hA]
    rfl
  rw [LawAt, tm, ← ha hp, preimage_inter, ← inter_assoc]
  have sub : fiber m k y ⊆ lifetimes (d := d) m ⁻¹' Q :=
    fun _ hx => ⟨hx.1.time_pos (hk _), hx.1.time_pos (hk _)⟩
  rw [inter_eq_left.mpr (inter_subset_left.trans sub)]

/-! ## The assembled family -/

def seed (m : Mass (Fin n)) (x : Phase (Fin n) d) : ℝ :=
  radius (m.H (m.centralPhase x)) (m.J (m.centralPhase x))

lemma measurable_seed : Measurable (seed (d := d) m) :=
  (m.measurable_H.norm.mul
    ((m.contDiff_J (n := 1)).continuous.measurable.norm.pow_const 2)).comp
    m.centralPhase.continuous.measurable

lemma seed_orth {R : V d →L[ℝ] V d} (hR : IsOrth R) :
    seed m (rotatePhase R x) = seed m x := by
  have c : m.centralPhase (rotatePhase R x) = rotatePhase R (m.centralPhase x) := by
    apply Prod.ext <;> funext i <;>
      simp only [Mass.centralPhase_fst, Mass.centralPhase_snd, Mass.central_apply,
        rotatePhase_fst, rotatePhase_snd, rotateConfig_apply, Mass.cm_rotateConfig, map_sub]
  simp only [seed, c, radius, m.H_rotatePhase hR, m.J_rotatePhase, hR.norm_wedgeMap]

lemma ae_seed (h : Setup m d) (E : ℝ) (J : Biv d) :
    ∀ᵐ x ∂m.vol (.joint E J), seed m x = radius E J := by
  have := h.nontrivial
  filter_upwards [m.ae_mem_locus (.joint E J)] with x hx
  obtain ⟨_, h0, hE, hJ, _⟩ := m.mem_locus_joint.mp hx
  rw [seed, h.pos.centralPhase_of_com_zero h0, hE, hJ]

namespace Generator

variable {ν : Measure Powers} {B : Set Powers} (G : Generator m d k ν B)

def family : Set (Phase (Fin n) d) :=
  {x | seed m x ∈ G.D ∧ Realizes m k x ∧ powers m k x = G.f (seed m x)}

lemma meas_family (h : Setup m d) : MeasurableSet G.family :=
  (G.meas.preimage measurable_seed).inter ((measurable_realizes h.pos k).inter
    (measurableSet_eq_fun (measurable_powers m k) (G.law.measurable.fun_comp measurable_seed)))

lemma member : x ∈ G.family ↔ seed m x ∈ G.D ∧ x ∈ fiber m k (G.f (seed m x)) := Iff.rfl

lemma same (he : ∀ s, m.SameEnd s z s x) (hl : ∀ s, m.HasLine s z ↔ m.HasLine s x)
    (hz : seed m z = seed m x) :
    z ∈ G.family ↔ x ∈ G.family := by
  have p : powers m k z = powers m k x := congrArg Prod.fst (raw_eq k he)
  have r : Realizes m k z ↔ Realizes m k x := by
    apply forall_congr' (fun s => ?_)
    match k s with
    | none => exact (he s).normal
    | some .super => exact and_congr (he s).super (hl s)
    | some .expl => exact and_congr (he s).explosive (hl s)
  simp only [member, fiber, mem_ofPred, hz, p, r]

lemma central (h : Setup m d) : m.centralPhase ⁻¹' G.family = G.family := by
  have := h.nontrivial
  ext x
  rw [mem_preimage, m.centralPhase_eq]
  refine G.same (fun _ => m.sameEnd_galilean ..) (fun _ => hasLine_galilean h.pos _) ?_
  simp only [seed, h.pos.centralPhase_galilean]

lemma rotate (R : V d ≃ₗᵢ[ℝ] V d) :
    rotatePhase R.toContinuousLinearEquiv.toContinuousLinearMap ⁻¹' G.family = G.family :=
  Set.ext fun _ => G.same (fun _ => m.sameEnd_rotate ..)
    (fun _ => hasLine_rotatePhase R) (seed_orth R.norm_map)

/-! ## Shell proof. Fix a test of powers and lifetimes. -/

variable (C : Set (Powers × Times))

def event := G.family ∩ raw m k ⁻¹' C

def mass : ℝ → ℝ≥0∞ :=
  G.D.indicator (fun x => timesLaw k (Prod.mk (G.f x) ⁻¹' C))

/-- The formula to prove at joint level. -/
def Match (E : ℝ) (J : Biv d) :=
  m.vol (.joint E J) (G.event C) = G.mass C (radius E J) * ∞

variable {C} {E : ℝ} {J : Biv d}

lemma measurable_event (h : Setup m d) (hc : MeasurableSet C) : MeasurableSet (G.event C) :=
  (G.meas_family h).inter (hc.preimage (measurable_raw m k))

lemma measurable_mass (hc : MeasurableSet C) : Measurable (G.mass C) :=
  ((measurable_measure_prodMk_left hc).fun_comp G.law.measurable).indicator G.meas

lemma compare (h : Setup m d) {w : ℝ} (hw : radius E J = w)
    (hl : w ∈ G.D → LawAt m k (G.f w) (.joint E J) (Prod.mk (G.f w) ⁻¹' C)) :
    G.Match C E J := by
  rw [Match, hw, mass]
  have ae : ∀ᵐ x ∂m.vol (.joint E J), x ∈ G.event C ↔
      w ∈ G.D ∧ x ∈ (fiber m k (G.f w) ∩ lifetimes m ⁻¹' Prod.mk (G.f w) ⁻¹' C) := by
    filter_upwards [ae_seed h E J] with x hx
    simp only [event, G.member, mem_inter_iff, mem_preimage, raw, hx, hw, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun hx => ?_
    rw [hx.2]
  by_cases hd : w ∈ G.D
  · rw [indicator_of_mem hd]
    refine (measure_congr ?_).trans (hl hd)
    exact ae.mono fun x hx => propext (hx.trans (and_iff_right hd))
  · rw [indicator_of_notMem hd, zero_mul, ← compl_mem_ae_iff]
    exact ae.mono fun x hx hbad => hd (hx.mp hbad).1

lemma suitable (h : Assumptions m d) (hd : radius E J ∈ G.D) :
    Suitable m k (G.f (radius E J)) (.joint E J) :=
  ⟨h, (G.allowed hd).2, G.ready E J hd⟩

/-- Exact if target sections are rectangles (for double explosions). -/
lemma match_all (h : Assumptions m d) (hc : MeasurableSet C)
    (hr : Double k → ∀ y, Rect (Prod.mk y ⁻¹' C)) (E J) :
    G.Match C E J :=
  G.compare h.toSetup rfl fun hd =>
    (G.suitable h hd).exact (hc.preimage (by fun_prop)) (fun hk => hr hk _)

/-- General test. For double explosions use that radius, and thus the
power target and relevant fiber, agree all along a ray. -/
lemma match_ae (h : Assumptions m d) (hc : MeasurableSet C) :
    ∀ᵐ p : ℝ × Biv d, G.Match C p.1 p.2 := by
  by_cases hk : Double k
  swap
  · exact Eventually.of_forall fun _ => G.match_all h hc (fun h => (hk h).elim) _ _
  apply ae_joint
  · refine measurableSet_eq_fun (m.measurable_vol_joint (G.measurable_event h.toSetup hc))
      (((G.measurable_mass hc).fun_comp ?_).mul_const _)
    unfold radius
    fun_prop
  rintro ⟨E, J⟩
  have rad (a : ℝ) (ha : 0 < a) : radius (E / a^2) (a • J) = radius E J := by
    rw [radius, radius, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos ha,
      abs_of_pos (pow_pos ha 2), mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ ha.ne')]
  by_cases hd : radius E J ∈ G.D
  · have hm : MeasurableSet (Prod.mk (G.f (radius E J)) ⁻¹' C) := hc.preimage (by fun_prop)
    exact ((G.suitable h hd).dilate hk hm).mono fun a hl ha =>
      G.compare h.toSetup (rad a ha) (fun _ => hl ha)
  · exact Eventually.of_forall fun a ha =>
      G.compare h.toSetup (rad a ha) (fun hx => (hd hx).elim)

/-! ## Integrate in angular momentum

The radial coordinate J ↦ |E| ‖J‖² has strictly positive density
on (0,∞). Use fiber integration once more to do the radial integral. -/

lemma radius_regular (hE : E ≠ 0) (hJ : J ≠ 0) : J ∈ regularSet (radius E) := by
  constructor
  · exact contDiffAt_const.mul (contDiffAt_id.norm_sq ℝ)
  · let f := fderiv ℝ (radius E) J
    have h : 0 < f J := by
      have deriv := (hasFDerivAt_id (𝕜 := ℝ) J).norm_sq.const_mul |E|
      unfold f
      rw [show fderiv ℝ (radius E) J = _ from deriv.fderiv]
      simp
      positivity
    change Function.Surjective f
    intro t
    exact ⟨(t / f J) • J, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne']⟩

lemma radial_dichotomy (hd : d = 2 ∨ d = 3) (hE : E ≠ 0)
    (v : ℝ → ℝ≥0∞) (hv : Measurable v) (hz : ∀ t, ¬0 < t → v t = 0) :
    ∫⁻ J : Biv d, v (radius E J) * ∞ = (∫⁻ t, v t) * ∞ := by
  have : Nontrivial (Biv d) := by rcases hd with rfl|rfl <;> infer_instance
  have full : (regularSet (radius (d := d) E)) ∈ ae volume := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0:Biv d))] with J hJ
    exact radius_regular hE hJ
  have mw : Measurable (fun J : Biv d => v (radius E J) * ∞) := by
    unfold radius
    fun_prop
  have dis := lintegral_fiberVol (radius E) mw
  rw [Measure.restrict_eq_self_of_ae_mem (s := regularSet _) full] at dis
  rw [← dis, ← lintegral_mul_const _ hv]
  refine lintegral_congr fun t => ?_
  calc
    _ = ∫⁻ _ : Biv d, v t * ∞ ∂fiberVol (radius E) t :=
      lintegral_congr_ae ((ae_mem_regFiber _ _).mono fun J h => by rw [h.2])
    _ = _ := by
      rw [lintegral_const, mul_assoc]
      by_cases ht : 0 < t
      · have he : 0 < |E| := abs_pos.mpr hE
        have hs := Real.sqrt_pos.mpr (div_pos ht he)
        obtain ⟨J, hJ⟩ := exists_norm_eq (Biv d) hs.le
        have mem : J ∈ regFiber (radius E) t := by
          refine ⟨radius_regular hE (norm_pos_iff.mp (hs.trans_eq hJ.symm)), ?_⟩
          rw [radius, hJ, Real.sq_sqrt (div_pos ht he).le, mul_div_cancel₀ _ he.ne']
        rw [ENNReal.top_mul (fiberVol_pos mem univ_mem).ne']
      · rw [hz t ht, zero_mul, zero_mul]

lemma shell (h : Assumptions m d) : Shell m k ν G.family := by
  have := h.toSetup.nontrivial
  intro C hc P
  have mass : ∫⁻ t, G.mass C t = ν.prod (timesLaw k) C := by
    rw [Measure.prod_apply hc]
    unfold Generator.mass
    rw [lintegral_indicator G.meas]
    exact G.law.lintegral_comp (measurable_measure_prodMk_left hc)
  have shell (E) (hE : E ≠ 0) (ae : ∀ᵐ J, G.Match C E J) : P E := by
    calc
      _ = ∫⁻ J, m.vol (.joint E J) (G.event C) :=
        h.pos.vol_energy_eq_joint h.dim _ (G.measurable_event h.toSetup hc)
      _ = ∫⁻ J : Biv d, G.mass C (radius E J) * ∞ := lintegral_congr_ae ae
      _ = _ := by
        rw [radial_dichotomy h.dim hE _ (G.measurable_mass hc), mass]
        exact fun t ht => indicator_of_notMem (show t ∉ G.D from fun hd => ht (G.positive hd)) _
  constructor
  · filter_upwards [Measure.ae_ae_of_ae_prod (G.match_ae h hc),
      compl_mem_ae_iff.mpr (measure_singleton (0:ℝ))] with E ae he
    exact shell _ he ae
  · exact fun hr E hE => shell E hE (Eventually.of_forall (G.match_all h hc hr E))

lemma good (h : Assumptions m d) : Good m k ν G.family where
  setup := h.toSetup
  meas := G.meas_family h.toSetup
  central := G.central h.toSetup
  realizes _ hx := hx.2.1
  rotate := G.rotate
  shell := G.shell h

end Generator
end

/-! ### Uniform line -/

abbrev G (d : ℕ) : Type := unitary (V d →L[ℝ] V d)

local instance : MeasurableSpace (G d) := borel _
local instance : BorelSpace (G d) := ⟨rfl⟩

local instance : ContinuousStar (V d →L[ℝ] V d) :=
  ⟨ContinuousLinearMap.adjoint.continuous⟩

def compactGroup (d : ℕ) : TopologicalSpace.PositiveCompacts (G d) :=
  letI : CompactSpace (G d) := by
    apply isCompact_iff_compactSpace.mp
    refine (isCompact_closedBall 0 1).of_isClosed_subset isClosed_unitary fun L h => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact L.opNorm_le_bound zero_le_one fun v => by
      rw [L.norm_map_of_mem_unitary h, one_mul]
  ⟨⟨univ, isCompact_univ⟩, by change (interior univ).Nonempty; simp⟩

def haar (d : ℕ) : Measure (G d) :=
  (Measure.haarMeasure (compactGroup d)).inv

local instance : (haar d).IsMulRightInvariant := by unfold haar; infer_instance

local instance : IsProbabilityMeasure (haar d) where
  measure_univ := by
    rw [haar, Measure.inv, Measure.map_apply measurable_inv MeasurableSet.univ]
    exact Measure.haarMeasure_self (K₀ := compactGroup d)

public instance : IsProbabilityMeasure (ballProb d) where
  measure_univ := by
    have hp := Metric.measure_ball_pos (volume : Measure (V d)) 0 one_pos
    simp only [ballProb, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hp.ne' (measure_ball_lt_top.ne)

def radial (v : V d) := ‖v‖⁻¹ • v

lemma mp : MeasurePreserving (projector ∘ radial) (ballProb d) (lineProb d) :=
  ⟨continuous_projector.measurable.comp (measurable_id.norm.inv.smul measurable_id), rfl⟩

public instance : IsProbabilityMeasure (lineProb d) where
  measure_univ := by rw [← mp.measure_preimage MeasurableSet.univ.nullMeasurableSet]; exact measure_univ

lemma mp_ball (g : G d) : MeasurePreserving g.val (ballProb d) (ballProb d) := by
  have m : MeasurePreserving g.val :=
    (Unitary.linearIsometryEquiv g).measurePreserving
  have h := m.restrict_preimage (s := Metric.ball 0 1) measurableSet_ball
  have e : g.val ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
    ext
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, Unitary.norm_map]
  rw [e] at h
  exact h.smul_measure _

lemma transitive {v w : V d} (h : ‖v‖ = ‖w‖) : ∃ g : G d, g.val v = w :=
  ⟨Unitary.linearIsometryEquiv.symm ((ℝ ∙ (v - w))ᗮ.reflection), Submodule.reflection_sub h⟩

lemma lintegral_const_prob {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (c : ℝ≥0∞) : (∫⁻ _, c ∂μ) = c := by
  rw [lintegral_const, measure_univ, mul_one]

/-- Replacing an integrand by its average over a group. -/
lemma averaging {K X : Type} [MeasurableSpace K] [MeasurableSpace X]
    (μ : Measure K) {ν : Measure X} [IsProbabilityMeasure μ] [SFinite ν]
    (act : K → X → X) (hm : Measurable (Function.uncurry act))
    (mp : ∀ k, MeasurePreserving (act k) ν ν) {v w : X → ℝ≥0∞} (hv : Measurable v)
    (he : ∀ᵐ x ∂ν, w x = ∫⁻ k, v (act k x) ∂μ) :
    ∫⁻ x, v x ∂ν = ∫⁻ x, w x ∂ν := by
  calc
    _ = ∫⁻ k, ∫⁻ x, v (act k x) ∂ν ∂μ :=
      ((lintegral_congr fun k => (mp k).lintegral_comp hv).trans (lintegral_const_prob _ _)).symm
    _ = _ := by
      rw [lintegral_lintegral_swap]
      · exact (lintegral_congr_ae he).symm
      · exact (hv.comp hm).aemeasurable

lemma uniform {f : Projector d → ℝ≥0∞} (hf : Measurable f)
    {e : V d} (he : ‖e‖ = 1) :
    (∫⁻ g, f (projector (g.val e)) ∂haar d) = ∫⁻ p, f p ∂lineProb d := by
  have : Nontrivial (V d) := ⟨e, 0, norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)⟩
  have hne : ∀ᵐ v ∂ballProb d, v ≠ 0 := by
    have ac : ballProb d ≪ volume :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
    exact ac.ae_le (compl_mem_ae_iff.mpr (measure_singleton _))
  have c : Continuous (fun p : G d × V d => p.1.val p.2) :=
    (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd
  rw [← mp.lintegral_comp hf, ← lintegral_const_prob (ballProb d) (∫⁻ _, _ ∂haar d)]
  symm
  refine averaging (haar d) (fun g => g.val) c.measurable mp_ball (hf.comp mp.measurable)
    (hne.mono fun v hv => ?_)
  obtain ⟨k, hk⟩ := transitive (show ‖e‖ = ‖radial v‖ by
    rw [he, radial, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])
  rw [← lintegral_mul_right_eq_self _ k]
  refine lintegral_congr fun g => ?_
  change f (projector (g.val (k.val e))) = f (projector (radial _))
  rw [hk, radial, map_smul, radial, Unitary.norm_map]

variable {m : Mass (Fin n)} {k : Kinds} {ν : Measure Powers} {F : Set (Phase (Fin n) d)}
    {s : Side} {x y : Phase (Fin n) d}

namespace Good

variable (h : Good m k ν F) (hs : k s ≠ none) {A : Set (Data d)}

lemma meas_rec (setup : Setup m d) (k : Kinds) (s : Side) :
    Measurable (record (d := d) m k s) := by
  have := setup.nontrivial
  exact (measurable_raw m k).prodMk (measurable_direction setup.pos s)

include h
include hs in
lemma central_rec (hx : x ∈ F) :
    record m k s (m.centralPhase x) = record m k s x := by
  have := h.setup.nontrivial
  have hr := h.realizes x hx
  obtain ⟨e, he⟩ := hasLine_iff.mp (hr.line hs)
  have he' : m.LineAt s (m.centralPhase x) e := by
    rwa [m.centralPhase_eq, lineAt_galilean h.setup.pos]
  exact Prod.ext (raw_eq k fun _ => m.sameEnd_central ..)
    ((direction_eq ((m.centralPhase_mem).mpr hr.ordinary) he').trans
      (direction_eq hr.ordinary he).symm)

lemma mp_rotate (E : ℝ) (g : G d) :
    MeasurePreserving (rotatePhase g.val) ((m.vol (.energy E)).restrict F)
      ((m.vol (.energy E)).restrict F) := by
  have t := m.transform_rotate (.energy E) (Unitary.norm_map g)
  have mp : MeasurePreserving (rotatePhase g.val) (m.vol (.energy E)) (m.vol (.energy E)) := by
    have c := (rotatePhase (ι := Fin n) g.val).continuous.measurable
    refine ⟨c, ?_⟩
    ext S hS
    rw [Measure.map_apply c hS]
    simpa only [image_preimage_eq _ t.bijective.2, ENNReal.ofReal_one, one_mul, Level.rotate] using
      (t.vol_image (rotatePhase g.val ⁻¹' S)).symm
  have e : rotatePhase g.val ⁻¹' F = F := h.rotate (Unitary.linearIsometryEquiv g)
  simpa only [e] using mp.restrict_preimage h.meas

include hs

/-! ### Averaging on each shell -/

lemma avg_point (hx : x ∈ F) {f : Data d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g, f (record m k s (rotatePhase g.val x)) ∂haar d) =
      ∫⁻ p, f (raw m k x, p) ∂lineProb d := by
  have := h.setup.nontrivial
  have hr := h.realizes x hx
  obtain ⟨e, he⟩ := hasLine_iff.mp (hr.line hs)
  let f' p := f (raw m k x, p)
  have hf' : Measurable f' := hf.comp (measurable_const.prodMk measurable_id)
  refine Eq.trans (lintegral_congr fun g => ?_) (uniform hf' he.1)
  let R := Unitary.linearIsometryEquiv g
  have ho := (rotatePhase_mem (Unitary.norm_map g)).mpr hr.ordinary
  exact congrArg f (Prod.ext (raw_eq k fun _ => m.sameEnd_rotate R _ _)
    (direction_eq ho ((lineAt_rotatePhase R).mpr he)))

lemma avg (hA : MeasurableSet A) (E : ℝ) :
    m.vol (.energy E) (F ∩ record m k s ⁻¹' A) =
      ∫⁻ x in F, lineProb d (Prod.mk (raw m k x) ⁻¹' A) ∂m.vol (.energy E) := by
  let f : Data d → ℝ≥0∞ := A.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hA
  let w := f ∘ record m k s
  have hw := hf.comp (meas_rec h.setup k s)
  calc
    _ = ∫⁻ x in F, w x ∂m.vol (.energy E) := by
      have hw' : w = (record m k s ⁻¹' A).indicator 1 := rfl
      rw [hw', lintegral_indicator_one ((meas_rec h.setup k s) hA),
        Measure.restrict_apply' h.meas, inter_comm]
    _ = _ := by
      have c : Continuous (fun p : G d × Phase (Fin n) d => rotatePhase p.1.val p.2) :=
        ((contDiff_rotatePhase (ι := Fin n) (d := d) (n := 1)).continuous.comp
          (continuous_subtype_val.comp continuous_fst)).clm_apply continuous_snd
      refine averaging (haar d) (fun g => rotatePhase g.val) c.measurable (h.mp_rotate E)
        hw ((ae_restrict_mem h.meas).mono fun x hx => ?_)
      symm
      exact (h.avg_point hs hx hf).trans
        (lintegral_indicator_one ((measurable_const.prodMk measurable_id) hA))

end Good

/-- For an integral dichotomy it suffices to know the dichotomy on one
superlevel set. -/
lemma threshold_dichotomy {X : Type} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    ∃ c, ∀ ν : Measure X, (ν {x | c < f x} = μ {x | c < f x} * ∞) →
      ∫⁻ x, f x ∂ν = (∫⁻ x, f x ∂μ) * ∞ := by
  by_cases h : ∫⁻ x, f x ∂μ = 0
  · refine ⟨0, fun ν hν => ?_⟩
    have hm : μ {x | 0 < f x} = 0 :=
      compl_mem_ae_iff.mp (((lintegral_eq_zero_iff hf).mp h).mono fun _ he => not_lt.mpr he.le)
    rw [hm, zero_mul] at hν
    rw [h, zero_mul]
    exact (lintegral_eq_zero_iff hf).mpr
      ((show ∀ᵐ x ∂ν, ¬ 0 < f x from compl_mem_ae_iff.mpr hν).mono fun _ he =>
        nonpos_iff_eq_zero.mp (not_lt.mp he))
  obtain ⟨c, hc, hc'⟩ : ∃ c, 0 < c ∧ μ {x | c < f x} ≠ 0 := by
    by_contra! hn
    obtain ⟨c, _, hc, ht⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ≥0∞) < 1 from one_pos)
    refine h ((lintegral_eq_zero_iff hf).mpr ?_)
    filter_upwards [ae_all_iff.mpr fun n => compl_mem_ae_iff.mpr (hn _ (hc n).1)] with x hx
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto' ht (fun n => not_lt.mp (hx n)))
  refine ⟨c, fun ν hν => ?_⟩
  rw [ENNReal.mul_top h]
  apply top_unique
  calc
    ∞ = ∫⁻ _ in {x | c < f x}, c ∂ν := by
      rw [setLIntegral_const, hν, ENNReal.mul_top hc', ENNReal.mul_top hc.ne']
    _ ≤ ∫⁻ x in {x | c < f x}, f x ∂ν :=
      setLIntegral_mono' (measurableSet_lt measurable_const hf) fun _ hx => le_of_lt hx
    _ ≤ _ := setLIntegral_le_lintegral ..

lemma Windows.meas {A : Set (Data d)} (h : Windows A) : MeasurableSet A := by
  rcases h with ⟨_, hs, _, _, hp, hq, rfl⟩
  exact ((measurable_fst.fst.prodMk measurable_snd) hs).inter (measurable_fst.snd (hp.prod hq))

lemma Windows.rect {A : Set (Data d)} (h : Windows A) (c : ℝ≥0∞) (y : Powers) :
    Rect {t | c < lineProb d (Prod.mk (y, t) ⁻¹' A)} := by
  obtain ⟨S, -, p, q, hp, hq, h⟩ := h
  have e (t) : c < lineProb d (Prod.mk (y, t) ⁻¹' A) ↔
      c < lineProb d (Prod.mk y ⁻¹' S) ∧ t ∈ p ×ˢ q := by
    by_cases ht : t ∈ p ×ˢ q
    · have e : Prod.mk (y, t) ⁻¹' A = Prod.mk y ⁻¹' S := by
        rw [h]
        exact Set.ext fun _ => and_iff_left ht
      rw [e, and_iff_left ht]
    · have e : Prod.mk (y, t) ⁻¹' A = ∅ := by
        rw [h]
        exact eq_empty_of_forall_notMem fun _ hx => ht hx.2
      rw [e, measure_empty]
      exact iff_of_false (not_lt.mpr zero_le) (fun h => ht h.2)
  by_cases h : c < lineProb d (Prod.mk y ⁻¹' S)
  · exact ⟨p, q, hp, hq, Set.ext fun t => (e t).trans (and_iff_right h)⟩
  · refine ⟨∅, q, .empty, hq, ?_⟩
    rw [empty_prod]
    exact eq_empty_of_forall_notMem fun _ hx => h ((e _).mp hx).1

namespace Good

variable (h : Good m k ν F) (hs : k s ≠ none) {A : Set (Data d)} (hA : MeasurableSet A)
include h hs hA

lemma energy :
    let P := fun E => m.vol (.energy E) (F ∩ record m k s ⁻¹' A) = productLaw k d ν A * ∞
    (∀ᵐ E, P E) ∧ ((Double k → Windows A) → ∀ E, E ≠ 0 → P E) := by
  intro P
  let μ := ν.prod (timesLaw k)
  let w p := lineProb d (Prod.mk p ⁻¹' A)
  have hw : Measurable w := measurable_measure_prodMk_left hA
  obtain ⟨c, hc⟩ := threshold_dichotomy μ hw
  let B := {p | c < w p}
  have hB : MeasurableSet B := measurableSet_lt measurable_const hw
  have one E (he : m.vol (.energy E) (F ∩ raw m k ⁻¹' B) = μ B * ∞) : P E := by
    unfold P
    rw [h.avg hs hA, productLaw, Measure.prod_apply hA]
    change (∫⁻ x in F, w (raw m k x) ∂m.vol (.energy E)) = (∫⁻ x, w x ∂μ) * ∞
    rw [← lintegral_map hw (measurable_raw m k)]
    apply hc
    rw [Measure.map_apply (measurable_raw m k) hB, Measure.restrict_apply' h.meas,
      inter_comm]
    exact he
  obtain ⟨ha, he⟩ := h.shell B hB
  exact ⟨ha.mono one, fun hw E hn => one E (he (fun h => (hw h).rect c) E hn)⟩

omit hs in
lemma meas_event : MeasurableSet (F ∩ record m k s ⁻¹' A) :=
  h.meas.inter (meas_rec h.setup k s hA)

lemma centered (U : Set ℝ) (hm : MeasurableSet U) (hp : volume U ≠ 0) :
    m.vol .centered ((F ∩ record m k s ⁻¹' A) ∩ m.H ⁻¹' U) = productLaw k d ν A * ∞ := by
  have := h.setup.nontrivial
  rw [h.setup.pos.vol_centered_inter_eq_energy h.setup.dim (h.meas_event (s := s) hA) hm,
    lintegral_congr_ae (ae_restrict_of_ae (h.energy hs hA).1),
    setLIntegral_const, mul_assoc, ENNReal.top_mul hp]

lemma standard (l : Level d) (hl : Standard k l) :
    m.vol l (F ∩ record m k s ⁻¹' A) = productLaw k d ν A * ∞ := by
  have := h.setup.nontrivial
  rcases hl with hl | rfl | ⟨hd, E, he, rfl⟩
  · let X := F ∩ record m k s ⁻¹' A
    have e : m.centralPhase ⁻¹' X = X := by
      unfold X
      rw [preimage_inter, h.central]
      exact Set.ext fun x => and_congr_right fun hx =>
        show record m k s (m.centralPhase x) ∈ A ↔ record m k s x ∈ A by
          rw [h.central_rec hs hx]
    have hp : volume l.energyRange ≠ 0 :=
      (l.isOpen_energyRange.measure_pos volume (by
        cases l <;> first | exact univ_nonempty | exact nonempty_Iio)).ne'
    change m.vol l X = _
    rw [← e, ← Measure.map_apply m.centralPhase.continuous.measurable (h.meas_event (s := s) hA),
      h.setup.pos.map_central_lab h.setup.dim l hl, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (h.meas_event (s := s) hA),
      h.centered hs hA l.energyRange l.isOpen_energyRange.measurableSet hp, mul_comm,
      mul_assoc, ENNReal.top_mul ENNReal.top_ne_zero]
  · simpa using h.centered hs hA univ .univ (by simp)
  · exact (h.energy hs hA).2 (fun h => (hd h).elim) E he

end Good

public lemma productLaw_ne [IsProbabilityMeasure ν] (k : Kinds) (d : ℕ) :
    productLaw k d ν univ ≠ 0 := by
  have e s : timeLaw k s univ ≠ 0 := by
    rw [timeLaw]; split <;> simp
  have mul {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
      (ν : Measure Y) [SFinite ν] : μ.prod ν univ = μ univ * ν univ := by
    rw [← univ_prod_univ, Measure.prod_prod]
  rw [productLaw, mul, mul, timesLaw, mul,
    measure_univ, show lineProb d univ = 1 from measure_univ, one_mul, mul_one]
  exact mul_ne_zero (e _) (e _)

lemma conditional {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {F : Set X} (hF : MeasurableSet F) {f : X → Y} (hf : Measurable f)
    {v : Measure X} {Λ : Measure Y} (hne : Λ univ ≠ 0)
    (law : ∀ S, MeasurableSet S → v (F ∩ f ⁻¹' S) = Λ S * ∞) :
    ConditionalLaw v F f Λ := by
  intro μ hμ h₁ h₂ p
  have h : μ F ≠ 0 := by
    have hw := law _ MeasurableSet.univ
    rw [preimage_univ, inter_univ, ENNReal.mul_top hne] at hw
    exact fun he => ENNReal.top_ne_zero (hw.symm.trans (h₂ he))
  have eq (S) (hs : MeasurableSet S) : p S = (μ F)⁻¹ * μ (F ∩ f ⁻¹' S) := by
    unfold p
    rw [Measure.map_apply hf hs, Measure.smul_apply,
      smul_eq_mul, Measure.restrict_apply' hF, inter_comm]
  have hn (S) (hs : MeasurableSet S) : p S = 0 ↔ Λ S = 0 := by
    rw [eq _ hs, mul_eq_zero, ENNReal.inv_eq_zero,
      or_iff_right (measure_ne_top μ F),
      show μ (F ∩ f ⁻¹' S) = 0 ↔ v (F ∩ f ⁻¹' S) = 0 from ⟨fun h => h₂ h, fun h => h₁ h⟩,
      law _ hs, mul_eq_zero, or_iff_left ENNReal.top_ne_zero]
  refine ⟨⟨?_⟩, .mk (fun _ hs => (hn _ hs).mpr), .mk (fun _ hs => (hn _ hs).mp)⟩
  rw [eq _ MeasurableSet.univ, preimage_univ, inter_univ,
    ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

lemma Good.recordLaw [IsProbabilityMeasure ν] (h : Good m k ν F) (hs : k s ≠ none) :
    RecordLaw m k ν F s where
  measurable := meas_rec h.setup k s
  law l hl := by
    ext A hA
    rw [Measure.map_apply (meas_rec h.setup k s) hA, Measure.restrict_apply' h.meas,
      Measure.smul_apply, smul_eq_mul, mul_comm, inter_comm]
    exact h.standard hs hA l hl
  conditional l hl := conditional h.meas (meas_rec h.setup k s) (productLaw_ne k d)
    (fun _ hA => h.standard hs hA l hl)
  almost _ hA := (h.energy hs hA).1
  windows _ hw := (h.energy hs hw.meas).2 (fun _ => hw)

end Prescribing

open Prescribing

public theorem prescribedLaws (h : Feasibility) : PrescribedLaws := by
  intro n d m hm hn k _ ν hprob heff B hB
  obtain ⟨G⟩ := generator heff hB
  have hg := G.good ⟨hm, hn, h⟩
  refine ⟨G.family, hg.meas, hg.central, ?_, fun _ hs => hg.recordLaw hs⟩
  intro x hx
  refine ⟨hg.realizes _ hx, ?_⟩
  rw [hx.2.2]
  exact G.allowed hx.1

end OAI.MathematicalPhysics.NewtonianGravity.Four
