module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryRelease
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry.Interior
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Gate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.Core.SecondFoundryStrike
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondGateBox
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationSpectral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Linear control of gate clusters (Thread.3)

Prove `Supply` at good anchors (`anchor_supply`). This is the gate
control to bake into the installation (see specification in `Release`).

Fix an intermediate carrier between
the inverse spacing (and count) and the asymptotic carrier. At a gate:
look at the subspace of possible limits of
carrier-normalized readings with off-target errors going to zero even
times the gate-count. Gate probes and the same plane-wave span as in
Strike imply we can reach all limits. Simple diagonal dominance then
lets us invert over the whole cluster achieving all the requisite
profile cost bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PostOffice

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open scoped Dominance Sat.Tactic

open Cyl Set Filter Topology Gate Gate.Core Aug
variable {c : Source.Config}

/-! ## Finite assembly and accounting -/

section Algebra

section
variable [c.Ready] {p : Play c} (hp : p.Host)
include hp

lemma orbit_zero : p.LinOrbit (.ofProfile 0) 0 :=
  ⟨Play.LinWith.zero hp _ _, .congr .zero (hp.linSnap_zero 0).symm, fun _ => rfl, fun _ => rfl⟩

variable {u v : Feed ℝ} {x y : Run c ℝ}

lemma orbit_add (hu : Source.Valid u.profile) (hv : Source.Valid v.profile)
    (hx : p.LinOrbit u x) (hy : p.LinOrbit v y) :
    p.LinOrbit (u+v) (x+y) := by
  refine ⟨hx.lin.add hy.lin hp (p.canRead_univ _), ?_,
    hx.slots.add hy.slots, Function.Periodic.add hx.g hy.g⟩
  refine Snap.Has.congr ?_ (hp.linSnap_add hu hx.lin.reg trivial hv hy.lin.reg).symm
  have e (u v : Snap c ℝ) : (u+v).ofReal = u.ofReal + v.ofReal := by
    ext <;> exact Complex.ofReal_add ..
  rw [Snap.Has, e]
  exact ((hp.stage.holds_encode five_work hx.data).add hp.stage five_work
    (hp.stage.holds_encode five_work hy.data)).hasC

lemma orbit_smul (hu : Source.Valid u.profile) (hx : p.LinOrbit u x) (z : ℝ) :
    p.LinOrbit (z • u) (z • x) := by
  refine ⟨hx.lin.smul hp (p.canRead_univ _) z, ?_,
    fun t => congrArg (z • ·) (hx.slots t), fun t => congrArg (z • ·) (hx.g t)⟩
  refine Snap.Has.congr ?_ (hp.linSnap_smul hu hx.lin.reg trivial z).symm
  have e (u : Snap c ℝ) : (z • u).ofReal = (z : ℂ) • u.ofReal := by
    ext <;> exact Complex.ofReal_mul ..
  rw [Snap.Has, e]
  exact ((hp.stage.holds_encode five_work hx.data).smul hp.stage five_work z).hasC

end

abbrev N (d : ℕ) := Gate.rank d
abbrev Panel (d : ℕ) := X 4 → X (N d)

/-- Gate reading (linearized) with carrier weights stripped off. -/
def pulse (d : ℕ) (s : Station c) (L : ℝ) (r : Run c ℝ) : Panel d :=
  fun x => ((tune L).comp (fderiv ℝ (Gate.readTape d) (tape d (s.G .inner) x)))
    (tape d (ER.tensor r.g) x)

/-- Profile f answers with tuned readings g on A. Superposable. -/
structure Answer (d m : ℕ) (s : Station c) (A : Set (X 4)) (B : Set (X 3)) (L : ℝ)
    (f : Source.Profile) (g : Panel d) (p : ℝ) : Prop where
  valid : Source.Valid f
  paid : Paid m B f p
  orbit : ∃ r, s.orbit.LinOrbit (.ofProfile f) r ∧
    (∀ x ∈ A, CAt d (ER.tensor r.g) x) ∧ EqOn (pulse d s L r) g A

variable {d m : ℕ} {s : Station c} {A : Set (X 4)} {B : Set (X 3)} {L p : ℝ}

namespace Answer

variable {f f' : Source.Profile} {g g' : Panel d} {p' : ℝ}

lemma mono (h : Answer d m s A B L f g p) (hp : p ≤ p') :
    Answer d m s A B L f g p' := by
  obtain ⟨u, hu, hB, hp₀, e⟩ := h.paid
  exact { h with paid := ⟨u, hu, hB, hp₀.mono hp, e⟩ }

variable [c.Ready] (hs : s.Good)
include hs

lemma zero : Answer d m s A B L 0 0 0 := by
  refine ⟨.zero, ⟨0, .zero, by simp, CBd.zero, funext fun _ => pds_zero _⟩,
    0, orbit_zero hs.host, fun _ _ => CAt.const 0, fun x _ => ?_⟩
  have e : tape d (ER.tensor (0 : Run c ℝ).g) x = 0 := tape_zero
  rw [pulse, e, ContinuousLinearMap.map_zero]; rfl

lemma add (h : Answer d m s A B L f g p) (h' : Answer d m s A B L f' g' p') :
    Answer d m s A B L (f+f') (g+g') (p+p') := by
  obtain ⟨u, hu, hB, hp, rfl⟩ := h.paid
  obtain ⟨v, hv, hB', hp', rfl⟩ := h'.paid
  obtain ⟨r, hr, reg, he⟩ := h.orbit
  obtain ⟨r', hr', reg', he'⟩ := h'.orbit
  refine ⟨h.valid.add h'.valid, ⟨u+v, hu.add hv,
    (tsupport_add u v).trans (union_subset hB hB'), hp.add hp',
    funext fun x => pds_add _ ((hu.reg x).lower le_top) ((hv.reg x).lower le_top)⟩,
    r+r', ?_, fun x hx => (reg x hx).add (reg' x hx), fun x hx => ?_⟩
  · have hz := orbit_add hs.host h.valid h'.valid hr hr'
    change s.orbit.LinOrbit (0+0, _, 0+0) _ at hz
    rwa [add_zero, add_zero] at hz
  rw [Pi.add_apply, ← he hx, ← he' hx]
  have t : tape d (ER.tensor (r+r').g) x = _ := tape_add (reg x hx) (reg' x hx)
  rw [pulse, t, ContinuousLinearMap.map_add]
  rfl

lemma smul (h : Answer d m s A B L f g p) (z : ℝ) :
    Answer d m s A B L (z • f) (z • g) (‖z‖ * p) := by
  obtain ⟨u, hu, hB, hp, rfl⟩ := h.paid
  obtain ⟨r, hr, reg, he⟩ := h.orbit
  refine ⟨h.valid.smul z,
    ⟨z • u, hu.smul z, (tsupport_smul_subset_right (fun _ => z) u).trans hB, hp.const_smul z,
      funext fun x => pds_clm (z • ContinuousLinearMap.id ℝ (X 2)) _ ((hu.reg x).lower le_top)⟩,
    z • r, ?_, fun x hx => (CAt.const z).smul (reg x hx), fun x hx => ?_⟩
  · have hz := orbit_smul hs.host h.valid hr z
    change s.orbit.LinOrbit (z • 0, _, z • 0) _ at hz
    rwa [smul_zero, smul_zero] at hz
  rw [Pi.smul_apply, ← he hx]
  have t : tape d (ER.tensor (z • r).g) x = z • tape d (ER.tensor r.g) x :=
    tape_clm (z • ContinuousLinearMap.id ℝ (Mat 4)) (reg x hx)
  rw [pulse, t, ContinuousLinearMap.map_smul]
  rfl

lemma sum {ι : Type} (t : Finset ι)
    {f : ι → Source.Profile} {g : ι → Panel d} {p : ι → ℝ}
    (h : ∀ i, Answer d m s A B L (f i) (g i) (p i)) :
    Answer d m s A B L (∑ i ∈ t, f i) (∑ i ∈ t, g i) (∑ i ∈ t, p i) := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero hs
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add hs ih

end Answer

/-!
### Turning approximate control into exact control

`mix` is linear synthesis with columns indexed by gates × reading components.
Given columns approximately realizing each basis vector, with sufficiently
small error in every *other* gate, invert the resulting endomorphism by
diagonal dominance in the sup norm.
-/

section Inverse
variable {α : Type} [Fintype α]

abbrev Ix (d : ℕ) (α : Type) := α × Fin (N d)

/-- Error unit in the own block. Off block divided by one plus number of seats. -/
def coin (d : ℕ) : ℝ := (1/4) / (N d + 1)

lemma coin_pos (d : ℕ) : 0 < coin d := by unfold coin; positivity

def mix {E : Type} [AddCommGroup E] [Module ℝ E] (g : Ix d α → E) :
    Bank d α →ₗ[ℝ] E where
  toFun k := ∑ i, k i.1 i.2 • g i
  map_add' k k' := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z k := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

lemma mix_apply (g : Ix d α → Bank d α) (k : Bank d α) (b : α) :
    mix g k b = ∑ i, k i.1 i.2 • g i b :=
  Finset.sum_apply ..

def single (i : Ix d α) : Bank d α :=
  by classical exact Pi.single i.1 (Pi.single i.2 1)

lemma mix_single (k : Bank d α) : mix single k = k := by
  classical
  funext a j
  rw [mix_apply, Finset.sum_apply, Finset.sum_eq_single (a, j)]
  · simp [single]
  · rintro ⟨b, i⟩ _ h
    by_cases e : a = b
    · subst b
      have : j ≠ i := by rintro rfl; exact h rfl
      simp [single, this]
    · simp [single, e]
  · simp

variable {g : Ix d α → Bank d α}
variable (hd : ∀ i, ‖g i i.1 - Pi.single i.2 1‖ ≤ coin d)
variable (ho : ∀ i b, b ≠ i.1 → ‖g i b‖ ≤ coin d / (Fintype.card α + 1))

lemma cell_norm (k : Bank d α) (i : Ix d α) : ‖k i.1 i.2‖ ≤ ‖k‖ :=
  (norm_le_pi_norm _ _).trans (norm_le_pi_norm k i.1)

include hd ho

lemma row (b : α) :
    ∑ i : Ix d α, ‖g i b - single i b‖ ≤ 1/2 := by
  classical
  let t := coin d / (Fintype.card α + 1)
  have ht : 0 < t := div_pos (coin_pos _) (by positivity)
  have step (i : Ix d α) : ‖g i b - single i b‖ ≤ (if b = i.1 then coin d else 0) + t := by
    by_cases he : b = i.1
    · simpa [single, he] using (hd i).trans (le_add_of_nonneg_right ht.le)
    · simpa [single, he] using ho i b he
  refine (Finset.sum_le_sum fun i _ => step i).trans ?_
  rw [Fintype.sum_prod_type]
  change ∑ x, ∑ _ : Fin (N d), ((if b = x then coin d else 0) + t) ≤ _
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have cost (n : ℕ) {p : ℝ} (hp : 0 < p) : n * (p / (n+1)) ≤ p := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
    rw [mul_add, mul_one, mul_comm p]
    exact le_add_of_nonneg_right hp.le
  have h1 : N d * coin d ≤ 1/4 := cost _ (by norm_num)
  have h2 : Fintype.card α * t ≤ coin d := cost _ (coin_pos _)
  refine (add_le_add h1 ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans h1)).trans ?_
  norm_num

lemma lower (k : Bank d α) : ‖k‖ ≤ 2 * ‖mix g k‖ := by
  have he : ‖mix g k - k‖ ≤ ‖k‖ * (1/2) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖k‖ * (1/2))).mpr fun b => ?_
    rw [Pi.sub_apply]
    nth_rw 2 [← mix_single k]
    rw [mix_apply, mix_apply, ← Finset.sum_sub_distrib]
    refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (row hd ho b) (norm_nonneg _)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_right (cell_norm k i) (norm_nonneg _)
  linarith only [he, norm_sub_norm_le k (mix g k), norm_sub_rev k (mix g k)]

/-- Solve for mixing coefficients to hit raw values k: first tune k
then invert the mixed tuned readings. -/
lemma knobs (hL : 1 ≤ L) :
    ∃ w : Bank d α →ₗ[ℝ] Bank d α, ∀ k, ‖w k‖ ≤ 2 * ‖k‖ ∧
      ∀ a, mix g (w k) a = tune L (k a) := by
  have hi : Function.Injective (mix g) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun k he => ?_)
    simpa [he] using lower hd ho k
  let e := LinearEquiv.ofInjectiveEndo (mix g) hi
  let T : Bank d α →ₗ[ℝ] Bank d α := LinearMap.pi (fun a => (tune L).toLinearMap.comp (LinearMap.proj a))
  refine ⟨e.symm.toLinearMap.comp T, fun k => ?_⟩
  have he : mix g (e.symm (T k)) = T k := e.apply_symm_apply _
  refine ⟨(lower hd ho (e.symm (T k))).trans ?_, congrFun he⟩
  rw [he]
  gcongr
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg k)).mpr fun a =>
    (tune_le hL (k a)).trans (norm_le_pi_norm k a)

omit hd ho

/-- At a gate configuration x, get the quota by mixing profiles for the columns. -/
lemma assembly [c.Ready] (hs : s.Good)
    {x : α → X 4} (hx : ∀ a, x a ∈ A)
    (hL : 1 ≤ L) (hp : 0 ≤ p)
    (hc : ∀ i : Ix d α, ∃ f g, Answer d m s A B L f g p ∧
      ‖g (x i.1) - Pi.single i.2 1‖ ≤ coin d ∧
      ∀ b, b ≠ i.1 → ‖g (x b)‖ ≤ coin d / (Fintype.card α + 1))
    {b : ℝ} (hb : Fintype.card α * N d * (2*p) ≤ b) :
    ∃ φ, Quota (d := d) s x B m b φ := by
  choose f g hf hd ho using hc
  obtain ⟨w, hw⟩ := knobs (g := fun i a => g i (x a)) hd ho hL
  refine ⟨(mix f).comp w, fun k => ?_⟩
  have h := Answer.sum hs Finset.univ (fun i => (hf i).smul hs (w k i.1 i.2))
  obtain ⟨r, hr, _, he⟩ := h.orbit
  refine ⟨h.valid, ⟨r, hr, fun a => ?_⟩, fun hk => (h.mono ?_).paid⟩
  · refine tune_inj (zero_lt_one.trans_le hL).ne' ?_
    refine (he (hx a)).trans (Eq.trans ?_ ((hw k).2 a))
    rw [mix_apply, Finset.sum_apply]; rfl
  · have hw' : ‖w k‖ ≤ 2 := (hw k).1.trans (by linarith only [hk])
    refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      ((cell_norm (w k) i).trans hw') hp)).trans ?_
    simpa only [Ix, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul] using hb

end Inverse

end Algebra

/-! ## Producing readings through a gate -/

def Away (A : Set (X 4)) (δ : ℝ) (y z : X 4) : Prop :=
  z ∈ A ∧ z 0 = y 0 ∧ δ ≤ dist z y

/-- Responses with carrier-moderate mail cost (including a given number of
moments) and a limit in scaled gate readings. Off target gate, we charge
a factor D (one plus the number of gates suffices). -/
def Reach (d m : ℕ) (s : Station c) (B : Set (X 3)) (L : Scale)
    (A : ℋ (Set (X 4))) (δ D : ℋ ℝ) (y : ℋ (X 4)) (v : X (N d)) : Prop :=
  ∃ (f : ℋ Source.Profile) (g : ℋ (Panel d)) (p : ℋ ℝ), L.Modt p ∧
    Ev (Answer d m s A B L.val f g p) ∧ Cv (g y) v ∧
    ∀ z : ℋ (X 4), Ev (Away A δ y z) → Cv (D • g z) 0

variable {s : Station c} {B : Set (X 3)} {L : Scale}
variable {A : ℋ (Set (X 4))} {δ D : ℋ ℝ} {y : ℋ (X 4)} {d m : ℕ}

def range [c.Ready] (hs : s.Good) (A : ℋ (Set (X 4))) (y : ℋ (X 4))
    (B : Set (X 3)) (L : Scale) (δ D : ℋ ℝ) (m : ℕ) : Submodule ℝ (X (N d)) where
  carrier := {v | Reach d m s B L A δ D y v}
  zero_mem' := ⟨0, 0, 0, by dominance only, .all (.zero hs), cv_const, fun _ _ => by simp⟩
  add_mem' := by
    rintro v w ⟨f, g, p, hp, h, hv, hoff⟩ ⟨f', g', p', hp', h', hw, hoff'⟩
    refine ⟨f+f', g+g', p+p', hp.add hp', (h.and h').mono fun hh => hh.1.add hs hh.2,
      hv.add hw, fun z hz => ?_⟩
    simp only [Pi.add_apply, smul_add]
    rw [← add_zero (0 : X (N d))]
    exact (hoff z hz).add (hoff' z hz)
  smul_mem' := by
    rintro a v ⟨f, g, p, hp, h, hv, hoff⟩
    refine ⟨a • f, a • g, ‖a‖*p, .mul (by dominance only) hp, h.mono fun hh => hh.smul hs _,
      hv.const_smul a, fun z hz => ?_⟩
    simp only [Pi.smul_apply, smul_comm _ a]
    rw [← smul_zero a]
    exact (hoff z hz).const_smul a

variable {x : X 4}

lemma pulse_limit (hx : TemporalAt ⊤ (s.G .inner) x)
    (hy : Cv y x) {r : ℋ (Run c ℝ)} {z : Tower d}
    (hz : ∀ (n : ℕ) (h : n ≤ d), Cv (D • Carve.readout n L.val r y) (floorJet z h)) :
    Cv (D • pulse d s L.val r y) (sound (s.G .inner x) z) := by
  unfold pulse
  refine linear_limit (t := tape d (s.G .inner) x) (z := z) (K := L) (a := D)
    (t' := tape d (s.G .inner) y) (δ := tape d (ER.tensor r.g) y)
    ?_ (show Temporal (tape d (s.G .inner) x).value from
      hx.eventually_temporal.self_of_nhds)
    (hy.post (hx.smooth.tape (l := ⊤) d le_top).continuousAt)
    (hy.eventually hx.eventually_temporal)
  intro n hn
  simp only [pitch, mul_smul]
  exact hz n hn

/-- Setup velocities for local control: an open patch on the (nonzero)
null cone at x covered, up to positive scaling, by gate directions. -/
structure Center (s : Station c) (x : X 4) (B : Set (X 3)) : Prop where
  good : s.Good
  stable : s.Stable
  smooth : TemporalAt ⊤ (s.G .inner) x
  compact : IsCompact B
  off : ∀ z ∈ B, X.tail z ≠ 0
  sky : Station.GateBox.Gate s B x

lemma tensor_reg {g : ER.TenF} (h : CAt d g x) : CAt d (ER.tensor g) x :=
  contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ => contDiffAt_pi.mp h _

variable [c.Ready]

open Foundry

/-- Arbitrary limiting reading at one target in the cluster,
with o(1) (even upon paying D) spillover at the other gates. -/
lemma Center.reach (hs : Center s x B)
    (hc : ∀ z : ℋ (X 4), Ev (z ∈ A) → Cv z x)
    (hy : Ev (y ∈ A)) (hp : Ev (0 < δ)) (hδ : L.Bd 0 δ⁻¹) (hD : L.Bd 0 D)
    (m : ℕ) (v : X (N d)) :
    Reach d m s B L A δ D y v := by
  obtain ⟨ξ, hne, hξ, h⟩ := hs.sky
  let R := range (d := d) hs.good A y B L δ D m
  change v ∈ R
  suffices R = ⊤ by simp [this]
  -- Use the sound spanning lemma to reduce to tones along null directions near ξ.
  refine sound_span (g := s.g .inner x) hs.smooth.eventually_temporal.self_of_nhds hne hξ _ ?_
  filter_upwards [h] with q h hq
  obtain ⟨j, i, rfl, rfl, hj, hx, a, ha, he⟩ := h hq
  -- Take a gate probe in that direction.
  obtain ⟨u, hu, hgate⟩ := Carve.gate hj hs.stable i x hx
  refine ⟨a, u, ha.ne', ?_⟩
  change Carve.gateQ j i x = _ at he
  rewrite [← he]
  refine ⟨hu, fun b l w => ?_⟩
  have hw : 0 < (Carve.harmonic l : ℝ) :=
    Int.cast_pos.mpr (by unfold Carve.harmonic; omega)
  -- Its harmonics provide the tones. Use the gate result's on- and off-target readouts,
  -- converted by `pulse_limit` into convergence of tuned readings.
  obtain ⟨f, ⟨hf, _, g, hg, heq⟩, hr⟩ := hgate b _ hw w L m y (hc y hy) δ hp hδ
  obtain ⟨p, hp, hpg⟩ := hg (2*m)
  obtain ⟨r, ho⟩ := Ev.exists_iff.mp (hf.mono fun hh => hs.good.stable_cycle hs.stable hh.1)
  obtain ⟨hreg, hr⟩ := hr r ho
  refine ⟨f, pulse d j.root L.val r, p, hp, ?_, ?_, fun z hz => ?_⟩
  · have reg : Ev (∀ z ∈ A, CAt d (ER.tensor r.g) z) :=
      Ev.forall_imp.mpr fun z hz =>
        (hreg z (hc z hz) d le_top).mono fun h => tensor_reg h
    evt [hf, ho, reg, heq, hpg]
    exact ⟨hf.1, ⟨g, heq.1, heq.2.1, hpg, heq.2.2⟩, r, ho, reg, fun _ _ => rfl⟩
  · let wave := tone d (Carve.harmonic l) (Carve.gateQ j i x) (u b) w
    have hlim : Cv ((1 : ℝ) • pulse d j.root L.val r y) (sound (j.root.G .inner x) wave) := by
      refine pulse_limit (z := wave) (r := r) (L := L) (D := 1) hs.smooth (hc y hy) (fun n _ => ?_)
      simp only [one_smul]
      exact (hr n).1
    simp only [one_smul] at hlim
    exact hlim
  · have hzc := hc z (hz.mono fun hh => hh.1)
    rw [← map_zero (sound (d := d) (j.root.G .inner x))]
    refine pulse_limit hs.smooth hzc (fun n _ => ?_)
    have he := (hr n).2 z hzc (hz.mono fun hh => hh.2)
    change Cv _ 0
    rw [cv_zero_iff]
    dominance only [he, hD]

variable {K : Scale}

/-- Therefore output approximates a single gate basis vector at subpower cost
(K-subpower since carrier L is itself K-subpower). -/
lemma Center.column (hs : Center s x B) (hc : ∀ z : ℋ (X 4), Ev (z ∈ A) → Cv z x)
    (hp : Ev (0 < δ)) (hδ : L.Bd 0 δ⁻¹)
    (hD : L.Bd 0 D) (hD' : Ev (0 < D))
    (hL : K.Bd 0 L.val) {ε : ℝ} (hε : 0 < ε) (d m : ℕ) :
    Ev (∀ (i : Fin (N d)) y, y ∈ A → ∃ f g, Answer d m s A B L.val f g (K.val ^ ε) ∧
      ‖g y - Pi.single i 1‖ ≤ coin d ∧
      ∀ z, Away A δ y z → ‖g z‖ ≤ coin d / D) := by
  refine eventually_all.mpr fun i => Ev.forall_imp.mpr fun y hy => ?_
  obtain ⟨f, g, p, hp, h, he, hoff⟩ := hs.reach hc hy hp hδ hD m (Pi.single i 1)
  have hu : Ev (∀ z, Away A δ y z → ‖g z‖ ≤ coin d / D) := by
    refine Ev.forall_imp.mpr fun z hz => ?_
    have hb : Ev (dist (D • g z) 0 < coin d) :=
      Metric.tendsto_nhds.mp (hoff z hz) _ (coin_pos _)
    evt [hb, hD']
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hD'.le] at hb
    exact (le_div_iff₀' hD').mpr hb.le
  have hb : Ev (dist (g y) (Pi.single i 1) < coin d) :=
    Metric.tendsto_nhds.mp he _ (coin_pos _)
  evt [h, hb, hu, hp.boost hL ε hε] with h hb hu hp
  exact ⟨f, g, h.mono ((le_abs_self p).trans hp), hb.le, hu⟩

/-! ## Cluster scale -/

/-- Intermediate carrier: K-subpower, but D and δ⁻¹ subpower even there. -/
lemma intermediate (hD : K.Bd 0 D) (hδ : K.Bd 0 δ⁻¹) :
    ∃ L : Scale, K.Bd 0 L.val ∧ L.Bd 0 D ∧ L.Bd 0 δ⁻¹ :=
  K.exists_smaller (fun L => L.Bd 0 D ∧ L.Bd 0 δ⁻¹)
    (fun _ => by sati) (fun _ h _ => ⟨h.bd hD, h.bd hδ⟩)

/-- Exact (unscaled) reading control with moment and cost requirements, at each fixed
moment order m and with a small-power (exponent tending to zero with m)
cluster assembly cost ceiling. -/
lemma Center.supply (hs : Center s x B) : Supply s x B := by
  refine ⟨hs.compact, hs.off, ?_⟩
  intro K A δ α _ z hc hp hδ card hz hw d m
  have hD : K.Bd 0 (Fintype.card α + 1 : ℋ ℝ) := by dominance only [card]
  obtain ⟨L, hL, hD', hδ'⟩ := intermediate hD hδ
  have hb : K.Bd (slack m / 2)
      ((Fintype.card α * (N d : ℝ)) * (2 * K.val ^ (slack m / 2))) := by
    dominance only [card]
  have hcol := hs.column hc hp hδ' hD' (by evt []; positivity) hL (half_pos (slack_pos m)) d m
  evt [hz, hw, hcol, hb (slack m) (half_lt_self (slack_pos m))] with hz hw hcol hb
  refine assembly hs.good hz L.one_lt.le (Real.rpow_nonneg K.pos.le _) ?_
    ((le_abs_self _).trans hb)
  intro i
  obtain ⟨_, _, h, hd, ho⟩ := hcol i.2 _ (hz i.1)
  exact ⟨_, _, h, hd, fun b h => ho _ ⟨hz b, hw _ b h⟩⟩

/-- Any good anchor supports all these gate controls. -/
public theorem anchor_supply {κ : ℝ} {a : Anchor c} (ha : a.Good κ) :
    ∃ B, Supply a.s a.d.site B := by
  obtain ⟨B, hc, ho, h⟩ := Station.gate_box c a.s.v a.d
  have hp := ha.good.profile
  have hc' := hc.union hp.compact
  have ho' : ∀ z ∈ B ∪ tsupport a.s.profile, X.tail z ≠ 0 :=
    fun z hz => hz.elim (ho z) (hp.offAxis z)
  refine ⟨B ∪ tsupport a.s.profile, Center.supply ?_⟩
  exact ⟨ha.good, ha.stable, ha.site_regular, hc', ho',
    h _ ha.good rfl ha.roomy _ hc' ho' subset_union_left subset_union_right⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PostOffice
