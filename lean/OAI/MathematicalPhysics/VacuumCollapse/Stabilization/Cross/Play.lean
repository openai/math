module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Focus
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep.LocalProof
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Integrating two signed expansions

After the local constructions the inputs to the oscillatory integrals
are all of one type: a localized field with a signed expansion, paired
with another field with such an expansion on the same crossing ball.
A mild test is the case of the empty slot in the second factor. The
product expansion has the same form, leaving just scalar stationary and
nonstationary integrals.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow
open Stabilization.Branching

open Set Filter MeasureTheory
open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced SmoothBranching.WJ Stabilization.Branching.WJ Stabilization.Beam Stabilization.Sweep
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Stabilization.Fixed
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4

open Metric
open Stabilization.Branching.Stab.Laser (cVec)

abbrev Amps (E : Type) := Signs → X → E

section
variable {E : Type}

/-- Conjugation symmetry (inside signs; padding off the slot). -/
def Twins [Star E] (S : Slot) (A : Amps E) : Prop :=
  ∀ ε ∈ signs S, A (flipOn S ε) = star (A ε)

/-- Signed wave synthesis. -/
def synth [AddCommMonoid E] [SMul ℂ E] (r : ℝ) (l : Lens) (S : Slot)
    (A : Amps E) (x : X) : E :=
  ∑ ε ∈ signs S, carrier r (l.ψ S ε) x • A ε x

/-- A smooth amplitude system for a slot. -/
structure Soft [Zoom] [NormedAddCommGroup E] [NormedSpace ℝ E] [Star E]
    (l : Hy Lens) (S : Slot) (A : Hy (Amps E)) : Prop where
  twins : Ev (Twins S A)
  smooth (ε : Signs) : ε ∈ signs S → SmoothBox l.y 1 (A ε)
end

/-! ### Scalar integrals -/

/-- Normalized, one sign pattern. -/
def moment (r : ℝ) (l : Lens) (S : Slot) (A : Amps ℂ) (ε : Signs) : ℂ :=
  (r ^ 2)⁻¹ • ∫ x in closedBall l.y (width r), carrier r (l.ψ S ε) x * A ε x

/-- Real normalized sum, as used in pairings. -/
def totalMoment (r : ℝ) (l : Lens) (S : Slot) (A : Amps ℂ) : ℝ :=
  ∑ ε ∈ signs S, (moment r l S A ε).re

theorem moment_flip {S : Slot} {A : Amps ℂ} (h : Twins S A) (r : ℝ) (l : Lens)
    {ε : Signs} (he : ε ∈ signs S) :
    moment r l S A (flipOn S ε) = star (moment r l S A ε) := by
  rw [moment, moment, h _ he, star_smul, star_trivial ((r ^ 2)⁻¹)]
  simp only [Lens.carrier_flip, Pi.star_apply, Complex.star_def, ← integral_conj, map_mul]

theorem resonates_cases {S : Slot} {ε : Signs} (h : Resonates S ε) :
    ε = plus ∨ ε = flipOn S plus := by
  rcases h with ⟨rfl, h⟩
  cases e : ε 0
  · right
    funext i
    rw [h i, e, flipOn_of_mem (Finset.mem_univ i)]
    rfl
  · left
    exact funext fun i => (h i).trans e

section
variable [Zoom] [Early]

local notation "δ" => r ^ (0.2 : ℝ)

theorem rate_bound : δ ≲[subp] 1 := by ugrow [r_pos, Fixed.small]

theorem Dust.leads {E : Type} [NormedAddCommGroup E] {x y : Hy E}
    (h : Dust (x - y)) (hy : ‖y‖ ≲[subp] 1) : Leads δ x y :=
  Leads.of_error (by ugrow [h.small, Fixed.polynomial, r_pos, subp_poly]) hy rate_bound

namespace Soft

variable {l : Hy Lens} (hl : Focused l) {S : Slot} {A : Hy (Amps ℂ)}
include hl

theorem plus_moment (h : Soft l Finset.univ A) :
    Leads δ (moment r l Finset.univ A plus) ((l.weight r) • A plus l.y) := by
  have ha := h.smooth plus (plus_mem _)
  apply Leads.of_error _ (by vgrow [hl.weight, (ha center).val]) rate_bound
  have he := stationary (Φ := l.total) (hl.smooth _ _).cont (hl.positive _ _)
    (fun _ hx => hl.cancel (inside hx)) ha
  let z : Hy ℂ := (∫ x in closedBall l.y (width r), carrier r l.total x * A plus x)
      - (r ^ 2 * l.weight r) • A plus l.y
  change ‖z‖ ≲[subp] r ^ 2 * δ at he
  have hz : Ev (moment r l Finset.univ A plus - (l.weight r) • A plus l.y =
      (r ^ 2)⁻¹ • z) := by
    filter_upwards [r_pos] with _ hr
    dsimp only [z]
    rw [smul_sub, smul_smul, inv_mul_cancel_left₀ (pow_pos hr 2).ne']
    rfl
  vgrow [hz, he, r_pos]

theorem off_moment (h : Soft l S A) (hS : 2 ≤ S.card) {ε : Signs} (he : ε ∈ signs S)
    (hn : ¬Resonates S ε) : Dust (moment r l S A ε) := by
  have hS' : S.Nonempty := Finset.card_pos.mp (by omega)
  let z : Hy ℂ := ∫ x in closedBall l.y (width r), carrier r (l.ψ S ε) x * A ε x
  have hz : Dust z := Sweep.oscillate
    ⟨width_pos, width_small, width_poly⟩ .rfl
    (fun _ hx => hl.smooth S ε (inside hx))
    (fun _ hx => h.smooth ε he (inside hx))
    (hl.freq ε hS' hn) (hl.positive _ _)
    (fun _ hx => hl.edge hS ε (inside (hx.mono fun hi => hi.2)) (hx.mono fun hi => hi.1))
  change ‖(r ^ 2)⁻¹ • z‖ ≺[poly] 1
  vgrow [hz.small, Fixed.polynomial]

theorem proper (h : Soft l S A) (hS : 2 ≤ S.card) (hS' : S ≠ Finset.univ) :
    Dust (totalMoment r l S A) :=
  Dust.sum fun _ he => (h.off_moment hl hS he (fun h => hS' h.1)).map Complex.reCLM

theorem full (h : Soft l Finset.univ A) :
    Leads δ (totalMoment r l Finset.univ A) (2 * l.weight r * (A plus l.y).re) := by
  let S : Slot := Finset.univ
  let pair : Finset Signs := {plus, flipOn S plus}
  let m : Hy (Signs → ℝ) := fun ε => (moment r l S A ε).re
  have hsub : pair ⊆ signs S := by simp [pair, Finset.insert_subset_iff, plus_mem, flipOn_mem]
  have hd : Dust (∑ ε ∈ signs S \ pair, m ε) := by
    apply Dust.sum
    intro ε he
    obtain ⟨he, hp⟩ := Finset.mem_sdiff.mp he
    apply Dust.map Complex.reCLM
    apply h.off_moment hl (by decide) he
    intro hr
    exact hp (by simpa only [pair, Finset.mem_insert, Finset.mem_singleton] using resonates_cases hr)
  have hd' : Dust ((∑ ε ∈ signs S, m ε) - (2 * m plus)) := by
    apply hd.congr
    filter_upwards [h.twins] with _ ht
    rw [Finset.sum_sdiff_eq_sub hsub]
    congr 1
    dsimp only [pair, m]
    rw [Finset.sum_pair (plus_ne_flip (by decide)), moment_flip ht r l (plus_mem S),
      Complex.star_def, Complex.conj_re, two_mul]
  have he := (Leads.const (2 : ℝ)).mul ((h.plus_moment hl).map Complex.reCLM)
  refine (hd'.leads he.left).trans (he.congr_right (.of_forall ?_))
  intro
  simp [mul_assoc]

end Soft
end

/-! ### Reducing periodic fields to scalar integrals -/

structure Scope [Zoom] (P : Hy ℝ) (l : Hy Lens) : Prop where
  time : P ≐[subp] 1
  pos : Ev (0 < P)
  focused : Focused l

/-- Localized to the crossing ball modulo periods. -/
def Localized [Zoom] {E : Type} [NormedAddCommGroup E] (P : Hy ℝ) (l : Hy Lens)
    (f : Hy (Ground E)) : Prop :=
  ∀ ⦃x : Hy X⦄, Ev (¬Sweep.Near P l.y (width r) x) → Dust (f.uncurry x)

private theorem moment_eq (r a : ℝ) (l : Lens) (S : Slot)
    {f : X → ℝ} {A : Amps ℂ}
    (he : ∀ x ∈ closedBall l.y (width r), ((a * f x : ℝ) : ℂ) = synth r l S A x)
    (hc : ∀ ε ∈ signs S, ContinuousOn (fun x => carrier r (l.ψ S ε) x * A ε x)
      (closedBall l.y (width r))) :
    totalMoment r l S A = (r ^ 2)⁻¹ * a * ∫ x in closedBall l.y (width r), f x := by
  rw [totalMoment, ← Complex.re_sum]
  simp only [moment]
  rw [← Finset.smul_sum,
    ← integral_finsetSum _ (fun ε h => (hc ε h).integrableOn_compact (isCompact_closedBall ..))]
  change ((r ^ 2)⁻¹ • (∫ x in _, synth r l S A x)).re = _
  rw [← setIntegral_congr_fun measurableSet_closedBall he, integral_complex_ofReal,
    integral_const_mul, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]

theorem compare_moment [Zoom] [Early] {P a : Hy ℝ} {l : Hy Lens} (hs : Scope P l)
    {S : Slot} {f : Hy (Ground ℝ)} {A : Hy (Amps ℂ)} (hf : Fast P f)
    (hl : Localized P l f) (ha : a ≲[poly] 1) (h : Soft l S A)
    (he : Ev (∀ x ∈ closedBall l.y (width r),
        ((a * f.uncurry x : ℝ) : ℂ) = synth r l S A x)) :
    Dust ((r ^ 2)⁻¹ * a * (∫ x in brick 0 P, f.uncurry x) - totalMoment r l S A) := by
  have hc : Ev (∀ ε ∈ signs S, ContinuousOn (fun x => carrier r (l.ψ S ε) x * A ε x)
      (closedBall l.y (width r))) := by
    refine eventually_all.mpr fun ε => eventually_all.mpr fun he => ?_
    filter_upwards [(hs.focused.smooth S ε).cont, (h.smooth ε he).cont] with _ hp ha
    exact (Complex.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul hp).div_const _)).mul ha
  have hd := Sweep.concentrate hs.time hs.pos width_small hf hl
  apply Dust.congr (x := (r ^ 2)⁻¹ * a * ((∫ x in brick 0 P, f.uncurry x) -
    ∫ x in closedBall l.y (width r), f.uncurry x))
  · unfold Dust
    ugrow [ha, hd, Fixed.polynomial]
  · filter_upwards [he, hc] with _ he hc
    rw [moment_eq r a l S he hc, mul_sub]

/-! ### Pairing two fields -/

variable {J : Type} [Fintype J]

/-- A periodic field with signed expansion after scaling. -/
structure Plays [Zoom] (P : Hy ℝ) (l : Hy Lens) (S : Slot) (a : Hy ℝ)
    (f : Hy (Ground (J → ℝ))) (A : Hy (Amps (J → ℂ))) : Prop extends Soft l S A where
  fast : Fast P f
  expand : Ev (∀ x ∈ closedBall l.y (width r),
    a • cVec (f.uncurry x) = synth r l S A x)

/-- Real-bilinear dot product of two complex amplitudes. -/
def dotAmps : (J → ℂ) →L[ℝ] (J → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))

def joined (S T : Slot) (A B : Amps (J → ℂ)) : Amps ℂ :=
  fun ε x => A (mask S ε) x ⬝ᵥ B (mask T ε) x

theorem synth_join (r : ℝ) (l : Lens) {S T : Slot} (hd : Disjoint S T)
    (A B : Amps (J → ℂ)) (x) :
    synth r l S A x ⬝ᵥ synth r l T B x =
      synth r l (S ∪ T) (joined S T A B) x := by
  have hu ε : l.ψ (S ∪ T) ε = l.ψ S ε + l.ψ T ε := by
    funext y
    exact Finset.sum_union hd
  simp only [dotProduct, synth, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_signs hd]
  rw [Finset.sum_comm]
  simp only [Lens.ψ_mask, joined, dotProduct, hu, carrier_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

theorem ofReal_dot (x y : J → ℝ) : ((x ⬝ᵥ y : ℝ) : ℂ) = cVec x ⬝ᵥ cVec y := by
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  rfl

variable [Zoom] {P a : Hy ℝ} {l : Hy Lens} {S T : Slot}
  {A B : Hy (Amps (J → ℂ))} {f g : Hy (Ground (J → ℝ))}

theorem Soft.join (h : Soft l S A) (g : Soft l T B) :
    Soft l (S ∪ T) (joined S T A B) where
  twins := by
    filter_upwards [h.twins, g.twins] with _ ha hb
    intro ε _
    funext x
    simp only [Pi.star_apply, joined, mask_flip Finset.subset_union_left,
      mask_flip Finset.subset_union_right, ha _ (mask_mem ..), hb _ (mask_mem ..),
      dotProduct, star_sum, star_mul']
  smooth ε _ _ hx :=
    ((h.smooth _ (mask_mem ..) hx).bilinear dotAmps (g.smooth _ (mask_mem ..) hx)).mono
      (by ugrow [])

theorem plays_empty (h : Mild P f) :
    Plays P l ∅ 1 f (fun _ x => cVec (f.uncurry x)) where
  fast := h.fast
  twins := .of_forall (by
    intro _ ε _
    funext x i
    exact (Complex.conj_ofReal _).symm)
  smooth _ _ x _ := (h.jet x).map cVec
  expand := .of_forall (by
    intro _ x _
    simp [synth, signs_empty, carrier, Lens.ψ])

namespace Plays

variable [Early]

theorem reduce (h : Plays P l S a f A) (hg : Plays P l T 1 g B)
    (hl : Localized P l f) (hs : Scope P l) (hd : Disjoint S T) (ha : a ≲[poly] 1) :
    Dust ((r ^ 2)⁻¹ * a * brickPair 0 P f g -
      totalMoment r l (S ∪ T) (joined S T A B)) := by
  refine compare_moment hs (f := fun t x => f t x ⬝ᵥ g t x)
    (h.fast.bilinear_one hg.fast dotProductB)
    (fun x hx => by
      have he := (hl hx).bilinear dotProductB (hg.fast.bound x)
      exact he) ha
    (h.toSoft.join hg.toSoft) ?_
  filter_upwards [h.expand, hg.expand] with _ hf hg
  intro x hx
  change ((a * (f.uncurry x ⬝ᵥ g.uncurry x) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, ofReal_dot, ← synth_join r l hd, ← hf x hx, ← hg x hx,
    one_smul, smul_dotProduct, Complex.real_smul]

/-- Proper-slot pairings against mild tests are negligible. -/
theorem small (h : Plays P l S a f A) (hl : Localized P l f) (hs : Scope P l)
    (ha : a ≐[poly] 1) (hS : 2 ≤ S.card) (hS' : S ≠ Finset.univ)
    (hg : Mild P g) : Dust (brickPair 0 P f g) := by
  have hd := h.reduce (plays_empty hg) hl hs disjoint_bot_right ha.1
  have he := (h.toSoft.join (plays_empty hg).toSoft).proper hs.focused
    (by simpa using hS) (by simpa using hS')
  unfold Dust
  ugrow [hd.small, he.small, ha, Fixed.polynomial]

theorem faint (h : Plays P l S a f A) (hl : Localized P l f) (hs : Scope P l)
    (ha : a ≐[poly] 1) (hS : 2 ≤ S.card) (hS' : S ≠ Finset.univ) :
    Faint P f where
  fast := h.fast
  test {L} hL := by
    classical
    obtain ⟨b, hb, hm⟩ := hL.scale
    let R : ((J → ℝ) →L[ℝ] ℝ) →L[ℝ] J → ℝ :=
      .pi fun j => ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)
    have hd : Dust (b * ∫ x in brick 0 P, L.uncurry x (f.uncurry x)) := by
      apply (h.small hl hs ha hS hS' (hm.map R)).congr
      apply Eventually.of_forall
      intro
      rw [← integral_const_mul, brickPair]
      congr 1
      funext x
      exact (clm_apply_eq_sum (b • L.uncurry x) (f.uncurry x)).symm
    ugrow [hb, hd.small]

/-- Full quartet pairing: only the two constant sign patterns survive. -/
theorem pair (h : Plays P l S (r ^ 2) f A) (hl : Localized P l f) (hs : Scope P l)
    (hd : Disjoint S T) (hu : S ∪ T = Finset.univ) (hg : Plays P l T 1 g B) :
    Leads (r ^ (0.2 : ℝ)) (brickPair 0 P f g)
      (2 * l.weight r * (A plus l.y ⬝ᵥ B plus l.y).re) := by
  have he := h.reduce hg hl hs hd (by ugrow [Fixed.polynomial])
  have hj := h.toSoft.join hg.toSoft
  rw [hu] at he hj
  have hm := hj.full hs.focused
  refine (((he.leads hm.left).trans hm).congr_left ?_).congr_right (.of_forall ?_)
  · filter_upwards [r_pos] with _ hr
    rw [inv_mul_cancel₀ (pow_pos hr 2).ne', one_mul]
  · intro
    simp only [joined, mask_plus]

/-- Full contact pairing with mild test. -/
theorem bound (h : Plays P l Finset.univ (r ^ 2) f A) (hl : Localized P l f)
    (hs : Scope P l) (hg : Mild P g) :
    brickPair 0 P f g ≲[subp] 1 := by
  have hb := (h.pair hl hs disjoint_bot_right (Finset.union_empty _) (plays_empty hg)).left
  ugrow [hb]

end Plays

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross
