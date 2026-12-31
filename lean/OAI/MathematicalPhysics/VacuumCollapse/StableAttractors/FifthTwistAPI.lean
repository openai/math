module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthTwistDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Twisted shift API: closure properties and cap characterization

See `Defs` for the arc tests and their role.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section
open scoped FastAdditive

section
namespace Scale

variable {K : Scale}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  {Y : Type} [AddCommGroup Y] [Module ℝ Y]

section Mode

/-- The normed-space structures automatically agree; cache the instance for elaboration. -/
@[local instance high]
theorem twistTower : IsScalarTower ℝ ℂ E := /-impl-/ Real.isScalarTower

variable {φ ψ : ℋ (ℝ → ℝ)} {f g : ℋ (ℝ → E)}

@[simp] theorem mode_zero :
    K.Mode 0 f ↔ K.Plot .arc f := /-impl-/ by
  simp only [Mode, Pi.zero_apply, neg_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_smul]

theorem Mode.congr (h : K.Mode φ f)
    (he : ∀ t : ℋ ℝ, K.Bd 0 t → Ev (f t = g t)) : K.Mode φ g := /-impl-/ by
  refine Plot.congr h (fun t ht => ?_)
  evt [he t ht] with h
  rw [h]

theorem Mode.of_approx
    (h : ∀ b : ℝ, ∃ f : ℋ (ℝ → E), K.Mode φ f ∧
      ∀ t : ℋ ℝ, K.Bd 0 t → K.Bd b (f t - g t)) :
    K.Mode φ g := /-impl-/ by
  apply Plot.of_approx
  intro b
  obtain ⟨f, hf, hg⟩ := h b
  refine ⟨_, hf, fun t ht => (hg t ht).mono_left ?_⟩
  evt []
  rw [← smul_sub, norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_sub_rev]

theorem Mode.near (h : K.Mode φ f)
    (he : ∀ t : ℋ ℝ, K.Bd 0 t → K.Negl (f t - g t)) : K.Mode φ g := /-impl-/
  Mode.of_approx fun b => ⟨_, h, fun t ht => he t ht b⟩

theorem Mode.congr_phase (h : K.Mode φ f)
    (he : ∀ t : ℋ ℝ, K.Bd 0 t → Ev (φ t = ψ t)) : K.Mode ψ f := /-impl-/ by
  refine Plot.congr h (fun t ht => ?_)
  evt [he t ht] with h
  rw [h]

theorem mode_phase (he : Ev (φ = ψ)) : K.Mode φ f ↔ K.Mode ψ f := /-impl-/
  ⟨fun h => h.congr_phase fun _ _ => he.mono (congrFun · _),
    fun h => h.congr_phase fun _ _ => he.mono fun h => congrFun h.symm _⟩

theorem Mode.shift (h : K.Mode φ f)
    (he : K.Plot .arc
      (fun t => Complex.exp (Complex.I * ((φ t - ψ t : ℝ) : ℂ)))) :
    K.Mode ψ f := /-impl-/ by
  refine (he.smul h).congr (fun t _ => ?_)
  evt []
  rw [smul_smul, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  rw [show φ t - ψ t + -φ t = -ψ t by abel]

theorem Mode.shift_freq {u w : ℋ ℝ}
    (h : K.Mode (fun t => t * u) f) (hw : K.Fine 0 (u - w)) :
    K.Mode (fun t => t * w) f := /-impl-/ by
  refine h.shift ((plot_phase_linear hw).congr fun _ _ => ?_)
  evt []
  rw [← mul_sub, mul_comm _ Complex.I, mul_comm (_ - _)]

theorem Mode.zero : K.Mode φ (0 : ℋ (ℝ → E)) := /-impl-/ by
  simp only [Mode, Pi.zero_apply, smul_zero]
  exact Plot.zero

theorem Mode.of_negl (h : ∀ t : ℋ ℝ, K.Bd 0 t → K.Negl (g t)) : K.Mode φ g := /-impl-/
  Mode.zero.near fun t ht => (h t ht).neg.congr (Ev.all (zero_sub _).symm)

theorem Mode.add (h : K.Mode φ f) (g' : K.Mode φ g) : K.Mode φ (f + g) := /-impl-/ by
  refine (Plot.add h g').congr (fun t _ => ?_)
  evt []
  rw [Pi.add_apply, smul_add]

theorem Mode.smul {a : ℋ (ℝ → ℂ)} (h : K.Mode φ f) (ha : K.Mode ψ a) :
    K.Mode (ψ + φ) (fun t => a t • f t) := /-impl-/ by
  refine (Plot.smul ha h).congr (fun t _ => ?_)
  evt []
  rw [smul_eq_mul, smul_smul, mul_right_comm, ← Complex.exp_add, ← mul_add,
    ← Complex.ofReal_add, ← neg_add, Pi.add_apply, smul_smul]

theorem Mode.cscale {a : ℋ (ℝ → ℂ)} (h : K.Mode φ g) (ha : K.Plot .arc a) :
    K.Mode φ (fun t => a t • g t) := /-impl-/
  Plot.congr (Plot.smul ha h) fun _ _ => Ev.all (smul_comm ..)

theorem Mode.scale {a : ℋ (ℝ → ℝ)} (h : K.Mode φ g) (ha : K.Plot .arc a) :
    K.Mode φ (fun t => a t • g t) := /-impl-/
  Plot.congr (Plot.smul ha h) fun _ _ => Ev.all (smul_comm ..)

theorem Mode.star [StarAddMonoid E] [StarModule ℂ E] [StarModule ℝ E] [NormedStarGroup E]
    (h : K.Mode φ f) :
    K.Mode (-φ) (fun t => star (f t)) := /-impl-/ by
  refine (Plot.star h).congr (fun t _ => ?_)
  evt []
  rw [star_smul, Pi.neg_apply, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, neg_neg, Complex.ofReal_neg, neg_mul_neg]

/-- Two frequencies for the same nonzero path agree up to positive cost. -/
theorem Mode.rigid {a b : ℋ ℝ} (ha : K.Mode (fun t => t * a) f)
    (hb : K.Mode (fun t => t * b) f) (h0 : ¬ K.Negl (f 0)) :
    K.Fine 0 (a - b) := /-impl-/ by
  intro h
  rw [neg_zero] at h
  apply h0
  have hh := Plot.osc ha (Plot.congr hb (fun t _ => by
    evt []
    rw [smul_smul, ← Complex.exp_add, mul_comm (_ : ℂ) Complex.I, ← mul_add,
      ← Complex.ofReal_add, show (a-b)*t + -(t*a) = -(t*b) by ring])) h
    (t := 0) Bd.zero
  simpa only [zero_mul, neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] using hh

theorem Mode.rigid_plain {a : ℋ ℝ} (ha : K.Mode (fun t => t * a) f)
    (hb : K.Plot .arc f) (h0 : ¬ K.Negl (f 0)) : K.Fine 0 a := /-impl-/ by
  have hb' : K.Mode (fun t => t * (0 : ℝ)) f := by
    simp only [mul_zero]
    exact mode_zero.mpr hb
  simpa only [sub_zero] using ha.rigid hb' h0

end Mode

section Twists

variable {v v' : ℋ Y} {ω ω' : ℋ (Y → ℝ)}
  {f g : ℋ (ℝ → Y → E)}

theorem twists_plain :
    K.Twists v 0 f ↔ ∀ y : ℋ Y, K.Plot .arc (fun t => f t (y + t • v)) := /-impl-/ by
  simp only [Twists, Pi.zero_apply, mul_zero]
  exact forall_congr' (fun _ => mode_zero)

@[simp] theorem twists_zero_zero :
    K.Twists 0 0 f ↔ K.Plots .arc f := /-impl-/ by
  simp only [twists_plain, smul_zero, add_zero, Plots]

theorem Twists.congr (h : K.Twists v ω f)
    (he : ∀ t : ℋ ℝ, K.Bd 0 t → Ev (f t = g t)) : K.Twists v ω g := /-impl-/ by
  intro y
  refine (h y).congr (fun t ht => ?_)
  evt [he t ht] with h
  rw [h]

theorem Twists.near (h : K.Twists v ω f)
    (he : ∀ t : ℋ ℝ, K.Bd 0 t → K.Similar (f t) (g t)) : K.Twists v ω g := /-impl-/
  fun y => (h y).near (fun t ht => he t ht _)

theorem Twists.vel (h : K.Twists v ω f) (he : Ev (v = v')) : K.Twists v' ω f := /-impl-/ by
  intro y
  refine (h y).congr (fun t _ => ?_)
  evt [he]
  rw [he]

theorem Twists.freq (h : K.Twists v ω f) (he : Ev (ω = ω')) : K.Twists v ω' f := /-impl-/ by
  intro y
  refine (h y).congr_phase (fun t _ => ?_)
  evt [he]
  rw [he]

theorem Twists.zero : K.Twists v ω (0 : ℋ (ℝ → Y → E)) := /-impl-/
  fun _ => Mode.zero

theorem Twists.add (h : K.Twists v ω f) (hg : K.Twists v ω g) : K.Twists v ω (f + g) := /-impl-/
  fun y => (h y).add (hg y)

theorem Twists.smul_complex (h : K.Twists v ω f) {a : ℋ ℂ} (ha : K.Modt a) :
    K.Twists v ω (a • f) := /-impl-/
  fun y => (h y).cscale (.const ha)

theorem Twists.smul (h : K.Twists v ω f) {a : ℋ ℝ} (ha : K.Modt a) :
    K.Twists v ω (a • f) := /-impl-/
  fun y => (h y).scale (.const ha)

/-- Twist at frequency ω implies twist at ω' close wherever the profile can matter. -/
theorem Twists.shift (h : K.Twists v ω f)
    (he : ∀ (y : ℋ Y) (t : ℋ ℝ), K.Bd 0 t → ¬ K.Negl (f t (y + t • v)) →
      K.Fine 0 (ω y - ω' y)) :
    K.Twists v ω' f := /-impl-/ by
  intro y
  by_cases hh : K.Fine 0 (ω y - ω' y)
  · exact (h y).shift_freq hh
  apply Mode.of_negl
  intro t ht
  by_contra hn
  exact hh (he y t ht hn)

theorem Twists.star [StarAddMonoid E] [StarModule ℂ E] [StarModule ℝ E] [NormedStarGroup E]
    (h : K.Twists v ω f) :
    K.Twists v (-ω) (fun t => star (f t)) := /-impl-/ by
  intro y
  refine (h y).star.congr_phase (fun t _ => ?_)
  evt []
  rw [Pi.neg_apply, Pi.neg_apply, mul_neg]

end Twists

section Tr

open Fifth

variable {v v' : ℋ (X 3)} {ω ω' : ℋ (X 3 → ℝ)}
  {f g : ℋ (ℝ → HTrace)}

@[simp] theorem trTwists_zero_zero :
    K.TrTwists 0 0 f ↔ K.TrPlots .arc f := /-impl-/ by
  simp only [TrTwists, Pi.zero_apply, mul_zero]
  exact forall_congr' (fun _ => twists_zero_zero)

theorem TrTwists.congr (h : K.TrTwists v ω f)
    (he : ∀ t : ℋ ℝ, K.Bd 0 t → Ev (f t = g t)) : K.TrTwists v ω g := /-impl-/ by
  intro n
  refine (h n).congr (fun t ht => ?_)
  evt [he t ht] with h
  rw [h]

theorem TrTwists.near (h : K.TrTwists v ω f)
    (he : ∀ t : ℋ ℝ, K.Bd 0 t → K.TrSimilar (f t) (g t)) : K.TrTwists v ω g := /-impl-/
  fun n => (h n).near (fun t ht => he t ht n)

theorem TrTwists.vel (h : K.TrTwists v ω f) (he : Ev (v = v')) : K.TrTwists v' ω f := /-impl-/
  fun n => (h n).vel he

theorem TrTwists.freq (h : K.TrTwists v ω f) (he : Ev (ω = ω')) : K.TrTwists v ω' f := /-impl-/ by
  intro n
  apply (h n).freq
  evt [he]
  rw [he]

theorem TrTwists.zero : K.TrTwists v ω (0 : ℋ (ℝ → HTrace)) := /-impl-/
  fun _ => Twists.zero

theorem TrTwists.add (h : K.TrTwists v ω f) (hg : K.TrTwists v ω g) :
    K.TrTwists v ω (f + g) := /-impl-/
  fun n => (h n).add (hg n)

theorem TrTwists.smul_complex (h : K.TrTwists v ω f) {a : ℋ ℂ} (ha : K.Modt a) :
    K.TrTwists v ω (a • f) := /-impl-/
  fun n => (h n).smul_complex ha

theorem TrTwists.smul (h : K.TrTwists v ω f) {a : ℋ ℝ} (ha : K.Modt a) :
    K.TrTwists v ω (a • f) := /-impl-/
  fun n => (h n).smul ha

end Tr

section Stable

variable {V : Type} [NormedAddCommGroup V] {ω ω' : ℋ (V → ℝ)}

theorem StableFreq.const {a : ℋ ℝ} (ha : K.Modt a) :
    K.StableFreq (fun _ : V => a) := /-impl-/ by
  refine ⟨fun _ _ => ha, fun _ _ _ _ => ?_⟩
  simp only [sub_self]
  exact Fine.zero

theorem StableFreq.zero :
    K.StableFreq (0 : ℋ (V → ℝ)) := /-impl-/
  const ⟨0, Bd.zero⟩

theorem StableFreq.neg (h : K.StableFreq ω) : K.StableFreq (-ω) := /-impl-/ by
  refine ⟨fun _ hx => (h.modt _ hx).neg, fun _ _ hx hy => ?_⟩
  simpa only [Pi.neg_apply, ← neg_sub'] using (h.fine _ _ hx hy).neg

theorem StableFreq.add (h : K.StableFreq ω) (h' : K.StableFreq ω') :
    K.StableFreq (ω + ω') := /-impl-/ by
  refine ⟨fun _ hx => (h.modt _ hx).add (h'.modt _ hx), fun _ _ hx hy => ?_⟩
  refine ((h.fine _ _ hx hy).add (h'.fine _ _ hx hy)).congr ?_
  evt []
  rw [Pi.add_apply, Pi.add_apply]
  abel

theorem StableFreq.smul (h : K.StableFreq ω) {a : ℋ ℝ} (ha : K.Bd 0 a) :
    K.StableFreq (a • ω) := /-impl-/ by
  refine ⟨fun _ hx => ha.modt.mul (h.modt _ hx), fun _ _ hx hy => ?_⟩
  simpa only [sub_zero, Pi.smul_apply, ← smul_sub] using ha.smul_fine (h.fine _ _ hx hy)

theorem StableFreq.dot {n : ℕ} {a : ℋ (X n)} (ha : K.Bd 0.25 a) :
    K.StableFreq (fun x => dotProduct a x) := /-impl-/ by
  refine ⟨fun _ hx => (ha.dot hx).modt, fun _ _ _ hy => ?_⟩
  obtain ⟨e, he, he'⟩ := hy.exists_bd
  simp only [← dotProduct_sub]
  exact (ha.dot he').fine (by linarith only [he])

end Stable

/-! ## Cap as shift criterion -/

section

variable {c d : ℝ} {v : ℋ (X 3)}

theorem Rapid.twists {f : ℋ (X 3 → E)} (h : K.Rapid d c f) (hd : 0 ≤ d)
    (hv : K.Fine d v) :
    K.Twists v 0 (fun _ => f) := /-impl-/ by
  refine twists_plain.mpr fun y => plot_shift_band_all h.band y ?_
  rwa [max_eq_left hd]

theorem twists_of_rapid {f : ℋ (ℝ → X 3 → E)}
    (h : ∀ t : ℋ ℝ, K.Bd 0 t → K.Rapid d c (f t)) (hp : K.Plots .arc f)
    (hd : 0 ≤ d) (hv : K.Fine d v) :
    K.Twists v 0 f := /-impl-/ by
  refine twists_plain.mpr fun y =>
    plot_eval (x := y)
      (fun t ht y' _ => band_all_iff_sym.mp (h t ht).band y')
      (fun y' _ => hp y') ?_ ?_
  · simp only [add_sub_cancel_left]
    exact (plot_id ..).smul (.const hv.bd.modt)
  · intro t ht
    change K.Bd 0 t at ht
    simpa only [add_sub_cancel_left, max_eq_left hd, sub_zero] using ht.smul_fine hv

/-- Improve cap on an already rapid profile. -/
theorem Rapid.of_twists {d' : ℝ} {f : ℋ (X 3 → E)}
    (h : K.Rapid d' c f) (hd : 0 ≤ d)
    (ht : ∀ v : ℋ (X 3), K.Fine d v → K.Twists v 0 (fun _ => f)) :
    K.Rapid d c f := /-impl-/ by
  refine h.renew_band (band_all_of_plot h.band h.pays (fun y v hv => ?_))
  rw [max_eq_left hd] at hv
  exact twists_plain.mp (ht v hv) y

end

end Scale
end

namespace Ep

open Fifth
variable [Epoch] {c d : ℝ} {v : ℋ (X 3)}

theorem Safe.trTwists {f : ℋ HTrace} (h : Safe d c f) (hd : 0 ≤ d)
    (hv : K.Fine d v) :
    K.TrTwists v 0 (fun _ => f) := /-impl-/ by
  intro n
  simp only [Pi.zero_apply, mul_zero]
  exact (h.rapid n).twists hd hv

theorem trTwists_of_safe {f : ℋ (ℝ → HTrace)}
    (h : ∀ t : ℋ ℝ, K.Bd 0 t → Safe d c (f t)) (hp : K.TrPlots .arc f)
    (hd : 0 ≤ d) (hv : K.Fine d v) :
    K.TrTwists v 0 f := /-impl-/ by
  intro n
  simp only [Pi.zero_apply, mul_zero]
  exact Scale.twists_of_rapid (fun t ht => (h t ht).rapid n) (hp n) hd hv

theorem Safe.of_trTwists {d' : ℝ} {f : ℋ HTrace}
    (h : Safe d' c f) (hd : 0 ≤ d)
    (ht : ∀ v : ℋ (X 3), K.Fine d v → K.TrTwists v 0 (fun _ => f)) :
    Safe d c f := /-impl-/ by
  refine ⟨fun n => (h.rapid n).of_twists hd (fun v hv => ?_), h.tight⟩
  exact (ht v hv n).freq (by evt []; ext; simp)

end Ep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
