module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.AxialAlgebra
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
import OAI.Analysis.AsymptoticField.Piola


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ClockAgreement

open Analysis.AsymptoticField Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]

/-- Long interval `U` starting (up to collars) at `a`; short (primed)
version. Common suffix `S`. Valuation allowances: vertical-to-horizontal
ratio `tilt`; curl increment size `fee`. -/
structure Comparison where
  U : Set 𝓡
  a : 𝓡
  U' : Set 𝓡
  a' : 𝓡
  S : Set 𝓡
  tilt : ℝ
  fee : ℝ

structure Comparison.OK (c : Comparison) : Prop where
  ord : c.U.OrdConnected
  ord' : c.U'.OrdConnected
  unique : UniqueDiffOn 𝓡 c.U
  unique' : UniqueDiffOn 𝓡 c.U'
  mem : c.a ∈ c.U
  mem' : c.a' ∈ c.U'
  sub : c.S ⊆ c.U
  sub' : c.S ⊆ c.U'
  fee_pos : 0 < c.fee

structure AngleOK (c : Comparison) (k : AsymptoticVector3) : Prop where
  nonzero : k ≠ 0
  slope : ‖k 2‖ ≤ c.tilt * ‖hor k‖

structure Licensed (c : Comparison) (k g : AsymptoticVector3) : Prop extends AngleOK c k where
  planar : (k ⨯₃ g) 2 = 0
  size : ‖k ⨯₃ g‖ ≤ c.fee

/-- Stroke.Tangent, phrased with static curl instead of a rate. -/
structure Turn (U : Set 𝓡) (a : 𝓡) (b : AsymptoticVector3) (F : 𝓡 → AsymptoticMatrix3)
    (k g : AsymptoticVector3) (v : 𝓡 → AsymptoticVector3) : Prop where
  reg : RegularOn v U
  tan : ∀ t ∈ U, k ⬝ᵥ v t = 0
  test : ∀ t ∈ U, ∀ u : AsymptoticVector3, k ⬝ᵥ u = 0 →
    u ⬝ᵥ (((F t)ᵀ * F t) *ᵥ v t + b ⨯₃ intervalIntegral a t v) = u ⬝ᵥ g

structure HasSpin (U : Set 𝓡) (b : AsymptoticVector3) (F ν : 𝓡 → AsymptoticMatrix3) : Prop where
  eq : ∀ t ∈ U, ∀ v, DifferentialLayer.beta (F t, ν t) *ᵥ v = b ⨯₃ v

theorem HasSpin.flat {U : Set 𝓡} {b : AsymptoticVector3}
    {F ν : 𝓡 → AsymptoticMatrix3} {k : AsymptoticVector3}
    (spin : HasSpin U b F ν) (hk : k ≠ 0) (hb : k ⬝ᵥ b = 0) :
    Stroke.Flat ⟨F, k, 0⟩ U ν := by
  intro t ht u w hu hw
  rw [Stroke.B, spin.eq t ht]
  exact triple_tangent _ _ _ _ hk hu hb hw

theorem HasSpin.child {U : Set 𝓡} {b : AsymptoticVector3} {s : Stroke} {ν : 𝓡 → AsymptoticMatrix3}
    {a : 𝓡} {g : AsymptoticVector3}
    (spin : HasSpin U b s.F ν) (tan : s.Tangent U a ν (fun _ => g) s.n) :
    HasSpin U (b + s.k ⨯₃ g) (s.child a) (s.rate a ν) :=
  ⟨fun t ht v => by
    rw [tan.beta_child ht, add_mulVec, Stroke.wedge_mulVec, LinearMap.map_add₂, ← spin.eq t ht]
    rfl⟩

theorem turn_iff {U : Set 𝓡} {a : 𝓡} {b k g : AsymptoticVector3}
    {F ν : 𝓡 → AsymptoticMatrix3} {v dummy : 𝓡 → AsymptoticVector3} (h : HasSpin U b F ν) :
    Turn U a b F k g v ↔ Stroke.Tangent ⟨F, k, dummy⟩ U a ν (fun _ => g) v := by
  constructor
  · exact fun t => ⟨t.reg, t.tan, fun s hs u hu => by
      rw [Stroke.B]
      change _ ⬝ᵥ (_ + DifferentialLayer.beta (F s, ν s) *ᵥ _) = _
      rw [h.eq s hs]; exact t.test s hs u hu⟩
  · exact fun t => ⟨t.reg, t.tan, fun s hs u hu => by
      rw [← h.eq s hs]; exact t.test s hs u hu⟩

/-- Representative of the parent two-form on tangent pairs. -/
def TurnRep (B : AsymptoticMatrix3) (b k : AsymptoticVector3) : Prop :=
  ∀ u v : AsymptoticVector3, k ⬝ᵥ u = 0 → k ⬝ᵥ v = 0 → u ⬝ᵥ B *ᵥ v = u ⬝ᵥ (b ⨯₃ v)

namespace TurnRep

open Stroke

variable {s : Stroke} {g : AsymptoticVector3}
variable {B : AsymptoticMatrix3} {b k : AsymptoticVector3} {U : Set 𝓡} {a : 𝓡}

/-- Tangential equation in normal form: we can use any representative. -/
lemma turn (h : TurnRep B b s.k) (hs : s.Good U) (ha : a ∈ U)
    {n : 𝓡 → AsymptoticVector3} (hn : RegularOn n U) :
    Turn U a b s.F s.k g n ↔ ∀ t ∈ U, n t = s.L t *ᵥ (g - B *ᵥ intervalIntegral a t n) := by
  rw [← Stroke.test_iff (r := fun _ => g) (small := fun _ => B) hs.ord ha hs.det hn
    (fun _ _ => h)]
  exact ⟨fun v => ⟨v.tan, v.test⟩, fun v => ⟨hn, v.1, v.2⟩⟩

lemma coupling (h : TurnRep B b k) {A : AsymptoticMatrix3}
    (ha : ∀ v : AsymptoticVector3, A *ᵥ v = b ⨯₃ v) :
    projector k * B * projector k = projector k * A * projector k := by
  have ep : (projector k)ᵀ = projector k := by simp [projector]
  have d (v w : AsymptoticVector3) : v ⬝ᵥ projector k *ᵥ w = (projector k *ᵥ v) ⬝ᵥ w := by
    conv_lhs => rw [← ep, dotProduct_transpose_mulVec, dotProduct_comm]
  refine ext_iff_mulVec.mpr fun _ => dot_ext fun _ => ?_
  simp only [← mulVec_mulVec]
  rw [d, h _ _ (projector_tan ..) (projector_tan ..), d, ha]

end TurnRep

structure PathOK (U : Set 𝓡) (F : 𝓡 → AsymptoticMatrix3) : Prop where
  reg : RegularOn F U
  det : ∀ t ∈ U, (F t).det = 1

structure Valid (c : Comparison) (F F' : 𝓡 → AsymptoticMatrix3) : Prop where
  ok : c.OK
  long : PathOK c.U F
  short : PathOK c.U' F'
  eq : EqOn F F' c.S

abbrev Invariant := ℕ → AsymptoticVector3 → (𝓡 → AsymptoticMatrix3) → (𝓡 → AsymptoticMatrix3) → Prop

/-- Post-fixed-point condition. This will make it easy to give the
invariant witnessing agreement: we prove one-step validity and
preservation by every allowed step. -/
structure Law (c : Comparison) (I : Invariant) : Prop where
  valid {n b F F'} : I n b F F' → Valid c F F'
  step {n b F F' k g v v'} :
    I (n + 1) b F F' →
    Licensed c k g →
    Turn c.U c.a b F k g v →
    Turn c.U' c.a' b F' k g v' →
    (∀ w, Turn c.U' c.a' b F' k g w → EqOn w v' c.U') →
    EqOn v v' c.S ∧ (∀ t ∈ c.S, intervalIntegral c.a t v = intervalIntegral c.a' t v') ∧
      I n (b + k ⨯₃ g)
        (Stroke.child ⟨F, k, v⟩ c.a) (Stroke.child ⟨F', k, v'⟩ c.a')

/-- They agree on the suffix, and continue to agree through
the next `n` shared strokes (within the price limits, and as
long as the rate is uniquely determined on the short path). -/
def Agreement (c : Comparison) (n : ℕ) (b : AsymptoticVector3)
    (F F' : 𝓡 → AsymptoticMatrix3) : Prop :=
  ∃ I, Law c I ∧ I n b F F'

namespace Agreement

variable {c : Comparison} {n : ℕ} {b k g : AsymptoticVector3} {F F' : 𝓡 → AsymptoticMatrix3}

theorem valid (h : Agreement c n b F F') : Valid c F F' :=
  let ⟨_, l, i⟩ := h
  l.valid i

theorem eq (h : Agreement c n b F F') : EqOn F F' c.S := h.valid.eq

/-- Main step: any licensed stroke, assuming uniqueness for that turn
on the short path, identifies the rates and their primitives on the
suffix, and gives agreement for the next pair. -/
theorem step {v v' : 𝓡 → AsymptoticVector3} (h : Agreement c (n + 1) b F F')
    (ok : Licensed c k g)
    (t : Turn c.U c.a b F k g v) (t' : Turn c.U' c.a' b F' k g v')
    (uniq : ∀ w, Turn c.U' c.a' b F' k g w → EqOn w v' c.U') :
    EqOn v v' c.S ∧ (∀ s ∈ c.S, intervalIntegral c.a s v = intervalIntegral c.a' s v') ∧
      Agreement c n (b + k ⨯₃ g)
        (Stroke.child ⟨F, k, v⟩ c.a) (Stroke.child ⟨F', k, v'⟩ c.a') :=
  let ⟨I, l, i⟩ := h
  let ⟨e, u, w⟩ := l.step i ok t t' uniq
  ⟨e, u, I, l, w⟩

/-- Same for the Darboux stroke API (`ν` and `ν'` need not be time
derivatives). -/
theorem tangent {s s' : Stroke} {ν ν' : 𝓡 → AsymptoticMatrix3}
    (h : Agreement c (n + 1) b s.F s'.F)
    (hk : s.k = s'.k) (ok : Licensed c s.k g)
    (j : HasSpin c.U b s.F ν) (j' : HasSpin c.U' b s'.F ν')
    (t : s.Tangent c.U c.a ν (fun _ => g) s.n)
    (t' : s'.Tangent c.U' c.a' ν' (fun _ => g) s'.n)
    (uniq : ∀ w, s'.Tangent c.U' c.a' ν' (fun _ => g) w → EqOn w s'.n c.U') :
    EqOn s.n s'.n c.S ∧ EqOn (s.l c.a) (s'.l c.a') c.S ∧
      Agreement c n (b + s.k ⨯₃ g) (s.child c.a) (s'.child c.a') := by
  rcases s with ⟨F, k, v⟩
  rcases s' with ⟨F', k', v'⟩
  change k = k' at hk
  subst k'
  obtain ⟨e, u, h⟩ := h.step ok ((turn_iff j).mpr t) ((turn_iff j').mpr t')
    fun w sw => uniq w ((turn_iff j').mp sw)
  exact ⟨e, fun _ ht => u _ ht, h⟩

end Agreement

/-! ## Instantaneous case (`k ⬝ᵥ b = 0`) -/

section

variable {U : Set 𝓡} {a : 𝓡} {F : 𝓡 → AsymptoticMatrix3}
variable {b k : AsymptoticVector3}

theorem PathOK.good (p : PathOK U F) (ord : U.OrdConnected)
    (unique : UniqueDiffOn 𝓡 U) (k g) :
    (Stroke.flash F k g).Good U :=
  Stroke.good_flash unique ord p.reg p.det ..

theorem PathOK.flash (p : PathOK U F) (ord : U.OrdConnected)
    (unique : UniqueDiffOn 𝓡 U) (ha : a ∈ U)
    (hk : k ≠ 0) (hb : k ⬝ᵥ b = 0) (g : AsymptoticVector3) :
    Turn U a b F k g (Stroke.flash F k g).n ∧
    ∀ w, Turn U a b F k g w → EqOn w (Stroke.flash F k g).n U := by
  let s := Stroke.flash F k g
  have hs : s.Good U := p.good ord unique k g
  -- Since b is tangent, zero represents the curl.
  have hz : TurnRep 0 b k := fun _ _ hu hw => by
    rw [triple_tangent _ _ _ _ hk hu hb hw, zero_mulVec, dotProduct_zero]
  have sol {w} (hw : RegularOn w U) : Turn U a b s.F s.k g w ↔ EqOn w s.n U := by
    rw [hz.turn hs ha hw]
    simp only [zero_mulVec, sub_zero]
    exact ⟨fun h _ ht => h _ ht, fun h _ ht => h ht⟩
  exact ⟨(sol hs.nreg).mpr (eqOn_refl ..), fun _ h => (sol h.reg).mp h⟩

end

namespace Agreement

variable {c : Comparison} {n : ℕ} {b k g : AsymptoticVector3} {F F' : 𝓡 → AsymptoticMatrix3}

/-- Instantaneous case of the match. -/
theorem flash (h : Agreement c (n + 1) b F F')
    (ok : Licensed c k g) (hb : k ⬝ᵥ b = 0) :
    let s := Stroke.flash F k g
    let s' := Stroke.flash F' k g
    EqOn s.n s'.n c.S ∧ EqOn (s.l c.a) (s'.l c.a') c.S ∧
      Agreement c n (b + k ⨯₃ g) (s.child c.a) (s'.child c.a') := by
  have v := h.valid
  have t := v.long.flash v.ok.ord v.ok.unique v.ok.mem ok.nonzero hb g
  have t' := v.short.flash v.ok.ord' v.ok.unique' v.ok.mem' ok.nonzero hb g
  obtain ⟨e, u, h⟩ := h.step ok t.1 t'.1 t'.2
  exact ⟨e, fun _ ht => u _ ht, h⟩

open PlaneKinematics

theorem clock_of_axis (h : Agreement c (n + 1) b F F')
    (ok : Licensed c k g) (hb : k ⬝ᵥ b = 0)
    {R : GramTriple} (ax : Stroke.Axis R k g) (nz : g ⬝ᵥ R.x ≠ 0) :
    EqOn (Shape.clock (fun t => (R.push (F t)).shape) c.a)
      (Shape.clock (fun t => (R.push (F' t)).shape) c.a') c.S := by
  have v := h.valid
  have p := v.long.good v.ok.ord v.ok.unique k g
  have p' := v.short.good v.ok.ord' v.ok.unique' k g
  intro t ht
  apply mul_left_cancel₀ nz
  exact (ax.coeff_l p (Stroke.flash_flash _ _ _ _) v.ok.mem (v.ok.sub ht)).symm.trans
    ((congrArg (R.kx ⬝ᵥ ·) ((h.flash ok hb).2.1 ht)).trans
      (ax.coeff_l p' (Stroke.flash_flash _ _ _ _) v.ok.mem' (v.ok.sub' ht)))

/-- Integrated clock agreement, by testing one auxiliary stroke. -/
theorem clock (h : Agreement c (n + 1) b F F')
    {R : GramTriple} (hr : R.Valid) (hd : R.d 2 = 0)
    (ok : AngleOK c R.ky) (hb : R.ky ⬝ᵥ b = 0) :
    EqOn (Shape.clock (fun t => (R.push (F t)).shape) c.a)
      (Shape.clock (fun t => (R.push (F' t)).shape) c.a') c.S := by
  have e : 0 < max ‖R.ky ⨯₃ R.kx‖ 1 := lt_max_of_lt_right zero_lt_one
  obtain ⟨w, wn, wc⟩ := NormedField.exists_norm_lt 𝓡 (div_pos h.valid.ok.fee_pos e)
  have ax : Stroke.Axis R R.ky (w • R.kx) :=
    ⟨hr, ok.nonzero, R.ky_x, R.ky_d, by rw [smul_dotProduct, R.kx_d, smul_zero]⟩
  apply h.clock_of_axis _ hb ax
  · rwa [smul_dotProduct, hr.kx_x, smul_eq_mul, mul_one, ← norm_pos_iff]
  refine ⟨ok, by rw [ax.cross, Pi.smul_apply, hd, smul_zero], ?_⟩
  rw [map_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) wn.le).trans ((lt_div_iff₀ e).mp wc).le

/-! ## Closure under shortening the window of tests and under congruence -/

theorem mono (h : Agreement c n b F F') {m : ℕ} (e : m ≤ n) :
    Agreement c m b F F' := by
  rcases h with ⟨I, l, i⟩
  refine ⟨(fun k b F F' => ∃ n ≥ k, I n b F F'), ⟨?_, ?_⟩, _, e, i⟩
  · rintro _ _ _ _ ⟨_, _, x⟩
    exact l.valid x
  · rintro _ _ _ _ _ _ _ _ ⟨_|k, hk, x⟩
    · exact absurd hk (Nat.not_succ_le_zero _)
    intro ok t t' u
    obtain ⟨v, w, r⟩ := l.step x ok t t' u
    exact ⟨v, w, k, Nat.le_of_succ_le_succ hk, r⟩

end Agreement

section

variable {U : Set 𝓡} {a : 𝓡} {F J : 𝓡 → AsymptoticMatrix3}
variable {b k g : AsymptoticVector3} {v : 𝓡 → AsymptoticVector3}

theorem Turn.congr (h : Turn U a b F k g v) (e : EqOn F J U) :
    Turn U a b J k g v :=
  ⟨h.reg, h.tan, fun t ht => by rw [← e ht]; exact h.test t ht⟩

theorem PathOK.congr (h : PathOK U F) (e : EqOn F J U) : PathOK U J :=
  ⟨h.reg.congr e.symm, fun t ht => by rw [← e ht]; exact h.det t ht⟩

theorem Agreement.congr {c : Comparison} {n : ℕ} {F' J' : 𝓡 → AsymptoticMatrix3}
    (h : Agreement c n b F F') (e : EqOn F J c.U) (e' : EqOn F' J' c.U') :
    Agreement c n b J J' := by
  rcases h with ⟨I, l, i⟩
  refine ⟨(fun n b J J' => ∃ F F', EqOn F J c.U ∧ EqOn F' J' c.U' ∧ I n b F F'),
    ⟨?_, ?_⟩, _, _, e, e', i⟩
  · rintro _ _ _ _ ⟨_, _, f, f', x⟩
    have q := l.valid x
    exact ⟨q.ok, q.long.congr f, q.short.congr f',
      (f.symm.mono q.ok.sub).trans (q.eq.trans (f'.mono q.ok.sub'))⟩
  · rintro _ _ _ _ _ _ _ _ ⟨_, _, f, f', x⟩ ok t t' u
    obtain ⟨w, y, z⟩ := l.step x ok (t.congr f.symm) (t'.congr f'.symm)
      fun w hw => u w (hw.congr f')
    exact ⟨w, y, _, _, fun _ ht => congrArg (· * _) (f ht),
      fun _ ht => congrArg (· * _) (f' ht), z⟩

end
end PressureFeedback.ClockAgreement

end

end OAI.MathematicalPhysics.NavierStokes
