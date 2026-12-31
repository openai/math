module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Channels
import OAI.NumberTheory.Langlands.Reel.Tint

/-!
# Calibrated circuit table

The leg data and scalar wires used by the square energy arguments.
In this file we do not need any analytic calibration arguments; we
are simply closing primitives under circuit operations.

Recall the direction: wires go from d to c by applying the rep at
the word reading (inverse label). The complex operation is the rep
on the inverse of the leg position.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Tunes

open Matrix Filter
open scoped Topology

variable {K I : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {D : Hub}
  {P : Pattern C D} {U : UFrame I} {k : I → ℕ}
  {pick : ∀ i, ℂ → D.W (k i)} {L : LegList C k}
  {F : P.Channels U k}
  (h : Tunes P U k pick L F)

include h

private theorem one_lt {s t} (a) (lt : s < t) :
    F (P.stamp a s) (P.stamp a t) 1 1 := by
  exact F.congr (h.base.fixed a lt 1)
    (.of_forall fun i => by rw [map_one, one_smul]; rfl) (by rw [map_one, one_smul])

theorem level (a) (s t) : F (P.stamp a s) (P.stamp a t) 1 1 := by
  rcases lt_trichotomy s t with hst|rfl|hts
  · exact h.one_lt a hst
  · exact F.id _
  · refine F.inv (h.one_lt a hts) (.of_forall fun _ => ⟨?_,?_⟩) ?_ ?_
    all_goals exact one_mul _

theorem relevel {a b s t A M} (hw : F (P.stamp a s) (P.stamp b t) A M)
    (s' t') : F (P.stamp a s') (P.stamp b t') A M := by
  refine F.congr (F.mul (h.level b t t') (F.mul hw (h.level a s' s)))
    (.of_forall fun _ => ?_) ?_
  · simp only [Pi.one_apply, Matrix.one_mul, Matrix.mul_one]
  · rw [Matrix.one_mul, Matrix.mul_one]

theorem fixed (a) (s t) (b : D.R) :
    F (P.stamp a s) (P.stamp a t)
      (fun i => D.red (k i) b • 1) (D.active b • 1) :=
  h.relevel (h.base.fixed a (show (0:Fin 20) < 1 by decide) b) s t

theorem cleared (a) (s t) (b : D.R) {u : I → ℂ} {z} (hu : Tendsto u U.f (𝓝 z)) :
    F (P.stamp a s) (P.stamp a t)
      (fun i => (D.red (k i) b * pick i (u i)) • 1) ((D.active b * z) • 1) :=
  h.relevel (h.base.clear a (show (0:Fin 20) < 1 by decide) b hu) s t

theorem rounded (a) (s t) {u : I → ℂ} {z} (hu : Tendsto u U.f (𝓝 z)) :
    F (P.stamp a s) (P.stamp a t)
      (fun i => pick i (u i) • 1) (z • 1) :=
  h.relevel (h.base.round a (show (0:Fin 20) < 1 by decide) hu) s t

variable {g : ∀ i, C.A (k i)} {z : TimeGroup C.base.G}
  (m : L g z)

include m

omit h m in
private theorem inverse_w {k} (j : P.J) (g : C.A k) :
    P.wr j g⁻¹ * P.wr j g = 1 := by
  unfold Pattern.wr
  rw [map_inv, inv_zpow, Units.inv_mul]

omit h m in
private theorem inverse_z (j : P.J) (z : TimeGroup C.base.G) :
    P.glow j z⁻¹ * P.glow j z = 1 := by
  simp [Pattern.glow, ← Complex.exp_add]

theorem back (r j) :
    F (P.stamp (.t r) 1) (P.stamp (.c r j) 1)
      (fun i => P.wr j (g i)⁻¹ • (1 : Matrix (Sq (P.n r)) (Sq (P.n r)) _))
      (P.glow j z⁻¹ • (1 : Matrix (Sq (P.n r)) (Sq (P.n r)) _)) := by
  refine F.inv ((h.leg m).scalar r j) (.of_forall fun i => ⟨?_,?_⟩) ?_ ?_
  all_goals rw [smul_mul, Matrix.one_mul, smul_smul]
  all_goals first
    | rw [inverse_w, one_smul]
    | rw [inverse_z, one_smul]
    | rw [mul_comm, inverse_w, one_smul]
    | rw [mul_comm, inverse_z, one_smul]

theorem op (r j) (s t) :
    F (P.stamp (.d r j) s) (P.stamp (.c r j) t)
      (fun i => opPin ((P.τ r).V (k i) (g i))) (opPin ((P.τ r).U z)) := by
  refine F.congr (h.relevel (F.mul (h.back m r j) ((h.leg m).op r j)) s t)
    (.of_forall fun i => ?_) ?_
  all_goals rw [smul_mul, Matrix.one_mul, smul_smul]
  · rw [inverse_w, one_smul]
  · rw [inverse_z, one_smul]

theorem c (r j j') (s t) :
    F (P.stamp (.c r j) s) (P.stamp (.c r j') t)
      (fun i => ((P.F.omega (k i) (g i) ^ (P.e j' - P.e j)).val) •
        (1 : Matrix (Sq (P.n r)) (Sq (P.n r)) _))
      ((Real.exp (-((P.e j' - P.e j : ℤ) : ℝ) * z.1.toAdd) : ℂ) •
        (1 : Matrix (Sq (P.n r)) (Sq (P.n r)) ℂ)) := by
  refine F.congr (h.relevel (F.mul (h.back m r j') ((h.leg m).scalar r j)) s t)
    (.of_forall fun i => ?_) ?_
  all_goals rw [smul_mul, Matrix.one_mul, smul_smul]
  · rw [Pattern.wr, Pattern.wr, map_inv, inv_zpow, zpow_neg, inv_inv,
      sub_eq_add_neg, zpow_add, Units.val_mul]
  · rw [Pattern.glow, Pattern.glow, ← Complex.ofReal_mul, ← Real.exp_add]
    simp only [Prod.fst_inv, toAdd_inv, Int.cast_sub]
    ring_nf

variable {d : ℕ} (hv : P.Valid d) (hg : ∀ᶠ i in U.f, C.dye (k i) (g i) = 1)
  (hz : C.paint z.2 = 1)

include hv hg hz

theorem opInv (r j) (s t) :
    F (P.stamp (.c r j) s) (P.stamp (.d r j) t)
      (fun i => opPin ((P.τ r).V (k i) (g i)⁻¹)) (opPin ((P.τ r).U z⁻¹)) := by
  have hw := hv.tint r
  have hx := hw.toArch
  refine F.inv (h.op m r j t s) ?_ ?_ ?_
  · filter_upwards [hg] with i hi
    constructor
    · rw [← opPin_mul, ← hw.V_mul _ hi, mul_inv_cancel, hw.V_one, opPin_one]
    · rw [← opPin_mul, ← hw.V_mul' _ _ hi, inv_mul_cancel, hw.V_one, opPin_one]
  · rw [← opPin_mul, ← hx.U_mul' _ hz, inv_mul_cancel, hx.U_one, opPin_one]
  · rw [← opPin_mul, ← hx.U_mul hz, mul_inv_cancel, hx.U_one, opPin_one]

theorem dWire (r j j') (s t) :
    F (P.stamp (.d r j) s) (P.stamp (.d r j') t)
      (fun i => ((P.F.omega (k i) (g i) ^ (P.e j' - P.e j)).val) •
        (1 : Matrix (Sq (P.n r)) (Sq (P.n r)) _))
      ((Real.exp (-((P.e j' - P.e j : ℤ) : ℝ) * z.1.toAdd) : ℂ) •
        (1 : Matrix (Sq (P.n r)) (Sq (P.n r)) ℂ)) := by
  refine F.congr (F.mul (h.opInv m hv hg hz r j' 1 t)
    (F.mul (h.c m r j j' 1 1) (h.op m r j s 1))) ?_ ?_
  · have hw := hv.tint r
    filter_upwards [hg] with i hi
    rw [smul_mul, Matrix.one_mul, Matrix.mul_smul, ← opPin_mul,
      ← hw.V_mul' _ _ hi, inv_mul_cancel, hw.V_one, opPin_one]
  · have hx := (hv.tint r).toArch
    rw [smul_mul, Matrix.one_mul, Matrix.mul_smul, ← opPin_mul,
      ← hx.U_mul hz, mul_inv_cancel, hx.U_one, opPin_one]

end OAI.NumberTheory.Langlands.BlochKato.Cal.Tunes

/-!
# Flag wires

At a ray phase at a split prime, provided there is a leg, access
the two flag operators (reading at conjugate Frobenius).
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Matrix Filter
open scoped Topology

variable {K I : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {D : Hub} {U : UFrame I} {k : I → ℕ}

theorem LegList.dye {w : ∀ i, TimeGroup (C.G (k i))} {g z}
    (m : LegList.atPos U k w g z) : ∀ᶠ i in U.f, C.dye (k i) (g i) = 1 := by
  obtain ⟨rfl,hz,ht⟩ := m
  have h : Tendsto _ U.f (𝓝 (C.paint z.2)) := (C.paint.continuous.tendsto _).comp ((continuous_snd.tendsto _).comp ht)
  rw [hz, nhds_discrete] at h
  filter_upwards [h.eventually (p := (· = 1)) (by simp)] with i hi
  exact (C.dye_record_eq_one ..).mpr hi

private theorem flagPaint {p : Nat.Primes} (hp : p ∈ C.split)
    {q : ∀ i, Phase (C.G (k i)) p} {a : TimeGroup C.base.G}
    (ht : Tendsto (fun i => C.blur (k i) (C.flag (k i) (q i))) U.f (𝓝 a)) :
    C.paint a.2 = 1 :=
  tendsto_nhds_unique ((C.paint.continuous.tendsto _).comp ((continuous_snd.tendsto _).comp ht))
    (tendsto_const_nhds.congr fun _ => (C.paint_flag _ _ hp).symm)

namespace Tunes

variable {P : Pattern C D} {pick : ∀ i, ℂ → D.W (k i)}
  {F : P.Channels U k}
  {p : Nat.Primes} {w : ∀ i, PhasePair (C.G (k i)) p}
  {g : ∀ i, C.A (k i)} {z : TimeGroup C.base.G}
  (h : Tunes P U k pick (LegList.around U k w) F)
  {d : ℕ} (hv : P.Valid d)
  (m : LegList.around U k w g z) (hp : p ∈ C.split)

include h hv m hp

/-- Horizontal flag: read on d. -/
theorem left {a} (ht : Tendsto (fun i => C.blur (k i) (C.flag (k i) (w i).1)) U.f (𝓝 a))
    (b : ℤ) (r j) (s t) :
    F (P.stamp (.d r j) s) (P.stamp (.d r j) t)
      (fun i => opPin ((P.τ r).V (k i) ((C.record (k i) (C.flag (k i) (w i).1))^b)))
      (opPin ((P.τ r).U (a^b))) := by
  have ha := flagPaint hp ht
  obtain ⟨n,hn⟩ := m
  have hg := LegList.dye hn
  have m' : LegList.around U k w
      (fun i => g i * C.record (k i) (C.flag (k i) (w i).1)^b) (a^b * z) := by
    obtain ⟨rfl,hz,hz'⟩ := hn
    refine ⟨b+n, ?_, ?_, ?_⟩
    · funext i; simp [C.leg_add_left]
    · simp [ha,hz]
    · simpa [C.leg_add_left] using (ht.zpow b).mul hz'
  have hz := hn.2.1
  have hw := hv.tint r
  refine F.congr (F.mul (h.opInv ⟨n,hn⟩ hv hg hz r j 1 t) (h.op m' r j s 1)) ?_ ?_
  · filter_upwards [hg] with i hi
    have hi' : C.dye (k i) (g i)⁻¹ = 1 := by simp [hi]
    rw [← opPin_mul, ← hw.V_mul _ hi', inv_mul_cancel_left]
  · have hz' : C.paint z⁻¹.2 = 1 := by simp [hz]
    rw [← opPin_mul, ← hw.toArch.U_mul' _ hz', mul_inv_cancel_right]

/-- Vertical flag: read on c. -/
theorem right {a} (ht : Tendsto (fun i => C.blur (k i) (C.flag (k i) (w i).2)) U.f (𝓝 a))
    (b : ℤ) (r j) (s t) :
    F (P.stamp (.c r j) s) (P.stamp (.c r j) t)
      (fun i => opPin ((P.τ r).V (k i) ((C.record (k i) (C.flag (k i) (w i).2))^b)))
      (opPin ((P.τ r).U (a^b))) := by
  have ha := flagPaint hp ht
  obtain ⟨n,hn⟩ := m
  have hg := LegList.dye hn
  have m' : LegList.around U k w
      (fun i => C.record (k i) (C.flag (k i) (w i).2)^b * g i) (z * a^b) := by
    obtain ⟨rfl,hz,hz'⟩ := hn
    refine ⟨n+b, ?_, ?_, ?_⟩
    · funext i; simp [C.leg_add_right]
    · simp [ha,hz]
    · simpa [C.leg_add_right] using hz'.mul (ht.zpow b)
  have hz := hn.2.1
  have hw := hv.tint r
  refine F.congr (F.mul (h.op m' r j 1 t) (h.opInv ⟨n,hn⟩ hv hg hz r j s 1)) ?_ ?_
  · filter_upwards [hg] with i hi
    have hi' : C.dye (k i) (g i)⁻¹ = 1 := by simp [hi]
    rw [← opPin_mul, ← hw.V_mul' _ _ hi', mul_inv_cancel_right]
  · have hz' : C.paint z⁻¹.2 = 1 := by simp [hz]
    rw [← opPin_mul, ← hw.toArch.U_mul hz', inv_mul_cancel_left]

end Tunes
end OAI.NumberTheory.Langlands.BlochKato.Cal
