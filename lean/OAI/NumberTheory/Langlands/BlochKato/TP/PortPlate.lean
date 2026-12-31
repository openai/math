module

public import OAI.NumberTheory.Langlands.BlochKato.TP.PortFamily
public import OAI.NumberTheory.Langlands.BlochKato.TP.Wind.WindRecurrence
import OAI.NumberTheory.Langlands.BlochKato.TP.PackedSynthesis
import OAI.NumberTheory.Langlands.PlacePt.PointRational
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Construction of the packed rotor

From coefficients split over embeddings, with modes, and compatible
positive-wind traces, we build a single rotor with markers and common
integral recurrences.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticGeometry.Langlands

open TimeGroup Wind

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable {p : ℕ} [Fact p.Prime] {D : Type} [Fintype D] [DecidableEq D]
variable {q : Nat.Primes}

theorem wind_hit (l : LieQuotient K) (q : Nat.Primes) :
    ∃ w : TimeGroup K, ∀ j, Hit l q j (w ^ j) := by
  obtain ⟨x,hx⟩ := PlacePt.place_surjective K (.id ℚ) (place q).toPlace
  change x.rational = _ at hx
  have ht : Real.log q.val ∈ x.rational.times := by
    rw [hx, Place.finite_times, FinPlace.q_rat]
    have : (place q).p = q := FinPlace.ratEquiv.apply_symm_apply _
    rw [this]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨w,hw,hf⟩ := (x.rational_times _).mp ht
  refine ⟨w,fun j => ⟨?_, x,hx,w^j, x.D.pow_mem hw _, rfl⟩⟩
  rw [Rotor.Sound.scale_pow]
  unfold scale
  rw [hf, Real.exp_log (by exact_mod_cast q.property.pos)]

theorem cyclo_frob (h : CycloGood p q) (g : AbsGal ℚ) :
    (cyclo ℚ p (frob q g) : ℤ_[p]) = q.val := by
  rw [frob, map_mul, map_mul, map_inv, mul_comm (cyclo ℚ p g), mul_inv_cancel_right]
  exact h.1

variable {E S : Type} [Field E] [NumberField E]

namespace Ports

open Matrix _root_.NumberField Module
open Rotor (sumDiag)

variable {σ : S ≃ (E →ₐ[ℚ] QpBar p)} {τ : S ≃ (E →ₐ[ℚ] ℂ)}
  {A : S → AbsGal ℚ →* Matrix D D (QpBar p)}
  {U : S → K → Matrix D D ℂ}
  {H : HilbRep (TimeGroup K)} {m : S → ℕ}
  {bad : Finset Nat.Primes} {r : ℕ}
  [DecidableEq (Color E)]

variable {R : Rotor K p (D × Color E)} {n : ℕ} {t : ℕ → 𝓞 E}

private theorem arch_match (ht : Match σ τ A U q n t)
    {b : Basis (Color E) ℝ (S → ℂ)} (hb : Captures b (fun s => (τ s).toRingHom))
    (hx : ∀ k, R.U k = Pack.mat b (fun s => U s k))
    (hr : R.Sound) (he : R.rate = 1/2)
    {l} (hl : R.Lesser l)
    (j z) (hz : Hit l q j z) :
    sumDiag ((R.twist n).X z) = (integerMatrix (t j)).map Int.cast := by
  obtain ⟨sc,y,hy,w,hw,ew⟩ := hz
  have fw : z.1 = w.1 := (congrArg Prod.fst ew.symm :)
  have sw : scale z = scale w := by unfold scale; rw [fw]
  have sh : Real.exp (R.rate * z.1.toAdd) = Real.sqrt (scale w) := by
    rw [fw, he, one_div, mul_comm, ← div_eq_mul_inv, Real.exp_half]
    rfl
  change sumDiag (scale z ^ n • R.X z) = _
  have eqU : R.U z.2 = R.U w.2 := hl _ _ (congrArg Prod.snd ew.symm)
  rw [sw, hr.X_time, sh, smul_smul, eqU, hx, ← map_smul, Pack.sumDiag, ← hb]
  congr 1
  funext s
  rw [Pi.smul_apply, Matrix.trace_smul]
  exact ht.arch j y hy w hw (sw.symm.trans sc) s

private theorem p_match (ht : Match σ τ A U q n t) (hc : CycloGood p q)
    {b : Basis (Color E) (QpBar p) (Fin 2 × S → QpBar p)}
    (hb : Captures b (fun s => (σ s.2).toRingHom))
    (hp : ∀ g, (R.P g).map (into p) = Pack.mat b (fun s => A s.2 g))
    (j g) :
    sumDiag ((R.twist n).P (frob q g ^ j)) = (integerMatrix (t j)).map Int.cast := by
  let f := frob q g ^ j
  have tr s : (A s f).trace = (A s ((place q).aFrob ^ j)).trace := by
    dsimp [f, frob]
    rw [conj_pow, map_mul, map_mul, trace_mul_comm, ← mul_assoc, ← map_mul,
      inv_mul_cancel, map_one, one_mul]
  have e : ((R.twist n).P f).map (into p) =
      ((q.val : QpBar p)^j)^n • (R.P f).map (into p) := by
    ext
    simp [Rotor.twist, f, cyclo_frob hc]
  apply Matrix.map_injective (isometry_into p).injective
  calc
    _ = sumDiag (((R.twist n).P f).map (into p)) := by
      ext; simp [sumDiag,f]
    _ = (integerMatrix (t j)).map Int.cast := by
      rw [e, hp, ← map_smul, Pack.sumDiag, ← hb]
      congr 1
      funext s
      rw [Pi.smul_apply, Matrix.trace_smul, tr]
      exact ht.padic _ _
    _ = _ := by ext; simp

variable [Fintype S]

private theorem rotor (h : Family σ τ A U H m bad r)
    (a : Basis (Color E) ℝ (S → ℂ))
    {b : Basis (Color E) (QpBar p) (Fin 2 × S → QpBar p)}
    (hb : Captures b (fun s => (σ s.2).toRingHom)) :
    ∃ R : Rotor K p (D × Color E), R.Sound ∧ R.rate = 1/2 ∧
      (∀ k, R.U k = Pack.mat a (fun s => U s k)) ∧
      (∀ g, (R.P g).map (into p) = Pack.mat b (fun s => A s.2 g)) := by
  have hi g i j : (fun s : Fin 2 × S => A s.2 g i j) ∈
      closure (Set.range (fun (x : 𝓞 E) (s : Fin 2 × S) => σ s.2 x)) := by
    refine Set.MapsTo.closure (f := fun y : S → QpBar p => fun s : Fin 2 × S => y s.2) ?_
      (continuous_pi fun s => continuous_apply s.2) (h.integral g i j)
    rintro _ ⟨x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨P,hPc,hP⟩ := p_pack _ _ hb (fun s => A s.2) (fun s => h.continuous _) hi
  let R : Rotor K p (D × Color E) :=
    { X := fun z => Real.exp (1/2 * z.1.toAdd) • Pack.mat a (fun s => U s z.2)
      P := P
      rate := 1/2 }
  have eq k : R.U k = Pack.mat a (fun s => U s k) := by simp [Rotor.U, R]
  refine ⟨R,⟨?_,?_,?_,?_,hPc,map_one P,map_mul P⟩,rfl,eq,hP⟩
  · exact (continuous_const.mul continuous_fst).rexp.smul
      ((Pack.mat a).continuous_of_finiteDimensional.comp
        (continuous_pi fun s => (h.bright s).continuous.comp continuous_snd))
  · change R.U 1 = _
    rw [eq, show (fun s => U s 1) = 1 by exact funext fun s => (h.bright s).one, Pack.mat_one]
  · intro z w
    dsimp [R]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Pack.mat_mul,
      mul_add, Real.exp_add]
    rw [show (fun s => U s (z.2 * w.2)) = (fun s => U s z.2) * (fun s => U s w.2)
      from funext fun s => (h.bright s).mul _ _]
  · intro z
    rw [eq]

theorem Family.plate_given [Nonempty D] (h : Family σ τ A U H m bad r)
    {a : Basis (Color E) ℝ (S → ℂ)}
    {b : Basis (Color E) (QpBar p) (Fin 2 × S → QpBar p)}
    (ha : Captures a (fun s => (τ s).toRingHom))
    (hb : Captures b (fun t => (σ t.2).toRingHom))
    (hc : ∀ q ∉ bad, CycloGood p q) (hp : TracePrinciple p) :
    ∃ R : Rotor K p (D × Color E),
      (∀ k, R.U k = Pack.mat a (fun s => U s k)) ∧
      (∀ g, (R.P g).map (into p) = Pack.mat b (fun t => A t.2 g)) ∧
      Plate A R bad r := by
  obtain ⟨R,hr,he,hx,hp'⟩ := rotor h a hb
  have unr q (hq : q ∉ bad) : R.Unram (place q) := by
    intro g hg
    apply Matrix.map_injective (isometry_into p).injective
    let i := (place q).loc.galMap g
    have e : (fun s : Fin 2 × S => A s.2 i) = 1 := funext fun s => h.unram q hq _ hg s.2
    dsimp only
    rw [hp', e, Pack.mat_one, Matrix.map_one]
    · exact map_zero _
    · exact map_one _
  refine ⟨R,hx,hp',hr,he,?_,⟨b,hp'⟩,h.pBad,unr,?_⟩
  · obtain ⟨n,g,b,c,hb,hc⟩ := Pack.awake a U (fun s => (h.bright s).span)
    unfold Rotor.Awake
    rw [funext hx]
    exact ⟨⟨n,g,b,hb⟩,⟨n,g,c,hc⟩⟩
  · intro l hl n hn
    have rf : Nonempty (Rotor.Refraction (R.twist n).U) := by
      rw [show (R.twist n).U = R.U from funext (by simp), funext hx]
      exact Pack.refraction a (fun s => (h.bright s).toLit)
    refine counted_blow hp (hr.twist n) rf.some (1 + 2*n) ?_
      ((R.lesser_twist_iff _ _).mpr hl) _ ?_
    · simp only [Rotor.twist, he]; push_cast; ring
    intro q hq
    obtain ⟨t,ht⟩ := h.compat q hq n hn
    refine ⟨fun j => integerMatrix (t j), wind_hit _ _, arch_match ht ha hx hr he hl,
      p_match ht (hc q hq) hb hp', ?_⟩
    intro g hg
    simp [Rotor.twist, (hc q hq).2 g hg, unr q hq g hg]

theorem Family.plate [Nonempty D] (h : Family σ τ A U H m bad r)
    (hc : ∀ q ∉ bad, CycloGood p q) (hp : TracePrinciple p) :
    ∃ (R : Rotor K p (D × Color E)) (a : Basis (Color E) ℝ (S → ℂ)),
      (∀ k, R.U k = Pack.mat a (fun s => U s k)) ∧ Plate A R bad r := by
  obtain ⟨a,ha⟩ := arch τ
  obtain ⟨b,hb⟩ := padic σ
  obtain ⟨R,hx,_,hp⟩ := h.plate_given ha hb hc hp
  exact ⟨R,a,hx,hp⟩

end Ports
end OAI.NumberTheory.Langlands.BlochKato.TP
