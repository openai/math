module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Taxed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
import OAI.NumberTheory.Langlands.LieInstance

/-!
# Real coefficient and allowed punctures

Time weight 1/2. Require punctures at infinity, short periods (length ≤4), and
ramification of the action.

Pure auxiliaries `asRotor`, `...lift` etc. for charging.

-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone

variable {K J : Type}

-- API surfaced in claims

/-- Multiply by exp(t/2). -/
def withTime (Y : K → Matrix J J ℝ) (z : TimeGroup K) : Matrix J J ℝ :=
  Real.exp (1/2 * z.1.toAdd) • Y z.2

variable [Group K] [TopologicalSpace K] [Fintype J] [DecidableEq J]

structure Action (Y : K → Matrix J J ℝ) : Prop where
  cont : Continuous Y
  one : Y 1 = 1
  mul (g h) : Y (g*h) = Y g * Y h

def Permit [GalCompact K] [Stabilizers K] (Y : K → Matrix J J ℝ)
    (S : Finset (Place ℚ)) : Prop :=
  (Place.infinite default : Place ℚ) ∈ S ∧
    ∀ (p : Nat.Primes), (FinPlace.ratEquiv.symm p).toPlace ∉ S →
      4 < logPrime p ∧
        (∀ x : PlacePt K, x.rational = (FinPlace.ratEquiv.symm p).toPlace →
          ∀ k : K, (1,k) ∈ x.D → Y k = 1)

-- Auxiliaries for charging

def asRotor (Y : K → Matrix J J ℝ) : Rotor K 2 J where
  X := withTime Y
  P _ := 1
  rate := 1/2

omit [Group K] [TopologicalSpace K] [Fintype J] in
theorem asRotor_U (Y : K → Matrix J J ℝ) :
    (asRotor Y).U = Y := by
  ext
  simp [asRotor, Rotor.U, withTime]

variable {Y : K → Matrix J J ℝ}

theorem Action.sound (h : Action Y) : (asRotor Y).Sound where
  X_continuous := (continuous_const.mul continuous_fst).rexp.smul (h.cont.comp continuous_snd)
  X_one := by simp [asRotor, withTime, h.one]
  X_mul _ _ := by
    simp only [asRotor, withTime, Prod.fst_mul, Prod.snd_mul, toAdd_mul, h.mul,
      mul_add, Real.exp_add]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  X_time z := by rw [asRotor_U]; rfl
  P_continuous := continuous_const
  P_one := rfl
  P_mul _ _ := (one_mul _).symm

variable [GalCompact K]

/-- Kernel-level version of `Rotor.Sound.exists_lesser` (same proof). -/
theorem Action.level (h : Action Y) :
    ∃ q : LieQuotient K, ∀ g k, q.proj g = q.proj k ↔ Y g = Y k := by
  let ρ : K →* Matrix J J ℝ := ⟨⟨Y, h.one⟩, h.mul⟩
  let f := ρ.toHomUnits
  let σ := (Units.coeHom _).comp (QuotientGroup.kerLift f)
  have hc : Continuous σ :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr h.cont
  have e := hc.isClosedEmbedding
    (Units.val_injective.comp (QuotientGroup.kerLift_injective f)) |>.isEmbedding
  have := e.t2Space
  have := IsMatrixLie.of_alg_embedding σ e
  let q : LieQuotient K := ⟨f.ker, inferInstance, IsLie.isCompactLie _⟩
  refine ⟨q, fun g k => ?_⟩
  rw [q.proj_eq]
  change f (g/k) = 1 ↔ (f g).val = (f k).val
  rw [map_div, div_eq_one, Units.val_injective.eq_iff]

variable [Stabilizers K] {S : Finset (Place ℚ)}

theorem Action.permit (h : Action Y) {q : LieQuotient K}
    (less : ∀ g k, q.proj g = q.proj k → Y g = Y k) (paid : Pixel.Taxed q S) :
    Permit Y S := by
  refine ⟨?_, fun p hp => ?_⟩
  · by_contra hi
    obtain ⟨_, hplace, _⟩ := paid _ hi
    cases hplace
  obtain ⟨tall, unram⟩ := paid.good hp
  refine ⟨tall, fun x hx k hk => ?_⟩
  exact (less k 1 ((unram x hx k hk).trans (map_one q.proj).symm)).trans h.one

open Filter

theorem Action.eventually_permit (tax : Pixel.TaxAPI K) (h : Action Y) :
    ∀ᶠ S in atTop, Permit Y S := by
  obtain ⟨q,hq⟩ := h.level
  obtain ⟨S,hs⟩ := tax.exists_taxed q
  exact (eventually_ge_atTop S).mono fun _ hst =>
    h.permit (fun g k => (hq g k).mp) (hs.mono hst)

theorem Action.lift (h : Action Y) (ok : Permit Y S) :
    ∃ q, (asRotor Y).Lesser q ∧ Pixel.Taxed q S := by
  obtain ⟨q,hq⟩ := h.level
  refine ⟨q, ?_, fun v hv => ?_⟩
  · unfold Rotor.Lesser; rw [asRotor_U]
    exact fun g k => (hq g k).mp
  cases v with
  | infinite w =>
    rw [Subsingleton.elim w default] at hv
    exact False.elim (hv ok.1)
  | finite w =>
    refine ⟨w, rfl, ?_⟩
    have out : (FinPlace.ratEquiv.symm w.p).toPlace ∉ S := by
      rw [show FinPlace.ratEquiv.symm w.p = w from FinPlace.ratEquiv.symm_apply_apply w]; exact hv
    obtain ⟨tall, unram⟩ := ok.2 _ out
    refine ⟨tall, fun x hx k hk => ?_⟩
    rw [← map_one q.proj, hq, h.one]
    exact unram x hx k hk

theorem window_of_paid {q : LieQuotient K} (paid : Pixel.Taxed q S) :
    (Gait.window S).Nonempty := by
  classical
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  refine ⟨(FinPlace.ratEquiv.symm p).toPlace, Finset.mem_erase.mpr ⟨(by intro e; cases e), ?_⟩⟩
  by_contra missing
  refine (paid.good missing).tall.not_ge ?_
  norm_num [p, logPrime]
  exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)


theorem sup_paid {q q' : LieQuotient K} (h : Pixel.Taxed q S) (h' : Pixel.Taxed q' S) :
    Pixel.Taxed (q ⊔ q') S := by
  intro v hv
  obtain ⟨w,rfl,g⟩ := h _ hv
  obtain ⟨w',hw,g'⟩ := h' _ hv
  have := Place.finite.inj hw
  subst w'
  refine ⟨w, rfl, g.tall, fun x hx k hk => ?_⟩
  have ha := g.unram x hx k hk
  have hb := g'.unram x hx k hk
  rw [LieQuotient.proj_eq_one] at ha hb ⊢
  exact ⟨ha,hb⟩

-- Helpers for arithmetic reach

section
variable {p : ℕ} [Fact p.Prime] {r : Rotor K p J}
omit [GalCompact K] [Stabilizers K]

theorem action_of_sound (h : r.Sound) : Action r.U :=
  ⟨h.U_continuous, h.U_one, h.U_mul⟩

theorem withTime_of_sound (h : r.Sound) (rate : r.rate = 1/2) : withTime r.U = r.X :=
  funext fun z => by simpa only [withTime, rate] using (h.X_time z).symm

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone
