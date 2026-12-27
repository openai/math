module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Chorus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Light
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Family
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Course

/-!
# Anti variation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

variable [Palette]
variable {R S : Type} [CommRing R] [CommRing S]

open PowerSeries Filter Brand
open scoped PowerSeries.WithPiTopology
variable {p : Primes}
local notation "L" => Λ p
local notation "Z" => ℤ_[p]
local notation "YZ" => PowerSeries Z
local notation "YL" => PowerSeries L

def point (T : Tint YZ) (n : Option ℕ) := T.move (evalY p n Z)

theorem point_none (T : Tint YZ) : point T none = T.move constantCoeff := by
  rw [point, evalY_none]

omit [Palette] in
theorem persist (x : YZ) (h : evalY p none Z x ≠ 0) :
    ∀ᶠ n in atTop, evalY p (some n) Z x ≠ 0 :=
  (tendsto_evalY p x).eventually_ne (evalY_none p Z ▸ h)

variable {T : Tint (PowerSeries ℤ_[p])} {o : Gauge}

theorem det_point (n) (g) :
    evalY p n Z (1 - rep p T g).det = (1 - rep p (point T n) g).det := by
  rw [RingHom.map_det, map_sub, map_one, point, ← move_rep]
  rfl

theorem Light.persists (h : Light (point T none) o) :
    ∀ᶠ n in atTop, Light (point T (some n)) o := by
  have H : ∀ᶠ n in atTop, ∀ q ∈ primes gConductor, q ≠ p →
      Shaded (rep p (point T (some n))) q := by
    refine (eventually_all_finset _).mpr fun q hq => ?_
    by_cases ne : q = p
    · exact Eventually.of_forall fun _ h => (h ne).elim
    obtain ⟨g,hg,e⟩ := h.shaded q ((mem_primes _).mp hq) ne
    rw [← det_point] at e
    exact (persist _ e).mono fun n k _ => ⟨g,hg,by rw [← det_point]; exact k⟩
  have e : evalY p none Z (factor T o) ≠ 0 := by rw [map_factor]; exact h.factor_ne
  filter_upwards [persist _ e, H] with n hn hk
  rw [map_factor] at hn
  exact ⟨hn,fun q hq => hk q ((mem_primes _).mpr hq)⟩

section
variable (T)
variable [Algebra ℤ_[p] R] [TopologicalSpace R] [Tight R]

def riff (χ : Γ →* R) :=
  (T.move (map (algebraMap Z R))).tint (pushC C χ)

theorem move_riff (χ : Γ →* R) (n) :
    (riff T χ).move (evalY p n R) = bias (point T n) χ := by
  ext g : 2
  simp only [Tint.move_val, riff, Tint.tint_val, pushC_apply, bias_val, point, map_mul,
    gMap_algebraMap, evalY_C]
  congr 1
  ext <;> simp [map_evalY]

end

variable (τ : Branch p)

/-- Both variables turned on. -/
def duo (T : Tint YZ) := riff T (wind τ)

theorem duo_slice : (duo τ T).move constantCoeff = bias (point T none) (wind τ) := by
  rw [duo, ← move_riff, evalY_none]

theorem Seed.sight_duo (h : Seed p T) (t : ℕ) : Sight p (duo τ T) t :=
  (h.move _).sight_tint _ _ ((Tight.continuous (PowerSeries.C : L →+* YL)).comp (continuous_wind τ)) (by
    intro g j _ _ e _
    simp only [pushC_apply, wind_apply, gal_apply, e])

def rod (i : refE.cofShape) : Z := vane (sign τ) i

theorem Seed.fixed {T : Tint Z} (h : Seed p T) :
    (sign τ : Z) • act (rep p T c) (rod τ) = rod τ := by
  rw [h.arch]
  exact (vane_spec (sign_cases τ)).fixed p

theorem duo_leads (n) :
    pushM (evalY p n L) (rep p (duo τ T)) = lead (rep p (point T n)) τ := by
  rw [move_rep, duo, move_riff, rep_bias, lead]

/-- Sound the integer transfer echo. -/
def sound (Q : Gauss ℤ) (N : Γ → Gauss R) := echo (sign τ) (gCast R Q) N

theorem tune_sound (f : R →+* S) (Q : Gauss ℤ) (N : Γ → Gauss R) (g i) :
    f (sound τ Q N g i) = sound τ Q (gMap f ∘ N) g i := by
  rw [← Function.comp_apply (f := f), sound, map_echo, gMap_cast]
  rfl

variable {a : Gauss ℤ}

def drift (h : Seed p T) (l : Light (point T none) o)
    (ha : Cleans p a) (w Q : Gauss ℤ) : Drift (arena p gConductor) τ
      (rep p (duo τ T)) (rod τ)
      (sound τ Q (chord p o (duo τ T) a w gConductor)) where
  dim := refE.card_shape
  entry m := sound τ Q (chord p o (riff T (gust τ m)) a w (tier m))
  slice := rep p (point T none)
  eval_rep := by simpa only [evalY_none] using duo_leads (T := T) τ none
  frame := l.frame (h.move _) _
  latch := l.latch
  tail := by
    filter_upwards [l.persists] with n hl
    have s : Seed p (point T (some n)) := h.move _
    obtain ⟨e, he⟩ := s.chorus _ τ o ha w Q
    rw [show (fun g i => evalY p (some n) L
        (sound τ Q (chord p o (duo τ T) a w gConductor) g i)) =
        bass (point T (some n)) τ o a w Q by
          funext g i
          rw [tune_sound, move_chord, duo, move_riff]
          rfl]
    refine ⟨_, e, duo_leads τ _, fun m g i => ?_, hl.frame s _, s.fixed τ⟩
    rw [tune_sound, move_chord, move_riff, he]
    rfl

/-- Two-variable gift for a specified Seed and multiplier h;
sound either sign (chosen by τ) with any input, preserving Drift. -/
structure Gift (T : Tint YZ) (o : Gauge) (h : YL) where
  N : Γ → Gauss YL
  record : Record p o (duo τ T) h N
  forSound (Q : Gauss ℤ) :
    ∃ d : Drift (arena p gConductor) τ (rep p (duo τ T)) (rod τ) (sound τ Q N),
      d.slice = rep p (point T none)

/-- Sing a chord and amplify. -/
def sing (h : Seed p T) (l : Light (point T none) o) (ha : Cleans p a)
    (w : Gauss ℤ) (x : YL) :
    Gift τ T o (x * rent o (duo τ T) a w) where
  N := x • chord p o (duo τ T) a w gConductor
  record := (record_chord o (h.sight_duo τ _) ha w).scale x
  forSound Q := by
    rw [sound, echo_scale]
    exact ⟨(drift τ h l ha w Q).mul x, rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
