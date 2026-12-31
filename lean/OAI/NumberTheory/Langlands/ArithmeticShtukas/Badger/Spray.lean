module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger.Haze
public import OAI.NumberTheory.Langlands.Livery
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trait.ClipTag

/-!
*Late* conditions on the accuracy of the polynomial model can be promised
at every point of a lantern neighborhood. Used with Silver.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger

open LatticeModifications Wall FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}


/-- The criterion needed from a model property (fulfilled regardless
of auxiliary choices such as floor). -/
def Late (P : Diadem (g.arcRise l) → Prop) : Prop :=
  ∀ T : Trait (g.arcForm l), T.Fine 1 →
    ∃ m : ℕ+, ∀ D : Diadem (g.arcRise l), D.A.T = T →
      (∀ i n, D.A.N i = some n → m ≤ n) →
      (∃ i, D.A.N i = none) →
      P D

open Polynomial

lemma lock_easy {G : Ground} (K : FieldOver G) {z t q N}
    (h : lockAt K z t q N) (van : q.eval 0 = 0) :
    lockAt K z t 0 (some 1) := by
  obtain ⟨a, ha⟩ := h
  have : X ∣ q := by rw [X_dvd_iff, coeff_zero_eq_eval_zero, van]
  obtain ⟨b, hb⟩ := this
  have : t ∣ Precision.power t N := by
    cases N with
    | none => exact dvd_zero _
    | some n => exact dvd_pow_self _ n.pos.ne'
  obtain ⟨c, hc⟩ := this
  rw [hb, map_mul, aeval_X, hc, mul_assoc, ← mul_add] at ha
  refine ⟨aeval t b + c * a, ?_⟩
  simpa only [Precision.power, PNat.one_coe, pow_one, map_zero, zero_add] using ha

lemma ribbon_fits {D : Diadem (g.arcRise l)} {z : Bundle g p}
    {u : ℕ} (e : D.stamp.t = (l.twilight u).t) (h : D.Fits (fun _ => z)) :
    (g.ribbon (l.twilight u)).Fits (fun _ => z) := by
  rintro ⟨⟩ j
  have := lock_easy l.field (h () j) (D.stamp.vanish () j)
  rw [e] at this
  exact this

theorem Late.lantern {P : Diadem (g.arcRise l) → Prop} (h : Late P)
    {a : Census} (ha : a.Basic) {u : ℕ} (hu : l.moon a.min ≤ u)
    (por : (l.setting Unit).Portrait) :
    Lantern (fun z => ∃ b : Badge g l, b.z = z ∧ b.Good a u ∧ P b.D) := by
  apply Lantern.of_fog l u
  intro z dawn
  have fine : (crystal l u z).A.T.Fine 1 :=
    fun j => dawn.squared l u ((g.arcRise l).panel _ j).2
  obtain ⟨m, hm⟩ := h _ fine
  refine ⟨m, ?_⟩
  intro i z' _ fits
  obtain ⟨k, ak⟩ := ha.issue (fog l u z m i) (fog_open l u z m i) (Diadem.high hu)
  refine ⟨⟨z', _, k⟩, rfl, ⟨rfl, rfl, fits, ribbon_fits ?_ fits, ak, ?_⟩, ?_⟩
  · rfl
  · exact ⟨inferInstanceAs (Subsingleton Unit), k.epoch.body, por⟩
  · exact hm (fog l u z m i) rfl (fog_bound l u z m i) (fog_anchor l u z m i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger
