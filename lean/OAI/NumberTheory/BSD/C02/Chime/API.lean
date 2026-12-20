module

public import OAI.NumberTheory.BSD.C02.Chime.Encode

/-! ## Hot pricing and encoding API -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open RankCircuits hiding Config
open Filter
open Bell

namespace Mill
namespace Lens

variable {p : Nat.Primes} {K : Type} [Field K] {α : Type}

abbrev up (z : Sensor K α) : Shot :=
  ⟨scene.core z.minus, z.size * z.band.b⟩

abbrev down (z : Sensor K α) : Shot :=
  ⟨scene.core z.plus, -(z.size * z.band.a)⟩

end Lens
end Mill

open Mill

class Chime.API : Prop where
  /-- Finite real excess for arbitrary representative; uniform over all prices at
  that temperature (in particular all samples of the hot price). -/
  bounded {p : Nat.Primes} {α : Type} [Finite α] [Nonempty α]
    {x : ℕ+ → Dev (α → Cp p)} (hx : (mk p x).Safe) :
    ∃ C : ℝ, ∀ᶠ t in divF, ∀ P : Rate p t, -(C : EReal) ≤ P.ask (x t) ∧ P.ask (x t) ≤ C

  tendsto_cost {p : Nat.Primes} (M : Market p) {α : Type} [Finite α] [Nonempty α]
    {x : ℕ+ → Dev (α → Cp p)} (hx : (mk p x).Safe) :
    Tendsto (fun t => (M.mean t).avg fun P => (P.rate.ask (x t)).toReal) divF
      (nhds (M.cost (mk p x)))
  cost_bound {p : Nat.Primes} (M : Market p) {α : Type} [Finite α] [Nonempty α]
    {x y : Bell p (α → Cp p)} (hx : x.Safe) (hy : y.Safe)
    {C} (h : x ≤ y * cash C) :
    M.cost x ≤ M.cost y + C
  cost_pair {p : Nat.Primes} (M : Market p) {α : Type} [Finite α] [Nonempty α] (x y : Site) :
    M.cost (record p (@id α) x * record p id y) = rho x y * Real.log (Nat.card α)
  cost_pull {p : Nat.Primes} (M : Market p) {α : Type} [Finite α] [Nonempty α]
    {x : Bell p (α → Cp p)} (hx : x.Safe) {β : Type} (e : β ≃ α) :
    M.cost (pull p e x) = M.cost x
  cost_times {p : Nat.Primes} (M : Market p) {α : Type} [Finite α] [Nonempty α]
    {β : Type} [Finite β] [Nonempty β]
    {x : Bell p (α → Cp p)} (hx : x.Safe)
    {y : Bell p (β → Cp p)} (hy : y.Safe) :
    M.cost (pull p (@Prod.fst α β) x * pull p Prod.snd y) = M.cost x + M.cost y
  cost_pi {p : Nat.Primes} (M : Market p)
    {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
    (f : (i : ι) → Bell p (α i → Cp p)) (hf : ∀ i, (f i).Safe) :
    M.cost (∏ i, pull p (fun a : ∀ i, α i => a i) (f i)) = ∑ i, M.cost (f i)

  cost_slide {p : Nat.Primes} (M : Market p) {α : Type} [Finite α] [Nonempty α]
    (d : Base) {x : Bell p (α → Cp p)} (hx : x.Safe) :
    M.cost (slide d x) = M.cost x
  convex {p : Nat.Primes} (M : Market p) {α : Type} [Finite α] [Nonempty α]
    {x y z : Bell p (α → Cp p)} (hx : x.Safe) (hy : y.Safe) (hz : z.Safe)
    {t} (ht : t ∈ Set.Icc 0 1) (h : Mix t x y z) :
    M.cost z ≤ (1-t)*M.cost x + t*M.cost y
  record_move (p : Nat.Primes) {α : Type} [Finite α]
    {β : Type} (f : α → β) (x y : Site) :
    record p f y ≤ record p f x * cash (rho x y * RankCircuits.Config.rangeLog f)
  cancel_pi {p : Nat.Primes} {α : Type} [Finite α] [Nonempty α]
    {ι : Type} [Fintype ι] [Nonempty ι] {x y : Bell p (α → Cp p)}
    (h : (∏ i, pull p (fun a : ι → α => a i) x) ≤
         (∏ i, pull p (fun a : ι → α => a i) y)) :
    x ≤ y


  enc_as_mask {p : Nat.Primes} {K : Type} [Field K] (v : K →+* Cp p) {α : Type} [Finite α]
    (z : Sensor K α) (hz : 0 ≤ z.size) :
    enc v (Config.sensor z) = mask p (fun i => v (z.read i)) (Lens.up z) (Lens.down z)
  enc_pull {p : Nat.Primes} {K : Type} [Field K] (v : K →+* Cp p) {α : Type} [Finite α]
    {β : Type} [Finite β] (f : α → β) (x) :
    enc v (Config.pull f x) = pull p f (enc v x)
  enc_shift {p : Nat.Primes} {K : Type} [Field K] (v : K →+* Cp p) {α : Type} [Finite α]
    (c : ℝ) (x : Config (.cash K) scene K α) :
    enc v (Config.shift c x) = slide (RankCircuits.Scene.xy c 0) (enc v x)
  enc_mix {p : Nat.Primes} {K : Type} [Field K] (v : K →+* Cp p) {α : Type} [Finite α]
    {x y z : Config (.cash K) scene K α}
    {t} (ht : t ∈ Set.Icc 0 1) (h : Config.Mix t x y z) :
    Mix t (enc v x) (enc v y) (enc v z)
  one_le_enc {p : Nat.Primes} {K : Type} [Field K] (v : K →+* Cp p) {α : Type} [Finite α]
    {x : Config (.cash K) scene K α} (h : x.Good) :
    1 ≤ enc v x
  enc_upper {p : Nat.Primes} {K : Type} [Field K] (v : K →+* Cp p) {α : Type} [Finite α]
    {x : Config (.cash K) scene K α} (h : x.Good) :
    (enc v x).Upper
  enc_safe {p : Nat.Primes} {K : Type} [Field K] (v : K →+* Cp p) {α : Type} [Finite α]
    {x : Config (.cash K) scene K α} (h : x.Valid) :
    (enc v x).Safe
  enc_holds {p : Nat.Primes} {K : Type} [Field K] (v : K →+* Cp p) {α : Type} [Finite α]
    {x : Config (.cash K) scene K α} {a : Site} {β : Type} {f : α → β}
    (h : x.Holds a f) :
    (enc v x).Absorbs (record p f a)


namespace Mill
export Chime.API (enc_as_mask enc_pull enc_shift enc_mix one_le_enc enc_upper enc_safe enc_holds)
end Mill

namespace Bell
export Chime.API (bounded record_move cancel_pi)

namespace Market
export Chime.API (tendsto_cost cost_bound cost_pair cost_pull cost_times cost_pi cost_slide convex)

variable [Chime.API] {p : Nat.Primes} (M : Market p) {α : Type} [Finite α] [Nonempty α]
variable {x y : Bell p (α → Cp p)}

lemma mono (hx : x.Safe) (hy : y.Safe) (h : x ≤ y) : M.cost x ≤ M.cost y := by
  simpa using M.cost_bound hx hy (C := 0) (by simpa)

lemma cost_cash (hx : x.Safe) (C) : M.cost (x * cash C) = M.cost x + C := by
  apply (M.cost_bound (hx.cash_mul C) hx le_rfl).antisymm
  simpa [← sub_eq_add_neg, le_sub_iff_add_le] using
    M.cost_bound hx (hx.cash_mul C) (C := -C) (by simp [mul_assoc,← cash_add])

lemma cost_record (a : Site) : M.cost (record p (@id α) a) = 0 := by
  simpa [(stock_record ..).idem] using M.cost_pair (α:=α) a a

end Market

variable [Chime.API] {p : Nat.Primes} {α : Type} [Finite α] {β : Type}

lemma record_pays (p) (f : α → β) (x y) : Pays (record p f x) (record p f y) :=
  ⟨_, record_move p f x y⟩

lemma safe_id_record (p) (α : Type) [Finite α] (a : Site) :
    (record p (@id α) a).Safe :=
  ⟨record_pays p id a 0, record_pays p id 0 a⟩


lemma upper_record (p) (f : α → β) (a) : (record p f a).Upper :=
  (safe_id_record p α a).upper.mono (record_le p _ (fun _ _ h => congrArg f h))

lemma Safe.move {x : Bell p (α → Cp p)} (h : x.Safe)
    (f : Site ≃ Site) (hf) : (move f hf x).Safe := by
  apply (safe_id_record p α (f 0)).of_pays
  · rw [← move_record _ f hf]; exact Pays.move h.lower f hf
  · rw [← move_record _ f hf]; exact Pays.move h.upper f hf

lemma Safe.slide {x : Bell p (α → Cp p)} (h : x.Safe) (d : Base) :
    (slide d x).Safe := h.move ..

end Bell
end OAI.NumberTheory.BSD.C02
