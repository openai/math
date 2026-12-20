module
public import OAI.NumberTheory.EllipticRank.Oscillator.Guest.Corner

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

open Radio

abbrev HalfSlip := Coin ×ᵢ Coin

/-- Two halves of two coins each. -/
abbrev Coupon := HalfSlip ×ᵢ HalfSlip
abbrev DrawSpace (E : EC.Env) := Packet E ×ᵢ Coupon

/-- Read the Packet plus one coupon. -/
abbrev Draw (E : EC.Env) (B : Obj.{0}) := DrawSpace E ⟶ᵢ B

abbrev spool := Qbits 1100000

/-- Depth after snipping the sampler. -/
abbrev snip := Qbits 930

theorem snip_spool : snip ≤ spool := Qbits_strictMono.monotone (by decide)
theorem spool_full : spool ≤ full := Qbits_strictMono.monotone (by decide)

/-- A word of readings using this draw, with fresh coupon at each leaf. -/
@[internal] def coupons (s : Draw E B) : Part E B :=
  ★[n := slips,f := (inferInstance : Nonempty Coupon)](fun j x =>
    s (x.1, if h : j < n then x.2 ⟨j,h⟩ else Classical.choice f))

/-- First block of leaves under a fixed spine entry. -/
@[internal] def samples (s : Draw E B) : Part E B :=
  ★[l := coupons s,w := (2:ℕˢ)^(spool-snip)](fun j => l (w*j))

/-- Conditional laws agree. -/
@[internal] def Twin (s t : Draw E B) :=
  ★(∀ x, law (fun b => s (x,b)) = law (fun b => t (x,b)))

theorem Twin.refl (s : Draw E B) : Twin s s := by standardize; exact fun _ => rfl
theorem Twin.symm {s t : Draw E B} (h : Twin s t) : Twin t s := by
  standardize with h; exact fun _ => (h _).symm

variable {k j : ℕˢ}

theorem stamp_terse (h : j < 2^full) : Terse j := by
  let p : Pipe ⟶ᵢ ℕˢ := ★(Fin.val)
  obtain ⟨x,rfl⟩ : ∃ x, j = p x := by standardize with h; exact ⟨⟨j,h⟩,rfl⟩
  have : Terse x := terse_info (by brief) (by rw [info_pow_two]; trop [hlog_two]) x
  brief

theorem leaf_terse (g : k ≤ full) (h : j < 2^k) : Terse j := by
  apply stamp_terse
  standardize with h g
  exact h.trans_le (Nat.pow_le_pow_right (by norm_num) g)

theorem level_terse (g : k ≤ full) : Terse k := by
  apply stamp_terse
  standardize with g
  norm_num
  exact lt_of_le_of_lt g Nat.lt_two_pow_self

theorem spool_count : slips = 2^spool := slips_eq

theorem coupon_wide {s : Draw E B} (b : WideArrow s) (h : j < 2^spool) :
    WideArrow (coupons s j) := by brief [leaf_terse spool_full h]

/-- Spectator-based evaluation of the coupon word at full sampler depth. -/
def Console.sample (c : Console E V) (s : Draw E B) := c.play spool (coupons s)

@[legal] theorem Console.legal_sample [Oven V] (c : Console E V) :
    Legal (fun B (s : Draw E B) => c.sample s) := by unfold sample; legal
