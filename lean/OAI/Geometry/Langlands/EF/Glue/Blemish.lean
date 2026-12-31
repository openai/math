module

public import OAI.Geometry.Langlands.EF.Glue.Kernel
public import OAI.Geometry.Langlands.EF.Glue.Flaw
public import OAI.Geometry.Langlands.EF.Tag.API
import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
# Through the assembly link
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Glue

variable {s : Scale} {k m : ℕ} {β : Type} [Bits β]

def miss (w : Shell s k β) (o : Tag.Output s k β) (y : Pins s k β) : ℚ :=
  (∏ᶠ i, (w.R (y i) : ℚ)) - o.eval y

def blemish (w : Shell s k β) (o : Tag.Output s k β) (d : Code s)
    (a : Dial s) (p : State s) (r : Frame s k) : ℚ :=
  H w r d a p - ∑ᶠ τ, B o.coeff τ * T w o.body r d a p τ

variable (w : Shell s k β) (o : Tag.Output s k β) (d : Code s) (a : Dial s) (p : State s)

theorem blemish_eq (r : Frame s k) :
    blemish w o d a p r = ∑ᶠ y, w.link a (port r d p) y * miss w o y := by
  simp only [blemish, H, Assembly.Kit.eval, FS.intCast_sum, Int.cast_mul,
    FS.intCast_prod, miss, mul_sub, FS.sum_sub]
  congr 1
  simp only [T, FS.mul_sum, Tag.Output.eval]
  rw [FS.sum_comm]
  refine finsum_congr fun y => finsum_congr fun τ => ?_
  rw [B, FS.sum_mul]
  exact finsum_congr fun j => mul_left_comm ..

def shyness (s : Scale) (m : ℕ) : ℕ := s.e / 2^m

variable {r₀ : ℝ} {b n : ℤ}

theorem blemish_flaw (he : Tag.Err s k r₀ b n (miss w o)) (ha : w.Legal m a) :
    Flaw (r₀ + 2*k*shyness s m) (b + shyness s m) (n - shyness s m) (blemish w o d a p) := by
  classical
  obtain ⟨ι, _, hn, t, ht⟩ := ha (payload d p)
  let readout (i : ι) (r : Frame s k) :=
    if ∀ j, (t i).mask j (r j) then miss w o ((t i).args (fun l j => r j l)) else 0
  suffices blemish w o d a p = (fun r => ∑ᶠ i, readout i r) by
    rw [this]
    refine Flaw.sum hn fun i => ?_
    have ho : Flaw r₀ b n (fun x : Axis k → Tag.Workers s → BitVec s.r =>
        miss w o (fun j => (fun a => x a j, (t i).side j))) := he (t i).side
    exact ho.test (t i).rail (t i).mask
  funext r
  specialize ht (fun l j => r j l)
  change ∀ y, w.link a (port r d p) y = _ at ht
  simp only [blemish_eq, ht, FS.intCast_sum, FS.sum_mul]
  rw [FS.sum_comm]
  refine finsum_congr fun i => ?_
  rw [finsum_eq_single _ ((t i).args (fun l j => r j l))]
  · dsimp only [readout]
    simp only [and_true]
    split
    · next h => rw [ite_eq_left (by exact h), Int.cast_one, one_mul]
    · next h => rw [ite_eq_right (by exact h), Int.cast_zero, zero_mul]
  · intro y hy
    simp [hy]

end OAI.Geometry.Langlands.EF.Glue
