module

public import OAI.NumberTheory.Beal.Sensor.Signals

/-! Noise readings and recovery. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open World

variable (W : World L.series)

def nIn (x : W.Val R.Random) (u : P.Noise) : W.Val L.R :=
  fun k w => R.noise k (x k w u)

def nOut (x : W.Val R.Random) (i : D) (a : P.Piece i) (j : Fin (N+1)) : W.Val L.R :=
  fun k w => R.noiseCoeff i j a k * R.nIn W x ⟨i,j,a⟩ k w

def nBlock (x : W.Val R.Random) (i : D) (a : P.Piece i) : W.Val L.R :=
  fun k w => R.noiseMix i a k (x k w)

def nMix (x : W.Val R.Random) (i : D) : W.Val L.R :=
  ∑ a, R.nBlock W x i a

variable {W} {x : W.Val R.Random}

theorem nBlock_eq (i : D) (a : P.Piece i) :
    R.nBlock W x i a = ∑ j, R.nOut W x i a j := by
  funext k w
  simp [nBlock, noiseMix, nOut, nIn]

variable [Fintype D]

theorem sees_noiseBase :
    W.Sees R.noiseBase x ↔
      ∀ u, (W.shift (-up (P.level S.h T u))).Assigns (R.atom u) (fun k w => x k w u) := by
  rw [noiseBase, sees_pi]
  exact forall_congr' fun _ => (sees_raise (R.level_nonneg _)).trans sees_bot

theorem typed_nIn (hx : W.Sees R.noiseBase x) (u : P.Noise) :
    W.Typed u.2.2.val (R.nIn W x u) :=
  (assigns_pi.mp hx.assigns u).typed (R.noise_typed u)

theorem at_nIn (hx : W.Sees R.noiseBase x) (u : P.Noise) :
    W.At (up (P.level S.h T u)) (R.nIn W x u) := by
  have h := ((R.sees_noiseBase.mp hx u).zero.map R.noise)
  rw [shift_at, sub_neg_eq_add, zero_add] at h
  exact h

/-- Other pieces are invisible. -/
theorem apart_block (hx : W.Sees R.noiseBase x) (i : D)
    (a b : P.Piece i) (hne : b ≠ a) (f : ℝ → ℝ) :
    W.Has (L.view (focus P i a) .id 0 f) (R.nBlock W x i b) := by
  have ha : a.val.Apart b.val :=
    (P.win i).cut.partition_parts.apart a.property b.property
      (fun h => hne (Subtype.ext h.symm))
  rw [nBlock_eq]
  refine has_sum fun j _ => has_auto_apart ?_ ?_ (focus P i b).le ha
  · exact (R.typed_nIn hx ⟨i,j,b⟩).map (fun k z => R.noiseCoeff i j b k * z)
  · rw [up_zero]
    exact hx.assigns.zero.map (fun k y => R.noiseCoeff i j b k * R.noise k (y ⟨i,j,b⟩))

variable [Profiles]

/-- All noise terms through the cap are automatic. -/
theorem auto_cap (hx : W.Sees R.noiseBase x) (i : D) (a : P.Piece i) :
    W.Has (L.view (focus P i a) .id 0 (R.cap i a)) (R.nMix W x i) := by
  refine has_sum fun b _ => ?_
  by_cases h : b = a
  · subst b
    rw [nBlock_eq]
    exact has_sum fun j _ =>
      has_mul_auto (R.radial_cap _ _) (R.level_nonneg ⟨i,j,a⟩) (R.val_noiseCoeff i j a)
        ((R.typed_nIn hx ⟨i,j,a⟩).mono (focus P i a).le)
        (R.at_nIn hx ⟨i,j,a⟩) (fun r _ => (S.curve T i a).listen_cap r j)
  · exact R.apart_block hx _ _ _ h _

theorem ear_iff (hx : W.Sees R.noiseBase x) (i : D) (a : P.Piece i) (j : Fin (N+1))
    {f : ℝ → ℝ} (hf : Radial 0 f) :
    W.Has (L.view (focus P i a) .id 0 f) (R.nOut W x i a j) ↔
      (W.shift (-up (P.level S.h T ⟨i,j,a⟩))).Has
        (L.win a.val .id 0 (R.ear ⟨i,j,a⟩ f)) (R.nIn W x ⟨i,j,a⟩) :=
  (has_mul_iff (c := focus P i a) hf (R.level_nonneg ⟨i,j,a⟩) (R.val_noiseCoeff i j a)
    ((R.typed_nIn hx ⟨i,j,a⟩).mono (focus P i a).le) (R.at_nIn hx ⟨i,j,a⟩)).trans
      (has_piece_iff (shift_typed.mpr (R.typed_nIn hx ⟨i,j,a⟩)))

theorem sees_noises {f : P.Noise → ℝ → ℝ} (hf : ∀ u, Radial 0 (f u)) :
    W.Sees (R.noises f) x ↔ W.Sees R.noiseBase x ∧
      ∀ i a j, W.Has (L.view (focus P i a) .id 0 (f ⟨i,j,a⟩)) (R.nOut W x i a j) := by
  rw [noises, sees_pi]
  simp only [sees_raise (R.level_nonneg _), noiseRead, sees_read (R.noise_typed _)]
  constructor
  · intro h
    have hb := R.sees_noiseBase.mpr fun u => (h u).1
    exact ⟨hb, fun i a j => (R.ear_iff hb _ _ _ (hf _)).mpr (h ⟨i,j,a⟩).2⟩
  · rintro ⟨hb, h⟩ ⟨i,j,a⟩
    exact ⟨R.sees_noiseBase.mp hb _, (R.ear_iff hb i a j (hf _)).mp (h i a j)⟩

/-- Recover full individual noise readings by supplementing the mix with
the complementary readings. -/
theorem noise_recover (hx : W.Sees (R.noises R.extraMode) x)
    (hs : ∀ i a, W.Has (L.view (focus P i a) .id 0 (R.full i a)) (R.nMix W x i)) :
    W.Sees (R.noises R.winMode) x := by
  obtain ⟨hb, h⟩ := (R.sees_noises R.radial_extra).mp hx
  refine (R.sees_noises R.radial_win).mpr ⟨hb, fun i a j => ?_⟩
  have hc := R.ok.curve i a
  have hBlock := has_of_sum a (hs i a) (fun _ hne => R.apart_block hb _ _ _ hne _)
  let c := S.curve T i a
  -- Hear through full = pay ∪ comp.
  have e : R.winMode ⟨i,j,a⟩ = fun r => max (c.pay j r) (c.comp j r) :=
    funext fun _ => (c.max_pay_comp ..).symm
  rw [e, ← L.view_sup (hc.radial_pay j) (hc.radial_comp j), has_sup]
  refine ⟨?_, h i a j⟩
  -- Through pay, isolate this term of the sum, since the others are
  -- available from their complementary readings.
  rw [nBlock_eq] at hBlock
  refine has_of_sum j (hBlock.mono (L.view_mono (hc.radial_pay j) hc.radial_full
    (fun r _ => c.pay_le_full j r))) ?_
  exact fun k hne => (h i a k).mono
    (L.view_mono (hc.radial_pay j) (hc.radial_comp k) (fun r _ => c.pay_le_comp hne.symm r))

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
