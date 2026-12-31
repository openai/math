module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BeaconAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Grid
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Bootstrap

/-! # Beacon uniformity -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

open CategoryTheory Filter

variable {C : TriCat.{0}} {P : ℝ → Price C} {G : Grid} {a : Bow C} {f : C → ℝ}
  {s r u p M c δ : ℝ} {j g k : ℕ}

lemma Socket.scales (w : Socket P g a r s) (h : Passive a f s)
    (hu : 1 ≤ u) (hj : 0 < j) (hf : r*(128*j)^g ≤ u) :
    Scales (P u) (a^j) f (s^j) where
  pos := pow_pos w.pos j
  z X := by
    suffices ∀ k : ℕ, (P u).Z ((a^k).A.obj X) = s^k • (P u).Z X from this j
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Bow.mul_A, Functor.comp_obj, w.z _ hu, ih, pow_succ' s, smul_smul]
  reading X := by
    suffices ∀ k : ℕ, f ((a^k).A.obj X) = s^k * f X from this j
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Bow.mul_A, Functor.comp_obj, h, ih, pow_succ' s, mul_assoc]
  rank p X hx := by
    suffices ∀ k : ℕ, ρ (P u) a j p ((a^k).A.obj X) = s^k * ρ (P u) a j p X from this j
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Bow.mul_A, Functor.comp_obj,
        w.rank u hu j hj hf _ (p+1/2+0) (by linarith) _ ((sends_source (w.src _ hu) k).low hx.2),
        ih, pow_succ' s, mul_assoc]

/-- Restart the hierarchy at height `b^i`. -/
lemma Rate.raise (h : Rate P g a r) (hu : 1 ≤ u) :
    Rate (fun x => P (u*x)) g a (r/u) where
  nonneg := div_nonneg h.nonneg (by linarith)
  src _ hx := h.src _ (one_le_mul_of_one_le_of_one_le hu hx)
  loss x δ hx hd hd' hr := h.loss _ _ (one_le_mul_of_one_le_of_one_le hu hx) hd hd'
    (by rw [mul_comm u, ← mul_assoc]; exact (div_le_iff₀ (by linarith)).mp hr)

lemma Grid.ready.raise (hp : G.ready P) (hu : 1 ≤ u) :
    G.ready (fun x => P (u*x)) := fun x hx => by
  dsimp only
  rw [← mul_assoc]
  exact hp _ (one_le_mul_of_one_le_of_one_le hu hx)

lemma Beacon.rough (h : Beacon P G a f) (i : ℕ) (hj : 0 < j) :
    Rough (G.run (fun x => P (G.b^i * x))) G.s (a^j) f := by
  obtain ⟨r,c,b⟩ := h
  intro e he
  refine ⟨2 * 2^G.s, by positivity, ?_⟩
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (c * 2^i) (by norm_num : (1:ℝ) < 2)
  filter_upwards [G.fast_eventually (r * (256*j)^G.g), eventually_ge_atTop k] with n hn hnk
  unfold Grid.run
  dsimp only
  rw [← pow_add, ← pow_mul]
  have room : r * (256 * ↑(j * 2^n))^G.g ≤ G.b^(i+G.s*n) := by
    push_cast
    rw [← mul_assoc, mul_pow, ← mul_assoc]
    exact hn.trans (pow_le_pow_right₀ G.base.le (by omega))
  refine (b _ _ (by positivity) room).mono le_rfl ?_ (by positivity)
  rw [pow_add, ← mul_assoc, mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_right
    (hk.le.trans (pow_le_pow_right₀ (by norm_num) hnk)) (by positivity)

/-- Auto-sharpening of Beacon: only needs a reasonable mass bound at the
starting height, pricing, passive behavior and the charge law. -/
theorem Lamp.beam (l : Lamp P G a f s) (hp : G.ready P)
    (w : Socket P G.g a r s)
    (hm : 0 < M) (hb : ∀ X, |f X| ≤ M * (P 1).mass X) :
    Beam P G a f r (cost G.s * M) (1/8) := by
  intro i j hj hr
  have hi := G.one_pow i
  let Ps := G.run (fun x => P (G.b^i * x))
  suffices Sharp Ps G.s (a^j) f (cost G.s * (M * 2^i)) by
    simpa [Ps, Grid.run, mul_assoc] using this 0
  have raised := w.toRate.raise hi
  have fits : G.Fits (r / G.b^i) j := by
    refine ⟨hj, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), one_mul]
    exact hr
  refine bootstrap (raised.ladder fits (hp.raise hi))
    l.charge ?_ (by positivity) ?_ (l.beacon.rough i hj)
  · intro n
    rw [← pow_mul]
    refine ⟨_, w.scales l.passive
      (one_le_mul_of_one_le_of_one_le hi (G.one_pow _)) (by positivity) ?_⟩
    have h := G.room fits raised.nonneg n (Nat.le_succ n) le_rfl
    rwa [div_mul_eq_mul_div, div_le_iff₀ (by linarith), mul_comm (G.b^(G.s*n))] at h
  · intro X
    simp only [Ps, Grid.run, pow_zero, mul_one, mul_assoc]
    exact (hb X).trans (mul_le_mul_of_nonneg_left (G.mass_growth hp i X).2 hm.le)

lemma Lamp.quick (l : Lamp P G a f s) (hp : G.ready P) (w : Socket P G.g a r s)
    (hb : ∀ X, |f X| ≤ (P 1).mass X) (hc : cost G.s ≤ c)
    (hk : r * (256*k)^G.g ≤ 1)
    (drift : ∀ X, |f (a.T.obj X) - f X| ≤ δ * (P 1).mass X) :
    Quick (P 1) a δ c k f where
  charge := l.charge
  unit := hb
  drift := drift
  signal j hj hj' := by
    have room : r * (256*j)^G.g ≤ G.b^0 := by
      rw [pow_zero]
      refine le_trans ?_ hk
      gcongr
      exact w.nonneg
    have e := l.beam hp w zero_lt_one (by simpa using hb) 0 j hj room
    simp only [pow_zero, mul_one] at e
    exact e.mono le_rfl hc le_rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

/-! # Linear operations and closure on Beacon lamps -/


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
open Filter Topology

variable {C : TriCat.{0}} {P : ℝ → Price C} {G : Grid} {a : Bow C} {f g : C → ℝ}
  {s r r' c c' l l' M : ℝ}

lemma Beam.weaken (h : Beam P G a f r c l) (hr : r ≤ r') (hc : c ≤ c') (hl : l ≤ l') :
    Beam P G a f r' c' l' := fun i j hj hj' =>
  (h i j hj ((mul_le_mul_of_nonneg_right hr (by positivity)).trans hj')).mono hl
    (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl

lemma Beam.beacon (h : Beam P G a f r c l) (hl : l ≤ 7/16) :
    Beacon P G a f := ⟨_,_,h.weaken le_rfl le_rfl hl⟩

lemma Beam.smul (h : Beam P G a f r c l) (x : ℝ) :
    Beam P G a (x • f) r (|x| * c) l := by
  intro i j hj hj' p X hx
  have w := mul_le_mul_of_nonneg_left (h i j hj hj' hx) (abs_nonneg x)
  simpa [abs_mul, mul_assoc] using w

lemma Beacon.smul (h : Beacon P G a f) (x : ℝ) :
    Beacon P G a (x • f) := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,h.smul x⟩

lemma Beam.zero : Beam P G a 0 r 0 l := by
  intro i j _ _ p X _
  simp

lemma Beacon.zero : Beacon P G a 0 := ⟨0,_,Beam.zero⟩

lemma Beam.add (h : Beam P G a f r c l) (k : Beam P G a g r c' l) :
    Beam P G a (f+g) r (c+c') l := by
  intro i j hj hj' p X hx
  rw [Pi.add_apply]
  linarith only [h i j hj hj' hx,k i j hj hj' hx,abs_add_le (f X) (g X)]

lemma Beacon.add (h : Beacon P G a f) (k : Beacon P G a g) :
    Beacon P G a (f+g) := by
  obtain ⟨r,_,h⟩ := h
  obtain ⟨r',_,k⟩ := k
  exact ⟨max r r',_, (h.weaken (le_max_left ..) le_rfl le_rfl).add
    (k.weaken (le_max_right ..) le_rfl le_rfl)⟩

lemma Lamp.zero : Lamp P G a 0 s :=
  ⟨fun _ _ _ _ => by simp, Beacon.zero, fun _ => by simp⟩

lemma Lamp.smul (h : Lamp P G a f s) (x : ℝ) :
    Lamp P G a (x • f) s where
  charge := fun _ _ _ t => by simp [h.charge t, mul_add]
  beacon := h.beacon.smul x
  passive := fun X => by simp [h.passive X, mul_left_comm]

lemma Lamp.add (h : Lamp P G a f s) (k : Lamp P G a g s) :
    Lamp P G a (f+g) s where
  charge := fun _ _ _ t => by simp [h.charge t, k.charge t]; abel
  beacon := h.beacon.add k.beacon
  passive := fun X => by simp [h.passive X,k.passive X,mul_add]

/-- The linear space of lamps. -/
@[expose] def lamps (P : ℝ → Price C) (G : Grid) (a : Bow C) (s : ℝ) :
    Submodule ℝ (C → ℝ) where
  carrier := { f | Lamp P G a f s }
  add_mem' := Lamp.add
  zero_mem' := Lamp.zero
  smul_mem' x _ h := Lamp.smul h x

lemma Lamp.neg (h : Lamp P G a f s) :
    Lamp P G a (-f) s := (lamps P G a s).neg_mem h

lemma Lamp.sub (h : Lamp P G a f s) (k : Lamp P G a g s) :
    Lamp P G a (f - g) s := (lamps P G a s).sub_mem h k

lemma Lamp.sum {ι : Type*} {t : Finset ι} {F : ι → C → ℝ} (h : ∀ i ∈ t, Lamp P G a (F i) s) :
    Lamp P G a (∑ i ∈ t, F i) s := (lamps P G a s).sum_mem h

variable {ι : Type*} {F : ι → C → ℝ} {v : Filter ι} [v.NeBot]

lemma Beam.limit (h : ∀ᶠ i in v, Beam P G a (F i) r c l)
    (lim : ∀ X, Tendsto (F · X) v (𝓝 (f X))) : Beam P G a f r c l := by
  intro i j hj hj' p X hx
  exact le_of_tendsto (lim X).abs (h.mono fun _ w => w i j hj hj' hx)

/-- On a fixed mass ball lamps are closed in the pointwise topology. -/
lemma Lamp.limit (h : ∀ᶠ i in v, Lamp P G a (F i) s) (hp : G.ready P)
    (w : Socket P G.g a r s)
    (hm : 0 < M) (hb : ∀ᶠ i in v, ∀ X, |F i X| ≤ M * (P 1).mass X)
    (lim : ∀ X, Tendsto (F · X) v (𝓝 (f X))) : Lamp P G a f s where
  charge := fun X Y Z t => tendsto_nhds_unique_of_eventuallyEq (lim Y) ((lim X).add (lim Z))
    (h.mono fun _ ht => ht.charge t)
  beacon := (Beam.limit ((h.and hb).mono fun _ k => k.1.beam hp w hm k.2) lim).beacon (by norm_num)
  passive X := tendsto_nhds_unique_of_eventuallyEq (lim _) ((lim X).const_mul s)
    (h.mono fun _ ht => ht.passive X)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
