module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.ReelsAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Infusion.Infuse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rendered
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Fugue

/-!
# Activating reels using the unary cuts and comparison

We convert the pulse facts and estimates
(especially for the Archimedean elliptic gauges) into the abstraction
used by the volume contradiction. To have the comparison from pairs of
scalar gauges available over a family of rectangles, we can use a spare
axis. For the preparation estimate see `Infusion.bottle`.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Studio

section

variable {E : Point} {R Y : Reel E} {V : ℝ} {k l : ℕ}

private lemma pow_bound (d : l ≤ k) (r : ℝ) (hr : 0 ≤ r) : l * r ≤ 2 ^ k * r :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast d.trans (Nat.lt_two_pow_self.le)) hr

private lemma price_twin (a : R.Price l (l*V)) (p : R.Mists) (v : 0 ≤ V)
    (d : 2*l ≤ k) : (R.copies Bool).Price k (k*V) := by
  refine (a.copies Bool).up (p.copies Bool) (by omega) ?_
  rw [Fintype.card_bool, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast d) v

private lemma swept {g : R.Readout Y} (a : Infusion g k (k*V)) (v : 0 ≤ V)
    (p : Y.Price l (l*V)) (s : Y.Stamp l (l*V)) (d : l ≤ k) :
    Spins.On Y (3*k) (↑(3*k)*V) := by
  have h : l ≤ 3*k := by omega
  have m : l*V ≤ ↑(3*k)*V :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) v
  refine ⟨a.right, p.up a.target h m, s.up a.target h m,
    a.bottle.up a.target le_rfl ?_, a.target⟩
  rw [← mul_assoc, Nat.cast_mul, Nat.cast_ofNat]
  gcongr
  norm_num

private lemma band (J : Type) [Fintype J] (v : 0 ≤ V)
    (a : Spins.On Y k (k*V)) :
    Spins.On (Y.copies J) ((Fintype.card J+1)*k) (↑((Fintype.card J+1)*k)*V) := by
  refine (a.copies J).up (Nat.le_mul_of_pos_left _ (by omega)) ?_
  rw [← mul_assoc, Nat.cast_mul, Nat.cast_add]
  gcongr
  simp

end

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {b : ℕ → ℝ} {x : ℕ} {f : Pin → ℕ →₀ Pole K}

private lemma freshEye (r : Rendered b) (s : Spins b x f) :
    ∃ z, b z = 1 ∧ ∀ v, f v z = 0 := by
  obtain ⟨z, hz, ne⟩ := r.one.exists_notMem_finset (insert x (f 0).support)
  rw [Finset.mem_insert, Finsupp.mem_support_iff, not_or, not_not] at ne
  refine ⟨z, hz, fun v => ?_⟩
  rw [s.step v, Finsupp.add_apply, Finsupp.single_eq_of_ne ne.1, ne.2, add_zero]

private lemma vols_eq (bp : ∀ i, 0 < b i) (s : Spins b x f)
    {u} (p : 0 < span u) (c : ℕ) :
    c * boxVol b (f 0) * span u = c * boxVol b (f u) := by
  rw [s.vol bp u p.le, mul_assoc, mul_comm (boxVol ..)]

private lemma vols_le (bp : ∀ i, 0 < b i) (s : Spins b x f)
    {u} (p : 0 < span u) {c k : ℕ} (l : c ≤ k) :
    c * boxVol b (f u) ≤ k * boxVol b (f 0) * span u := by
  rw [vols_eq bp s p]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (vol_nonneg bp _)

end

open Set

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {D : Cadre K} {dye : D.Pigment}
  {B : Braid D dye} {T : TanShift D.E} {x : ℕ} {f : Pin → ℕ →₀ Pole K}

section
variable {u} {O : Octave D u}

private lemma mists : (solo O T x f).Mists :=
  fun _ _ => ⟨O.cloud T _, fun _ _ => rfl⟩

private lemma splits (e : O.Sounds T) (s : Spins D.b x f) : (solo O T x f).Splits where
  refl _ w := e.rise_refl (s.above w.le)
  transit w uv vw := e.rise_trans (s.above w.le) (s.mono uv) (s.mono vw)
  left c y := (e.cut_iff (s.split c) ..).mpr ⟨0, (map_zero _).trans (sub_self _).symm⟩
  zero {v u p} c _ y := by
    change O.cut T _ _ _ y = 0 ↔ ∃ z, O.rise T (f (v-p)) (f v) z = y
    erw [e.cut_iff (s.split c), s.sub, map_zero, sub_zero, LinearMap.mem_range]

private lemma price (e : O.Sounds T) (s : Spins D.b x f) (bp : ∀ i, 0 < D.b i) :
    (solo O T x f).Price O.loudness (O.loudness * boxVol D.b (f 0)) where
  cut c r H hr q := by
    rw [vols_eq bp s c.pos]
    exact e.cut_bound (s.split c) q r hr.le
  rise w uv r hr y hy := by
    exact (O.cloud T _).mono (Real.toNNReal_le_toNNReal (pow_bound le_rfl r hr.le))
      (e.rise_ball (s.above w.le) (s.mono uv) hr.le hy)

end

private lemma stamp (e : B.Endorsed T) (s : Spins D.b x f) (bp : ∀ i, 0 < D.b i) :
    (solo B.strings T x f).Stamp B.loudness (B.loudness * boxVol D.b (f 0)) := by
  intro W hW v w p c d r H hr q
  obtain ⟨g, hg, hw, mem⟩ := s.grid w c d
  have w' : 0 < span v := by rw [w]; exact_mod_cast show 0 < W by omega
  have spl (a) (m : a ∈ g) : BoxSplit D.b x (Pole.pin K (v-0)) a (f v) (f 0)
      (f v - Finsupp.single x a) := by
    obtain ⟨i, rfl⟩ := mem _ m
    exact s.split (c i)
  rw [vols_eq bp s w']
  refine (T.target.h_mono ?_ subset_rfl).trans (e.multi (s.above w'.le) hg hw spl hr.le q)
  intro y hy a m
  obtain ⟨i, rfl⟩ := mem _ m
  exact hy i

private lemma infuse
    (e : B.Endorsed T) (t : B.Tuned T)
    (s : Spins D.b x f) (bp : ∀ i, 0 < D.b i)
    {z n C : ℕ} (p : B.Fugue T z n C) (hz : ∀ v, f v z = 0)
    {k : ℕ} (d : C ≤ k) (d' : 2 * B.keys.loudness ≤ k) :
    Infusion (R := (solo B.keys T x f).copies Bool) (Y := solo B.strings T x f)
      (fun v => p.beta (f v)) k (k * boxVol D.b (f 0)) where
  nn := mul_nonneg (Nat.cast_nonneg _) (vol_nonneg bp _)
  left := (splits t.toSounds s).copies Bool
  right := splits e.toSounds s
  source := mists.copies Bool
  target := mists
  price := price_twin (price t.toSounds s bp) mists (vol_nonneg bp _) d'
  reflect w uv r hr := by
    intro y hy i
    have b := t.reflect (s.above w.le) (s.mono uv) hr.le (hy i)
    exact (B.keys.cloud T _).mono (Real.toNNReal_le_toNNReal (pow_bound (by omega) r hr.le)) b
  natural := fun _ _ w uv y =>
    (p.rise (hz _) (hz _) (s.above w.le) (s.mono uv) y).symm
  ker _ _ _ y hy := p.inj (hz _) y (fun i => (B.keys.cloud T _).bounded (hy i))
  prepare w r _ :=
    (p.reverse (hz _) r.toNNReal).trans (ENNReal.ofReal_le_ofReal (vols_le bp s w d))
  forward w r H hr q := by
    have hh : 1 ≤ H := by linarith
    refine (T.target.h_mono subset_rfl ?_).trans ((p.forward (hz _) q r hr.le).trans ?_)
    · exact preimage_mono ((B.cloud T _).mono (Real.toNNReal_le_toNNReal (by gcongr)))
    · exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (vols_le bp s w d) (by linarith))

public theorem spinner_of (e : B.Endorsed T) (t : B.Tuned T)
    (a : B.Crossed T) (r : Rendered D.b)
    (J : Type) [Fintype J] : Spinner B T J := by
  obtain ⟨C, hC, g⟩ := a 2 le_rfl dvd_rfl
  let k := C + 2 * B.keys.loudness + B.loudness
  have hk : 0 < k := by unfold k; omega
  refine ⟨(Fintype.card J+1)*(3*k), by positivity, fun x f s => ?_⟩
  obtain ⟨z, u, hz⟩ := freshEye r s
  obtain ⟨p⟩ := g z u
  have d := infuse e t s D.pos p hz (k := k) (by unfold k; omega) (by unfold k; omega)
  have v := vol_nonneg D.pos (f 0)
  exact band J v (swept d v (price e.toSounds s D.pos) (stamp e s D.pos) (Nat.le_add_left ..))

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit
