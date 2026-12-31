module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.ScalarGood.Invoice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cup.Cubit

/-!
# The scalar projection estimate

We work with a Cadre presented on sensors (Plate).

Project an integer pulse of small radius `r`, *first* at an auxiliary
modulus `n` just over `ℓ+2r`. The price to bound this projection by `ℓ/2`
can be controlled since our allowed cost covers the projected box
volume times `log n - log ℓ`: the *ball*
of that radius already consumes entropy at least this volume times
`log ℓ` (use the alphabet of size ℓ).

After paying, we can read even the discrepancy of the two small labels
without wraps at modulus n. Thus we win smallness of the projection at
the originally requested modulus m, whether larger or smaller.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cup

open Color Label Studio Set

private theorem parameters {r H : ℝ} (hr : 1 ≤ r) (hH : 2 ≤ H) :
    ∃ ℓ n : ℕ, 0 < ℓ ∧ 0 < n ∧ 2*(r + ℓ/2) < n ∧ (ℓ:ℝ)/2 ≤ H^(2:ℝ)*r ∧
      Real.log n ≤ 2/H + Real.log ℓ := by
  have r₀ : 0 < r := by linarith
  have H₀ : 0 < H := by linarith
  let ℓ := ⌈2*H*r⌉₊
  have l : 2*H*r ≤ ℓ := Nat.le_ceil _
  have u : (ℓ:ℝ) < 2*H*r + 1 := Nat.ceil_lt_add_one (by positivity)
  let n := ℓ + ⌊2*r⌋₊ + 1
  have ln : 2*r + ℓ < n := by
    unfold n; push_cast
    linarith [Nat.lt_floor_add_one (2*r)]
  have lp : (0:ℝ) < ℓ := lt_of_lt_of_le (by positivity) l
  have np : (0:ℝ) < n := by linarith
  refine ⟨ℓ, n, Nat.cast_pos.mp lp, Nat.cast_pos.mp np, by linarith, ?_, ?_⟩
  · rw [Real.rpow_two]
    have a : H*r ≤ H^2*r/2 := by
      linarith only [mul_le_mul_of_nonneg_right hH (mul_pos H₀ r₀).le]
    linarith only [a, u, mul_le_mul hH hr (by norm_num) H₀.le]
  · rw [← sub_le_iff_le_add, ← Real.log_div np.ne' lp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos np lp)).trans ?_
    rw [div_sub_one lp.ne', div_le_div_iff₀ lp H₀]
    have hi : (n:ℝ) - ℓ ≤ 4*r := by
      unfold n; push_cast
      linarith [Nat.floor_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) r₀.le)]
    linarith only [l, mul_le_mul_of_nonneg_right hi H₀.le]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable (D : Cadre K)
variable {R : Type} [CommRing R] [Module D.E.R R] [Stage D.E R]
variable (Q : Subring R) [Safe D.E Q]

local notation "Z" m:max => Coef.of (ZMod m)

/-- A presentation of scalar box spaces on sensors. -/
structure Plate where
  sensor : (ℕ →₀ Pole K) → Subring R
  quiet : ∀ d, Q ≤ sensor d
  emit : ∀ m [NeZero m], D.M (Z m) →ₗ[D.E.R] Color Q (ZMod m)
  inj : ∀ m [NeZero m], Function.Injective (emit m)
  range : ∀ d m [NeZero m], emit m '' (D.X (Z m) d : Set _) = part Q (sensor d) (ZMod m)

namespace Plate

variable {D Q} (P : Plate D Q)
variable {d v w : ℕ →₀ Pole K} {m n : ℕ} [NeZero m] [NeZero n]
variable {r H : ℝ} {t : Label R ℤ}

/-- Bounded on the sensor. -/
def ball (d) (m : ℕ) [NeZero m] (r : ℝ) : Set (D.X (Z m) d) :=
  {x | Bounded (P.sensor d) r (P.emit m x.val)}

theorem mem_ball {x : D.X (Z m) d} :
    x ∈ P.ball d m r ↔
      ∃ t, Meas (P.sensor d) t ∧ Near r t ∧ intOf Q m t = P.emit m x.val :=
  Iff.rfl

theorem emit_iff (x) :
    P.emit m x ∈ part Q (P.sensor d) (ZMod m) ↔ x ∈ D.X (Z m) d := by
  have h := (P.inj m).preimage_image (D.X (Z m) d : Set _)
  rw [P.range] at h
  exact Set.ext_iff.mp h x

theorem realize (m : ℕ) [NeZero m] (ht : Meas (P.sensor d) t) :
    ∃ x : D.X (Z m) d, intOf Q m t = P.emit m x.val := by
  have : intOf Q m t ∈ P.emit m '' (D.X (Z m) d : Set _) := by
    rw [P.range]
    exact mem_part.mpr ⟨_, ht.map Int.cast, rfl⟩
  obtain ⟨x, hx, e⟩ := this
  exact ⟨⟨x, hx⟩, e.symm⟩

theorem move {x : D.X (Z m) d}
    (h : intOf Q m t = P.emit m x.val) (g : D.E.M) :
    intOf Q m (act D.E g t) = P.emit m (g • x).val := by
  rw [intOf_act, h]
  exact (D.E.equivar_linearMap (P.emit m) g x.val).symm

theorem small {x : D.X (Z m) d} (ht : Near r t)
    (he : intOf Q m t = P.emit m x.val) : x ∈ P.ball d m r :=
  bounded_of_near ((P.emit_iff _).mpr x.prop) (P.quiet d) ht he

theorem stable : D.E.Stable (P.ball d m r) := by
  intro g x hx
  obtain ⟨_, _, ht, he⟩ := P.mem_ball.mp hx
  exact P.small (ht.act D.E g) (P.move he g)

theorem half (x : D.X (Z m) d) : x ∈ P.ball d m (m/2) :=
  bounded_half ((P.emit_iff _).mpr x.prop)

/-- Ball entropy by transferring labels of width `m` to modulus `n`. -/
theorem entropy (d) (h : 2*((m:ℝ)/2) < n) :
    D.E.length (D.X (Z m) d) ≤ D.E.h (P.ball d n (m/2)) {0} := by
  apply D.E.h_le.mpr
  intro x _
  obtain ⟨t, ht, hn, he⟩ := P.mem_ball.mp (P.half x)
  obtain ⟨y, hy⟩ := P.realize n ht
  refine le_trans (D.E.valid.anti ?_) (D.E.le_h (P.small hn hy) {0})
  rintro g (hg : g • y = 0)
  change g • x = 0
  have hq : Meas Q (act D.E g t) := by
    apply (hn.act D.E g).meas h
    rw [← of_eq_zero, ← intOf_apply, P.move hy, hg, ZeroMemClass.coe_zero, map_zero]
  apply Subtype.ext
  apply P.inj m
  rw [← P.move he, intOf_apply, ZeroMemClass.coe_zero, map_zero]
  exact of_eq_zero.mpr (hq.map _)

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
variable {rates : Rates K} (h : D.Equipped rates)
include h

private theorem length (d) (m : ℕ) [NeZero m] :
    D.E.length (D.X (Z m) d) = ENNReal.ofReal (Real.log m * boxVol D.b d) := by
  rw [h.box_length, show Nat.card (Z m) = m from Nat.card_zmod _]

theorem force (x : D.X (Z n) d) (hmn : 2*((m:ℝ)/2) < n)
    (hp : Real.log n ≤ 2/H + Real.log m) (hH : 0 ≤ H) :
    D.E.Force (2*boxVol D.b d/H) (fun g => g • x ∈ P.ball d n (m/2)) := by
  have v : 0 ≤ boxVol D.b d :=
    finprod_nonneg fun i => div_nonneg (le_max_right ..) (D.pos i).le
  have f : 0 ≤ 2*boxVol D.b d/H := by positivity
  have ne : (P.ball d n (m/2)).Nonempty := by
    refine ⟨0, ?_⟩
    change Bounded _ _ _
    rw [ZeroMemClass.coe_zero, map_zero]
    exact Bounded.zero (by positivity)
  refine .of_h f ?_ (mem_univ x)
  have e := D.E.h_add_h ⊤ P.stable ne (subset_univ _)
  rw [D.E.length_top, length h] at e
  have q := P.entropy d hmn
  rw [length h] at q
  apply (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
  refine le_trans (add_le_add le_rfl q) (e.le.trans ?_)
  refine le_trans ?_ (ENNReal.ofReal_add_le)
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right hp v).trans ?_
  rw [add_mul, div_mul_eq_mul_div]

variable {i : ℕ} {a p : Pole K}

/-- Cut test on a pair of labels. -/
theorem cut_iff (s : BoxSplit D.b i a p v d w)
    {x : D.X (Z m) v} {y : D.X (Z m) d} {u : Label R ℤ}
    (hx : intOf Q m t = P.emit m x.val) (hy : intOf Q m u = P.emit m y.val) :
    D.boxCut _ v d w x = y ↔
      Meas (P.sensor w) ((t-u).map (Int.cast : ℤ → ZMod m)) := by
  rw [← of_mem_part (P.quiet w), ← intOf_apply, map_sub, hx, hy, ← map_sub,
    P.emit_iff, h.box_cut_iff s]

theorem cut (s : BoxSplit D.b i a p v d w) (hr : 1 ≤ r) (hH : 2 ≤ H)
    {x : D.X (Z m) v} (hx : x ∈ P.ball v m r) :
    D.E.Force (2*boxVol D.b d/H) (fun g =>
      g • D.boxCut _ v d w x ∈ P.ball d m (H^(2:ℝ)*r)) := by
  obtain ⟨ℓ, n, hℓ, hn, hgap, hb, hp⟩ := parameters hr hH
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨t, ht, tr, tx⟩ := P.mem_ball.mp hx
  obtain ⟨z, tz⟩ := P.realize n ht
  refine (P.force h (D.boxCut _ v d w z)
    (by linarith only [hgap, hr]) hp (by linarith only [hH])).imp fun g hg => ?_
  rw [← D.E.equivar_linearMap] at hg ⊢
  obtain ⟨u, hu, ur, uz⟩ := P.mem_ball.mp hg
  have hd : Meas (P.sensor w) (act D.E g t - u) :=
    ((tr.act D.E g).sub ur).meas hgap ((P.cut_iff h s (P.move tz g) uz).mp rfl)
  obtain ⟨y, uy⟩ := P.realize m hu
  rw [(P.cut_iff h s (P.move tx g) uy).mpr (hd.map _)]
  exact P.mem_ball.mpr ⟨u, hu, fun p => (ur p).trans hb, uy⟩

theorem scalarGood : D.ScalarGood P.ball where
  rise _ l m _ _ _ x := by
    constructor <;> intro hx <;> obtain ⟨_, _, ht, he⟩ := P.mem_ball.mp hx
    · rw [h.box_rise l] at he
      exact P.small ht he
    · apply P.small ht
      rw [h.box_rise l, he]
  cut := ⟨2, by norm_num, fun s _ _ _ _ hr hH _ hx => P.cut h s hr hH hx⟩

end Plate
end OAI.NumberTheory.Langlands.BlochKato.TP.Cup
