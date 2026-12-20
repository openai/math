module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Template
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Train

/-!
# Batching on a finite grid
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open OAI.NumberTheory.Transcendence Schanuel TensorPrice
open Filter
open scoped Classical

namespace Request

variable {S D : Type}

variable (r : Request S D) {n : ℕ}

instance small [Fintype D] [Finite S] (q : ℕ) : Finite {r : Request S D // r.mass ≤ q} :=
  Finite.of_injective
    (fun r => (r.val.edge,
      (fun i => (⟨r.val.width i, Nat.lt_succ_of_le ((r.val.width_le i).trans r.prop)⟩
        : Fin (q + 1))),
      (⟨r.val.mark, Nat.lt_succ_of_le (r.val.mark_le.trans r.prop)⟩ : Fin (q + 1))))
    (by
      rintro ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩
      simp [funext_iff])

lemma tiny [Fintype D] (h : r.mass = 0) : r.width = 0 :=
  funext fun i => Nat.eq_zero_of_le_zero (h ▸ r.width_le i)

/-- Single demand bit. -/
def unit (e : D → Bool → S) [DecidableEq D] (i : D) : Request S D :=
  ⟨e, Pi.single i 1, 0⟩

lemma unit_mass [Fintype D] (e : D → Bool → S) [DecidableEq D] (i : D) :
    (unit e i).mass = 1 := by simp [unit, mass, Pi.single_apply]

/-- Scale down rounding widths and mark down. -/
def base (n : ℕ) : Request S D :=
  ⟨r.edge, fun i => r.width i / n, r.mark / n⟩

/-- Remainder request for per-bit fallback. -/
def rest (n : ℕ) : Request S D :=
  ⟨r.edge, fun i => r.width i % n, 0⟩

lemma grid (n : ℕ) :
    n • (r.base n).width + (r.rest n).width = r.width :=
  funext fun _ => Nat.div_add_mod _ _

lemma base_width (n : ℕ) (i) : n * (r.base n).width i ≤ r.width i :=
  Nat.mul_div_le _ _

lemma base_mark (n : ℕ) : n * (r.base n).mark ≤ r.mark :=
  Nat.mul_div_le _ _

lemma base_mass [Fintype D] (n : ℕ) : n * (r.base n).mass ≤ r.mass := by
  rw [mass, mul_add, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun i _ => r.base_width n i) (r.base_mark n)

lemma near_mark (hn : 0 < n) : r.mark ≤ n * (r.base n).mark + n :=
  (Nat.div_add_mod r.mark n).symm.le.trans (add_le_add le_rfl (Nat.mod_lt _ hn).le)

lemma rest_qty [Fintype D] (hn : 0 < n) : qty (r.rest n).width ≤ Fintype.card D * n := by
  simpa [rest, qty] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (Nat.mod_lt (r.width i) hn).le))

lemma scale_scale (a b) : (r.scale a).scale b = r.scale (b * a) := by
  simp [scale, mul_assoc, mul_smul]

end Request

lemma eventually_small {S D : Type} [Finite S] [Fintype D] {q : ℕ}
    {P : ℕ → Request S D → Prop} :
    (∀ᶠ n in atTop, ∀ r, r.mass ≤ q → P n r) ↔
      ∀ r, r.mass ≤ q → ∀ᶠ n in atTop, P n r := by
  simpa only [Subtype.forall] using (eventually_all (l := atTop)
    (p := fun (r : {r : Request S D // r.mass ≤ q}) n => P n r.val))

variable {M : Market} {D : Type} [Fintype D] {r : Request M.S D}

variable {k N L H s : ℕ}

/-- Fixed-size templates and per-bit fallback blocks have uniformly
bounded size once demand type and grid parameters are fixed. -/
lemma grid_all [Laws] (D : Type) [Fintype D] (ck : M.Cushion k)
    (hL : 0 < L) (q : ℕ) :
    ∃ n, 0 < n ∧ ∀ᶠ s in atTop, ∀ r : Request M.S D, r.mass ≤ q →
      Ships M (bump M k) L H s (r.scale n) (n * (M.minimum r + bump M k)) := by
  apply Eventually.exists (f := atTop)
  refine (eventually_gt_atTop 0).and ?_
  simp only [eventually_small]
  intro r _
  obtain h | h := Nat.eq_zero_or_pos r.mass
  · filter_upwards with n
    have := ck.nn r
    filter_upwards with s
    exact Ships.empty (by simp [Request.scale, r.tiny h]) (by positivity)
  filter_upwards [template (H := H) ck h hL] with n g
  obtain ⟨B, d, e⟩ := g
  filter_upwards [B.fits] with s f
  exact Ships.one d f e

lemma per_bit (M : Market) (D : Type) [Fintype D] (hN : 2 * M.overhead ≤ N) :
    ∀ᶠ s in atTop, ∀ r : Request M.S D, Ships M N L H s r (qty r.width * (N : ℝ)) := by
  let b e := Request.unit (S := M.S) (D := D) e
  filter_upwards [eventually_all.mpr (fun e =>
    eventually_all.mpr (fun i => (serve M (b e i)).fits))] with s f
  intro r
  have one (i) : Ships M N L H s (b r.edge i) N := by
    have h : (b r.edge i).mass = 1 := Request.unit_mass ..
    exact Ships.one ((serve_good (by rw [h]; decide)).mono hN) (f _ _)
      (by simpa [serve, h] using (show (2 : ℝ) * M.overhead ≤ N by exact_mod_cast hN))
  refine Ships.sum (fun i => (one i).scale (r.width i)) (fun _ => rfl) ?_ ?_ ?_
  · ext; simp [Request.scale, b, Request.unit, Pi.single_apply]
  · simp [Request.scale, b, Request.unit]
  · simp [qty, Finset.sum_mul]

lemma grid_use {m d} (lim : M.Limit d) (hm : 0 < m)
    (base : Ships M N L H s ((r.base m).scale m) (m * (M.minimum (r.base m) + N)))
    (fallback : ∀ r : Request M.S D, Ships M N L H s r (qty r.width * (N : ℝ))) :
    Ships M N L H s r
      (M.minimum r + m * (d + N + Fintype.card D * (N : ℝ))) := by
  refine Ships.add base (fallback (r.rest m)) rfl rfl (r.grid m)
    (by simpa [Request.scale, Request.rest] using r.base_mark m) ?_
  rw [mul_add]
  have h := lim.copies (r := r) (b := r.base m) rfl (r.base_width m) (r.near_mark hm)
  have q := r.rest_qty hm
  rify at q
  linarith only [h, mul_le_mul_of_nonneg_right q (Nat.cast_nonneg N)]

lemma slots (C ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℕ, ∀ n R : ℕ, 0 < n → ∃ t : ℕ,
      0 < t ∧ R ≤ t * n * q ∧ t * n * C ≤ ε * R + n * C := by
  obtain ⟨q, hq⟩ := exists_nat_gt (max (C / ε) 0)
  have q0 : 0 < q := by exact_mod_cast (le_max_right ..).trans_lt hq
  have e := (div_lt_iff₀ hε).mp ((le_max_left ..).trans_lt hq)
  refine ⟨q, fun n R hn => ?_⟩
  let t := R / (n * q)
  refine ⟨t + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [mul_assoc]
    exact ((Nat.div_lt_iff_lt_mul (by positivity)).mp (by exact Nat.lt_succ_self t)).le
  · push_cast
    have a : t * (n * q) ≤ R := Nat.div_mul_le_self ..
    rify at a
    linarith only [mul_le_mul_of_nonneg_left e.le (show (0 : ℝ) ≤ t * n by positivity),
      mul_le_mul_of_nonneg_left a hε.le]

theorem all_ships [Laws] (M : Market) :
    ∃ N, 0 < N ∧ ∀ (D : Type) [Fintype D] (L H : ℕ), 0 < L →
      ∃ s : ℕ, ∀ r : Request M.S D,
        Ships M N L H s r (M.minimum r + (M.ε : ℝ) * r.mass + s) := by
  obtain ⟨k, ck⟩ := M.cushion_exists
  let N := bump M k
  refine ⟨N, by unfold N bump; omega, fun D _ L H hL => ?_⟩
  obtain ⟨d, lim, _⟩ := ck.limit
  let C := d + N + Fintype.card D * (N : ℝ)
  obtain ⟨q, hq⟩ := slots C M.ε (by exact_mod_cast M.pos)
  obtain ⟨n, hn, bases⟩ := grid_all (H := H) D ck hL q
  have overhead : 2 * M.overhead ≤ N := by unfold N bump; omega
  apply Eventually.exists (f := atTop)
  filter_upwards [bases, per_bit (L := L) (H := H) M D overhead,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (n * C))] with s base fallback hs
  intro r
  obtain ⟨t, ht, le, e⟩ := hq n r.mass hn
  have hm : 0 < t * n := by positivity
  refine (grid_use lim hm ?_ fallback).mono ?_
  · have b := base (r.base (t * n)) (le_of_mul_le_mul_left
      ((r.base_mass (t * n)).trans le) hm)
    rw [← Request.scale_scale, Nat.cast_mul, mul_assoc]
    exact b.scale t
  · rw [add_assoc (M.minimum _), Nat.cast_mul]
    exact add_le_add le_rfl (e.trans (add_le_add le_rfl hs))

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
