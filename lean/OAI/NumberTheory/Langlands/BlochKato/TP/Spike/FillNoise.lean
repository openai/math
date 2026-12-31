module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Border
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Noise completion

Given a PP subgroup X inside a square and injective amplification for
every noise-perturbed local problem, fill the square up to padding by a
short noise list. Also transfer the lower bound to any film with local
positive-prescription-to-cover transfer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike
open Filter Topology
open Noise

lemma cost_continuous (L : Noise) : Continuous (fun s => (L.pad s).cost) := by
  induction L with
  | nil => exact continuous_const
  | cons p L ih =>
    exact Continuous.add (show Continuous (fun s => Poles.vol (p + tile 0 (both s))) by
      simp [Poles.vol_eq_prod, width_tile]; fun_prop) ih

lemma cost_pick (L : Noise) (r : ℝ) {ε : ℝ} (he : 0 < ε) (k : ℝ) :
    ∃ n : ℕ, r / 2^n ≤ ε ∧ (L.pad (k*(r/2^n))).cost ≤ L.cost + ε := by
  have hv : Tendsto (fun n : ℕ => r/2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have ht : Tendsto (fun n : ℕ => (L.pad (k*(r/2^n))).cost) atTop (𝓝 L.cost) := by
    simpa [pad_zero, Function.comp_def] using (cost_continuous L).continuousAt.tendsto.comp (hv.const_mul k)
  exact ((hv.eventually (ge_mem_nhds he)).and
    (ht.eventually (ge_mem_nhds (by linarith)))).exists

private lemma near_cost (P : Noise → Prop) (h : ∃ L, P L) {M : ℝ}
    (hb : ∀ L, P L → L.cost ≤ M) {η : ℝ} (he : 0 < η) :
    ∃ L, P L ∧ ∀ L', P L' → L'.cost < L.cost + η := by
  let S := cost '' {L | P L}
  have hS : S.Nonempty := Set.Nonempty.image _ h
  have hbS : BddAbove S := ⟨M, by rintro _ ⟨L, hL, rfl⟩; exact hb _ hL⟩
  obtain ⟨_, ⟨L, hL, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hS (sub_lt_self _ he)
  exact ⟨L, hL, fun L' hL' => lt_of_le_of_lt (le_csSup hbS ⟨L', hL', rfl⟩) (by linarith)⟩

variable {K X : Type} [CommRing K] [AddCommGroup X] [Module K X]

/-- Source hypothesis on X queried (and padded queries X(s)). -/
structure Fills (a : Carpet K X) (W : Box → AddSubgroup X)
    (A : ℝ → AddSubgroup X) : Prop where
  film : Film a W 1
  nice : a.Nice (A 0)
  mono : Monotone A
  amplify (L : Noise) (t : Place) {δ : ℝ} :
    0 < δ → W (tile t (both δ)) ⊓ (A 0 ⊔ wire W L) ≠ ⊥ →
    ∃ D, Amplifies a W D t δ ∧
      ∀ s : ℝ, 0 < s → (W (tile 0 (both s))).map D ≤ A s ⊔ wire W (L.pad s)

namespace Fills

variable {a : Carpet K X} {W : Box → AddSubgroup X} {A : ℝ → AddSubgroup X}
  (h : Fills a W A)
include h

/-- Maximize efficient lists (twice). -/
private lemma isolate {p : Box} (hb : A 0 ≤ W p) (r : ℝ) (hr : 0 < r)
    {ε : ℝ} (he : 0 < ε) {k : ℝ} (hk : 0 < k) :
    ∃ (n : ℕ) (L : Noise), r/2^n ≤ ε ∧
      (L.pad ((1-k)*(r/2^n))).cost ≤ Poles.vol p - a.size (A 0) + 2*ε ∧
      ∀ t, tile t (both (k*(r/2^n))) ≤ p →
        W (tile t (both (k*(r/2^n)))) ⊓ (A 0 ⊔ wire W L) ≠ ⊥ := by
  let P (L : Noise) :=
    A 0 ⊔ wire W L ≤ W p ∧ a.size (A 0 ⊔ wire W L) = a.size (A 0) + L.cost
  have bd (L) (hL : P L) : L.cost ≤ Poles.vol p - a.size (A 0) := by
    have hi := (h.nice.sup (h.film.wire_nice L)).mono (h.film.nice _) hL.1
    rw [hL.2, h.film.size] at hi
    linarith
  obtain ⟨L₀, h₀, s₀⟩ := near_cost P ⟨[], by simpa [P, cost, wire]⟩ bd
    (show 0 < k^2 * ε by positivity)
  obtain ⟨n, hn, c₀⟩ := cost_pick L₀ r he (1-k)
  let x := r/2^n
  let s := (1-k)*x
  let δ := k*x
  have hx : 0 < x := by unfold x; positivity
  have hd : 0 < δ := mul_pos hk hx
  let Q (L : Noise) :=
    P L ∧ k^2*((L.pad s).cost - (L₀.pad s).cost) ≤ L.cost - L₀.cost
  obtain ⟨L, ⟨hL, hq⟩, hi⟩ := near_cost Q ⟨L₀, h₀, by simp⟩
    (fun _ hL => bd _ hL.1) (sq_pos_of_pos hd)
  refine ⟨n, L, hn, ?_, ?_⟩
  · have step : (L.pad s).cost - (L₀.pad s).cost ≤ ε :=
      le_of_mul_le_mul_left (hq.trans (by linarith only [s₀ L hL])) (sq_pos_of_pos hk)
    change (L₀.pad s).cost ≤ _ at c₀
    change (L.pad s).cost ≤ _
    linarith only [bd _ h₀, c₀, step]
  · intro t ht hone
    let g := tile t (both δ)
    have vg : Poles.vol g = δ^2 := vol_square _ hd.le
    have qual : Q (g::L) := by
      constructor
      · unfold P
        rw [wire, cost, sup_left_comm]
        refine ⟨sup_le (h.film.mono ht) hL.1, ?_⟩
        have e := (h.film.nice g).modular (h.nice.sup (h.film.wire_nice L))
        change W g ⊓ _ = ⊥ at hone
        rw [hone, Carpet.size_bot, h.film.size, hL.2] at e
        linarith
      · have vp : Poles.vol (g+tile 0 (both s)) = x^2 := by
          have : both δ + both s = both x := by
            funext; simp [δ, s]; ring
          rw [show g = tile t (both δ) from rfl, tile_add, this, vol_square _ hx.le]
        rw [show pad (g::L) s = _ :: L.pad s from rfl, cost, cost, vg, vp]
        dsimp only [δ]
        linarith only [hq]
    exact (hi _ qual).ne (by rw [cost, vg, add_comm])

theorem complete {t : Place} {r : ℝ} (hr : 0 < r) (hb : A 0 ≤ W (tile t (both r)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : Noise, L.cost ≤ r^2 - a.size (A 0) + 3*ε ∧
      W (tile t (both r)) ≤ A ε ⊔ wire W L := by
  obtain ⟨k, hk, hk'⟩ := exists_between (show 0 < min 1 (ε/(4*r^2)) by positivity)
  obtain ⟨hk1, hkm⟩ := lt_min_iff.mp hk'
  have hbudget := (lt_div_iff₀ (by positivity)).mp hkm
  obtain ⟨n, L, hn, hc, htile⟩ := h.isolate hb r hr he hk
  let x := r/2^n
  let s := (1-k)*x
  let δ := k*x
  have hx : 0 < x := by unfold x; positivity
  have hs : 0 < s := mul_pos (sub_pos.mpr hk1) hx
  have hd : 0 < δ := mul_pos hk hx
  have e : s+δ = x := by unfold s δ; ring
  let B := A ε ⊔ wire W (L.pad s)
  let P (T : AddSubgroup X) (z : ℝ) :=
    ∃ R : Noise, R.cost = 4*k*z ∧ T ≤ B ⊔ wire W R
  have done : P (W (tile t (both r))) (r^2) := by
    apply h.film.subdivide P _ t hr.le n
    · intro u hu
      have hit := htile u ((tile_mono _ (show both δ ≤ both x from
        fun i => show δ ≤ x by linarith)).trans hu)
      obtain ⟨D, hD, hmap⟩ := h.amplify _ _ hd hit
      refine ⟨Border.noise u (both s) δ, ?_, ?_⟩
      · change Noise.cost _ = 4*k*x^2
        rw [Border.cost _ hs.le hd.le, e]
        dsimp only [δ]
        ring
      · change W (tile u (both x)) ≤ _
        rw [← e]
        apply (hD.covers hs.le).trans
        have hse : s ≤ ε := le_trans (by linarith : s ≤ x) hn
        exact sup_le_sup ((hmap s hs).trans (sup_le_sup (h.mono hse) le_rfl)) le_rfl
    · rintro U V z z' ⟨R, hR, hU⟩ ⟨S, hS, hV⟩
      refine ⟨R ++ S, by rw [cost_append, hR, hS, mul_add], ?_⟩
      rw [wire_append]
      exact sup_le (hU.trans (sup_le_sup le_rfl le_sup_left))
        (hV.trans (sup_le_sup le_rfl le_sup_right))
  obtain ⟨R, hR, hT⟩ := done
  refine ⟨L.pad s ++ R, ?_, by rwa [wire_append, ←sup_assoc]⟩
  rw [vol_square _ hr.le] at hc
  rw [cost_append, hR]
  change (L.pad s).cost ≤ _ at hc
  linarith only [hc, hbudget]

variable {Y : Type} [AddCommGroup Y] [Module K Y] {b : Carpet K Y}
  {W' : Box → AddSubgroup Y} {B : ℝ → AddSubgroup Y} {f : ℝ}

theorem lower {t : Place} {r : ℝ} (hr : 0 < r) (hb : A 0 ≤ W (tile t (both r)))
    (hy : Film b W' f) (hB : ∀ s, b.Nice (B s)) (hm : Monotone B)
    (hc : Tendsto (fun s => b.size (B s)) (𝓝[>] 0) (𝓝 (b.size (B 0))))
    (hit : ∀ (u : Place) (L : Noise) (ε : ℝ),
      (∀ s > 0, W (tile u (both s)) ⊓ (A (ε+s) ⊔ wire W (L.pad s)) ≠ ⊥) →
      ∀ s > 0, W' (tile u (both s)) ≤ B (ε+s) ⊔ wire W' (L.pad s)) :
    a.size (A 0) * f ≤ b.size (B 0) := by
  suffices main : ∀ d > 0, a.size (A 0) * f ≤ b.size (B d) + 2*d*f by
    have h0 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have ht := hc.add ((h0.const_mul 2).mul_const f)
    simpa using ge_of_tendsto ht (eventually_nhdsWithin_of_forall main)
  intro d hd
  obtain ⟨L, hcost, hw⟩ := h.complete hr hb (half_pos hd)
  obtain ⟨n, hn, hpad⟩ := cost_pick L r (half_pos hd) 1
  rw [one_mul] at hpad
  let x := r/2^n
  have hx : 0 < x := by unfold x; positivity
  have incl : W' (tile t (both r)) ≤ B d ⊔ wire W' (L.pad x) := by
    apply hy.subdivide (fun T _ => T ≤ _) (fun h k => sup_le h k) t hr.le n
    intro u hu
    have hpos (s) (hs : 0 < s) :
        W (tile u (both s)) ⊓ (A (d/2+s) ⊔ wire W (L.pad s)) ≠ ⊥ := by
      intro hbot
      have hmin : W (tile u (both (min s x))) ≤ ⊥ := by
        rw [← hbot]
        refine le_inf (h.film.mono (tile_mono _ (fun _ => min_le_left ..))) ?_
        refine (h.film.mono ((tile_mono _ (fun _ => min_le_right ..)).trans hu)).trans (hw.trans ?_)
        exact sup_le_sup (h.mono (by linarith)) (h.film.wire_pad L hs.le)
      have hv := h.film.size (tile u (both (min s x)))
      have hp := lt_min hs hx
      rw [vol_square _ hp.le, mul_one, le_bot_iff.mp hmin, Carpet.size_bot] at hv
      exact (sq_pos_of_pos hp).ne hv
    exact (hit _ _ _ hpos x hx).trans (sup_le_sup (hm (by unfold x; linarith)) le_rfl)
  have hi := ((hy.nice _).mono ((hB d).sup (hy.wire_nice _)) incl).trans
    (((hB d).sup_le (hy.wire_nice _)).trans (add_le_add le_rfl (hy.wire_size _)))
  rw [hy.size, vol_square _ hr.le] at hi
  change (L.pad x).cost ≤ _ at hpad
  linarith only [hi, mul_le_mul_of_nonneg_right hcost hy.nonneg,
    mul_le_mul_of_nonneg_right hpad hy.nonneg]

end Fills
end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
