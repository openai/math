module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Season

@[expose] public section

set_option autoImplicit false

noncomputable section

/-! ## Spread: Portrait bounds at the spectator enlargement -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Tower

namespace Flight
variable {E : Point} (F : Flight E)

def start (W : ℕ) : Set (F.S.Tuple W) :=
  {x | ∀ i, F.S.coord i x ∈ (F.S.T 0).B 1}

end Flight

open Reel Filter Set

variable {E : Point} {F : Flight E} {W : ℕ}

namespace Exhibit.Season
variable {G : Exhibit F} (a : G.Season)
include a

private theorem invoke (w : 2 ≤ W) {r} (l : 0 < r) (p) :
    Fare E {x | ∀ i, F.S.coord i x ∈ G.Portrait 0 r (p+G.K)}
      (F.S.full W ⁻¹' G.Portrait (wide W) r p) (G.fees * W) := by
  have hw : 0 < span (wide W) := by rw [span_wide]; positivity
  rw [fees, ← tsum_mul_right]
  change Fare E _ {x | ∀ i, G.post i _ (F.S.full W x) ∈
    ((G.showAt i).T _).B (G.rad r p i)} _
  refine Fare.all (a.summable.mul_right _) (fun i => ?_)
  have h := a.stamp i W w _ (span_wide W) port clip (fun _ _ => apart)
    _ _ (a.rad_pos l (p+G.K) i) (a.tax i)
  have e : G.t i ^ G.K * G.rad r (p+G.K) i = G.rad r p i := by simpa using a.rad_up r 1 p i
  rw [e, span_wide, mul_div_right_comm] at h
  have f := Fare.mk (mul_nonneg (div_nonneg (a.mass i) (a.two i).le) (Nat.cast_nonneg _))
    ((a.live i _ hw).tight (a.rad_pos l p i)) h
  refine ((f.pull (G.post i _)).pull (F.S.full W)).onSet (fun x hx j => ?_)
  rw [a.sol.convey (a.splits i) (a.nat i) (clip j)]
  exact hx j i

/-- Simultaneously impose all portrait bounds after assembly. -/
theorem spread (p) : ∃ r C : ℝ, 1 ≤ r ∧ ∀ W, 2 ≤ W →
    Fare E (F.start W) (F.S.full W ⁻¹' G.Portrait (wide W) r p) (C * W) := by
  obtain ⟨r, p0, h⟩ := a.fat (p + G.K)
  let D := (E.h ((F.S.T 0).B 1) (G.Portrait 0 r (p+G.K))).toReal
  have l := zero_lt_one.trans_le p0
  have f : Fare E ((F.S.T 0).B 1) (G.Portrait 0 r (p+G.K)) D :=
    .mk ENNReal.toReal_nonneg (a.tight (by simp) l _) (ENNReal.ofReal_toReal h).ge
  refine ⟨r, D + G.fees, p0, fun W hw => ?_⟩
  have e : (D + G.fees) * W = (∑ _ : Fin W, D) + G.fees * W := by
    rw [add_mul]
    simp [mul_comm]
  rw [e]
  refine Fare.trans ?_ (a.invoke hw l p)
  exact Fare.finite (fun i => (f.pull (F.S.coord i)).onSet (fun _ h => h i))

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Exhibit.Season

/-! ## Relay: Portrait movement -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

variable {E : Point} {F : Flight E}

namespace Exhibit
variable (G : Exhibit F)

def rough (r w : ℝ) (i : ℕ) := (w^G.K)^i * r
def camp (r w : ℝ) (i : ℕ) (v) := G.Portrait v (G.rough r w i) ((6-i)*G.K)

variable {G} {r w : ℝ} (wr : 1 ≤ w) (l : 0 < r)

include wr l in
theorem rough_pos (i) : 0 < G.rough r w i := by unfold rough; positivity

theorem rough_succ (r w : ℝ) (i) :
    G.rough r w (i+1) = w^G.K * G.rough r w i := by
  rw [rough, rough, pow_succ', mul_assoc]

namespace Season
variable (a : G.Season)
include a

private theorem step (i) (hi : i < 6) (j) :
    (w * G.t j)^G.K * G.rad (G.rough r w i) ((6-i)*G.K) j =
      G.rad (G.rough r w (i+1)) ((6-(i+1))*G.K) j := by
  rw [show 6-i = (6-(i+1))+1 by omega, add_mul, one_mul, a.rad_up, rough_succ]

variable {u v p : Pin}

include l wr

omit l in
theorem tax' (i) : 2 ≤ w * G.t i :=
  (a.tax i).trans (le_mul_of_one_le_left (a.two i).le wr)

theorem camp_cut (c : Clip v u p) (hu : span u ≤ w) (i : ℕ) (hi : i < 6) :
    Fare E (G.camp r w i v) (F.S.cut v u p ⁻¹' G.camp r w (i+1) u) G.fees := by
  change Fare E _ {x | ∀ j, G.post j _ (F.S.cut v u p x) ∈ ((G.showAt j).T _).B
    (G.rad (G.rough r w _) _ j)} _
  refine Fare.all a.summable (fun j => ?_)
  have f := (a.live j).cut (a.price j) (a.mass j) c
    (a.rad_pos (rough_pos (G:=G) wr l i) ((6-i)*G.K) j) (a.tax' wr j)
  rw [a.step _ hi] at f
  refine (((f.pull (G.post j _)).onSet (C:=G.camp r w i v) (fun _ h => h j)).give ?_).up ?_
  · intro x h
    rw [Set.mem_ofPred_eq, ← a.sol.convey (a.splits j) (a.nat j) c]
    exact h
  · rw [mul_comm w, mul_div_mul_comm]
    exact mul_le_of_le_one_right (div_nonneg (a.mass j) (a.two j).le)
      ((div_le_one (by positivity)).mpr hu)

theorem camp_rise (h : 0 < span u) (q : u ≤ v) (i) (hi : i < 6) :
    G.camp r w i u ⊆ F.S.i u v ⁻¹' G.camp r w (i+1) v := by
  intro x hx j
  change G.post j v _ ∈ Tin.B _ (G.rad _ _ j)
  rw [a.nat j _ _ h q, ← a.step _ hi]
  have p := a.rad_pos (rough_pos (G:=G) wr l i) ((6-i)*G.K) j
  refine (a.live j _ (h.trans_le (span_mono q))).mono ?_ ?_
    ((a.price j).rise h q _ p (hx j))
  · positivity
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (a.tax' wr j) _) p.le

theorem camp_comp {s : Pin} (c : Clip v u p) (d : Clip v s p) (hs : span s ≤ w)
    (i) (hi : i+1 < 6) :
    Fare E (G.camp r w i u) (F.S.comp v p u s ⁻¹' G.camp r w (i+2) s) G.fees :=
  ((a.camp_cut wr l d hs _ hi).pull (F.S.i u v)).onSet
    (a.camp_rise wr l c.pos c.le i (by omega))

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Exhibit.Season

/-! ## Ascent: Crude bounds in the suffix -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Tower Reel Filter Set

variable {E : Point} {F : Flight E} {W : ℕ}

namespace Exhibit.Season
variable {G : Exhibit F} (a : G.Season)
include a

private theorem traverse (w : (1 : ℝ) ≤ W) {r} (l : 0 < r) (j : Fin W) :
    let c := G.camp r W
    let bw := F.S.i (rest j) (wide W) ⁻¹' G.Portrait (wide W) r (6*G.K)
    let bn := F.S.cut (rest j) (brim F.q j) Pin.H
    Fare E bw (bn ⁻¹' c 2 _ ∩ (F.S.toe F.q j ⁻¹' c 6 0)) (4*G.fees) := by
  dsimp only
  have rw' := zero_lt_one.trans_le (span_rest_ge j)
  let cl := F.q.clip_suffix rw' (by positivity) (gap j)
  have s := a.camp_cut w l cl
    ((span_mono (rest_le _)).trans (span_wide _).le) 0 (by decide)
  have s' : Fare E (F.S.i (rest j) (wide W) ⁻¹' G.Portrait (wide W) r (6*G.K))
      (G.camp r W 1 (rest j)) G.fees := by
    rw [show G.camp r W 0 _ = G.Portrait (wide W) r (6*G.K) by simp [camp, rough]] at s
    refine (s.pull (F.S.i (rest j) _)).give (fun _ h => ?_)
    simpa only [mem_preimage, a.sol.left cl] using h
  have p := clip_brim F.q j
  have f := a.camp_comp w l p (leaf_in j) (by simpa using w) 2 (by decide)
  have b := a.camp_comp w l (leaf_out j) (clip j) (by simpa using w) 4 (by decide)
  have u : Fare E (G.camp r W 2 _) (F.S.back F.q j ⁻¹' G.camp r W 6 0) _ :=
    f.trans (b.pull _)
  exact ((s'.trans (a.camp_cut w l p (by simpa [brim] using w) 1 (by decide))).stepBoth
    ((u.pull _).onSet inter_subset_right)).up (le_of_eq (by ring))

theorem ascend {r} (l : 0 < r) :
    ∃ D, ∀ s, ∀ᶠ n in atTop, ∀ j : Fin (size n),
      Fare E (F.S.i (rest j) (wide (size n)) ⁻¹'
        G.Portrait (wide (size n)) r (6*G.K)) (F.Peak D s j) (4*G.fees) := by
  let D := 4 * G.K * 6 + 1
  have g (i) (hi : i ≤ 6) (b : ℝ) : ∀ᶠ n in atTop,
      G.rough r (size n) i * b ≤ jump n ^ D := by
    filter_upwards [jump_lim.eventually (eventually_ge_atTop (r*b))] with n hn
    rw [rough, size_eq, mul_assoc, ← pow_mul, ← pow_mul, ← mul_assoc 4, pow_succ]
    exact (mul_le_mul_of_nonneg_left hn (pow_nonneg (jump_pos _).le _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (jump_ge _) (Nat.mul_le_mul_left _ hi))
        (jump_pos _).le)
  refine ⟨D, fun s => ?_⟩
  filter_upwards [g 6 le_rfl 1,
    (eventually_all_finset _).mpr (fun i (_ : i ∈ s) => g 2 (by decide) (gust i.2))] with n h k j
  rw [mul_one] at h
  have p := rough_pos (G:=G) (wpos n) l
  refine (a.traverse (wpos n) l j).give (fun x t => ⟨?_, fun i hi => ?_⟩)
  · apply a.core.mono (p _) h
    apply a.bound _ (p _)
    simpa only [mem_preimage, camp, Nat.sub_self, zero_mul] using t.2
  · have c := clip_brim F.q j
    apply (a.live i.title _ c.pos).mono (mul_pos (p _) (gust_pos _)) (k i hi)
    change (G.showAt i.title).cut _ _ Pin.H (G.post i.title _ x) ∈ _
    rw [a.sol.convey (a.splits _) (a.nat _) c]
    exact a.read c.pos (p _) t.1 _ _ i.2.2

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Exhibit.Season
