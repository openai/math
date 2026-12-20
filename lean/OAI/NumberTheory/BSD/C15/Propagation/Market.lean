module

public import OAI.NumberTheory.BSD.C15.Propagation.Economy
import OAI.NumberTheory.BSD.C13.CashRat

noncomputable section
namespace OAI.NumberTheory.BSD.C15.Propagation
open BSD.AC ShaFiniteness Stage HeckeWeil.AR Filter
open scoped HeckeWeil.AR.DualLen BSD.CashRat

variable {A : AC} [A.Tensor]

@[expose] public section

/-- Data of a family of bundles at all positive rational widths, in
independent slots. `L` is the sale lattice, `align` at a rational depth
is a relation between cuts, `kill` is vanishing of a test.
-/
structure Market (v : A.Place) (R : ℝ) where
  B : ℕ → ℚ → A.Bundle
  L : ∀ k w, v.Lat (B k w)
  align : ∀ (k : ℕ) (w : ℚ) (j : ℕ) (u : ℚ),
    (B k w).DCut → (B j u).DCut → ℚ → Prop
  kill : ∀ (k : ℕ) (w : ℚ), (B k w).DCut → Fin 2 → ℚ → Prop

/-- Width safely large for comparison. -/
def Large (W w : ℚ) : Prop := W ≤ δ*w

lemma Large.pos {W w : ℚ} (h : Large W w) (p : 0 < W) : 0 < w := by
  cash unfold [Large, δ]

lemma Large.mono {W w w' : ℚ} (h : Large W w) (h' : w ≤ w') : Large W w' := by
  cash unfold [Large, δ]

lemma eventually_large (W : ℚ) : ∀ᶠ n : ℕ in atTop, Large W n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (W / δ)
  filter_upwards [eventually_ge_atTop n] with m hm
  cash unfold [Large, δ] over ℚ

structure Allowed (W : ℚ) (n : ℕ) : Prop where
  pos : 0 < n
  large : Large W n
  divisible : 100000 ∣ n

lemma exists_allowed (W : ℚ) : ∃ n, Allowed W n := by
  obtain ⟨n, hn, hp⟩ := ((eventually_large W).and (eventually_gt_atTop 0)).exists
  exact ⟨100000*n, Nat.mul_pos (by decide) hp, hn.mono (by cash), dvd_mul_right ..⟩

lemma Allowed.mul {W : ℚ} {n : ℕ} (h : Allowed W n) {q : ℕ} (hq : 0 < q) : Allowed W (q*n) :=
  ⟨Nat.mul_pos hq h.pos, h.large.mono (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hq)),
   dvd_mul_of_dvd_right h.divisible q⟩

end

namespace Market
variable {R : ℝ} {v : A.Place} (M : Market v R)

@[expose] public section

def H (k : ℕ) (w : ℚ) (s : ℝ) : (M.B k w).DCut := shelf (M.L k w) R s

def Y (W : ℚ) : (M.B 0 W).DCut := M.H 0 W (4*ε*W)

def T (k : ℕ) (w : ℚ) : (M.B k w).DCut := M.H k w (β*w)

def Hit (k : ℕ) (a : Fin 2) (w : ℚ) (s : ℝ) (r : ℚ) : Prop :=
  ∃ U ≤ M.H k w s, U ≠ ⊥ ∧ M.kill k w U a r

/-- A test a propagated across a width W return. -/
def Detects (k : ℕ) (a : Fin 2) (W : ℚ) : Prop :=
  ∀ {w r : ℚ}, 0 < r → 2*r + W < w →
    ∀ U : (M.B k w).DCut, U ≠ ⊥ → M.kill k w U a r →
      ¬ M.align k w 0 W U (M.Y W) (depth W)

structure Ready (W : ℚ) (penalty : ℝ) : Prop where
  Wpos : 0 < W
  small : penalty ≤ δ
  shop (k : ℕ) {w : ℚ} : 0 < w → Shop R w (M.L k w)
  /-- Marker propagation input on the nonreturn slot, with fixed test
  detecting against Y (all widths). The width W return is only needed
  to produce this detection! -/
  detect (k : ℕ) : k ≠ 0 → ∃ a, M.Detects k a W
  /-- Dimension lower bound on the marker kernel. -/
  long (k : ℕ) {w r : ℚ} (a : Fin 2) : 0 < r → 2*r < w →
    ∃ T : (M.B k w).DCut, 2*(r:ℝ) ≤ len T ∧ ∀ U ≤ T, M.kill k w U a r

  /-- Drop rule: a new nonzero cheaper first prefix given misalignment,
  preserving a kill test in the first variable. -/
  drop {k j : ℕ} (hd : k ≠ j) {w₁ w₂ v₁ v₂ e : ℚ}
      (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (st₁ : v₁ < w₁) (st₂ : v₂ < w₂)
      (he : 0 < e) (th : e/(w₁-v₁) + e/(w₂-v₂) < 1)
      {s t d : ℝ} {U : (M.B k w₁).DCut} {V : (M.B j w₂).DCut} :
    U ≤ M.H k w₁ s → V ≤ M.H j w₂ t → ¬ M.align k w₁ j w₂ U V e →
    (M.L j v₂).bundle.SlopesGE (R*d) →
    let p := s+t-d-(1-penalty)*e
    M.H k v₁ p ≠ ⊥ ∧
    ∀ (a : Fin 2) (r : ℚ), 0 < r → 2*r < v₁ → M.kill k w₁ U a r → M.Hit k a v₁ p r

end

@[expose] public section

def atBar (k N m : ℕ) : (M.B k m).DCut := M.H k m (bar N (m:ℚ))

/-- First integer width reaching a sloping bar. -/
structure Reaches (k N m : ℕ) : Prop where
  lo : N < m
  hi : m ≤ 2*N
  ne : M.atBar k N m ≠ ⊥
  below (d : ℕ) : 0 < d → d < m → M.H k (m-d) (bar N (m:ℚ) - 0.01*(d:ℚ)) = ⊥

end

public def m (k N : ℕ) : ℕ := Classical.epsilon (M.Reaches k N)

@[expose] public def beam (k N : ℕ) : (M.B k (M.m k N)).DCut := M.atBar k N _

namespace Ready

variable {M} {W : ℚ} {penalty : ℝ} (h : M.Ready W penalty)
include h

private theorem mono (k : ℕ) {w : ℚ} (hw : 0 < w) : Monotone (M.H k w) :=
  (h.shop k hw).mono

private theorem dense (k : ℕ) (a : Fin 2) {w r : ℚ} {s : ℝ}
    (hr : 0 < r) (hw : 2*r < w) (big : (w:ℝ) < len (M.H k w s) + 2*r) :
    M.Hit k a w s r := by
  obtain ⟨T, ht, kill⟩ := h.long k a hr hw
  refine ⟨M.H k w s ⊓ T, inf_le_left, fun eq => ?_, kill _ inf_le_right⟩
  have z := len_val (M.H k w s) T
  rw [eq, len_bot] at z
  have bound := (M.H k w s ⊔ T).len_le_vol.trans_eq (h.shop k (by cash)).rank
  cash only [big, ht, bound, z]

private theorem down {k : ℕ} (hk : k ≠ 0) {a : Fin 2} (ha : M.Detects k a W)
    {w r : ℚ} {s : ℝ} (hr : 0 < r) (hw : 2*r + W < w) (hit : M.Hit k a w s r) :
    M.Hit k a (w-step W) (s-(1-10*(δ:ℝ))*step W) r := by
  obtain ⟨U, le, ne, kill⟩ := hit
  have bad := ha hr hw U ne kill
  obtain ⟨sp, ss⟩ := step_bounds h.Wpos
  have rem : 2*r < w-step W := by cash only [hw, ss]
  have p1 : 0 < w-step W := by cash only [rem, hr]
  have p2 : 0 < W/2 := half_pos h.Wpos
  have thin : depth W/(w-(w-step W)) + depth W/(W-W/2) < 1 := by
    rw [sub_sub_cancel, sub_half]
    exact decrement_ok h.Wpos
  obtain ⟨U', le', ne', kill'⟩ :=
    (h.drop hk p1 p2 (sub_lt_self _ sp) (half_lt_self h.Wpos) (depth_pos h.Wpos) thin
      le (le_refl (M.H 0 W _)) bad (h.shop 0 p2).floorSlopes).2 a r hr rem kill
  exact ⟨U', le'.trans (h.mono k p1 (by cash only [drop_amount h.Wpos h.small])), ne', kill'⟩

public theorem fraction {k : ℕ} (hk : k ≠ 0) {w : ℚ} (hw : Large W w) :
    1e-41*(w:ℝ) ≤ len (M.T k w) := by
  obtain ⟨a, ha⟩ := h.detect k hk
  have pack : Input W R (M.Hit k a) (fun u s => len (M.H k u s))
      (fun u s => (M.L k u).bundle.put (R*s)) := {
    W_pos := h.Wpos
    R_pos := (h.shop k h.Wpos).rate
    bound hp := (h.shop k hp).bound _
    floor hp _ hit := by
      obtain ⟨_, le, ne, _⟩ := hit
      exact (h.shop k hp).floor (ne_bot_of_le_ne_bot ne le)
    dense := h.dense k a
    down := h.down hk ha
    mean hp := (h.shop k hp).mean
    initial hp := (h.shop k hp).initial
    subgrad hp := (h.shop k hp).subgrad
  }
  exact pack.fraction (hw.pos h.Wpos) hw

public theorem T_ne {k : ℕ} (hk : k ≠ 0) {w : ℚ} (hw : Large W w) :
    M.T k w ≠ ⊥ := by
  intro eq
  have z := h.fraction hk hw
  rw [eq, len_bot] at z
  cash only [z, hw.pos h.Wpos] over ℝ

public theorem reaches {k N : ℕ} (hk : k ≠ 0) (hN : Large W N) :
    M.Reaches k N (M.m k N) := by
  apply Classical.epsilon_spec
  have pos : 0 < N := Nat.cast_pos.mp (hN.pos h.Wpos)
  have big : Large W ((2*N:ℕ):ℚ) := hN.mono (by cash)
  obtain ⟨m, lo, hi, ne, below⟩ := pick (fun w s => M.H k w s ≠ ⊥)
    (fun _ _ hp => (h.shop k hp).floor) N pos (h.T_ne hk big)
  exact ⟨m, lo, hi, ne, fun d hd dm => not_ne_iff.mp (below d hd dm)⟩

public theorem beam_good {k N : ℕ} (hk : k ≠ 0) (hN : Large W N) :
    N < M.m k N ∧ M.m k N ≤ 2*N ∧ M.beam k N ≠ ⊥ ∧
    (M.B k _).DGood (M.beam k N) ∧
    (M.B k _).fee (M.beam k N) ≤ (R * M.m k N) * len (M.beam k N) := by
  have g := h.reaches hk hN
  have p : 0 < M.m k N := (Nat.zero_le _).trans_lt g.lo
  have sh := h.shop k (Nat.cast_pos.mpr p)
  refine ⟨g.lo, g.hi, g.ne, sh.good _, sh.fee_le (mul_le_mul_of_nonneg_left ?_ sh.rate.le)⟩
  cash only [p, g.hi] unfold [bar, β]

private theorem align_of_narrow {k N m j : ℕ} (g : M.Reaches k N m)
    (apart : k ≠ j) {w e : ℚ} (d : ℕ) (ep : 0 < e) (de : (d:ℚ) = 3*e)
    (dn : d ≤ N) (dw : (d:ℚ) < w) {s p : ℝ}
    (floor : (M.L j (w-d)).bundle.SlopesGE (R*p))
    (narrow : s - p ≤ 0.1*e) :
    M.align k m j w (M.atBar k N m) (M.H j w s) e := by
  by_contra bad
  have dm : d < m := dn.trans_lt g.lo
  have dp : 0 < (d:ℚ) := by cash only [de, ep]
  have p1 : 0 < (m:ℚ)-d := sub_pos.mpr (Nat.cast_lt.mpr dm)
  have p2 : 0 < w-d := sub_pos.mpr dw
  have thin : e/(m-(m-(d:ℚ))) + e/(w-(w-d)) < 1 := by
    rw [sub_sub_cancel, sub_sub_cancel, de]
    cash only [ep]
  have ne := (h.drop apart p1 p2 (sub_lt_self _ dp) (sub_lt_self _ dp) ep thin
    (le_refl (M.H k m (bar N (m:ℚ)))) (le_refl (M.H j w s)) bad floor).1
  refine ne (bot_unique (le_trans (h.mono k p1 ?_) (g.below d (Nat.cast_pos.mp dp) dm).le))
  cash only [de, ep, narrow, h.small] unfold [δ]

/-- The two beams align, using the price bar on both slots. -/
public theorem align_beam {k j N : ℕ} (apart : k ≠ j) (hk : k ≠ 0) (hj : j ≠ 0)
    (hN : Large W N) (hn : 3 ≤ N) :
    M.align k _ j _ (M.beam k N) (M.beam j N) 1 := by
  have g := h.reaches hj hN
  have dm : 3 < M.m j N := hn.trans_lt g.lo
  have dq := (Nat.cast_lt (α := ℚ)).mpr dm
  exact h.align_of_narrow (h.reaches hk hN) apart 3 zero_lt_one (by cash only []) hn dq
    ((h.shop j (sub_pos.mpr dq)).slopes (g.below 3 (by decide) dm)) (by cash only [])

/-- A beam aligns with any fixed advised-price prefix T on another
slot, eventually in N (depending on the fixed width). -/
public theorem align_T {k j N : ℕ} (apart : k ≠ j) (hk : k ≠ 0) (hN : Large W N)
    {n : ℕ} (hn : Allowed W n) (fit : n ≤ N) :
    M.align k _ j _ (M.beam k N) (M.T j n) (1e-5*n) := by
  obtain ⟨m, eq⟩ := hn.divisible
  have np := hn.pos
  have dm : 3*m < n := by omega
  have dq := (Nat.cast_lt (α := ℚ)).mpr dm
  exact h.align_of_narrow (h.reaches hk hN) apart (3*m) (by cash only [np])
    (by cash only [eq]) (dm.le.trans fit) dq
    (h.shop j (sub_pos.mpr dq)).floorSlopes (by cash only [np] unfold [β])

end Ready
end Market
end OAI.NumberTheory.BSD.C15.Propagation
