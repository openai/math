module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Park.Relays
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Park

open Stabilization

/-!
# Making a recurrence in a layer contact limit

Block system and its implementation with ideal signed wires on
the rig. `Slit.Setup.done`: it suffices to arrange (1) old successful
cancellation wiring and (2) joint scheduling geometry.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Stabilization.Branching

open Filter Set
open SmoothBranching.Stab Stabilization.Branching.Stab Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control.Design SmoothBranching.Stab.Pole
open scoped Topology

variable {n : ℕ}

/-!
## Blockwise recurrence

The pole group in the contact limit has an especially simple
layered description. The period has L+1 blocks. Each block has n
channels, and within-block transmissions given by an n×n real
matrix from read to send. Late sends are seen, with gain one, in
the *next* block only (with the reciprocal twist factor q when
wrapping the period). This last link will arise from a near-contact
in the rig.

Use identity transmission everywhere except in the final block.
There we accelerate by `sun`, perturb by the matrix parameter, and
plug in the input/output terminals.
-/

namespace Layer

abbrev Slot (n L : ℕ) := Fin (L+1) × Fin n

/-- The four parallel wires permit variation via level⁴ gains. -/
abbrev Steps (n L : ℕ) := Slot n L × (Fin n × Fin 4)

/-- All new wires. -/
abbrev Extra (n L : ℕ) := Steps n L ⊕ Passive n

variable {L : ℕ}

def seen : Passive n → Fin n
  | .sensor i | .act i => i
  | .win p => p.1

def into : Passive n → Fin n
  | .sensor i | .act i => i
  | .win p => p.2

def src : Extra n L → Slot n L
  | .inl (j,i,_) => (j.1,i)
  | .inr p => (Fin.last L, seen p)

def dst : Extra n L → Slot n L
  | .inl (j,_,_) => j
  | .inr p => (Fin.last L, into p)

lemma same_block (w : Extra n L) : (src w).1 = (dst w).1 := by cases w <;> rfl

/-! ### Quartic polarization -/

/-- A contribution to wire gain. -/
structure Tap (n : ℕ) where
  base : ℝ
  power : Pot n →L[ℝ] ℝ

def Tap.factor (a : Tap n) (p : Pot n) : ℝ :=
  (a.power p)^4 * a.base

/-- Stored power is attenuated to respect norm bound, multiplying
the design coefficient by a compensating fourth power. -/
def tap (x : ℝ) (v : Pot n →L[ℝ] ℝ) : Tap n where
  base := (6 * (‖v‖ + 1))^4 * x
  power := (6 * (‖v‖ + 1))⁻¹ • v

lemma tap_power (x : ℝ) (v : Pot n →L[ℝ] ℝ) : ‖(tap x v).power‖ ≤ 1/6 := by
  have h : (0 : ℝ) < 6 * (‖v‖ + 1) := by positivity
  rw [tap, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le),
    inv_mul_le_iff₀ h]
  linarith only

lemma tap_factor (x : ℝ) (v : Pot n →L[ℝ] ℝ) (p) :
    (tap x v).factor p = (v p)^4 * x := by
  have h : (0 : ℝ) < 6 * (‖v‖ + 1) := by positivity
  simp only [Tap.factor, tap, smul_apply, smul_eq_mul]
  rw [mul_pow, mul_mul_mul_comm, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, one_mul]

def fst : Pot n →L[ℝ] ℝ := ContinuousLinearMap.fst ..

def taps (v : Pot n →L[ℝ] ℝ) (m : Fin 4) : Tap n :=
  if m = 0 then tap (1/48) (fst + fst + v)
  else if m = 1 then tap (-1/48) (fst + fst - v)
  else if m = 2 then tap (-2/48) (fst + v)
  else tap (2/48) (fst - v)

lemma taps_power (v : Pot n →L[ℝ] ℝ) (m : Fin 4) : ‖(taps v m).power‖ ≤ 1/6 := by
  unfold taps; split_ifs <;> apply tap_power

lemma polarization (v : Pot n →L[ℝ] ℝ) {p : Pot n} (h : p.1 = 1) :
    ∑ m, (taps v m).factor p = v p := by
  have e : fst p = 1 := h
  simp [Fin.sum_univ_succ, taps, tap_factor, e]
  ring

variable [Rig]

def entry (j i : Fin n) : Pot n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.proj j : Pole.Mat n →L[ℝ] Fin n → ℝ).comp
      (ContinuousLinearMap.snd ..))

def diag (j i : Fin n) : Pot n →L[ℝ] ℝ := if i = j then fst else 0

def mat (P : ℕ) (a : Slot n L) (i : Fin n) : Pot n →L[ℝ] ℝ :=
  if a.1 = Fin.last L then sun (period P) • (diag a.2 i - eps n • entry a.2 i)
  else diag a.2 i

def activeTap (P : ℕ) (j : Steps n L) : Tap n :=
  taps (mat P j.1 j.2.1) j.2.2

def postScale (P : ℕ) : Passive n → ℝ
  | .act _ => sun (period P)
  | _ => -sun (period P)

lemma post_ne (P : ℕ) (p : Passive n) : postScale P p ≠ 0 := by
  rcases p with _ | (_|_) <;> simp [postScale, sun]

/-! ### Solving the layered system -/

abbrev Succ (j i : Slot n L) := i.1.val = j.1.val + 1 ∧ i.2 = j.2

abbrev Wrap (j i : Slot n L) := j.1 = Fin.last L ∧ i.1 = 0 ∧ i.2 = j.2

def link (q : ℂ) (j i : Slot n L) : ℂ :=
  if Succ j i then 1
  else if Wrap j i then q
  else 0

/-- Readings assigned via intended transfers from all wires. -/
def current (q : ℂ) (u : Extra n L → ℂ) (i : Slot n L) : ℂ :=
  ∑ j, link q (dst j) i * u j

/-- The layered system used at the corner. -/
structure Path (P : ℕ) (b : Bool) (t : Trial n)
    (u : Extra n L → ℂ) (x y : Ports n) : Prop where
  power : t.1.1 = 1
  feed (j : Steps n L) :
    u (.inl j) = (activeTap P j).factor t.1 * current t.2 u (src (.inl j))
  passive (p) : u (.inr p) = postScale P p * emit x y p
  observe : Observe b x y fun p => current t.2 u (src (.inr p))

variable {u : Extra n L → ℂ} {P : ℕ} {t : Trial n} {b : Bool} {x y : Ports n}

def flow (u : Extra n L → ℂ) (a : Slot n L) : ℂ :=
  ∑ j, if dst j = a then u j else 0

omit [Rig] in
lemma current_zero (q : ℂ) (i : Fin n) :
    current q u (0,i) = q * flow u (Fin.last L, i) := by
  rw [current, flow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨⟨a,k⟩,e⟩ : ∃ z, dst j = z := ⟨_,rfl⟩
  simp [link, e, Succ, Wrap, eq_comm (a:=i), ite_mul]

omit [Rig] in
lemma current_succ (q : ℂ) (m : Fin L) (i : Fin n) :
    current q u (m.succ,i) = flow u (m.castSucc,i) := by
  rw [current, flow]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨⟨a,k⟩,e⟩ : ∃ z, dst j = z := ⟨_,rfl⟩
  simp [link, e, Succ, Wrap, eq_comm (a:=i), ite_mul, Fin.ext_iff]
  simp only [eq_comm (a:=m.val)]

lemma Path.block (h : Path P b t u x y) (m : Fin (L+1)) (i : Fin n) :
    flow u (m,i) =
      (∑ j, (mat P (m,i) j t.1 : ℂ) * current t.2 u (m,j)) +
      if Fin.last L = m then sun (period P) * (y.1 i - ∑ j, x.2 (j,i)) else 0 := by
  rw [flow, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · simp only [dst]
    rw [Finset.sum_eq_single (m,i)]
    · simp only [ite_true]
      rw [Fintype.sum_prod_type]
      simp_rw [h.feed]
      simp only [activeTap, src, ← Finset.sum_mul, ← Complex.ofReal_sum,
        polarization _ h.power]
    · intro p _ ne; simp [ne]
    · simp
  · simp_rw [h.passive]
    by_cases em : Fin.last L = m
    · subst m
      simp [dst, Fintype.sum_prod_type, postScale, emit, into,
        sub_eq_add_neg, mul_add, Finset.mul_sum]
    · simp [dst, em]

omit [Rig] in
lemma diag_apply (hp : t.1.1 = 1) (i : Fin n) (v : Fin n → ℂ) :
    ∑ j, (diag i j t.1 : ℂ) * v j = v i := by
  have e (j : Fin n) : diag i j t.1 = if j = i then 1 else 0 := by
    unfold diag; split
    · exact hp
    · rfl
  simp [e, apply_ite Complex.ofReal]

lemma Path.constant (h : Path P b t u x y) (m : Fin (L+1)) (i : Fin n) :
    current t.2 u (m,i) = current t.2 u (0,i) := by
  induction m using Fin.induction with
  | zero => rfl
  | succ m ih =>
    rw [current_succ, h.block]
    have ne := Fin.castSucc_ne_last m
    simp only [mat, ne, ne.symm, ite_false, add_zero]
    exact (diag_apply h.power _ (fun j => current t.2 u (m.castSucc,j))).trans ih

def mv (m : Pole.Mat n) (v : Fin n → ℂ) : Fin n → ℂ :=
  fun i => ∑ j, (m i j : ℂ) * v j

lemma last (P : ℕ) (hp : t.1.1 = 1) (i : Fin n) (v : Fin n → ℂ) :
    ∑ j, (mat P (Fin.last L,i) j t.1 : ℂ) * v j =
      sun (period P) * (v i - eps n * mv t.1.2 v i) := by
  have proj (j : Fin n) : (entry i j) t.1 = t.1.2 i j := rfl
  simp only [mat, ite_true, smul_apply, smul_eq_mul, sub_apply, proj,
    Complex.ofReal_mul, Complex.ofReal_sub, mul_assoc, sub_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, diag_apply hp, mv]

def memory (q : ℂ) (u : Extra n L → ℂ) (i : Fin n) := current q u (0,i)

lemma Path.cycle (h : Path P b t u x y) (i : Fin n) :
    let v := memory t.2 u
    v i = (t.2 * sun (period P)) *
      (v i - eps n * mv t.1.2 v i + (y.1 i - ∑ j, x.2 (j,i))) := by
  rw [show memory t.2 u = fun i => current t.2 u (0,i) from rfl]
  dsimp only
  nth_rw 1 [current_zero, h.block]
  have e := last (L := L) P h.power i (fun i => current t.2 u (0,i))
  simp only [ite_true, h.constant (Fin.last L), e, ← mul_add, ← mul_assoc]

omit [Rig] in
private lemma rearrange (q z v m y e : ℂ) (hq : q ≠ 0) (hz : z ≠ 0)
    (hv : v = q*z * (v - m + (y - e))) :
    y = (q⁻¹/z - 1)*v + m + e := by
  have t : q⁻¹/z * v = v - m + (y - e) := by
    conv_lhs => rw [hv, ← mul_assoc]
    rw [div_mul_eq_mul_div, ← mul_assoc, inv_mul_cancel₀ hq, one_mul, div_self hz, one_mul]
  rw [sub_mul, t]; ring

lemma Path.outcome (h : Path P b t u x y) (hq : t.2 ≠ 0) (i : Fin n) :
    y.1 i = dream (period P) (eps n) t.2⁻¹ t.1.2 (memory t.2 u) i + ∑ j, x.2 (j,i) :=
  rearrange _ _ _ _ _ _ hq (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (h.cycle i)

/-! ### Small matrix on unbordered tests -/

omit [Rig] in
lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

omit [Rig] in
lemma mv_bound {m : Pole.Mat n} (hm : ‖m‖ ≤ 6) (v : Fin n → ℂ) :
    ‖mv m v‖ ≤ (n:ℝ) * (6 * ‖v‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (n:ℝ)*(6*‖v‖))).mpr fun i => ?_
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ j, ‖(m i j : ℂ) * v j‖ ≤ ∑ _j : Fin n, 6 * ‖v‖ := Finset.sum_le_sum fun j _ => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul ((norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans hm))
        (norm_le_pi_norm _ _) (norm_nonneg _) (by norm_num)
    _ = _ := by simp

omit [Rig] in
lemma eps_lt (n : ℕ) : eps n * n * 6 < (1:ℝ)/8 := by
  unfold eps
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) n]

lemma gap (ht : t ∈ Box P false) {v : Fin n → ℂ}
    (h : dream (period P) (eps n) t.2⁻¹ t.1.2 v = 0) : v = 0 := by
  by_contra hv
  have nz : n ≠ 0 := by
    rintro rfl
    exact hv (funext fun i => i.elim0)
  let z := sun (period P)
  have zp : 0 < z := Real.exp_pos _
  have zn : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr zp.ne'
  let c := t.2⁻¹ / z - 1
  have lower : (1:ℝ)/8 ≤ ‖c‖ := by
    rw [show c = (t.2⁻¹ - z) / z from by rw [sub_div, div_self zn],
      norm_div, Complex.norm_real, Real.norm_of_nonneg zp.le,
      le_div_iff₀ zp, div_mul_eq_mul_div, one_mul]
    exact ht.2 nz
  have vec : c • v = -((eps n : ℂ) • mv t.1.2 v) := eq_neg_of_add_eq_zero_left h
  exact lt_irrefl _ (calc
    (1:ℝ)/8 * ‖v‖ ≤ ‖c‖ * ‖v‖ := mul_le_mul_of_nonneg_right lower (norm_nonneg _)
    _ = eps n * ‖mv t.1.2 v‖ := by
      rw [← norm_smul, vec, norm_neg, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (eps_pos _).le]
    _ ≤ eps n * ((n:ℝ) * (6 * ‖v‖)) :=
      mul_le_mul_of_nonneg_left (mv_bound ht.1.1.2 _) (eps_pos _).le
    _ < (1:ℝ)/8 * ‖v‖ := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (eps_lt n) (norm_pos_iff.mpr hv))

lemma Path.zero (h : Path P b t u x y)
    (hv : memory t.2 u = 0) (hx : x = 0) (hy : y.1 = 0) :
    u = 0 ∧ x = 0 ∧ y = 0 := by
  have z (a) : current t.2 u a = 0 := (h.constant a.1 a.2).trans (congrFun hv _)
  refine ⟨funext ?_, hx, Prod.ext hy (funext fun p => (h.observe.windows p).symm.trans (z _))⟩
  rintro (j|p)
  · rw [h.feed, z, mul_zero]; rfl
  · have e : emit x y p = 0 := by
      rcases p with _ | (i|p)
      · rfl
      · exact congrFun hy i
      · rw [hx]; rfl
    rw [h.passive, e, mul_zero]; rfl

theorem Path.wins (h : Path P b t u x y) (ht : t ∈ Box P b) {η : ℝ} (he : 0 < η) :
    (u = 0 ∧ x = 0 ∧ y = 0) ∨ Goal P η b t x y := by
  cases b with
  | false =>
    obtain ⟨hx,hy⟩ := h.observe.unbordered rfl
    refine .inl (h.zero ?_ hx hy)
    by_cases q : t.2 = 0
    · funext i
      exact (h.cycle i).trans (by rw [q, zero_mul, zero_mul]; rfl)
    · refine gap ht (funext fun i => ?_)
      simpa [hx,hy] using (h.outcome q i).symm
  | true =>
    have hv : memory t.2 u = x.1 :=
      funext fun i => (h.constant (Fin.last L) i).symm.trans (h.observe.sensors rfl i)
    have oy : y = prediction P t x := by
      apply Prod.ext
      · funext i
        rw [h.outcome (reciprocal_ne ht), hv]; rfl
      · exact funext fun p => (h.observe.windows p).symm.trans
          ((h.constant (Fin.last L) p.1).trans (congrFun hv _))
    by_cases hx : x = 0
    · refine .inl (h.zero (by rw [hv,hx]; rfl) hx ?_)
      rw [oy,hx]
      funext i; simp [prediction,dream]
    · refine .inr ⟨rfl, ?_⟩
      rw [oy, sub_self, norm_zero]
      exact mul_pos he (norm_pos_iff.mpr hx)

end Layer

/-!
## Opening the layer contacts

A single singular channel coefficient in each gap comes from a direct
link (or a one-period echo across the end gap). Split it off, leaving
a continuous kernel. New sends at x are measured in units reciprocal
to the singular gain. The model matrix then extends continuously to
the exact-contact geometry, where new sends cannot influence old
circuits or state — a triangular limit allowing unchanged use of
SB's stabilized design `Charted` (including positive-delay memory).

This file assumes a staging condition `Setup` (geometry incl the
templates needed to realize all wires).
-/

namespace Slit

open Stabilization.Branching.Stab.Port.Control.Design.Rig Layer

variable [Rig] {L P : ℕ}

/-! ### Trimming one summand -/

lemma later_iff (a b : Node) :
    Later shell O P a.ray b.ray ↔
      ∀ k : ℕ, 0 < k → Free shell O a.ray (echo (k*P) b).ray := by
  simp only [Later, echo, period_mul]
  rfl

lemma later_echo {a b : Node} (h : Later shell O P a.ray b.ray) :
    Later shell O P a.ray (echo P b).ray := by
  rw [later_iff] at h ⊢
  intro k _
  rw [← echo_add, ← one_add_mul]
  exact h _ (by omega)

lemma split [OK] [Node.Theory] {q : ℂ} {a b : Node} (pos : 0 < P)
    (ha : Admitted shell O a) (hb : Admitted shell O b)
    (h : Later shell O P a.ray b.ray) (hq : Disk P q) :
    ringBack P q a b = q * ringBack P q a (echo P b) + q * rest a (echo P b) := by
  have s := (hasSum_nat_add_iff' 1).mpr (ringBack_sum pos ha hb h (hq.wide pos))
  have t := (ringBack_sum pos ha (admit_echo hb P) (later_echo h) (hq.wide pos)).mul_left q
  rw [← sub_eq_iff_eq_add]
  simp only [Finset.sum_range_one, zero_add, pow_one, one_mul] at s
  apply s.unique
  convert t using 1; try rfl
  funext k
  rw [← echo_add, pow_succ', ← mul_assoc, add_mul (k+1) 1, one_mul,
    add_comm ((k+1)*P)]

/-- Needed at an x,y pair before tuning. -/
structure Clear (P : ℕ) (j i : Layer.Slot n L) (a b : Node) : Prop where
  here : ¬Succ j i → Quiet shell O a.ray b.ray
  later : ¬Wrap j i → Later shell O P a.ray b.ray
  later_echo : Wrap j i → Later shell O P a.ray (echo P b).ray

/-- Exact tuning of designated gains. -/
structure Tuned (P : ℕ) (j i : Layer.Slot n L) (a b : Node) (s : ℝ) : Prop where
  now (h : Succ j i) : s * direct a b = 1
  delayed (h : Wrap j i) : s * direct a (echo P b) = 1

def regular (P : ℕ) (j i : Layer.Slot n L) (q : ℂ) (a b : Node) : ℂ :=
  (if Succ j i then 0 else (direct a b : ℂ)) +
    if Wrap j i then q * (ringBack P q a (echo P b) -
      (recv (echo P b) ⬝ᵥ send a : ℝ))
    else ringBack P q a b

section
open SmoothBranching.Extensions

variable [OK] [Node.Theory] {j i : Layer.Slot n L} {q : ℂ} {a b : Node} {s : ℝ}

lemma unfold_link (pos : 0 < P)
    (ha : Admitted shell O a) (hb : Admitted shell O b)
    (h : Later shell O P a.ray b.ray) (hq : Disk P q)
    (ht : Tuned P j i a b s) :
    s * regular P j i q a b + link q j i = s * pass P q a b := by
  by_cases hw : Wrap j i
  · have hn : ¬Succ j i := fun hs => by
      have e := hs.1; rw [hw.2.1, Fin.val_zero] at e; omega
    rw [regular, ite_eq_right hn, ite_eq_left hw, link, ite_eq_right hn, ite_eq_left hw, pass,
      split pos ha hb h hq, rest, Complex.ofReal_sub]
    have e : (s : ℂ) * direct a (echo P b) = 1 := by exact_mod_cast ht.delayed hw
    linear_combination -q * e
  by_cases hs : Succ j i
  · have e : (s : ℂ) * direct a b = 1 := by exact_mod_cast ht.now hs
    rw [regular, ite_eq_left hs, ite_eq_right hw, link, ite_eq_left hs, zero_add, pass, mul_add, e, add_comm]
  · simp [regular, hs, hw, link, pass]
lemma ct_regular {Z : Type} [TopologicalSpace Z] {z : Z}
    {q : Z → ℂ} {a : Z → Node}
    (pos : 0 < P) (ha : Admitted shell O (a z)) (hb : Admitted shell O b)
    (clear : Clear P j i (a z) b) (hq : Disk P (q z))
    (ca : ContinuousAt a z) (cq : ContinuousAt q z) :
    ContinuousAt (fun v => regular P j i (q v) (a v) b) z := by
  have r (c : Node) (hc : Admitted shell O c) (h : Later shell O P (a z).ray c.ray) :
      ContinuousAt (fun v => ringBack P (q v) (a v) c) z := by
    simpa only [Function.comp_def] using
      (cd_ringBack pos ha hc h (hq.wide pos)).continuousAt.comp_of_eq
        (cq.prodMk (ca.prodMk (continuousAt_const (y := c)))) rfl
  unfold regular
  refine ContinuousAt.add ?_ ?_
  · split
    · exact continuousAt_const
    · rename_i ne
      have d : ContinuousAt (fun v => direct (a v) b) z := by
        simpa only [Function.comp_def, Function.uncurry_apply_pair] using
          (cd_direct ha hb (clear.here ne)).continuousAt.comp_of_eq
            (ca.prodMk (continuousAt_const (y := b))) rfl
      exact d.ofReal
  · split
    · rename_i hw
      exact cq.mul ((r _ (admit_echo hb P) (clear.later_echo hw)).sub
        (continuousAt_const.dotProduct ((cd_send ha).continuousAt.comp ca)).ofReal)
    · rename_i hn; exact r _ hb (clear.later hn)

end

/-! ### Staging hypothesis -/

abbrev Band (E : Type) (n L : ℕ) := E ⊕ Extra n L
abbrev Slots (n L : ℕ) := Layer.Slot n L → Node

variable {E : Type} [Fintype E]

def probe (p : Passive n) : Band E n L := .inr (.inr p)

/-- Endpoints: old from fixed wire templates; new from x,y layouts. -/
def readEnd (v : E → Trip) (Y : Slots n L) : Band E n L → Node :=
  Sum.elim (fun e => v e .A) (fun w => Y (src w))

def sendEnd (v : E → Trip) (X : Slots n L) : Band E n L → Node :=
  Sum.elim (fun e => v e .C) (fun w => X (dst w))

/-- Geometry after detuning away from exact contacts. -/
structure SetStage (P : ℕ) (v : E → Trip) (X Y : Slots n L) (s : Layer.Slot n L → ℝ) :
    Prop where
  slate : ∃ w, Slate P w ∧
    (fun i => w i .A) = readEnd v Y ∧
    (fun j => w j .C) = sendEnd v X
  apart (j i) : Apart shell O P (sendEnd v X j).ray (readEnd v Y i).ray
  tuned (j i) : Tuned P j i (X j) (Y i) (s j)
  nonzero (j) : s j ≠ 0

structure Setup (P : ℕ) (v : E → Trip) (f : E → ℝ) (X Y : Slots n L) :
    Prop where
  pos : 0 < P
  old : Charted P v f
  x_ok (j) : Admitted shell O (X j)
  y_ok (i) : Admitted shell O (Y i)
  clear (j i) : Clear P j i (X j) (Y i)
  x_old (j i) : Apart shell O P (X j).ray (v i .A).ray
  old_y (j i) : Apart shell O P (v j .C).ray (Y i).ray
  tune : ∃ᶠ p in 𝓝 (X,0), SetStage P v p.1 Y p.2

/-! ### Scaling across the new singular entries -/

def knob (P : ℕ) (f : E → ℝ) : Band E n L → Tap n
  | .inl e => tap (f e) Layer.fst
  | .inr (.inl j) => activeTap P j
  | .inr (.inr _) => tap 0 Layer.fst

/-- Send units. -/
def sigma (s : Layer.Slot n L → ℝ) : Band E n L → ℝ
  | .inl _ => 1
  | .inr j => s (dst j)

def dial (P : ℕ) (f : E → ℝ) (s : Layer.Slot n L → ℝ) : Knurl (Band E n L) n where
  base i := sigma s i * (knob P f i).base
  intensity i := (knob P f i).power
  readScale _ := 1
  sendScale p := s (dst (.inr p)) * postScale P p

variable {v : E → Trip} {f : E → ℝ} {X Y : Slots n L} {s : Layer.Slot n L → ℝ}

omit [Fintype E] in
lemma dial_neat (ne : ∀ j, s j ≠ 0) : (dial P f s).Neat where
  intensity_le := by
    rintro (e|(j|p))
    · exact tap_power (f e) _
    · exact taps_power (mat P j.1 j.2.1) j.2.2
    · exact tap_power 0 _
  read_ne _ := one_ne_zero
  send_ne _ := mul_ne_zero (ne _) (post_ne _ _)
def thru (P : ℕ) (v : E → Trip) (X Y : Slots n L) (s : Layer.Slot n L → ℝ) (q : ℂ) :
    Band E n L → Band E n L → ℂ
  | .inl j, i => pass P q (v j .C) (readEnd v Y i)
  | .inr j, .inl i => s (dst j) * pass P q (X (dst j)) (v i .A)
  | .inr j, .inr i =>
      s (dst j) * regular P (dst j) (src i) q (X (dst j)) (Y (src i)) +
        link q (dst j) (src i)

def model (P : ℕ) (v : E → Trip) (f : E → ℝ) (X Y : Slots n L) (s : Layer.Slot n L → ℝ)
    (t : Trial n) : Plant (Band E n L) n where
  column j := (sigma s j : ℂ) • post (sendEnd v X j)
  row i := hear (readEnd v Y i)
  thru := thru P v X Y s t.2
  g i := (knob P f i).factor t.1
  read _ := 1
  send := postScale P

variable {t : Trial n}

omit [Fintype E] in
lemma scales [OK] [Node.Theory] (pos : 0 < P) (st : SetStage P v X Y s) (hq : Disk P t.2) :
    Scales probe (model P v f X Y s t)
      (line P (readEnd v Y) (sendEnd v X) (dial P f s) t 1) (sigma s) (fun _ => 1) where
  nonzero := by
    rintro (j|j)
    · exact one_ne_zero
    · exact st.nonzero _
  column _ := rfl
  row i := by simp [line, model]
  read p := by simp [line, model, dial]
  send p := rfl
  g i := by
    simp only [line, model, Knurl.gain, dial, Tap.factor, Complex.ofReal_one, mul_one,
      Pi.one_apply, one_mul, Complex.ofReal_mul]
    ac_rfl
  thru j i := by
    simp only [line, model, Complex.ofReal_one, mul_one]
    rcases j with j | j
    · rw [sigma, Complex.ofReal_one, one_mul]
      rfl
    rcases i with i | i
    · rfl
    obtain ⟨w,sw,a,c⟩ := st.slate
    have ha : Admitted shell O (readEnd v Y (.inr i)) := by
      rw [← a]; exact ((sw.each _).ready _).toAdmitted
    have hc : Admitted shell O (sendEnd v X (.inr j)) := by
      rw [← c]; exact ((sw.each _).ready _).toAdmitted
    exact unfold_link pos hc ha (st.apart (.inr j) (.inr i)).next hq (st.tuned _ _)

section Corner

variable {b : Bool} {h : State} {u : Band E n L → ℂ} {x y : Ports n}

lemma empty_old (chart : Charted P v f) (ht : t ∈ Inner P b)
    (sol : Plugs probe P b t (model P v f X Y 0 t) h u x y) :
    h = 0 ∧ ∀ j, u (.inl j) = 0 := by
  let lhs := carry P t.2 h
  let m (j : E) := u (.inl j)
  have sh : h = lhs + ∑ j, m j • post (v j .C) := by
    simpa [Fintype.sum_sum_type, model, m, lhs, sigma, sendEnd] using sol.state
  have advance' : lhs = advance P t.2 (fun j => v j .C) lhs m := by
    simpa only [advance, carry_apply, lhs] using congrArg (carry P t.2) sh
  have feed (i : E) : m i =
      f i * readout P t.2 (fun j => v j .C) lhs m (v i .A) := by
    have p : Layer.fst t.1 = 1 := ht.2
    have sig : (model P v f X Y 0 t).signal P t h u (.inl i) =
        readout P t.2 (fun j => v j .C) lhs m (v i .A) := by
      rw [Plant.signal, Fintype.sum_sum_type, readout]
      simp only [model, thru, readEnd, Sum.elim_inl, Pi.zero_apply, Complex.ofReal_zero,
        zero_mul, Finset.sum_const_zero, add_zero, m, lhs]
    have no : Sum.inl i ∉ range (probe : Passive n → Band E n L) := by simp [probe]
    refine (sol.feed _ no).trans ?_
    rw [sig]
    simp only [model, knob, tap_factor, p, one_pow, one_mul]
  obtain ⟨el,em⟩ := chart.wired _ ht.1.1.2 lhs m advance' feed
  exact ⟨by simpa [el,em] using sh, congrFun em⟩

lemma corner (chart : Charted P v f) (ht : t ∈ Inner P b) {η : ℝ} (he : 0 < η) :
    Wins probe P η b t (model P v f X Y 0 t) := by
  intro h u x y sol
  obtain ⟨rfl,zu⟩ := empty_old chart ht sol
  let m (j : Extra n L) := u (.inr j)
  have sig (i) : (model P v f X Y 0 t).signal P t 0 u (.inr i) =
      current t.2 m (src i) := by
    rw [Plant.signal, Fintype.sum_sum_type, map_zero, map_zero]
    simp only [model, thru, Pi.zero_apply, Complex.ofReal_zero, zero_mul, zu, mul_zero,
      Finset.sum_const_zero, zero_add, current, m]
  have path : Path P b t m x y := {
    power := ht.2
    feed j := by
      have no : Sum.inr (Sum.inl j) ∉ range (probe : Passive n → Band E n L) := by simp [probe]
      exact (sol.feed _ no).trans (by rw [sig]; rfl)
    passive p := sol.passive p
    observe := sol.observe.copy (fun p => by
      rw [probe, sig]; simp only [model, Complex.ofReal_one, one_mul])
  }
  refine (path.wins ht.1 he).imp_left ?_
  rintro ⟨zm,ex,ey⟩
  exact ⟨rfl, funext (Sum.rec zu (congrFun zm)), ex, ey⟩

end Corner

section Open

variable [OK] [Node.Theory] {Z : Type} [TopologicalSpace Z] {z : Z}
    {X : Z → Slots n L} {s : Z → Layer.Slot n L → ℝ} {t : Z → Trial n}

lemma ct_thru (h : Setup P v f (X z) Y) (hq : Disk P (t z).2)
    (cx : Continuous X) (cs : Continuous s) (ct : Continuous t) (j i) :
    ContinuousAt (fun e => thru P v (X e) Y (s e) (t e).2 j i) z := by
  have c (j) := ((continuous_apply j).comp cx).continuousAt (x := z)
  have cq := ct.snd.continuousAt (x := z)
  rcases j with j|j
  · have apart : Apart shell O P (v j .C).ray (readEnd v Y i).ray := by
      cases i
      · exact h.old.apart ..
      · exact h.old_y ..
    have adm : Admitted shell O (readEnd v Y i) := by
      rcases i with i | i
      · exact ((h.old.slate.each i).ready .A).toAdmitted
      · exact h.y_ok _
    exact ct_pass (a := fun _ => v j .C) (b := fun _ => readEnd v Y i)
      (q := fun e => (t e).2) h.pos ((h.old.slate.each j).ready .C).toAdmitted
      adm apart.next (.inl apart.here) hq cq continuousAt_const continuousAt_const
  have sc : ContinuousAt (fun e => (s e (dst j) : ℂ)) z :=
    ((continuous_apply _).comp cs).continuousAt.ofReal
  rcases i with i|i
  · have ap := h.x_old (dst j) i
    simpa only [thru, ContinuousAt] using sc.tendsto.mul
      (ct_pass (a := fun e => X e (dst j)) (b := fun _ => v i .A)
        (q := fun e => (t e).2) h.pos (h.x_ok _) ((h.old.slate.each i).ready .A).toAdmitted
        ap.next (.inl ap.here) hq cq (c _) continuousAt_const).tendsto
  · have cl : ContinuousAt (fun e => link (t e).2 (dst j) (src i)) z := by
      unfold link
      split
      · exact continuousAt_const
      split
      · exact cq
      · exact continuousAt_const
    simpa only [thru, ContinuousAt] using
      (sc.tendsto.mul (ct_regular (q := fun e => (t e).2) (a := fun e => X e (dst j))
        h.pos (h.x_ok _) (h.y_ok (src i)) (h.clear _ _) hq (c _) cq).tendsto).add cl.tendsto

lemma reg_model (h : Setup P v f (X z) Y) (hq : Disk P (t z).2)
    (cx : Continuous X) (cs : Continuous s) (ct : Continuous t) :
    RegularAt (fun e => model P v f (X e) Y (s e) (t e)) z where
  column j := by
    rcases j with j|j
    · exact continuousAt_const
    · have cp := (cd_post (h.x_ok (dst j))).continuousAt.comp_of_eq
        (show ContinuousAt (fun e => X e (dst j)) z from
          ((continuous_apply _).comp cx).continuousAt) rfl
      simpa only [model, Function.comp_def, sigma, sendEnd, Sum.elim_inr, ContinuousAt] using
        (((continuous_apply (dst j)).comp cs).tendsto z).ofReal.smul cp.tendsto
  row i _ := ((hear (readEnd v Y i)).continuous.comp continuous_snd).continuousAt
  thru := ct_thru h hq cx cs ct
  g i := by
    let a := knob P f i
    simpa only [model, Tap.factor, Function.comp_def, ContinuousAt, a] using
      ((((a.power.continuous.comp ct.fst).tendsto z).pow 4).mul
        (tendsto_const_nhds (x := a.base))).ofReal
  read _ := continuousAt_const
  send _ := continuousAt_const

end Open

theorem Setup.done [OK] [Node.Theory] (h : Setup P v f X Y) {η : ℝ} (he : 0 < η) :
    Done n P η := by
  have near : ∀ᶠ p in 𝓝 (X,0), ∀ b, ∀ t ∈ Inner P b,
      Wins probe P η b t (model P v f p.1 Y p.2 t) := by
    apply eventually_all.mpr
    intro b
    apply compact_inner.eventually_forall_of_forall_eventually
    intro t ht
    refine wins_near (corner h.old ht he) ?_ continuousAt_snd ?_
    · rintro rfl; exact reciprocal_ne ht.1
    exact reg_model (z := ((X,(0 : Layer.Slot n L → ℝ)),t)) (X := fun p => p.1.1)
      (s := fun p => p.1.2) (t := Prod.snd) h ht.1.1.2
      continuous_fst.fst continuous_fst.snd continuous_snd
  obtain ⟨⟨X',s⟩,st,win⟩ := (h.tune.and_eventually near).exists
  obtain ⟨w,sl,a,c⟩ := st.slate
  apply Planned.done (probe := probe) (v := w) (k := dial P f s)
  refine ⟨h.pos, fun _ _ e => Sum.inr.inj (Sum.inr.inj e),
    dial_neat st.nonzero, sl, ?_, ?_⟩
  · intro j i
    rw [show w i .A = _ from congrFun a i, show w j .C = _ from congrFun c j]
    exact st.apart ..
  · intro b t ht
    rw [a,c]
    exact (win b t ht).of_scales (scales h.pos st ht.1.1.2)

end Slit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Park
