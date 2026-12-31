module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderPoly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Reader API

The degree of a polynomial arc needn't be specified explicitly
(`APoly`). Similarly with clean formulas that depend on the reader
input: we usually just check they map arc to arc (`ReadPoly`) and
bound the output at *unit* cost.

The API gives resulting estimates:

* differentiation in the field variable (`readAD`), including at
  non-unit cost;
* finite-difference control along paths (even though the paths may
  have tiny discontinuities);
* reading with cutoffs, mapping chamber-tame paths to such paths.

Also included: nesting and exact localization of the cutoffs.
For computation see `Reader.Exec`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section

noncomputable section

open scoped Ultra.Grow

open Ultra Param Filter
open scoped Topology

/-! ## Reading windows -/

lemma one_le_readPad (h : ℝ) : 1 ≤ readPad h :=
  le_add_of_nonneg_left (by positivity)

lemma readPad_le (w : Bool) (h : ℝ) : readPad h ≤ padLen w h := by
  cases w
  · dsimp [padLen]
    linarith [one_le_readPad h]
  · exact le_rfl

lemma padInner_range (w : Bool) :
    0.1311 ≤ padInner w ∧ padInner w < padOuter w ∧ padOuter w ≤ 0.1314 := by
  cases w <;> norm_num [padInner, padOuter]

lemma padInner_pos (w : Bool) : 0 < padInner w :=
  lt_of_lt_of_le (by norm_num) (padInner_range _).1

lemma padOuter_pos (w : Bool) : 0 < padOuter w :=
  (padInner_pos w).trans (padInner_range w).2.1

lemma pad_sq_pos (w : Bool) : 0 < padOuter w ^ 2 - padInner w ^ 2 :=
  sub_pos.mpr (pow_lt_pow_left₀ (padInner_range w).2.1 (padInner_pos w).le (by decide))

private lemma continuous_radius : Continuous (fun x : V 4 => rad (sp x)) :=
  continuous_rad.comp (continuous_pi fun _ => continuous_apply _)

lemma isClosed_readWin (w h t₀ t₁) : IsClosed (readWin w h t₀ t₁) :=
  (isClosed_le continuous_radius continuous_const).inter
    (isClosed_Icc.preimage (continuous_apply _))

lemma cutRead_apply (w h t₀ t₁ n x) :
    cutRead w h t₀ t₁ n x = (readFactor w h t₀ t₁ x / h) • n x := rfl

section
variable {w : Bool} {h t₀ t₁ : ℝ} {x : V 4}

lemma readFactor_one (r : rad (sp x) ≤ padInner w)
    (l : t₀ - padLen w h ≤ x 0) (u : x 0 ≤ t₁ + padLen w h) :
    readFactor w h t₀ t₁ x = 1 := by
  rw [readFactor, Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul, one_mul]
  · linarith only [u]
  · linarith only [l]
  · exact (one_le_div (pad_sq_pos _)).mpr
      (sub_le_sub_left (pow_le_pow_left₀ (rad_nonneg _) r 2) _)

lemma cutRead_inside (hh : h ≠ 0) (r : rad (sp x) ≤ padInner w)
    (l : t₀ - padLen w h ≤ x 0) (u : x 0 ≤ t₁ + padLen w h)
    (n : Fld) :
    h • cutRead w h t₀ t₁ n x = n x := by
  rw [cutRead_apply, readFactor_one r l u, smul_smul, one_div, mul_inv_cancel₀ hh, one_smul]

lemma cutRead_germ (hh : h ≠ 0) (r : rad (sp x) < padInner w)
    (l : t₀ - padLen w h < x 0) (u : x 0 < t₁ + padLen w h) (n : Fld) :
    h • cutRead w h t₀ t₁ n =ᶠ[𝓝 x] n := by
  have ht := (continuous_apply 0).continuousAt (x := x)
  filter_upwards [continuous_radius.continuousAt.eventually (ge_mem_nhds r),
    ht.eventually (le_mem_nhds l), ht.eventually (ge_mem_nhds u)] with y r l u
  exact cutRead_inside hh r l u n

lemma readFactor_outside (hx : x ∉ readWin w h t₀ t₁) : readFactor w h t₀ t₁ x = 0 := by
  rw [readFactor]
  by_cases r : rad (sp x) ≤ padOuter w
  · by_cases l : t₀ - padLen w h - 1 ≤ x 0
    · have u : ¬ x 0 ≤ t₁ + padLen w h + 1 := fun u => hx ⟨r, l, u⟩
      exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr (le_of_not_ge u)))
    · exact mul_eq_zero_of_left (mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr (le_of_not_ge l)))) _
  · rw [Real.smoothTransition.zero_of_nonpos, zero_mul, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (pow_le_pow_left₀ (padOuter_pos _).le (le_of_not_ge r) 2))
      (pad_sq_pos _).le

lemma cutRead_outside (hx : x ∉ readWin w h t₀ t₁) (n : Fld) :
    cutRead w h t₀ t₁ n x = 0 := by
  rw [cutRead_apply, readFactor_outside hx, zero_div, zero_smul]

lemma cutRead_germ_outside (hx : x ∉ readWin w h t₀ t₁) (n : Fld) :
    cutRead w h t₀ t₁ n =ᶠ[𝓝 x] 0 :=
  eventually_of_mem ((isClosed_readWin ..).isOpen_compl.mem_nhds hx)
    (fun _ hy => cutRead_outside hy n)

end

lemma cutRead_congr {w : Bool} {h t₀ t₁ : ℝ} {m n : Fld}
    (eq : Set.EqOn m n (readWin w h t₀ t₁)) :
    cutRead w h t₀ t₁ m = cutRead w h t₀ t₁ n := by
  funext x
  by_cases hx : x ∈ readWin w h t₀ t₁
  · rw [cutRead_apply, cutRead_apply, eq hx]
  · rw [cutRead_outside hx, cutRead_outside hx]

/-- Restoring a write reader before passing through a wire reader.
So the extra cutoff for any whole write job has no effect on its wires. -/
lemma wireRead_writeRead {h t₀ t₁ s₀ s₁ : ℝ} (hh : h ≠ 0)
    (l : s₀ ≤ t₀) (u : t₁ ≤ s₁) (n : Fld) :
    wireRead h t₀ t₁ (h • writeRead h s₀ s₁ n) = wireRead h t₀ t₁ n := by
  apply cutRead_congr
  rintro x ⟨r, a, b⟩
  refine cutRead_inside hh (w := false) r ?_ ?_ n
  · refine le_trans ?_ a
    simp only [padLen, Bool.false_eq_true, ↓reduceIte]
    linarith only [one_le_readPad h, l]
  · refine le_trans b ?_
    simp only [padLen, Bool.false_eq_true, ↓reduceIte]
    linarith only [one_le_readPad h, u]

/-! ## The window lies within zone and contains a limited time fringe -/

section
variable [Scale] {h t₀ t₁ c : Hy ℝ}

private lemma log_of_sq (x y : Hy ℝ) (hx : Ev (0 < x)) (hy : Ev (0 < y))
    (p : x^2 ≺[sub] y) : Ev (Real.log y⁻¹ ≤ 2 * Real.log x⁻¹) := by
  filter_upwards [p.strict.lt, hx, hy] with _ g hx hy
  rw [abs_of_pos hy, abs_of_pos (sq_pos_of_pos hx)] at g
  have q := Real.log_le_log (sq_pos_of_pos hx) g.le
  rw [Real.log_pow, Nat.cast_ofNat] at q
  rwa [Real.log_inv, Real.log_inv, mul_neg, neg_le_neg_iff]

lemma log_inv_bounds (ok : Scale.Ok) (hp : Ev (0 < h)) (hs : h ≐[sub] hh) :
    Ev (L ≤ 2 * Real.log h⁻¹ ∧ Real.log h⁻¹ ≤ 2 * L) :=
  (log_of_sq h hh hp ok.pos (by ugrow [hs, ok.strict, hp])).and
    (log_of_sq hh h ok.pos hp (by ugrow [hs, ok.strict, hp]))

lemma padLen_bounds (ok : Scale.Ok) (hp : Ev (0 < h)) (hs : h ≐[sub] hh)
    (w : Hy Bool) :
    1 ≺[Budget.level YY] padLen w h ∧ padLen w h ≺[Budget.level YY] L := by
  have logs := log_inv_bounds ok hp hs
  have eq : Ev ((√(Real.log h⁻¹))^2 = Real.log h⁻¹) := by
    filter_upwards [logs, ok.L_pos] with _ g p
    exact Real.sq_sqrt (by linarith only [g.1, p])
  have pad : Ev (readPad h ≤ padLen w h ∧ padLen w h ≤ 2 * readPad h) := by
    apply Ev.of_forall
    intro
    refine ⟨readPad_le _ _, ?_⟩
    rw [padLen]
    split
    · linarith only [one_le_readPad h]
    · exact le_rfl
  unfold readPad at pad
  ugrow [logs, ok.L_pos, eq, ok.one_strict_L, pad]

variable {w : Hy Bool} {x : Hy (V 4)}

omit [Scale] in
lemma inner_readWin (hx : Ev (x ∈ readWin w h t₀ t₁)) : Inner x := by
  refine ⟨0.1314, .const _, hx.mono (fun g => ⟨by norm_num [Rcpu], ?_⟩)⟩
  exact g.1.trans (padInner_range w).2.2

lemma zone_readWin (ok : Scale.Ok) (hp : Ev (0 < h)) (hs : h ≐[sub] hh)
    (h₀ : Zone c t₀) (h₁ : Zone c t₁)
    (hx : Ev (x ∈ readWin w h t₀ t₁)) :
    Zone c (x 0) := by
  have e : Ev (max (c - x 0) 0 ≤ max (c - t₀) 0 + (padLen w h + 1) ∧
      max (x 0 - c) 0 ≤ max (t₁ - c) 0 + (padLen w h + 1)) := by
    filter_upwards [hx] with _ hx
    have p : 0 ≤ padLen w h + 1 := by
      linarith only [(one_le_readPad h).trans (readPad_le w h)]
    exact ⟨max_le (by linarith only [hx.2.1, le_max_left (c - t₀) 0])
      (add_nonneg (le_max_right ..) p),
      max_le (by linarith only [hx.2.2, le_max_left (t₁ - c) 0])
        (add_nonneg (le_max_right ..) p)⟩
  unfold Zone
  have p : Ev (0 ≤ max (c - x 0) 0 ∧ 0 ≤ max (x 0 - c) 0) :=
    .of_forall ⟨le_max_right .., le_max_right ..⟩
  ugrow [p, h₀.1, h₁.2, (padLen_bounds ok hp hs w).2, e, ok.one_strict_L]

lemma near_readWin (ok : Scale.Ok) (hp : Ev (0 < h)) (hs : h ≐[sub] hh)
    (h₀ : NearTime c t₀) (h₁ : NearTime c t₁)
    (hx : Ev (x ∈ readWin w h t₀ t₁)) :
    NearTime c (x 0) := by
  have e : Ev ((t₀-c) - (padLen w h + 1) ≤ x 0 - c ∧
      x 0 - c ≤ (t₁-c) + (padLen w h + 1)) :=
    hx.mono (fun g => ⟨by linarith only [g.2.1], by linarith only [g.2.2]⟩)
  unfold NearTime at *
  ugrow [e, h₀, h₁, (padLen_bounds ok hp hs w).2, ok.one_strict_L]

lemma cutRead_plateau (ok : Scale.Ok) (hp : Ev (0 < h)) (hs : h ≐[sub] hh)
    (hr : Ev (rad (sp x) < padInner w)) (hc : Ev (c ∈ Set.Icc t₀ t₁))
    (ht : Lim (x 0 - c)) :
    Ev (∀ n : Fld, h • cutRead w h t₀ t₁ n =ᶠ[𝓝 x] n) := by
  have g : x 0 - c ≺[Budget.level YY] padLen w h :=
    fun b => (padLen_bounds ok hp hs w).1 (b.trans ht)
  filter_upwards [hp, hr, hc, g.strict.lt] with _ hp hr hc lt n
  have p := (one_le_readPad h).trans (readPad_le w h)
  rw [abs_of_pos (zero_lt_one.trans_le p), abs_lt] at lt
  exact cutRead_germ hp.ne' hr (by linarith only [hc.1, lt.1]) (by linarith only [hc.2, lt.2]) n

end

/-! ## Raw bounded fields -/

open scoped FastInstances

/-- The pointwise bound on a reader derivative. -/
def readNorm (j : ℕ) (m : Fld) (x : V 4) :=
  ‖iteratedFDeriv ℝ j m x‖

lemma readNorm_nonneg (j m x) : 0 ≤ readNorm j m x := norm_nonneg _

lemma readNorm_zero (m x) : readNorm 0 m x = ‖m x‖ := norm_iteratedFDeriv_zero

def ReadSmall (k : ℕ) (m : Fld) (r : ℝ) :=
  ContDiff ℝ k m ∧ ∀ j ≤ k, ∀ x, readNorm j m x ≤ r

lemma readBounded_iff {k m} : ReadBounded k m ↔ ∃ r, ReadSmall k m r :=
  exists_and_left.symm

namespace ReadSmall
variable {k : ℕ} {m n : Fld} {r s : ℝ}

lemma mono (h : ReadSmall k m r) (e : r ≤ s) : ReadSmall k m s :=
  ⟨h.1, fun j hj x => (h.2 j hj x).trans e⟩

lemma zero : ReadSmall k 0 0 := by
  refine ⟨contDiff_const, fun j _ x => ?_⟩
  rw [readNorm, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]

lemma nonneg (h : ReadSmall k m r) : 0 ≤ r :=
  (readNorm_nonneg ..).trans (h.2 0 (Nat.zero_le _) 0)

private lemma cd (h : ReadSmall k m r) {j : ℕ} (hj : j ≤ k) (x : V 4) :
    ContDiffAt ℝ j m x :=
  (h.1.of_le (by exact_mod_cast hj)).contDiffAt

lemma add (h : ReadSmall k m r) (g : ReadSmall k n s) :
    ReadSmall k (m+n) (r+s) := by
  refine ⟨h.1.add g.1, fun j hj x => ?_⟩
  rw [readNorm, iteratedFDeriv_add_apply (h.cd hj x) (g.cd hj x)]
  exact (norm_add_le ..).trans (add_le_add (h.2 j hj x) (g.2 j hj x))

lemma smul (h : ReadSmall k m r) (s : ℝ) :
    ReadSmall k (s • m) (|s| * r) := by
  refine ⟨h.1.const_smul s, fun j hj x => ?_⟩
  rw [readNorm, iteratedFDeriv_const_smul_apply (h.cd hj x), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.2 j hj x) (abs_nonneg _)

lemma bounded (h : ReadSmall k m r) : ReadBounded k m :=
  readBounded_iff.mpr ⟨_, h⟩

lemma sum {ι : Type} (s : Finset ι) (m : ι → Fld) (h : ∀ i ∈ s, ReadSmall k (m i) r) :
    ReadSmall k (∑ i ∈ s, m i) (s.card * r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm _ r]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end ReadSmall

def readSubspace (k : ℕ) : Submodule ℝ Fld where
  carrier := {m | ReadBounded k m}
  zero_mem' := ReadSmall.zero.bounded
  add_mem' {_ _} h g := by
    obtain ⟨_, h⟩ := readBounded_iff.mp h
    obtain ⟨_, g⟩ := readBounded_iff.mp g
    exact (h.add g).bounded
  smul_mem' s _ h := by
    obtain ⟨_, h⟩ := readBounded_iff.mp h
    exact (h.smul s).bounded

/-! ## Cost -/

namespace ReadCost

variable [Scale] {m n : Hy Fld} {a d s : Hy ℝ}

lemma norm (h : ReadCost a m) (j : Hy ℕ) (hj : Ev (j ≤ kReader)) (x : Hy (V 4)) :
    readNorm j m x ≲[sub] hh^a := by
  have g := (h x).2 j hj
  simp only [mul_zero, sub_zero] at g
  exact g

lemma val (h : ReadCost a m) (x : Hy (V 4)) : ‖m x‖ ≲[sub] hh^a := by
  simpa only [readNorm_zero] using h.norm 0 (.of_forall (Nat.zero_le _)) x

lemma cd (h : ReadCost a m) : Ev (ContDiff ℝ kReader m) := by
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun x => (h x).1

lemma uniform {ι : Hy Type} [∀ [UIdx], Nonempty ι] (p : Family (ι → Prop))
    (f : Family (ι → Fld)) (h : ∀ i : Family ι, Ev (p i) → ReadCost a (f i)) :
    ∃ C : Hy ℝ, C ≲[sub] hh^a ∧ Ev (∀ i, p i → ReadSmall kReader (f i) C) := by
  obtain ⟨C, hC, -, hc⟩ := sub.uniform
    (fun i : ι × ℕ × V 4 => p i.1 ∧ i.2.1 ≤ kReader)
    (fun i => readNorm i.2.1 (f i.1) i.2.2)
    (fun _ => hh^a)
    (fun i hi => (h i.1 (hi.mono And.left)).norm i.2.1 (hi.mono And.right) i.2.2)
  have cd : Ev (∀ i, p i → ContDiff ℝ kReader (f i)) :=
    ev_forall'.mpr fun i => ev_imp.mpr (fun hi => (h i hi).cd)
  refine ⟨C * |hh^a|, by ugrow [sub.bound_one.mpr hC], ?_⟩
  filter_upwards [hc, cd] with _ hc cd i hi
  exact ⟨cd i hi, fun j hj x =>
    (le_abs_self _).trans (hc (i,j,x) ⟨hi,hj⟩)⟩

lemma small (h : ReadCost a m) :
    ∃ C : Hy ℝ, C ≲[sub] hh^a ∧ Ev (ReadSmall kReader m C) := by
  obtain ⟨C, hc, e⟩ := uniform (fun _ : Unit => True) (fun _ => m) (fun _ _ => h)
  exact ⟨C, hc, e.mono (fun g => g () trivial)⟩

lemma bounded (h : ReadCost a m) : Ev (ReadBounded kReader m) := by
  obtain ⟨_, _, g⟩ := h.small
  exact g.mono (fun q => q.bounded)

lemma of_small {C : Hy ℝ} (hc : C ≲[sub] hh^a) (p : Ev (ReadSmall kReader m C)) :
    ReadCost a m := by
  intro x
  exact ⟨p.mono (fun q => q.1.contDiffAt), fun j hj => by
    simp only [mul_zero, sub_zero]
    refine Budget.Bound.trans (sub.of_at (sub.const 1) ?_) hc
    filter_upwards [p, hj] with _ q hj
    rw [abs_norm, one_mul]
    exact (q.2 j hj x).trans (le_abs_self _)⟩

lemma zero : ReadCost a 0 :=
  of_small (C := 0) (by ugrow []) (.of_forall .zero)

lemma add (h : ReadCost a m) (g : ReadCost a n) : ReadCost a (m+n) := by
  obtain ⟨_, hc, p⟩ := h.small
  obtain ⟨_, hd, q⟩ := g.small
  exact of_small (hc.add hd) ((p.and q).mono (fun z => z.1.add z.2))

lemma mono (h : ReadCost a m) (ok : Scale.Ok) (e : Ev (d ≤ a)) :
    ReadCost d m := by
  obtain ⟨_, hc, p⟩ := h.small
  exact of_small (hc.trans (ok.rpow_le e)) p

lemma congr (h : ReadCost a m) (e : Ev (m = n)) : ReadCost a n := by
  obtain ⟨_, hc, p⟩ := h.small
  exact of_small hc ((e.and p).mono (fun z => by rw [← z.1]; exact z.2))

lemma smul_unit (h : ReadCost a m) (hs : s ≲[sub] 1) :
    ReadCost a (s • m) := by
  obtain ⟨C, hc, p⟩ := h.small
  exact of_small (C := |s| * C) (by ugrow [hs, hc]) (p.mono (fun q => q.smul s))

lemma neg (h : ReadCost a m) : ReadCost a (-m) :=
  (h.smul_unit (s := -1) (by ugrow [])).congr (.of_forall (neg_one_smul ..))

lemma sub (h : ReadCost a m) (g : ReadCost a n) : ReadCost a (m-n) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma smul_to (h : ReadCost a m) (ok : Scale.Ok) (hs : s ≲[CPU.sub] hh^(d-a)) :
    ReadCost d (s • m) := by
  obtain ⟨C, hc, p⟩ := h.small
  have eq : Ev (hh^(d-a) * hh^a = hh^d) :=
    ok.pos.mono (fun hp => by rw [← Real.rpow_add hp, sub_add_cancel])
  exact of_small (C := |s| * C) (by ugrow [hs, hc, eq]) (p.mono (fun q => q.smul s))

lemma smul (h : ReadCost a m) (ok : Scale.Ok) (hs : s ≲[CPU.sub] hh^d) :
    ReadCost (d+a) (s • m) :=
  h.smul_to ok (by simpa only [add_sub_cancel_right])

lemma factor (h : ReadCost a m) (ok : Scale.Ok) :
    ∃ n : Hy Fld, ReadCost 0 n ∧ Ev (m = hh^a • n) := by
  refine ⟨hh^(0-a) • m, h.smul_to ok (.refl _), ?_⟩
  exact ok.pos.mono (fun hp => by rw [smul_smul, ← Real.rpow_add hp,
    zero_sub, add_neg_cancel, Real.rpow_zero, one_smul])

lemma sum {ι : Hy Type} [∀ [UIdx], Nonempty ι] {s : Family (Finset ι)}
    {f : Family (ι → Fld)} (hs : ↑s.card ≲[CPU.sub] 1)
    (h : ∀ i : Family ι, Ev (i ∈ s) → ReadCost a (f i)) :
    ReadCost a (∑ i ∈ s, f i) := by
  obtain ⟨C, hc, p⟩ := uniform (· ∈ s) f h
  exact of_small (C := s.card * C) (by ugrow [hs, hc]) (p.mono (fun q => .sum s f q))

end ReadCost

namespace ReadArc

variable [Scale]

lemma const {m : Hy Fld} (h : ReadCost 0 m) : ReadArc (fun _ => m) :=
  ⟨.const _, fun _ _ => h⟩

lemma ray {m : Hy Fld} (h : ReadCost 0 m) : ReadArc (fun t => t • m) :=
  ⟨APoly.id.smul (.const _), fun _ ht => h.smul_unit (ht.bound sub)⟩

lemma add {m n : Hy (ℝ → Fld)} (h : ReadArc m) (g : ReadArc n) :
    ReadArc (fun t => m t + n t) :=
  ⟨h.1.add g.1, fun t ht => (h.2 t ht).add (g.2 t ht)⟩

end ReadArc

/-! ## Linearization

On a small ball it is easy to test additivity on a single bivariate
variation. This yields raw additivity, not just approximate:
the polynomial identity is exact. Any bounded field rescales to such
a small one; thus the derivative extends to their whole subspace, and
can be represented by an actual linear map. `readAD` chooses such a
representative, including without any topology on the outputs.
-/

section
variable {k : ℕ}

private lemma common_unit {m n : Fld} (hm : ReadBounded k m) (hn : ReadBounded k n) :
    ∃ (r : ℝ) (u v : Fld), ReadSmall k u 1 ∧ ReadSmall k v 1 ∧
      m = r • u ∧ n = r • v := by
  obtain ⟨a, hm⟩ := readBounded_iff.mp hm
  obtain ⟨b, hn⟩ := readBounded_iff.mp hn
  let r := max 1 (max a b)
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have prep {m c} (h : ReadSmall k m c) (e : c ≤ max a b) :
      ReadSmall k (r⁻¹ • m) 1 :=
    (h.smul r⁻¹).mono (by
      rw [abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]
      exact e.trans (le_max_right ..))
  exact ⟨r, _, _, prep hm (le_max_left ..), prep hn (le_max_right ..),
    (smul_inv_smul₀ hr.ne' _).symm, (smul_inv_smul₀ hr.ne' _).symm⟩

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def readSlope (f : Fld → E) (m : Fld) : E :=
  apCoeff (fun t => f (t • m)) 1

private lemma slope_represent (f : Fld → E)
    (poly : ∀ m, ReadSmall k m 1 → ∃ d, ArcPoly d (fun t => f (t • m)))
    (add : ∀ m n, ReadSmall k m 1 → ReadSmall k n 1 →
      readSlope f (m+n) = readSlope f m + readSlope f n) :
    ∃ L : Fld →ₗ[ℝ] E, ∀ m, ReadBounded k m → L m = readSlope f m := by
  have mul₁ {m} (h : ReadSmall k m 1) (s : ℝ) :
      readSlope f (s • m) = s • readSlope f m := by
    obtain ⟨d, p⟩ := poly m h
    simpa only [readSlope, smul_smul, pow_one] using p.coeff_scale s 1
  have mul' {m} (h : ReadBounded k m) (s : ℝ) :
      readSlope f (s • m) = s • readSlope f m := by
    obtain ⟨r,u,_,hu,_,rfl,_⟩ := common_unit h h
    rw [smul_smul, mul₁ hu, mul₁ hu, smul_smul]
  have add' {m n} (h : ReadBounded k m) (g : ReadBounded k n) :
      readSlope f (m+n) = readSlope f m + readSlope f n := by
    obtain ⟨r,u,v,hu,hv,rfl,rfl⟩ := common_unit h g
    rw [← smul_add, mul' (hu.add hv).bounded, add _ _ hu hv, smul_add,
      mul₁ hu, mul₁ hv]
  let l : readSubspace k →ₗ[ℝ] E :=
    { toFun := fun m => readSlope f m
      map_add' := fun m n => add' m.property n.property
      map_smul' := fun s m => mul' m.property s }
  obtain ⟨L, eq⟩ := l.exists_extend
  exact ⟨L, fun m hm => LinearMap.congr_fun eq ⟨m,hm⟩⟩

end

namespace ReadPoly

variable [Scale] {m n : Hy Fld}

section
variable {E : Hy Type} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
  {f : Family (Fld → E)}

lemma ray (hf : ReadPoly f) (hm : ReadCost 0 m) :
    APoly (fun t => f (t • m)) :=
  hf _ (.ray hm)

private lemma slope_add (hf : ReadPoly f) (hm : ReadCost 0 m) (hn : ReadCost 0 n) :
    Ev (readSlope f (m+n) = readSlope f m + readSlope f n) := by
  have p := APoly.coeff_diag (f := fun x y => f (x • m + y • n))
    (fun y hy => hf _ ((ReadArc.ray hm).add (.const (hn.smul_unit (hy.bound sub)))))
    (fun x hx => hf _ ((ReadArc.const (hm.smul_unit (hx.bound sub))).add (.ray hn)))
  simpa only [readSlope, smul_add, zero_smul, zero_add, add_zero] using p

lemma represents (hf : ReadPoly f) :
    Ev (∀ m, ReadBounded kReader m →
      readAD f m = apCoeff (fun t => f (t • m)) 1) := by
  have unit (m : Hy Fld) (hm : Ev (ReadSmall kReader m 1)) : ReadCost 0 m :=
    ReadCost.of_small (by simp only [Real.rpow_zero]; exact .refl _) hm
  have p : Ev (∀ m, ReadSmall kReader m 1 → ∃ d, ArcPoly d (fun t => f (t • m))) := by
    refine ev_forall.mpr fun m => ev_imp.mpr fun hm => ?_
    obtain ⟨_, _, q⟩ := (hf.ray (unit m hm)).degree
    exact q.mono (fun p => ⟨_, p⟩)
  have q : Ev (∀ m n, ReadSmall kReader m 1 → ReadSmall kReader n 1 →
      readSlope f (m+n) = readSlope f m + readSlope f n) :=
    ev_forall.mpr fun m => ev_forall.mpr fun n => ev_imp.mpr fun hm => ev_imp.mpr fun hn =>
      hf.slope_add (unit m hm) (unit n hn)
  filter_upwards [p, q] with _ p q
  rw [readAD]
  exact Classical.epsilon_spec (slope_represent f p q)

lemma ad (hf : ReadPoly f) {a : Hy ℝ} (hm : ReadCost a m) :
    Ev (readAD f m = apCoeff (fun t => f (t • m)) 1) := by
  filter_upwards [hf.represents, hm.bounded] with _ rep h using rep m h

end

/-! ## Estimates -/

private lemma arc (ok : Scale.Ok) {d : Hy ℝ} (hd : Ev (0 ≤ d)) : Arc (hh^d) := by
  filter_upwards [ok.pos, ok.lt_one, ok.rpow_pos d, hd] with _ hp lt ht hd
  rw [abs_of_pos ht]
  exact Real.rpow_le_one hp.le lt.le hd

variable {E : Hy Type} [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
  {f : Family (Fld → E)} {v d : Hy ℝ}

lemma ad_unit (hf : ReadPoly f) (h : ∀ m : Hy Fld, ReadCost 0 m → ‖f m‖ ≲[sub] v)
    (hm : ReadCost 0 m) :
    ‖readAD f m‖ ≲[sub] v := by
  have p := (hf.ray hm).coeff_bound level_le_sub
    (fun _ ht => h _ (hm.smul_unit (ht.bound sub))) 1
  have eq : Ev (‖readAD f m‖ = ‖apCoeff (fun t => f (t • m)) 1‖) :=
    (hf.ad hm).mono (fun q => by rw [q])
  ugrow [p, eq]

lemma ad_bound (hf : ReadPoly f) (ok : Scale.Ok)
    (h : ∀ m : Hy Fld, ReadCost 0 m → ‖f m‖ ≲[sub] v) (hm : ReadCost d m) :
    ‖readAD f m‖ ≲[sub] hh^d * v := by
  obtain ⟨u,hu,e⟩ := hm.factor ok
  have eq : Ev (‖readAD f m‖ = hh^d * ‖readAD f u‖) := by
    filter_upwards [e, ok.rpow_pos d] with _ e hp
    rw [e, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  ugrow [eq, hf.ad_unit h hu]

lemma lip (hf : ReadPoly f) (ok : Scale.Ok)
    (h : ∀ m : Hy Fld, ReadCost 0 m → ‖f m‖ ≲[sub] v)
    (hd : Ev (0 ≤ d)) (hn : ReadCost 0 n) (hm : ReadCost d (m-n)) :
    ‖f m - f n‖ ≲[sub] hh^d * v := by
  obtain ⟨u,hu,e⟩ := hm.factor ok
  have p := (hf _ ((ReadArc.ray hu).add (.const hn))).diff_bound level_le_sub
    (fun _ ht => h _ ((hu.smul_unit (ht.bound sub)).add hn)) (arc ok hd)
  simp only [zero_smul, zero_add] at p
  have eq : Ev (‖f m - f n‖ = ‖f (hh^d • u + n) - f n‖) :=
    e.mono (fun q => by rw [← q, sub_add_cancel])
  ugrow [p, eq]

lemma quadratic (hf : ReadPoly f) (ok : Scale.Ok)
    (h : ∀ m : Hy Fld, ReadCost 0 m → ‖f m‖ ≲[sub] v)
    (hd : Ev (0 ≤ d)) (hm : ReadCost d m) :
    ‖f m - f 0 - readAD f m‖ ≲[sub] (hh^d)^2 * v := by
  obtain ⟨u,hu,e⟩ := hm.factor ok
  have p := (hf.ray hu).quadratic_bound level_le_sub
    (fun _ ht => h _ (hu.smul_unit (ht.bound sub))) (arc ok hd)
  have eq : Ev (‖f m - f 0 - readAD f m‖ =
      ‖f (hh^d • u) - f ((0:ℝ) • u) - hh^d • apCoeff (fun t => f (t • u)) 1‖) := by
    filter_upwards [e, hf.ad hu] with _ e he
    rw [e, map_smul, zero_smul, he]
  ugrow [p, eq]

end ReadPoly

/-! ## Affine criterion

Sometimes easier than computing coefficients, especially for affine
operations only known on the reader ball.
-/

open ArcPoly Finset

lemma weight_lim {d i : Hy ℕ} (hd : Std YY d) (hi : Ev (i ≤ d))
    {t : Hy ℝ} (ht : Arc t) :
    Lim (weight d i t) := by
  have p := hd.map₂ (hd.of_le hi)
    (fun d i C => ∀ t ∈ Set.Icc (-1) 1, ‖weight d i t‖ ≤ C)
  obtain ⟨C,hc,e⟩ := p.ev_exists.mp (hi.mono (fun h =>
    isCompact_Icc.exists_bound_of_continuousOn
      (poly_weight (mem_range.mpr (Nat.lt_succ_iff.mpr h))).continuous.continuousOn))
  refine Budget.Bound.trans ?_ hc.level_bound
  apply (Budget.level YY).of_at ((Budget.level YY).const 1)
  filter_upwards [e, ht] with _ e ht
  rw [one_mul]
  exact (e t (abs_le.mp ht)).trans (le_abs_self _)

section

variable [Scale] {E : Hy Type} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
  {f : Family (Fld → E)}

lemma reader_affine_sum (h : ∀ (m n : Hy Fld) (s : Hy ℝ),
    ReadCost 0 m → ReadCost 0 n → Lim s → Ev (f (s • m + n) = s • (f m - f 0) + f n))
    {d : Hy ℕ} (hd : Std YY d) {a : Hy (ℕ → ℝ)} {m : Hy (ℕ → Fld)}
    (ha : ∀ i : Hy ℕ, Ev (i < d) → Lim (a i))
    (hm : ∀ i : Hy ℕ, Ev (i < d) → ReadCost 0 (m i)) :
    Ev (f (∑ i ∈ range d, a i • m i) - f 0 =
      ∑ i ∈ range d, a i • (f (m i) - f 0)) := by
  let part : Hy (ℕ → Fld) := fun k => ∑ i ∈ range k, a i • m i
  have step : Ev (∀ i < d, f (part (i+1)) - f (part i) = a i • (f (m i) - f 0)) := by
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
    have pi : ReadCost 0 (part i) := by
      apply ReadCost.sum
      · simp only [card_range]
        exact ((hd.of_le (hi.mono le_of_lt)).map Nat.cast).level_bound.mono level_le_sub
      intro j hj
      have lt : Ev (j < d) := (hj.and hi).mono (fun g => (mem_range.mp g.1).trans g.2)
      exact (hm j lt).smul_unit ((ha j lt).mono level_le_sub)
    filter_upwards [h _ _ _ (hm i hi) pi (ha i hi)] with _ e
    have : part (i+1) = a i • m i + part i := by
      simp only [part, sum_range_succ]
      exact add_comm ..
    rw [this, e, add_sub_cancel_right]
  filter_upwards [step] with _ step
  have e := sum_range_sub (fun i => f (part i)) d
  rw [show part 0 = 0 by simp [part]] at e
  exact e.symm.trans (sum_congr rfl fun i hi => step i (mem_range.mp hi))

lemma ReadPoly.of_affine (h : ∀ (m n : Hy Fld) (s : Hy ℝ),
    ReadCost 0 m → ReadCost 0 n → Lim s → Ev (f (s • m + n) = s • (f m - f 0) + f n)) :
    ReadPoly f := by
  intro m hm
  suffices p : APoly (fun t => f (m t) - f 0) by
    simpa only [sub_add_cancel] using p.add (.const (f 0))
  obtain ⟨d,hd,p⟩ := hm.1.degree
  have eq : Ev (∀ t, |t| ≤ 1 →
      f (m t) - f 0 = ∑ i ∈ range (d+1), weight d i t • (f (m (node d i)) - f 0)) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    filter_upwards [reader_affine_sum h (hd.map (·+1)) (a := fun i => weight d i t)
      (m := fun i => m (node d i))
      (fun _ hi => weight_lim hd (hi.mono Nat.lt_succ_iff.mp) ht)
      (fun _ hi => hm.2 _ (hi.mono (fun g => node_mem (mem_range.mpr g)))),
      p, ht] with _ e p ht
    rw [p.interp t ht, e]
  exact APoly.iff.mpr ⟨_, hd, eq.mono of_interp⟩

end

/-! ## Cutoff and path contract -/

class ReaderAPI : Prop where
  /-- Reading in a window. No regularity required outside the window. -/
  cutRead_cost [Scale] {w : Hy Bool} {h t₀ t₁ a : Hy ℝ} {m : Hy Fld}
    (ok : Scale.Ok) (hp : Ev (0 < h)) (hs : h ≐[sub] hh)
    (hm : ∀ x : Hy (V 4), Ev (x ∈ readWin w h t₀ t₁) → Jet kReader 0 a m x) :
    ReadCost (a-1) (cutRead w h t₀ t₁ m)
  /-- Read a path of fields when the cut is to a window within the zone. -/
  cutRead_path [Clock] [ClockOK] [Scale] {w : Hy Bool} {h t₀ t₁ c p a : Hy ℝ}
    {m : Hy (ℝ → Fld)}
    (hc : Alive c) (hp : Ev (0 < h)) (hs : h ≐[sub] hh)
    (h₀ : Zone c t₀) (h₁ : Zone c t₁)
    (sp : Std YY p) (pos : Ev (0 ≤ p)) (sa : Std YY a)
    (hm : ∀ t : Hy ℝ, Lim t → Ch p a (m t))
    (path : ChPath c m)
    (jet : ∀ t : Hy ℝ, Lim t →
      ∀ x : Hy (V 4), Ev (x ∈ readWin w h t₀ t₁) → Jet kReader 0 1 (m t) x) :
    ReadPath (fun t => cutRead w h t₀ t₁ (m t))
  /-- Fill in a row of samples by a polynomial arc. -/
  interpolate [Scale] {m : Hy (ℝ → Fld)} (hm : ReadPath m)
    {t d s : Hy ℝ} {n : Hy ℕ} (ok : Scale.Ok) (ht : Lim t) (hn : Std YY n)
    (hd : Std YY d) (hd₀ : Ev (0 < d)) (hs : s ≲[sub] hh^d) :
    ∃ z : Hy (ℝ → Fld), ReadArc z ∧
      Ev (∀ k : ℕ, k ≤ n → m (t + k*s) = z (k * hh^d))

export ReaderAPI (cutRead_cost cutRead_path)

namespace ReadPath
export ReaderAPI (interpolate)

lemma unit [Scale] {m : Hy (ℝ → Fld)} (hm : ReadPath m) {t : Hy ℝ} (ht : Lim t) :
    ReadCost 0 (m t) := by
  have p := hm t ht 0 (.const 0) 1 (.const 1) (.of_forall zero_lt_one) 0 (by ugrow [])
  simp only [Nat.cast_zero, zero_mul, fd, Function.iterate_zero_apply] at p
  exact p

end ReadPath

section
variable [Scale]

lemma arc_nat_mul (ok : Scale.Ok) {n : Hy ℕ} (hn : Std YY n)
    {d : Hy ℝ} (hd : Std YY d) (hd₀ : Ev (0 < d)) : Arc (n * hh^d) := by
  have p : n * hh^d ≺[sub] 1 := by
    ugrow [(hn.map (fun n => (n:ℝ))).level_bound.mono level_le_sub,
      ok.strict_rpow hd hd₀]
  exact p.strict.lt.mono (fun g => by rw [abs_one] at g; exact g.le)

lemma ReadPoly.fd_bound [ReaderAPI] {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    {f : Family (Fld → E)} {m : Hy (ℝ → Fld)}
    {a t d s : Hy ℝ} {n : Hy ℕ} (hf : ReadPoly f) (ok : Scale.Ok)
    (h : ∀ u : Hy Fld, ReadCost 0 u → ‖f u‖ ≲[sub] hh^a) (hm : ReadPath m)
    (ht : Lim t) (hn : Std YY n) (hd : Std YY d)
    (hd₀ : Ev (0 < d)) (hs : s ≲[sub] hh^d) :
    ‖fd n (fun t => f (m t)) t s‖ ≲[sub] hh^(a + n*d) := by
  obtain ⟨z, hz, eq⟩ := hm.interpolate ok ht hn hd hd₀ hs
  have p : ‖fd n (fun t => f (m t)) t s‖ ≲[sub] (hh^d)^n * hh^a :=
    (hf _ hz).fd_estimate level_le_sub (fun _ ht => h _ (hz.2 _ ht)) hn
      (arc_nat_mul ok hn hd hd₀) (fun k hk =>
        (eq.and hk).mono (fun g => congrArg f (g.1 k g.2)))
  have e : Ev (hh^(a+n*d) = (hh^d)^n * hh^a) :=
    ok.pos.mono (fun hp => by
      rw [add_comm, Real.rpow_add hp, mul_comm (n:ℝ) d,
        Real.rpow_mul hp.le, Real.rpow_natCast])
  ugrow [p, e]

lemma ReadPoly.regularAt [ReaderAPI] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Fld → E)} {m : Hy (ℝ → Fld)} {a : Hy ℝ}
    (hf : ReadPoly f) (ok : Scale.Ok)
    (h : ∀ u : Hy Fld, ReadCost 0 u → ‖f u‖ ≲[sub] hh^a)
    (hm : ReadPath m) :
    RegularAt a (fun t => f (m t)) :=
  fun _ ht _ hn _ hd hd₀ _ hs => hf.fd_bound ok h hm ht hn hd hd₀ hs

lemma ReadPoly.regular [ReaderAPI] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Fld → E)} {m : Hy (ℝ → Fld)} {a : Hy ℝ}
    (hf : ReadPoly f) (ok : Scale.Ok) (ha : Std YY a)
    (h : ∀ u : Hy Fld, ReadCost 0 u → ‖f u‖ ≲[sub] hh^a)
    (hm : ReadPath m) :
    Regular (fun t => f (m t)) :=
  ⟨a, ha, hf.regularAt ok h hm⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
