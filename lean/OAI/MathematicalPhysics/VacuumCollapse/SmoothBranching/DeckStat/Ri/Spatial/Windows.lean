module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Nonstationary

/-!
# Frequency windows in spatial Egorov

Continuation of Kernel, for Ri4.2. The window (called a `Frame` here)
is just a finite set of modes. The point is that we can satisfy
padding conditions without ever including frequencies outside
|ξ| ≐ N in the launch-dependent budget. Thus operator estimates on
windowed operators automatically control the tails in the required
*rapid* norms, after paying the launch's budget.

* `qu` is left quantization cropped to the window. Symbol regularity at
  frequency scale N, with frequency support at |ξ| ≐ N: `Neat`.
  With padding, `Neat.reads`: the kernel reads the symbol.
* `Warp.moves` finishes the justification of `pullOp` by testing it on
  modes: the push of a mode has rapid tails outside a suitably padded
  output window, by nonstationary phase; so cropping to the window
  still gives high accuracy in physical space.
* `pushSym` is explicit transport of the symbol. `Warp.egorov`:
  transport preserves symbol quality, with a choice of padded window
  at output and a gain of 1/N for the operator error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix KArith Ultra.Grow

open Ultra Stat Micro Filter Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "X" => V 3
local notation "N" => Freq.N
local notation "Γ" => Λ 3

variable [Freq]

/-! ## Choosing windows -/

def Hot (b : Budget) (R : Hy (Set X)) :=
  ∀ ξ : Hy X, Ev (ξ ∈ R) → ‖ξ‖ ≐[b] N

def Frame (b : Budget) (S : Hy (Finset Γ)) :=
  ∀ k : Hy Γ, Ev (k ∈ S) → ‖freq k‖ ≐[b] N

/-- Inside an ε-frequency collar of R, the frame must be complete.
Here ε at ξ is taken to be the norm divided by 16. -/
def Pads (S : Hy (Finset Γ)) (R : Hy (Set X)) :=
  Ev (∀ ξ ∈ R, ∀ k, ‖freq k - ξ‖ ≤ ‖ξ‖ / 16 → k ∈ S)

variable {b : Budget} {R R' : Hy (Set X)} {S T : Hy (Finset Γ)}

omit [Freq] in
theorem Pads.sub (h : Pads S R) (hs : Ev (R' ⊆ R)) :
    Pads S R' := by
  unfold Pads at *
  filter_upwards [h, hs] with _ h hs
  exact fun _ hx => h _ (hs hx)

omit [Freq] in
theorem Pads.hit (h : Pads S R) :
    Ev (∀ k, freq k ∈ R → k ∈ S) := by
  unfold Pads at h
  filter_upwards [h] with _ h
  exact fun k hk => h _ hk k (by rw [sub_self, norm_zero]; positivity)

theorem Hot.union (h : Hot b R) (g : Hot b R') : Hot b (R ∪ R') := by
  intro ξ hξ
  exact (ev_or.mp hξ).elim (h ξ) (g ξ)

def collar (R : Set X) : Set X := {η | ∃ ξ ∈ R, ‖η-ξ‖ ≤ ‖ξ‖ / 16}

omit [Freq] in
theorem pay_small {x y : Hy X} (h : Ev (‖y‖ ≤ 16 * ‖x‖)) : ‖y‖ ≲[b] ‖x‖ :=
  Pay.via h ((Budget.Bound.const _).mul_left .rfl)

theorem Hot.widen (h : Hot b R) : Hot b (collar R) := by
  intro η hη
  obtain ⟨ξ, hh⟩ := ev_exists.mp hη
  obtain ⟨hx, hd⟩ := ev_and.mp hh
  exact ⟨(pay_small (hd.mono fun h => by
      karith [h, norm_le_norm_sub_add η ξ, norm_nonneg ξ])).trans (h ξ hx).1,
    (h ξ hx).2.trans (pay_small (hd.mono fun h => by
      rw [norm_sub_rev] at h
      karith [h, norm_le_norm_sub_add ξ η, norm_nonneg ξ]))⟩

private theorem outer {P : Hy (Γ → Prop)}
    (h : ∀ k : Hy Γ, Ev (P k) → ‖freq k‖ ≲[b] N) :
    ∃ S : Hy (Finset Γ), Nat.cast S.card ≲[b] N^3 ∧ Ev (∀ k, k ∈ S ↔ P k) := by
  classical
  obtain ⟨c, hc, hp, hu⟩ := b.uniform P (fun k => ‖freq k‖) (fun _ => N) h
  let s : Hy (Finset Γ) := freqBall 3 (c*N)
  refine ⟨s.filter P, ?_, ?_⟩
  · have hr : c*N+1 ≲[b] N :=
      ((b.bound_one.mpr hc).mul_left .rfl).add (.of_le (.of_forall zero_le_one) oneN)
    refine Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _)) ?_) (hr.pow 3)
    filter_upwards [hp, Freq.high.pos] with _ hp hn
    exact (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans
      (card_freqBall_le (mul_nonneg hp.le hn.le))
  · filter_upwards [hu, Freq.high.pos] with _ hu hn
    intro k
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨mem_freqBall.mpr (by simpa [abs_of_pos hn] using hu k h), h⟩⟩

theorem Hot.pad (h : Hot b R) :
    ∃ S : Hy (Finset Γ), Frame b S ∧ Pads S R := by
  obtain ⟨s, _, hs⟩ := outer (P := fun k => freq k ∈ collar R)
    (fun k hk => (h.widen _ hk).1)
  exact ⟨s, fun k hk => h.widen _ ((hs.and hk).mono fun p => (p.1 _).mp p.2),
    hs.mono fun h ξ hx k hk => (h k).mpr ⟨ξ, hx, hk⟩⟩

theorem Frame.card (h : Frame b S) : Nat.cast S.card ≲[b] N^3 := by
  obtain ⟨s, hc, hs⟩ := outer (P := fun k => k ∈ S) (fun k hk => (h k hk).1)
  exact Budget.Bound.trans (.of_ev_eq (hs.mono fun h => by rw [Finset.ext h])) hc

theorem Frame.count (h : Frame b S) (hb : b ≤ subpow) : Count S :=
  (h.card.mono (hb.trans subpow_le_poly)).trans (Freq.tame.pow 3).1

/-! ## Fourier tails -/

def tailRate (k : Hy Γ) : Hy ℝ := N + ‖freq k‖

theorem rate_pos (k : Hy Γ) : Ev (0 < tailRate k) :=
  Freq.high.pos.mono fun h => add_pos_of_pos_of_nonneg h (norm_nonneg _)

theorem rate_N (k : Hy Γ) : N ≲[b] tailRate k :=
  .of_le (Freq.high.pos.mono fun h => h.le) (.of_forall (le_add_of_nonneg_right (norm_nonneg _)))

theorem rate_freq (k : Hy Γ) : freq k ≲x[b] tailRate k :=
  Pay.of_le (Freq.high.pos.mono fun h => le_add_of_nonneg_left h.le)

/-- For the output frequency outside the window the full tail rate
is bounded by the displacement from any relevant frequency. -/
theorem Pads.far (h : Pads S R)
    {ξ : Hy X} (hx : Ev (ξ ∈ R)) (hb : N ≲[b] ‖ξ‖)
    {k : Hy Γ} (hk : Ev (k ∉ S)) : tailRate k ≲[b] ‖freq k - ξ‖ := by
  have hl : ξ ≲x[b] ‖freq k - ξ‖ := by
    apply pay_small
    unfold Pads at h
    filter_upwards [h, hx, hk] with _ h hx hk
    exact (div_lt_iff₀' (by norm_num : (0:ℝ) < 16)).mp
      (not_le.mp (fun hn => hk (h _ hx k hn))) |>.le
  exact (hb.trans hl).add (Pay.via (.of_forall (norm_le_norm_sub_add (freq k) ξ))
    (.add .rfl hl))

def FastTail (b : Budget) (k : Hy Γ) (z : Hy ℂ) :=
  ∀ d : ℕ, ‖z‖ * tailRate k ^ d ≲[b] 1

namespace FastTail

variable {k : Hy Γ} {z w : Hy ℂ}

theorem free (h : Ev (z = 0)) : FastTail b k z :=
  fun _ => Budget.Bound.trans (.of_ev_eq
    (h.mono fun h => by dsimp only; rw [h, norm_zero, zero_mul])) .zero

theorem cong (h : FastTail b k z) (he : Ev (w = z)) : FastTail b k w :=
  fun d => Budget.Bound.trans (.of_ev_eq (he.mono fun h => by dsimp only; rw [h])) (h d)

theorem dust (h : FastTail b k z) (hb : b ≤ subpow) : Dust z :=
  tiny_of_decay (fun d => (Budget.Bound.mul .rfl ((rate_N k).pow d)).trans ((h d).mono hb))

theorem weighted (h : FastTail b k z) (hb : b ≤ subpow) :
    Tiny (‖z‖ * weight k) := by
  have hg : grid k ≲x[b] tailRate k := by
    refine Pay.via ?_ (rate_freq k).bound
    apply Ev.of_forall
    intro
    rw [freq_grid, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by karith [Real.two_le_pi])
  have ho : 1 ≲[b] tailRate k :=
    Budget.Bound.trans (.of_le (.of_forall zero_le_one) oneN) (rate_N k)
  have hr := (bracket_top (grid k)).trans (ho.add hg)
  apply tiny_of_decay
  intro d
  simp only [mul_assoc]
  exact (Budget.Bound.trans (Budget.Bound.mul .rfl ((hr.pow 4).mul ((rate_N k).pow d)))
    (by simp only [← pow_add]; exact h _)).mono hb

end FastTail

theorem recover (hb : b ≤ subpow) {I : Type} {f : Hy (X → ℂ)} {v : Hy (FSeq 3 I)}
    (hc : Ev (ContDiff ℝ 4 f)) (hp : Ev (TPer f))
    (i : I) (hs : Ev (InBand S v))
    (he : Ev (∀ k ∈ S, v (k, i) = analyze f k))
    (ht : ∀ k : Hy Γ, Ev (k ∉ S) → FastTail b k (analyze f k))
    (x : Hy X) :
    Dust (vsynth v x i - f x) := by
  have hw : Ev (HasSum (fun k => osc k x * v (k, i) - osc k x * analyze f k)
      (vsynth v x i - f x)) := by
    filter_upwards [hc, hp, hs] with _ hc hp hs
    have hs' : Supported S (pr i v) := fun k hk => hs (k, i) (fun h => hk h.1)
    exact (hasSum_synth (hs'.finSupp S.finite_toSet).summable x).sub
      (hasSum_analyze (k := 4) hp hc (by norm_num) x)
  apply dust_sum hw
  intro k
  by_cases hk : Ev (k ∈ S)
  · apply Tiny.of_zero
    filter_upwards [hk, he] with _ hk he
    simp [he k hk]
  replace hk := ev_not.mpr hk
  apply ((ht k hk).weighted hb).of_eq
  filter_upwards [hk, hs] with _ hk hs
  simp [hs (k, i) (fun h => hk h.1)]

omit [Freq] in
theorem periodic_decay {f : Hy (X → ℂ)} (hp : Ev (TPer f))
    (hj : ∀ x : Hy X, AllJetAt b 1 f x)
    (k : Hy Γ) (d : ℕ) :
    ‖analyze f k‖ * brk (freq k) ^ d ≲[b] 1 := by
  obtain ⟨c, hc, _, hu⟩ := jetAt_uniform b (fun _ => True) (fun _ => d) (fun _ => 1)
    (fun _ => f) (fun x => x) (fun x _ => hj x d)
  refine Budget.Bound.trans (.of_le (.of_forall
    (mul_nonneg (norm_nonneg _) (pow_pos (brk_pos _) _).le)) ?_)
    ((Budget.Bound.const 2).mul_left ((Budget.Bound.const ((((3:ℕ):ℝ)+1)^d)).mul_left hc))
  filter_upwards [hp, hu] with _ hp hu
  have hj' := torBall_of_jnorm (k := d) hp
    (contDiff_iff_contDiffAt.mpr fun x => (hu x trivial).1) (r := c)
    (fun x => by simpa using (hu x trivial).2)
  rw [mul_comm]
  simpa only [sob_apply, Real.rpow_natCast] using hj'.analyze_ball.coord k

/-! ## Hard-band quantization -/

omit [Freq] in
theorem jet_sub_self {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Hy E) :
    AllJetAt b 1 (fun z => z-x) x := by
  refine (AllJetAt.comp_add_left (f := fun z => z) (-x) (.id
    (by simp only [neg_add_cancel]; exact .const _))).congr ?_
  exact .of_forall (.of_forall (fun z => by dsimp only; rw [sub_eq_add_neg, add_comm]))

section
variable {I : Type}

abbrev Sym (I : Type) := MSym 3 I I

def footprint (q : Sym I) := {ξ | ∃ x, q (x, ξ) ≠ 0}

variable [Fintype I]

/-- For symbols taking actual ξ as argument; jets in normalized units. -/
structure Neat (b : Budget) (q : Hy (Sym I)) : Prop where
  jets (z : Hy (PS 3)) : AllJetAt b 1 (fun z => q (z.1, N • z.2)) z
  per : Ev (∀ ξ, TPer (fun x => q (x, ξ)))
  hot : Hot b (footprint q)

def qu (S : Finset Γ) (q : Sym I) :=
  cutBand I S ∘ₗ qt 0 q ∘ₗ cutBand I S

omit [Freq] in
theorem packed_qu (S : Finset Γ) (q : Sym I) : Packed S S (qu S q) :=
  ⟨(inSupp_projOp.comp _).comp _, outSupp_projOp.comp _⟩

variable {q : Hy (Sym I)}

theorem Neat.tight (h : Neat b q) (x : Hy X) :
    Tight b (fun p => q (x, N • p)) := by
  constructor
  · intro p
    apply AllJetAt.comp_centered (f := fun z => (x, z)) (h.jets _)
    simp only [Prod.mk_sub_mk, sub_self]
    exact AllJetAt.zero.prodMk (jet_sub_self p)
  · intro p hp
    have hr := (h.hot (N • p) (hp.mono fun hp => ⟨_, hp⟩)).1
    simp only [norm_smul] at hr
    ugrow [hr, Freq.high.pos]

theorem Neat.pos (h : Neat b q) (x ξ : Hy X) :
    AllJetAt b 1 (fun x => q (x, ξ)) x := by
  refine (AllJetAt.comp_centered (f := fun z => (z, N⁻¹ • ξ)) (h.jets _) ?_).congr ?_
  · simp only [Prod.mk_sub_mk, sub_self]
    exact (jet_sub_self x).prodMk .zero
  · filter_upwards [Freq.high.pos] with _ hn
    exact .of_forall (fun _ => by dsimp only; rw [smul_inv_smul₀ hn.ne'])

theorem Neat.entry (h : Neat b q) (x ξ : Hy X) (i j : I) :
    AllJetAt b 1 (fun x => q (x, ξ) i j) x :=
  ((show AllJetAt b 1 (fun x i => q (x, ξ) i) x from h.pos x ξ).apply i).apply j

omit [Freq] [Fintype I] in
theorem band_unit {S : Finset Γ} {k : Γ} (hk : k ∈ S) (i : I) :
    cutBand I S (unit (k, i)) = unit (k, i) :=
  (supported_unit (show (k, i) ∈ (S ×ˢ univ) from ⟨hk, trivial⟩)).proj

omit [Freq] in
theorem mat_qu {S : Finset Γ} (q : Sym I) {k l : Γ} (hk : k ∈ S) (hl : l ∈ S) (i j : I) :
    mat (qu S q) (k, i) (l, j) = mat (qt 0 q) (k, i) (l, j) := by
  rw [mat, qu, LinearMap.comp_apply, LinearMap.comp_apply, band_unit hl]
  exact projOp_mem _ ⟨hk, trivial⟩

omit [Freq] in
theorem qt_wave (q : Sym I) (k l : Γ) (i j : I) :
    mat (qt 0 q) (k, i) (l, j) = analyze (fun x => osc l x * q (x, freq l) i j) k := by
  rw [mat_qt, qtCenter_zero, analyze_osc_mul]
  rfl

omit [Freq] in
theorem no_col (q : Sym I) {l : Γ} (hl : freq l ∉ footprint q) (k : Γ) (i j : I) :
    mat (qt 0 q) (k, i) (l, j) = 0 := by
  have e : ∀ x, q (x, freq l) = 0 := fun x => not_not.mp (fun h => hl ⟨x, h⟩)
  rw [qt_wave]
  simp only [e, Matrix.zero_apply, mul_zero]
  exact congrFun (map_zero analyze) _

theorem Neat.tail (h : Neat b q) (hs : Pads S (footprint q)) {k : Hy Γ}
    (hk : Ev (k ∉ S)) (l : Hy Γ) (i j : I) :
    FastTail b k (mat (qt 0 q) (k, i) (l, j)) := by
  by_cases hl : Ev (freq l ∈ footprint q)
  · have hr : tailRate k ≲[b] brk (freq (k-l)) :=
      (hs.far hl (h.hot _ hl).2 hk).trans (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (by intro; rw [freq_sub]; exact norm_le_brk _)))
    intro d
    simp only [qt_wave, analyze_osc_mul]
    exact Budget.Bound.trans (.mul .rfl (hr.pow d))
      (periodic_decay (h.per.mono fun hp => (hp (freq l)).map (fun A => A i j))
        (fun x => h.entry x _ i j) _ _)
  · exact .free ((ev_not.mpr hl).mono fun hl => no_col _ hl _ _ _)

theorem Neat.reads (h : Neat b q) (hb : b ≤ subpow)
    (hf : Frame b S) (hs : Pads S (footprint q)) :
    Reads b (qu S q) (fun x p => q (x, N • p)) := by
  refine reads_column hb (hf.count hb) (.of_forall (packed_qu S q).inp) h.tight ?_ ?_
  · filter_upwards [hs.hit, Freq.high.pos] with _ hit hn
    intro x k hk
    rw [smul_inv_smul₀ hn.ne']
    exact not_not.mp (fun h => hk (hit k ⟨x, h⟩))
  intro x l hl i j
  let f : Hy (X → ℂ) := fun x => osc l x * q (x, freq l) i j
  have hc : Ev (ContDiff ℝ 4 f) := by
    rw [show (4:WithTop ℕ∞) = ↑(4:ℕ) from rfl]
    simp only [contDiff_iff_contDiffAt, ev_forall]
    exact fun y => (h.entry y (freq l) i j 4).cd.mono fun h =>
      (contDiff_osc l).contDiffAt.mul h
  refine (recover hb hc (h.per.mono fun hp =>
    (tper_osc l).map₂ (hp (freq l)) (fun z A => z*A i j)) i
    (.of_forall ((packed_qu S q).out.write (unit (l, j))))
    (hl.mono fun hl k hk => (mat_qu q hk hl i j).trans (qt_wave ..))
    (fun k hk => (h.tail hs hk l i j).cong (.of_forall (qt_wave ..).symm)) x).cong ?_
  filter_upwards [Freq.high.pos] with _ hn
  dsimp only [f]
  rw [smul_inv_smul₀ hn.ne']

end

/-! ## Changing window with the coordinates -/

variable {φ : Hy (X → X)}

omit [Freq] in
theorem Pay.tr_vec {A : Hy (Mat 3 3)} (ha : A ≲x[b] 1) (ξ : Hy X) :
    Aᵀ *ᵥ ξ ≲x[b] ‖ξ‖ :=
  (Pay.cl (x := ξ) (.of_le (.of_forall le_rfl))
    ((ha.cl_const transposeL).cl_const (matCL 3 3).toContinuousLinearMap)).cost
      (.of_ev_eq (.of_forall (one_mul _)))

omit [Freq] in
theorem Warp.canonical (h : Warp b φ) {x : Hy X} (hx : x ≲x[b] 1) (ξ : Hy X) :
    ‖(jacmat φ x)ᵀ *ᵥ ξ‖ ≐[b] ‖ξ‖ := by
  refine ⟨((h.jac_small hx).tr_vec ξ).bound,
    Pay.cong ((h.jac_inv x).tr_vec ((jacmat φ x)ᵀ *ᵥ ξ)) ?_⟩
  filter_upwards [h.det_unit] with _ hu
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (hu x),
    Matrix.transpose_one, Matrix.one_mulVec]

open Sliding

def pathSet (ψ : X → X) (S : Finset Γ) :=
  {ξ | ∃ x ∈ cell, ∃ k ∈ S, (jacmat ψ x)ᵀ *ᵥ freq k = ξ}

omit [Freq] in
theorem in_cell {x : Hy X} (hx : Ev (x ∈ cell)) : x ≲x[b] 1 :=
  Pay.via (hx.mono fun h => mem_closedBall_zero_iff.mp h) (.const _)

theorem Warp.hot (h : Warp b φ) (hs : Frame b S) : Hot b (pathSet φ S) := by
  intro ξ hξ
  obtain ⟨x, hx⟩ := ev_exists.mp hξ
  obtain ⟨hx, hξ⟩ := ev_and.mp hx
  obtain ⟨k, hk⟩ := ev_exists.mp hξ
  obtain ⟨hk, he⟩ := ev_and.mp hk
  obtain ⟨h₁, h₂⟩ := h.canonical (in_cell hx) (freq k)
  exact ⟨Budget.Bound.trans (.of_ev_eq (he.mono fun e => congrArg norm e.symm))
    (h₁.trans (hs _ hk).1), ((hs _ hk).2.trans h₂).trans
    (.of_ev_eq (he.mono fun e => congrArg norm e))⟩

/-! ### Nonstationary decay outside the new window -/

open MeasureTheory

def testPhase (r : ℝ) (ψ : X → X) (ξ η x : X) :=
  (r⁻¹ • ξ) ⬝ᵥ ψ x - (r⁻¹ • η) ⬝ᵥ x

omit [Freq] in
private theorem phase_lower {r : ℝ} (hr : 0 < r) {ψ : X → X} (hd : Differentiable ℝ ψ)
    (ξ η x : X) :
    ‖η - (jacmat ψ x)ᵀ *ᵥ ξ‖ ≤ ‖fderiv ℝ (testPhase r ψ ξ η) x‖ * r := by
  have he : fderiv ℝ (testPhase r ψ ξ η) x =
      dotProductB (r⁻¹ • ((jacmat ψ x)ᵀ *ᵥ ξ - η)) := by
    have hj := (((dotProductB (r⁻¹ • ξ)).hasFDerivAt.comp x (hd x).hasFDerivAt).sub
      (dotProductB (r⁻¹ • η)).hasFDerivAt).fderiv
    refine hj.trans (ContinuousLinearMap.ext fun z => ?_)
    rw [sub_apply, ContinuousLinearMap.comp_apply, dotProductB_apply,
      dotProductB_apply, dotProductB_apply, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      ← jacmat_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, sub_dotProduct, smul_sub]
  rw [norm_sub_rev, mul_comm, ← inv_mul_le_iff₀ hr, ← Real.norm_of_nonneg
    (inv_nonneg.mpr hr.le), ← norm_smul, he]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
    simpa only [dotProductB_apply, dotProduct_single, mul_one, Pi.norm_single, norm_one]
      using (dotProductB (r⁻¹ • ((jacmat ψ x)ᵀ *ᵥ ξ - η))).le_opNorm (Pi.single i 1)

private theorem phase_jet (h : Warp b φ)
    {x : Hy X} (hx : Ev (x ∈ cell)) (k l : Hy Γ) (hl : ‖freq l‖ ≲[b] N) :
    AllJetAt b 1 (testPhase (tailRate k) φ (freq l) (freq k)) x := by
  have scale {ξ : Hy X} (hh : ξ ≲x[b] tailRate k) :
      (tailRate k)⁻¹ • ξ ≲x[b] 1 :=
    (hh.scale _).cost (.of_ev_eq ((rate_pos k).mono fun hr => inv_mul_cancel₀ hr.ne'))
  unfold testPhase
  simpa only [one_mul, dotProductB_apply] using
    (AllJetAt.bilinear dotProductB
      (AllJetAt.const (scale (hl.trans (rate_N k))))
      (h.jet x (in_cell hx))).sub
    (AllJetAt.bilinear dotProductB (AllJetAt.const (scale (rate_freq k))) (.id (in_cell hx)))

private theorem phase_gradient (h : Warp b φ) (hs : Frame b S)
    (ht : Pads T (pathSet φ S)) {x : Hy X} (hx : Ev (x ∈ cell))
    {k l : Hy Γ} (hk : Ev (k ∉ T)) (hl : Ev (l ∈ S)) :
    1 ≲[b] ‖fderiv ℝ (testPhase (tailRate k) φ (freq l) (freq k)) x‖ := by
  have he : Ev ((jacmat φ x)ᵀ *ᵥ freq l ∈ pathSet φ S) :=
    (hx.and hl).mono fun p => ⟨x, p.1, l, p.2, rfl⟩
  have hf := ht.far he (h.hot hs _ he).2 hk
  have hb : tailRate k ≲[b] ‖fderiv ℝ (testPhase (tailRate k) φ (freq l) (freq k)) x‖ * tailRate k :=
    hf.trans (.of_le (.of_forall (norm_nonneg _)) (((rate_pos k).and h.clean).mono fun p =>
      phase_lower p.1 p.2.1 ..))
  ugrow [hb, rate_pos k]

def tone (ψ : X → X) (a : X → ℂ) (l : Γ) (x : X) := osc l (ψ x) * a x

omit [Freq] in
theorem Spot.tone {a : X → ℂ} (h : Spot a) (ψ : X → X) (l : Γ) : Spot (tone ψ a l) :=
  fun x hx => h x fun he => hx (by rw [Spatial.tone, he, mul_zero])

omit [Freq] in
theorem Spot.cell {a : X → ℂ} (h : Spot a) : tsupport a ⊆ cell :=
  closure_minimal (fun x hx => mem_closedBall_zero_iff.mpr ((h x hx).trans (by norm_num)))
    cmp.isClosed

omit [Freq] in
private theorem analyze_tone {r : ℝ} (hr : r ≠ 0) {ψ : X → X} {a : X → ℂ}
    (k l : Γ) (hs : Spot (tone ψ a l)) (hc : Continuous (tone ψ a l)) :
    analyze (wrap (tone ψ a l)) k =
      ∫ x, Complex.exp (Complex.I * r * (testPhase r ψ (freq l) (freq k) x : ℂ)) • a x := by
  rw [analyze_eq (integrable_tvol (hs.continuous hc)), hs.period,
    integral_comp_periodSum (subset_closure.trans hs.cell)
      ((tper_osc (-k)).map (fun z w => z*w)) (fun _ => mul_zero _)]
  congr 1
  funext x
  rw [tone, ← mul_assoc, osc, osc, cis, cis, ← Complex.exp_add, smul_eq_mul, mul_assoc Complex.I,
    ← Complex.ofReal_mul, testPhase, smul_dotProduct, smul_dotProduct, ← smul_sub,
    smul_eq_mul, mul_inv_cancel_left₀ hr, ← mul_add, ← Complex.ofReal_add,
    freq_neg, neg_dotProduct, sub_eq_add_neg, add_comm (-_)]

namespace Warp

omit [Freq] in
theorem tone_cd (h : Warp b φ) {a : Hy (X → ℂ)} (hs : Ev (Spot a))
    (ha : ∀ x : Hy X, AllJetAt b 1 a x) (l : Hy Γ) (d : ℕ) :
    Ev (ContDiff ℝ d (tone φ a l)) := by
  simp only [contDiff_iff_contDiffAt, ev_forall]
  intro x
  by_cases hx : Ev (x ∈ cell)
  · filter_upwards [(h.jet x (in_cell hx) d).cd, (ha x d).cd] with _ hp h
    exact ((contDiff_osc _).contDiffAt.comp _ hp).mul h
  · filter_upwards [ev_not.mpr hx, hs] with _ hx hs
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun he => hx ((hs.tone φ l).cell he)))

theorem tone_tail (h : Warp b φ) (hf : Frame b S) (ht : Pads T (pathSet φ S))
    {a : Hy (X → ℂ)} (hs : Ev (Spot a)) (ha : ∀ x : Hy X, AllJetAt b 1 a x)
    {k l : Hy Γ} (hk : Ev (k ∉ T)) (hl : Ev (l ∈ S)) :
    FastTail b k (analyze (wrap (tone φ a l)) k) := by
  intro d
  have hn := nonstationary volume (a := a) (A := 1)
    (φ := testPhase (tailRate k) φ (freq l) (freq k))
    (tailRate k) d cmp (hs.mono fun h => subset_closure.trans h.cell) (b := b)
    (fun x hx =>
      let hy : Ev (x ∈ cell) := (hx.and hs).mono fun p => p.2.cell p.1
      ⟨phase_jet h hy k l (hf l hl).1, phase_gradient h hf ht hy hk hl, ha x⟩)
  refine Budget.Bound.trans (.of_ev_eq ?_) hn
  filter_upwards [rate_pos k, hs, h.tone_cd hs ha l 0] with _ hr hs hc
  rw [abs_of_pos hr, analyze_tone hr.ne' k l (hs.tone φ l) hc.continuous]

end Warp

section
variable {I J : Type} [Fintype I] [Fintype J]

omit [Freq] [Fintype I] in
theorem pull_column {ψ : X → X} {M : X → Block I J} {S T}
    {k l : Γ} (hk : k ∈ T) (hl : l ∈ S) (i : I) (j : J) :
    pullOp ψ M S T (unit (l, j)) (k, i) =
      analyze (wrap (tone ψ (fun x => M x i j) l)) k := by
  rw [pullOp]
  simp only [LinearMap.comp_apply, band_unit hl]
  rw [cutBand, projOp_mem _ (show (k, i) ∈ (T ×ˢ univ) from ⟨hk, trivial⟩), vanalyze_apply]
  apply congrArg (fun f => analyze f k)
  funext x
  exact congrFun (wave_unit (M (ctrPoint x)) l j (ψ (ctrPoint x))) i

theorem Warp.moves (h : Warp b φ) (hb : b ≤ subpow)
    {M : Hy (X → Block I J)} (hm : Mark b φ M) (hs : Frame b S) (ht : Pads T (pathSet φ S)) :
    Moves b φ M S T (pullOp φ M S T) := by
  have hp : Ev (Packed S T (pullOp φ M S T)) := .of_forall (packed_pull ..)
  apply moves_column hp (pull_ob h hm S T) (hs.count hb)
  intro x hx l hl j
  apply Dust.pi
  intro i
  let a : Hy (X → ℂ) := fun x => M x i j
  have ha (x : Hy X) : AllJetAt b 1 a x :=
    ((show AllJetAt b 1 (fun x i => M x i) x from hm.jet x).apply i).apply j
  have hz : Ev (Spot a) :=
    hm.spot.mono fun h x hx => (h x (fun he => hx (congrArg (fun A => A i j) he))).1
  have hz' : Ev (Spot (tone φ a l)) := hz.mono fun h => h.tone φ l
  have hc : Ev (ContDiff ℝ 4 (wrap (tone φ a l))) := by
    filter_upwards [h.tone_cd hz ha l 4, hz'] with _ hc hz'
    rw [hz'.period]
    exact contDiff_periodSum hz'.compact hc
  refine (recover hb hc (hz'.mono fun h => h.tper) i
    (hp.mono fun h => h.out.write (unit (l, j)))
    (hl.mono fun hl k hk => pull_column hk hl i j)
    (fun _ hk => h.tone_tail hs ht hz ha hk hl) x).cong ?_
  filter_upwards [hz', hx] with _ hz' hx
  rw [hz'.eq hx]
  rfl

end

/-! ## Jets for transformed symbols -/

section
omit [Freq]
open scoped Topology

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {x : Hy E} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem j_const (c : F) : AllJetAt b 1 (fun _ => c) x :=
  .const (.const _)

theorem j_bilin {B : F → G → H} (hB : IsBoundedBilinearMap ℝ (Function.uncurry B))
    {f : Hy (E → F)} {g : Hy (E → G)}
    (h : AllJetAt b 1 f x) (k : AllJetAt b 1 g x) :
    AllJetAt b 1 (fun y => B (f y) (g y)) x :=
  (AllJetAt.bilinear hB.toContinuousLinearMap h k).mono (.of_ev_eq (.of_forall (one_mul _)))

theorem j_mul {R' : Type} [NormedRing R'] [NormedAlgebra ℝ R']
    {f g : Hy (E → R')} (h : AllJetAt b 1 f x) (k : AllJetAt b 1 g x) :
    AllJetAt b 1 (fun y => f y * g y) x := by
  simpa only [one_mul] using h.mul k

theorem j_scale {f : Hy (E → ℝ)} {g : Hy (E → F)}
    (h : AllJetAt b 1 f x) (k : AllJetAt b 1 g x) :
    AllJetAt b 1 (fun y => f y • g y) x := by
  simpa only [one_mul] using h.smul k

theorem j_inv {f : Hy (E → ℝ)} (h : AllJetAt b 1 f x)
    (hn : 1 ≲[b] f x) :
    AllJetAt b 1 (fun y => (f y)⁻¹) x := by
  intro k
  simpa only [inv_one] using
    (h k).inv_real hn (hn.nz (.of_forall one_ne_zero)) (.const _)

theorem j_cts {f : Hy (E → F)} {a : Hy ℝ} (h : AllJetAt b a f x) :
    Ev (ContinuousAt f x) :=
  (h 0).cd.mono fun h => h.continuousAt

theorem j_abs {f : Hy (E → ℝ)} (h : AllJetAt b 1 f x) (hn : Ev (f x ≠ 0)) :
    AllJetAt b 1 (fun y => |f y|) x := by
  rcases ev_or.mp (hn.mono fun h => lt_or_gt_of_ne h) with hl | hl
  · exact h.neg.congr (((j_cts h).and hl).mono fun p =>
      (p.1.eventually (gt_mem_nhds p.2)).mono fun _ h => abs_of_neg h)
  · exact h.congr (((j_cts h).and hl).mono fun p =>
      (p.1.eventually (lt_mem_nhds p.2)).mono fun _ h => abs_of_pos h)

theorem j_prod {ι : Type} (s : Finset ι) {f : Hy (ι → E → ℝ)}
    (h : ∀ i, AllJetAt b 1 (f i) x) :
    AllJetAt b 1 (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact j_const _
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact j_mul (h i) ih

theorem j_matrix {A : Hy (E → Matrix I J F)} {a : Hy ℝ}
    (h : ∀ i j, AllJetAt b a (fun y => A y i j) x) : AllJetAt b a A x :=
  AllJetAt.pi (p := fun y i => A y i) (fun i => .pi (h i))

theorem j_entry {A : Hy (E → Matrix I J F)} {a : Hy ℝ}
    (h : AllJetAt b a A x) (i : I) (j : J) :
    AllJetAt b a (fun y => A y i j) x :=
  ((show AllJetAt b a (fun y i => A y i) x from h).apply i).apply j

theorem j_mm {A : Hy (E → Block I J)} {B : Hy (E → Block J K)}
    (h : AllJetAt b 1 A x) (k : AllJetAt b 1 B x) :
    AllJetAt b 1 (fun y => A y * B y) x :=
  j_bilin (B := (· * ·)) block_bilin h k

theorem j_ctr {A : Hy (E → Block I J)} (h : AllJetAt b 1 A x) :
    AllJetAt b 1 (fun y => (A y)ᴴ) x :=
  j_matrix (fun j i => (j_entry h i j).map Complex.conjCLE.toContinuousLinearMap)

variable [DecidableEq I]

theorem j_det {A : Hy (E → Matrix I I ℝ)} (h : AllJetAt b 1 A x) :
    AllJetAt b 1 (fun y => (A y).det) x := by
  simp only [Matrix.det_apply']
  exact AllJetAt.sum (fun σ _ => j_mul (j_const _) (j_prod _ fun i => j_entry h (σ i) i))

theorem j_inverse {A : Hy (E → Matrix I I ℝ)} (h : AllJetAt b 1 A x)
    (hd : 1 ≲[b] (A x).det) :
    AllJetAt b 1 (fun y => (A y)⁻¹) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  refine j_scale (j_inv (j_det h) hd) (j_matrix fun i j => ?_)
  simp only [Matrix.adjugate_apply]
  refine j_det (j_matrix (fun r s => ?_))
  simp only [Matrix.updateRow_apply]
  by_cases hr : r = j
  · simp only [ite_eq_left hr]; exact j_const _
  · simp only [ite_eq_right hr]; exact j_entry h r s

end

/-! ## The transported symbol -/

omit [Freq] in
theorem Warp.det_mat (h : Warp b φ) (x : Hy X) :
    1 ≲[b] (jacmat φ x).det := by
  have hi := (h.jac_inv x).det
  simp only [Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at hi
  ugrow [hi, h.det_unit.mono fun h => (h x).ne_zero]

section
variable {I J : Type}

def pushRaw [Fintype J] (ψ : X → X) (M : X → Block I J) (q : Sym J) : Sym I :=
  fun z => |(jacmat ψ z.1).det|⁻¹ •
    (M z.1 * q (ψ z.1, ((jacmat ψ z.1)⁻¹)ᵀ *ᵥ z.2) * (M z.1)ᴴ)

def pushSym [Fintype J] (ψ : X → X) (M : X → Block I J) (q : Sym J) : Sym I :=
  fun z => pushRaw ψ M q (ctrPoint z.1, z.2)

omit [Freq] in
theorem push_spot [Fintype J] (ψ : X → X) {M : X → Block I J}
    (hm : Spot M) (q : Sym J) (ξ : X) :
    Spot (fun x => pushRaw ψ M q (x, ξ)) :=
  fun x hx => hm x (fun he => hx (by simp [pushRaw, he]))

variable [Fintype I] [Fintype J]

omit [Freq] in
theorem push_per (ψ : X → X) {M : X → Block I J}
    (hm : Spot M) (q : Sym J) (ξ : X) :
    TPer (fun x => pushSym ψ M q (x, ξ)) :=
  (push_spot ψ hm q ξ).tper

omit [Freq] in
theorem push_eq (ψ : X → X) {M : X → Block I J}
    (hm : Spot M) (q : Sym J) (ξ : X) {x : X} (hx : ‖x‖ ≤ 3/4) :
    pushSym ψ M q (x, ξ) = pushRaw ψ M q (x, ξ) :=
  (push_spot ψ hm q ξ).eq hx

variable {M : Hy (X → Block I J)} {q : Hy (Sym J)}

omit [Freq] in
theorem Mark.small (hm : Mark b φ M) : Ev (Spot M) :=
  hm.spot.mono fun h x hx => (h x hx).1

omit [Freq] in
theorem inv_apply {A : Mat 3 3} (h : IsUnit A.det) (ξ : X) :
    (A⁻¹)ᵀ *ᵥ (Aᵀ *ᵥ ξ) = ξ := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ h,
    Matrix.transpose_one, Matrix.one_mulVec]

theorem Warp.transfer (h : Warp b φ) (hm : Mark b φ M)
    (q : Hy (Sym J)) (x : Hy X) (hx : Ev (‖x‖ ≤ 1/2)) :
    Ev (Transfer φ M x (fun p => q (φ x, N • p))
      (fun p => pushSym φ M q (x, N • p))) := by
  filter_upwards [h.det_unit, hm.small, hx] with _ hu hs hx
  refine ⟨(hu x).ne_zero, fun ξ => ?_⟩
  dsimp only
  rw [push_eq _ hs _ _ (hx.trans (by norm_num))]
  simp only [pushRaw, Matrix.mulVec_smul, inv_apply (hu x),
    smul_inv_smul₀ (abs_ne_zero.mpr (hu x).ne_zero)]

omit [Fintype I] in
theorem Warp.push_hot (h : Warp b φ) (M : Hy (X → Block I J)) (hq : Neat b q) :
    Hot b (footprint (pushSym φ M q)) := by
  intro ξ hξ
  obtain ⟨x, hx⟩ := ev_exists.mp hξ
  let y : Hy X := ctrPoint x
  let η : Hy X := ((jacmat φ y)⁻¹)ᵀ *ᵥ ξ
  have he : Ev (η ∈ footprint q) :=
    hx.mono fun hx => ⟨φ y, fun hz => hx (by
      dsimp only [pushSym, pushRaw]; dsimp only [η, y] at hz
      rw [hz, Matrix.mul_zero, Matrix.zero_mul, smul_zero])⟩
  have eq : Ev ((jacmat φ y)ᵀ *ᵥ η = ξ) := by
    filter_upwards [h.det_unit] with _ hu
    dsimp only [η]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (hu y),
      Matrix.transpose_one, Matrix.one_mulVec]
  have hy : y ≲x[b] 1 := Pay.via (.of_forall (ctr_small _)) (.const _)
  obtain ⟨hu, hl⟩ := h.canonical hy η
  exact ⟨Budget.Bound.trans (.of_ev_eq (eq.mono fun e => congrArg norm e.symm))
    (hu.trans (hq.hot η he).1), ((hq.hot η he).2.trans hl).trans
    (.of_ev_eq (eq.mono fun e => congrArg norm e))⟩

end

theorem Hot.close (h : Hot b R) : Hot b (closure R) := by
  have aux {f g : Hy (X → ℝ)} (hf : Ev (Continuous f)) (hg : Ev (Continuous g))
      (hs : ∀ x : Hy X, Ev (x ∈ R) → f x ≲[b] g x)
      (x : Hy X) (hx : Ev (x ∈ closure R)) : f x ≲[b] g x := by
    obtain ⟨C, hC, hp, hu⟩ := b.uniform (fun x => x ∈ R) f g hs
    refine ⟨C, hC, hp, ?_⟩
    filter_upwards [hf, hg, hu, hx] with _ hf hg hu hx
    exact closure_minimal (fun y hy => hu y hy)
      (isClosed_le hf.abs (continuous_const.mul hg.abs)) hx
  exact fun _ hx => ⟨aux (.of_forall continuous_norm) (.of_forall continuous_const)
      (fun x hx => (h x hx).1) _ hx,
    aux (.of_forall continuous_const) (.of_forall continuous_norm)
      (fun x hx => (h x hx).2) _ hx⟩

theorem unit_iff (p : Hy X) :
    ‖N • p‖ ≐[b] N ↔ ‖p‖ ≐[b] 1 := by
  simp only [norm_smul]
  constructor <;> intro h <;> ugrow [Freq.high.pos, h]

omit [Freq] in
theorem Pay.pair {E F : Type} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {x : Hy E} {y : Hy F} {a : Hy ℝ} (hx : x ≲x[b] a) (hy : y ≲x[b] a) :
    (x, y) ≲x[b] a :=
  Pay.via (.of_forall (max_le
    (le_add_of_nonneg_right (norm_nonneg y)) (le_add_of_nonneg_left (norm_nonneg x))))
    (hx.bound.add hy.bound)

open Sliding
open scoped Topology
section
variable {I J : Type} [Fintype I] [Fintype J]

theorem neat_core {q : Hy (Sym I)}
    (hp : Ev (∀ ξ, TPer (fun x => q (x, ξ)))) (hh : Hot b (footprint q))
    (hj : ∀ z : Hy (PS 3), Ev (z.1 ∈ cell) → ‖z.2‖ ≐[b] 1 →
      AllJetAt b 1 (fun w => q (w.1, N • w.2)) z) : Neat b q := by
  refine ⟨fun z => ?_, hp, hh⟩
  by_cases hz : Ev (N • z.2 ∈ closure (footprint q))
  · obtain ⟨k, hk⟩ := ev_exists.mp (Ev.of_forall (exists_center z.1))
    let v : Hy (PS 3) := (grid k, 0)
    have hv : Ev ((v+z).1 ∈ cell) :=
      hk.mono fun h => mem_closedBall_zero_iff.mpr (by simpa [v, add_comm] using h)
    have hy : ‖(v+z).2‖ ≐[b] 1 := by simpa [v] using (unit_iff z.2).mp (hh.close _ hz)
    refine ((hj _ hv hy).comp_add_left v).congr ?_
    filter_upwards [hp] with _ hp
    apply Eventually.of_forall
    intro w
    simpa [v, add_comm] using (hp (N • w.2) w.1 k).symm
  · apply AllJetAt.zero.congr
    filter_upwards [ev_not.mpr hz] with _ hn
    have hc : ContinuousAt (fun z : PS 3 => N • z.2) z :=
      (continuous_snd.const_smul N).continuousAt
    filter_upwards [hc.eventually (isClosed_closure.isOpen_compl.mem_nhds hn)] with w hw
    exact not_not.mp fun h => hw (subset_closure ⟨w.1, h⟩)

omit [Freq] in
theorem Warp.jac_jet (h : Warp b φ) {x : Hy X} (hx : x ≲x[b] 1) :
    AllJetAt b 1 (jacmat φ) x := by
  refine ((h.jet x hx).fderiv.map
    (matCL 3 3).symm.toContinuousLinearMap).congr (.of_forall ?_)
  intro
  exact .of_forall (fun y => by
    change jacmat φ y = (matCL 3 3).symm (fderiv ℝ φ y)
    rw [← matCL_jacmat, ContinuousLinearEquiv.symm_apply_apply])

variable {q : Hy (Sym J)} {M : Hy (X → Block I J)}

theorem Warp.push_neat (h : Warp b φ) (hm : Mark b φ M) (hq : Neat b q) :
    Neat b (pushSym φ M q) := by
  apply neat_core (hm.small.mono fun hs => push_per φ hs q) (h.push_hot M hq)
  intro z hx hp
  have hx' := in_cell (b := b) hx
  have hi : AllJetAt b 1 (fun w => w) z := .id (hx'.pair hp.1)
  have hf := hi.fst
  have hj := hf.comp_left (h.jet _ hx')
  have hA := hf.comp_left (h.jac_jet hx')
  have hd := h.det_mat z.1
  have hd' : 1 ≲[b] |(jacmat φ z.1).det| := by ugrow [hd]
  have hs := j_inv (j_abs (j_det hA) (hd.nz (.of_forall one_ne_zero))) hd'
  have ht := (j_inverse hA hd).map transposeL
  have hg := hj.prodMk (j_bilin isBoundedBilinearMap_matrix_mulVec ht hi.snd)
  have hq' := hg.comp_left (hq.jets _)
  have hm' := hf.comp_left (hm.jet _)
  refine (j_scale hs (j_mm (j_mm hm' hq') (j_ctr hm'))).congr ?_
  filter_upwards [hx, hm.small] with _ hx hsmall
  have hl : ‖z.1‖ < 3/4 := (mem_closedBall_zero_iff.mp hx).trans_lt (by norm_num)
  filter_upwards [continuous_fst.norm.continuousAt.eventually (gt_mem_nhds hl)] with w hw
  rw [push_eq _ hsmall _ _ hw.le, pushRaw]
  simp only [Matrix.mulVec_smul, transposeL_apply]

/-- For a source window S with padding there is an output window T
with padding, such that P := pullOp ... S T implements the change of
coordinates. The quantized covariance symbol transforms modulo O(1/N)
in operator norm. -/
theorem Warp.egorov (h : Warp b φ) (hb : b ≤ subpow)
    (hm : Mark b φ M) (hq : Neat b q)
    (hs : Frame b S) (hp : Pads S (footprint q)) :
    ∃ (T : Hy (Finset Γ)) (P : Hy (FOp 3 J I)),
      Frame b T ∧ Pads T (footprint (pushSym φ M q)) ∧ Moves b φ M S T P ∧
      OBd b 1 1 (P ∘ₗ qu S q ∘ₗ adj P - qu T (pushSym φ M q)) (N⁻¹) := by
  have hn := h.push_neat hm hq
  obtain ⟨T, ht, htp⟩ := ((h.hot hs).union hn.hot).pad
  have hp' : Pads T (footprint (pushSym φ M q)) := htp.sub (.of_forall (fun hx => Or.inr hx))
  have he := h.moves hb hm hs (htp.sub (.of_forall (fun hx => Or.inl hx)))
  exact ⟨T, _, ht, hp', he,
    he.compare (hb.trans subpow_le_poly) h hm (hs.count hb) (ht.count hb)
      (.of_forall (packed_qu ..)) (.of_forall (packed_qu ..))
      (hq.reads hb hs hp) (hn.reads hb ht hp') (h.transfer hm q)⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial
