module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Vertices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexAPI

/-!
# Dyadic estimates on realized amplitudes

From the profile of the pieces in `Amp`:

* Bounds for actual derivatives, using almost diagonal behavior of the
  linear operator.
* Resilience to changes of annular cutoffs.
* Bounds on the sum field `combine`.

For the Rf8 feedback estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

public section

noncomputable section

section

open Micro Ultra

theorem Peak.improve {n : ℕ} {I : Type} {b b' : Budget} {u : Hy (FSeq n I)}
    {A A' : Hy ℝ} (h : Peak b u A) (g : A ≺[b] A') :
    Peak b' u A' :=
  ⟨h.fin, fun _ _ => b'.of_bound
    (Budget.StrictBound.strict (fun k => g (k.trans (h.at_x _ _)))).bound⟩

end

section
namespace Rf
open scoped FilterAll

open Micro Ultra
open Freq (N)
open scoped FastInstances

variable {I : Type} [Fintype I] {X : Indices} [Freq]
variable {p q M : Hy ℝ} {b : Budget}

/-! ## The scale profiles -/

namespace Piece

variable {i : Piece}

theorem InBand.upper (h : i.InBand p) : p ≲ₛ N := by
  cases i
  all_goals first | exact h.1 | exact h.2

theorem InBand.lower (h : i.InBand p) : N ^ (0.46 : ℝ) ≲ₛ p := by
  have a : N ^ (0.46 : ℝ) ≲ₛ N := by fgrow [Freq.huge.one_lt]
  cases i
  all_goals first | exact h.1 | exact a.trans h.2

theorem InBand.high (h : i.InBand p) : 1 ≺ₛ p := by
  fgrow [h.lower, Freq.large, Freq.huge.pos]

theorem InBand.same (h : i.InBand p) (e : p ≐ₛ q) : i.InBand q := by
  cases i
  case a | h => exact ⟨e.2.trans h.1, h.2.trans e.1⟩
  all_goals exact ⟨h.1.trans e.1, e.2.trans h.2⟩

theorem InBand.sharp [Later] (h : i.InBand p) (e : p ≐[sharp] q) : i.InBand q :=
  h.same ⟨e.1.mono sharp_le, e.2.mono sharp_le⟩

/-- All the statistical fields except the leading wave are expensive-looking
in some norms but cheap compared to their frequency divided by N. -/
theorem InBand.small (h : i.InBand p) (hp : Ev (0 < p)) (ne : i ≠ .a) :
    i.size N p ≲ₛ N ^ (-0.73 : ℝ) * (p / N) := by
  cases i
  case a => contradiction
  all_goals
    dsimp only [size]
    dsimp only [InBand] at h
    fgrow [hp, h, Freq.huge.one_lt]

theorem InBand.size (h : i.InBand p) (hp : Ev (0 < p)) : i.size N p ≲ₛ p / N := by
  by_cases ne : i = .a
  · subst i
    change p ≐ₛ N at h
    change 1 ≲ₛ p / N
    fgrow [hp, h, Freq.huge.pos]
  · refine (h.small hp ne).trans ?_
    fgrow [Freq.huge.one_lt]

theorem InBand.size_one (h : i.InBand p) (hp : Ev (0 < p)) : i.size N p ≲ₛ 1 :=
  (h.size hp).trans (by fgrow [h.upper, Freq.huge.pos])

variable (i)

theorem size_tame (hp : Dyad p) : Tame (i.size N p) := by
  cases i
  · exact Tame.one
  · exact (hp.tame.rpow_posBase hp.pos _).mul (Freq.tame.rpow_posBase Freq.huge.pos _)
  · exact Freq.tame.rpow_posBase Freq.huge.pos _
  · exact (hp.tame.rpow_posBase hp.pos _).mul (Freq.tame.rpow_posBase Freq.huge.pos _)
  · exact (hp.tame.rpow_posBase hp.pos _).mul (Freq.tame.rpow_posBase Freq.huge.pos _)

theorem dsize_tame (hp : Dyad p) : Tame (i.dsize N p) := by
  by_cases h : i = .z
  · simp only [dsize, ite_eq_left h]
    exact hp.tame.mul (i.size_tame hp)
  · simp only [dsize, ite_eq_right h]
    exact i.size_tame hp

theorem dsize_bound (hp : Dyad p) (b : Budget) : i.dsize N p ≲[b] p * i.size N p := by
  by_cases h : i = .z
  · simp only [dsize, ite_eq_left h]
    exact .refl _
  · simp only [dsize, ite_eq_right h]
    fgrow [hp.one_le]

theorem size_same (hp : Dyad p) (hq : Dyad q) (e : p ≐[b] q) :
    i.size N p ≐[b] i.size N q := by
  cases i
  case a | h => exact ⟨.rfl, .rfl⟩
  all_goals exact ⟨(rpow_same e hp.pos hq.pos _).1.mul (.refl _),
    (rpow_same e hp.pos hq.pos _).2.mul (.refl _)⟩

theorem dsize_same (hp : Dyad p) (hq : Dyad q) (e : p ≐[b] q) :
    i.dsize N p ≐[b] i.dsize N q := by
  have h := i.size_same hp hq e
  by_cases g : i = .z
  · simp only [dsize, ite_eq_left g]
    exact ⟨e.1.mul h.1, e.2.mul h.2⟩
  · simp only [dsize, ite_eq_right g]
    exact h

end Piece

/-! ## Almost diagonal estimates -/

variable {A B : Hy (FOp 3 I I)} {u : Hy (FSeq 3 I)} {cost : Hy ℝ}

omit [Fintype I] in
theorem Pass.to_fuzz (h : Pass A) (hu : u ≋ 0) : A u ≋ 0 :=
  Fuzz.zero_iff.mpr fun k => (hu.norm k).of_bound (h.coord poly _ _)

omit [Freq] in
theorem Pass.pass_peak [PassAPI] (h : Pass A) (hu : Peak b u cost) : Peak b (A u) cost := by
  simpa only [one_mul] using h.peak b hu

omit [Fintype I] [Freq] in
theorem Band.away {M' : Hy ℝ} (h : Band M p A) (g : Band M' q B)
    (far : ¬ (p ≐[sharp] q)) (u : Hy (FSeq 3 I)) : Ev (A (B u) = 0) := by
  have sep : Ev (∀ i : Port I, i ∈ ann M p → i ∉ ann M' q) := by
    refine Testable.ev_all fun i => ev_imp.mpr fun hp => ev_not.mpr fun hq => ?_
    have a := same_ann_band (h.one_le_width.mono (zero_lt_one.trans_le ·)) h.width hp
    have d := same_ann_band (g.one_le_width.mono (zero_lt_one.trans_le ·)) g.width hq
    exact far ⟨a.2.trans d.1, d.2.trans a.1⟩
  filter_upwards [sep, h.box, g.box] with _ sep' h' g'
  exact (h'.inp.read (y := 0) fun i hi => g'.out.write _ i (sep' i hi)).trans (map_zero _)

variable [Later]

omit [Fintype I] in
theorem Band.shelled (h : Band M p A) (hp : Dyad p) (u : Hy (FSeq 3 I)) :
    Shelled (A u) :=
  ⟨M * p, filter_all _i => one_le_mul_of_one_le_of_one_le ¡(h.one_le_width) ¡(hp.one_le),
    .mul_left ((h.width.mono sharp_le).mono subpow_le_poly) hp.tame.1,
    h.box.mono fun h' => (h'.out.write _).mono (ann_subset_fball ..)⟩

/-- Peak price, with negligible tails unless in range. -/
structure Quote (b : Budget) (loc : Prop) (u : Hy (FSeq 3 I)) (cost : Hy ℝ) : Prop where
  peak : Peak b u cost
  tail : ¬ loc → u ≋ 0

variable {loc : Prop}

omit [Fintype I] [Later] in
theorem Quote.add {v : Hy (FSeq 3 I)} (h : Quote b loc u cost) (g : Quote b loc v cost) :
    Quote b loc (u + v) cost :=
  ⟨h.peak.add g.peak, fun k => by simpa only [add_zero] using (h.tail k).add (g.tail k)⟩

omit [Fintype I] [Later] in
theorem Quote.congr {v : Hy (FSeq 3 I)} (h : Quote b loc u cost) (e : Ev (u = v)) :
    Quote b loc v cost :=
  ⟨h.peak.congr e, fun k => (Fuzz.of_eq e).symm.trans (h.tail k)⟩

omit [Fintype I] [Later] in
theorem Quote.trans {cost' : Hy ℝ} (h : Quote b loc u cost) (e : cost ≲[b] cost') :
    Quote b loc u cost' :=
  ⟨h.peak.trans e, h.tail⟩

omit [Later] in
/-- Sum localized quotes. Inputs at scales comparable to p must pay; all other scales
should give negligible contributions. Dyadic summation costs nothing here. -/
private theorem sum_local (f : Hy (ℝ → FSeq 3 I))
    (hb : sharp ≤ b) (hp : Dyad p) (hc : Tame cost)
    (shell : ∀ q : Hy ℝ, Dyad q → Shelled (f q))
    (near : ∀ q : Hy ℝ, Dyad q → p ≐[sharp] q → Quote b loc (f q) cost)
    (away : ∀ q : Hy ℝ, Dyad q → ¬ (p ≐[sharp] q) → f q ≋ 0) :
    Quote b loc (∑ q ∈ dyads N, f q) cost where
  peak := Peak.sum_dyads_wt hp.pos (show (-1 : ℝ) < 0 by norm_num) fun q hq => by
    by_cases e : p ≐[sharp] q
    · refine (near q hq e).peak.trans ?_
      have a := (wt_rpow_same_one hp.pos hq.pos e (-1)).2.mono hb
      simpa only [one_mul] using a.mul (.refl cost)
    · exact (away q hq e).shelled_peak (shell q hq) (((wt_tame hp.scale hq.scale).rpow_posBase
        (wt_positive hp.pos hq.pos) _).mul hc)
  tail err := by
    apply RBall.to_fuzz
    have hd (q : Hy ℝ) (hq : Dyad q) : f q ≋ 0 := by
      by_cases e : p ≐[sharp] q
      · exact (near q hq e).tail err
      · exact away q hq e
    refine (RBall.hsum_const fun q hq => (hd q hq).dust_l2 (shell q hq)).trans ?_
    simpa only [mul_one] using dyads_card.mono subpow_le_poly

section

variable [PassAPI]

theorem Band.quote (hA : Band M p A) (hp : Dyad p) (hb : sharp ≤ b)
    (hu : Ev (Capped N u)) (hc : Tame cost)
    (near : ∀ q : Hy ℝ, Dyad q → p ≐[sharp] q → Quote b loc (lpBand q u) cost) :
    Quote b loc (A u) cost := by
  refine (sum_local (fun q => A (lpBand q u)) hb hp hc
    (fun _ _ => hA.shelled hp _) (fun q hq e => ?_)
    (fun _ hq e => .of_eq (hA.away (.lp hq.one_le) e _))).congr ?_
  · exact ⟨hA.pass.pass_peak (near q hq e).peak,
      fun err => hA.pass.to_fuzz ((near q hq e).tail err)⟩
  · filter_upwards [cap_sum_eq hu] with _ e
    rw [← map_sum, e]

variable {s : Hy (Sys I X)}

omit [Fintype I] [PassAPI] [Later] in
theorem Raw.lin_to_fuzz (h : Raw s) (t : Hy ℝ) (hu : u ≋ 0) : s.lin N t u ≋ 0 := by
  simpa only [map_zero] using
    (h.lin_fuzz (t := t) (t' := t) (by simpa only [sub_self] using Tiny.zero)
      (u := 0) (fun _ => by simp only [Pi.zero_apply, norm_zero]; exact .zero) hu.symm).symm

/-- Move a peak estimate through the linear generator. -/
theorem Raw.lin_quote (h : Raw s) (t : Hy ℝ)
    (hA : Band M p A) (hp : Dyad p) (hb : sharp ≤ b)
    (hu : Ev (Capped N u)) (mod : ModArr u)
    (high : ∀ q : Hy ℝ, Dyad q → ¬(1 ≺ₛ q) → lpBand q u ≋ 0)
    (hc : Tame cost)
    (near : ∀ q : Hy ℝ, Dyad q → p ≐[sharp] q → Quote b loc (lpBand q u) cost) :
    Quote b loc (A (s.lin N t u)) (p * cost) := by
  refine (sum_local (fun q => A (s.lin N t (lpBand q u))) hb hp (hp.tame.mul hc)
    (fun _ _ => hA.shelled hp _) ?_ ?_).congr ?_
  · intro q hq e
    refine ⟨hA.pass.pass_peak ?_, fun err => hA.pass.to_fuzz (h.lin_to_fuzz t
      ((near q hq e).tail err))⟩
    refine (((h.lin_peak t (.buf16 hq.one_le)).mono hb (near q hq e).peak).congr ?_).trans
      ((e.2.mono hb).mul .rfl)
    filter_upwards [hq.one_le] with _ g
    rw [LinearMap.comp_apply, buf_eq (by norm_num) g (supported_lpBand g _)]
  · intro q hq e
    by_cases hi : 1 ≺ₛ q
    · exact h.lin_tiny t (.lp hq.one_le) hA (.inl hi) (fun g => e ⟨g.2, g.1⟩) mod
    · exact hA.pass.to_fuzz (h.lin_to_fuzz t (high q hq hi))
  · filter_upwards [cap_sum_eq hu] with _ e
    rw [← map_sum, ← map_sum, e]

end

/-! ## Elementary stability of upper frequency bounds -/

section

omit [Fintype I]

namespace Active

section

omit [Later]

variable {v : Hy (FSeq 3 I)}

theorem zero : Active (I := I) 0 := fun _ => .zero

theorem add (h : Active u) (g : Active v) : Active (u + v) :=
  fun j => (h j).add (g j)

theorem sub (h : Active u) (g : Active v) : Active (u - v) :=
  fun j => (h j).sub (g j)

theorem congr (h : Active u) (e : Ev (u = v)) : Active v :=
  fun j => (h j).congr e

theorem l2 (h : Active u) : OBall subpow 1 u 1 := by
  simpa only [Nat.cast_zero, vsob_zero, pow_zero] using h 0

theorem pass (h : Active u) (hA : Pass A) : Active (A u) :=
  fun j => (hA.obd subpow _).ap₁ (h j)

theorem lpLow (h : Active u) (p : Hy ℝ) : Active (lpLow p u) :=
  fun j => (h j).via_lpLow p

theorem mod (h : Active u) : ModArr u := by
  intro i
  simpa only [Wt.one_apply, one_mul] using (h.l2.coord i).mono subpow_le_poly

theorem fits (h : Active u) (a : ℝ) : Ev (Fits (vsob a) u) := by
  obtain ⟨j, g⟩ := exists_nat_gt a
  exact (RBall.iff.mp ((h j).vsob_weak g.le)).1

/-- Above the active range we have arbitrary decay. -/
theorem high (h : Active u) (hp : Ev (0 < p)) (hi : N ≺ₛ p)
    (hs : Ev (Supported (fball p)ᶜ u)) (a : ℝ) :
    RBall poly.Little (vsob a) u 1 := by
  obtain ⟨j, ha⟩ := exists_nat_gt a
  refine RBall.iff.mpr ⟨h.fits a, Or.inr (tiny_of_decay
    (show N / p ≺ₛ 1 by fgrow [hi, hp, Freq.huge.pos]) (Freq.tame.pow j).1 ?_)⟩
  intro k
  have bd := ((h (j+k)).high_shift hp hs
    (show (j : ℝ) ≤ ((j+k : ℕ) : ℝ) by exact_mod_cast Nat.le_add_right _ _)).vsob_weak ha.le
  refine bd.norm.trans (.of_ev_eq ?_)
  filter_upwards [hp] with _ g
  rw [pow_add, Nat.cast_add, sub_add_cancel_left, Real.rpow_neg g.le, Real.rpow_natCast, div_pow]
  ring

theorem high_cut (h : Active u) (hp : Ev (0 < p)) (hi : N ≺ₛ p) (a : ℝ) :
    RBall poly.Little (vsob a) (u - Micro.lpLow p u) 1 := by
  refine (h.sub (h.lpLow _)).high hp hi ?_ a
  filter_upwards [hp] with _ g i ni
  exact sub_eq_zero.mpr (lpLow_eqOn g _ (not_not.mp ni)).symm

theorem cap_cut (h : Active u) (a : ℝ) :
    RBall poly.Little (vsob a) (u - Micro.lpLow (N^2) u) 1 :=
  h.high_cut (Freq.huge.pos.mono (pow_pos · _))
    (by fgrow [Freq.huge.pos, Freq.large]) a

end

theorem high_band (h : Active u) (hA : Band M p A) (hi : N ≺ₛ p) (a : ℝ) :
    RBall poly.Little (vsob a) (A u) 1 := by
  have hp := hA.pos
  have hm := hA.one_le_width
  refine (h.pass hA.pass).high (p := p / M / 2) (by fgrow [hp, hm])
    (by fgrow [hp, hm, hA.width.mono sharp_le, hi]) ?_ a
  filter_upwards [hp, hm, hA.box] with _ hp' hm' b
  exact (b.out.write _).mono (fun i g k =>
    (half_lt_self (div_pos hp' (zero_lt_one.trans_le hm'))).not_ge (g.1.trans k))

end Active

namespace Profile

omit [Later]

variable {v : Hy (FSeq 3 I)}

theorem zero : Profile (I := I) 0 :=
  ⟨.zero, fun _ _ => by simp only [map_zero]; exact .zero⟩

theorem add (h : Profile u) (g : Profile v) : Profile (u + v) :=
  ⟨h.active.add g.active, fun _ hp => by
    simp only [map_add]
    exact (h.peak _ hp).add (g.peak _ hp)⟩

theorem sub (h : Profile u) (g : Profile v) : Profile (u - v) :=
  ⟨h.active.sub g.active, fun _ hp => by
    simp only [map_sub]
    exact (h.peak _ hp).sub (g.peak _ hp)⟩

theorem congr (h : Profile u) (e : Ev (u = v)) : Profile v :=
  ⟨h.active.congr e, fun _ hp => (h.peak _ hp).congr (e.mono (congrArg _))⟩

theorem combined {v : Hy (Piece → FSeq 3 I)} (h : ∀ i : Piece, Profile (v i)) :
    Profile (combine v) := by
  simp only [combine_eq]
  exact ((((h _).add (h _)).add (h _)).add (h _)).add (h _)

end Profile

end

omit [Later] in
theorem Profile.of_low (h : Active u) (g : OBall subpow (vsob 0.505) u N⁻¹) :
    Profile u := by
  refine ⟨h, fun _ hp => ?_⟩
  refine ((g.lpBand_down hp.one_le).peak_ann hp.one_le (by norm_num)
    (hp.one_le.mono (fun g => supported_lpBand g _))).trans ?_
  unfold bern
  fgrow [hp.one_le, Freq.huge.pos]

/-! ## Applying the profiles -/

namespace Amp

variable {s : Hy (Sys I X)} {t : Hy ℝ} {v v' : Hy (Piece → FSeq 3 I)}
  (h : Amp s t v v')

include h

omit [Fintype I] in
private theorem near (i : Piece) (hp : Dyad p) (hq : Dyad q) (e : p ≐[sharp] q) :
    Quote subpow (i.InBand p) (lpBand q (v i)) (i.size N p) :=
  ⟨(h.peak i hq).trans ((i.size_same hp hq e).2.mono sharp_le),
    fun g => h.tail i hq (fun k => g (k.sharp ⟨e.2, e.1⟩))⟩

theorem on_band [PassAPI] (i : Piece) (hv : Ev (Capped N (v i)))
    (hp : Dyad p) (hA : Band M p A) :
    Quote subpow (i.InBand p) (A (v i)) (i.size N p) :=
  hA.quote hp sharp_le hv (i.size_tame hp) (fun _ => h.near i hp)

theorem on_bandD [PassAPI] (i : Piece) (hv' : Ev (Capped N (v' i)))
    (hp : Dyad p) (hA : Band M p A) :
    Quote subpow (i.InBand p) (A (v' i - s.lin N t (v i))) (i.dsize N p) :=
  hA.quote hp sharp_le
    (filter_all _i => (¡hv').sub (s.capped_lin (¡Freq.huge.one_lt).le _ _))
    (i.dsize_tame hp) fun _ hq e =>
      ⟨(h.peakD i hq).trans ((i.dsize_same hp hq e).2.mono sharp_le),
        fun g => h.tailD i hq (fun k => g (k.sharp ⟨e.2, e.1⟩))⟩

variable [VertexAPI]

omit [Later] in
theorem profile (i : Piece) (hv : Ev (Capped N (v i))) : Profile (v i) where
  active j := by
    refine RBall.of_dyads_soft hv fun p hp => ?_
    by_cases hi : i.InBand p
    · refine (((h.peak i hp).trans (hi.size_one hp.pos)).ball.lpBand_up hp.one_le _).trans ?_
      simpa only [Real.rpow_natCast, mul_one] using hi.upper.pow j
    · exact ((h.tail i hp hi).dust_vsob (.band hp _) _).tiny_big (Freq.tame.pow j)
  peak p hp := by
    by_cases hi : i.InBand p
    · exact (h.peak i hp).trans (hi.size hp.pos)
    · exact (h.tail i hp hi).shelled_peak (.band hp _) (hp.tame.div Freq.tame)

omit [Later] in
theorem combined (hv : Ev (∀ i, Capped N (v i))) : Profile (combine v) :=
  .combined fun i => h.profile i (hv.mono fun g => g i)

variable [Engine] [RawAPI] [PassAPI]

theorem lin (hs : Good s) (i : Piece) (hv : Ev (Capped N (v i)))
    (hp : Dyad p) :
    Quote subpow (i.InBand p) (lpBand p (s.lin N t (v i))) (p * i.size N p) :=
  hs.raw.lin_quote t (.lp hp.one_le) hp sharp_le hv (h.profile i hv).active.mod
    (fun _ hq low => h.tail i hq (fun g => low g.high))
    (i.size_tame hp) (fun _ => h.near i hp)

/-- Differentiating any piece costs at most its frequency. -/
theorem deriv (hs : Good s) (i : Piece) (hv : Ev (Capped N (v i)))
    (hp : Dyad p) :
    Quote subpow (i.InBand p) (lpBand p (v' i)) (p * i.size N p) := by
  have g : Quote subpow (i.InBand p) (lpBand p (v' i - s.lin N t (v i))) (p * i.size N p) :=
    ⟨(h.peakD i hp).trans (i.dsize_bound hp _), h.tailD i hp⟩
  exact (g.add (h.lin hs i hv hp)).congr
    (.of_forall (by intro; rw [← map_add, sub_add_cancel]))

/-- Sharp estimate (with log power) for the leading piece. -/
theorem rapid_deriv (hs : Good s) (hv : Ev (Capped N (v .a)))
    (hp : Dyad p) (j : ℝ) :
    Peak sharp (lpBand p (v' .a)) (p * (Real.log N ^ (0.7 : ℝ) * wt N p ^ j)) := by
  have c := ((Tame.of_one log_soft).rpow_posBase log_pos 0.7).mul (hp.wpow j)
  have lin :=
    (hs.raw.lin_quote t (loc := True) (.lp hp.one_le) hp le_rfl hv
      (h.profile _ hv).active.mod
      (fun _ hq low => h.tail _ hq (fun g => low g.high)) c
      (fun _ hq e =>
        ⟨(h.rapid hq j).trans (.mul .rfl
          (wt_rpow_same hp.pos hq.pos Freq.huge.pos e j).2), fun g => (g trivial).elim⟩)).peak
  have d : Peak sharp (lpBand p (v' .a - s.lin N t (v .a)))
      (p * (Real.log N ^ (0.7 : ℝ) * wt N p ^ j)) := by
    by_cases hi : Piece.a.InBand p
    · refine (h.peakD _ hp).improve ?_
      change 1 ≺ₛ _
      have w := wt_rpow_same_one Freq.huge.pos hp.pos (show N ≐ₛ p from ⟨hi.2, hi.1⟩) j
      fgrow [log_soft, log_pos, w, hi.high]
    · exact (h.tailD _ hp hi).shelled_peak (.band hp _) (hp.tame.mul c)
  exact (d.add lin).congr (.of_forall (by intro; rw [← map_add, sub_add_cancel]))

end Amp

omit [Later] in
theorem Amp.small {s : Hy (Sys I X)} {t : Hy ℝ} {v v' : Hy (Piece → FSeq 3 I)}
    (h : Amp s t v v') {i} (ne : i ≠ Piece.a) (hp : Dyad p) :
    Peak subpow (lpBand p (v i)) (N ^ (-0.73 : ℝ) * (p / N)) := by
  by_cases hi : i.InBand p
  · exact (h.peak i hp).trans (hi.small hp.pos ne)
  · exact (h.tail i hp hi).shelled_peak (.band hp _)
      ((Freq.tame.rpow_posBase Freq.huge.pos _).mul (hp.tame.div Freq.tame))

theorem Amp.small_deriv [Engine] [VertexAPI] [RawAPI] [PassAPI]
    {s : Hy (Sys I X)} {t : Hy ℝ} {v v' : Hy (Piece → FSeq 3 I)}
    (h : Amp s t v v') (hs : Good s) {i} (ne : i ≠ Piece.a)
    (hv : Ev (Capped N (v i))) (hp : Dyad p) :
    Peak subpow (lpBand p (v' i)) (p * (N ^ (-0.73 : ℝ) * (p / N))) := by
  have g := h.deriv hs i hv hp
  by_cases hi : i.InBand p
  · exact g.peak.trans (.mul .rfl (hi.small hp.pos ne))
  · exact (g.tail hi).shelled_peak (.band hp _)
      (hp.tame.mul ((Freq.tame.rpow_posBase Freq.huge.pos _).mul (hp.tame.div Freq.tame)))

/-! ## Getting the envelopes for the high energy bound

At one time we are given

    J u = r + combine v.

Here r is bootstrapped in Sobolev 0.505. We can read u itself from
its projection J at frequencies not too high, and still higher frequencies
are easy (we include a high Sobolev norm in the bootstrap).
Similarly for its derivative with one less degree.
-/

local notation "env" p:max => profile N p * (wt N p)⁻¹

omit [Later] in
private theorem leading_ok (hp : Dyad p) :
    Real.log N ^ (0.7 : ℝ) * wt N p ^ (-2 : ℝ) ≲[sharp] env p := by
  unfold profile
  fgrow [Freq.huge.log.one_lt, hp.wpos, hp.pos]

private theorem rest_ok (hp : Dyad p) (hlow : Ev (p ≤ N ^ (1.001 : ℝ))) :
    radius N ^ 2 * p ^ (0.995 : ℝ) / N ≲[sharp] env p := by
  have core : p ^ (0.997 : ℝ) / N ≲[sharp] (wt N p)⁻¹ := by
    unfold wt
    fgrow [hlow, hp.one_le, Freq.huge.one_lt]
  unfold profile
  fgrow [Freq.huge.pos, hp.pos, hp.wpos, log_pos, core,
    radius_rpow_log 2 (show (0 : ℝ) < 0.8 by norm_num), radius_pos]

private theorem small_ok (hp : Dyad p) (hlow : Ev (p ≤ N ^ (1.001 : ℝ))) :
    N ^ (-0.73 : ℝ) * (p / N) ≺ₛ env p := by
  intro g
  have z := ((rest_ok hp hlow).mono sharp_le).trans g
  refine Freq.large ?_
  fgrow [z, hp.pos, hlow, Freq.huge.one_lt, radius_soft]

omit [Later] in
private theorem tail_ok (hp : Ev (1 ≤ p)) (hhi : Ev (N ^ (1.001 : ℝ) < p)) :
    bern p * (p ^ (-10000 : ℝ) * N ^ (10002 : ℝ)) ≺ₛ env p := by
  have g : p ^ (-0.002 : ℝ) * (N/p) ≲ₛ env p := by
    unfold profile wt
    fgrow [hp, hhi, Freq.huge.one_lt, Freq.huge.log.one_lt]
  unfold bern
  intro k
  fgrow [g.trans k, hp, hhi, Freq.large, Freq.huge.pos]

omit [Later] in
private theorem envelope {k c : Hy ℝ} {v : Hy (Piece → FSeq 3 I)}
    (hp : Ev (p ∈ powers k))
    (high : OBall subpow (vsob 10000) u (N ^ (10002 : ℝ)))
    (allow : Ev (1 ≤ p) → (env p) ≲[sharp] c)
    (low : Dyad p → Ev (p ≤ N ^ (1.001 : ℝ)) →
      Peak sharp (lpBand p (lpLow (N^2) u - combine v)) c ∧
      ∀ i : Piece, Peak sharp (lpBand p (v i)) c) (x : Hy (V 3)) :
    ‖vsynth (lpBand p u) x‖ ≲[sharp] c := by
  suffices peak : Peak sharp (lpBand p u) c by
    obtain ⟨_, hr, hn, he⟩ := peak.out
    exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
      (filter_all _i => (pi_norm_le_iff_of_nonneg ¡hn).mpr ((¡he) x))) hr
  have p1 := hp.mono fun h => one_le_of_mem_powers h
  by_cases hl : Ev (p ≤ N ^ (1.001 : ℝ))
  · have cut : Ev (3 * p ≤ N ^ 2) := by fgrow [p1, hl, Freq.large, Freq.huge.pos]
    have dyad : Dyad p := by
      filter_upwards [Freq.huge.one_lt, hp, cut, p1] with _ g a b d
      obtain ⟨j, _, e⟩ := Finset.mem_image.mp a
      exact (mem_dyads g.le).mpr ⟨⟨j, e.symm⟩, by linarith only [b,d]⟩
    obtain ⟨base, pieces⟩ := low dyad hl
    refine (base.add (Peak.sum (s := Finset.univ) (f := fun i => lpBand p (v i))
      (fun i _ => pieces i))).congr ?_
    filter_upwards [Freq.huge.pos, p1, cut] with _ g a b
    rw [← map_sum, ← combine_apply, ← map_add, sub_add_cancel]
    exact (inSupp_lpBand a).read (fun _ hi => lpLow_eqOn (pow_pos g _) u
      (fball_mono b (ann_subset_fball _ _ hi)))
  · exact (((high.lpBand_down p1).peak_ann p1 (by norm_num)
      (p1.mono fun g => supported_lpBand g _)).improve
      (tail_ok p1 ((ev_not.mpr hl).mono fun g => lt_of_not_ge g))).trans (allow p1)

variable {s : Hy (Sys I X)} {t k : Hy ℝ} {v v' : Hy (Piece → FSeq 3 I)}

theorem Amp.top_lp (h : Amp s t v v') (hp : Ev (p ∈ powers k))
    (high : OBall subpow (vsob 10000) u (N ^ (10002 : ℝ)))
    (rest : OBall sharp (vsob 0.505) (lpLow (N^2) u - combine v) (radius N / N))
    (x : Hy (V 3)) :
    ‖vsynth (lpBand p u) x‖ ≲[sharp] Rf.profile N p * (wt N p)⁻¹ := by
  refine envelope (v := v) hp high (fun _ => .rfl) (fun d hl => ⟨?_, fun i => ?_⟩) x
  · refine ((rest.lpBand_down d.one_le).peak_ann d.one_le (by norm_num)
      (d.one_le.mono fun g => supported_lpBand g _)).trans (.trans ?_ (rest_ok d hl))
    unfold bern
    fgrow [d.pos, radius_large, radius_pos, Freq.huge.pos]
  · by_cases e : i = .a
    · subst i
      exact (h.rapid d _).trans (leading_ok d)
    · exact (h.small e d).improve (small_ok d hl)

theorem Amp.top_lp_dt [Engine] [VertexAPI] [RawAPI] [PassAPI]
    (h : Amp s t v v') (hs : Good s) (hv : Ev (∀ i, Capped N (v i))) (hp : Ev (p ∈ powers k))
    (high : OBall subpow (vsob 10000) u (N ^ (10002 : ℝ)))
    (rest : OBall sharp (vsob (-0.495)) (lpLow (N^2) u - combine v') (radius N ^ 2 / N))
    (x : Hy (V 3)) :
    ‖vsynth (lpBand p u) x‖ ≲[sharp] Rf.profile N p * p := by
  have p1 := hp.mono fun g => one_le_of_mem_powers g
  refine Budget.Bound.trans (envelope (v := v') (c := p * (env p)) hp high
    (by intro; fgrow [p1]) (fun d hl => ⟨?_, fun i => ?_⟩) x) ?_
  · refine ((rest.lpBand_down d.one_le).peak_ann d.one_le (by norm_num)
      (d.one_le.mono fun g => supported_lpBand g _)).trans
      (.trans ?_ (.mul .rfl (rest_ok d hl)))
    unfold bern
    fgrow [d.pos, Freq.huge.pos]
  · by_cases e : i = .a
    · subst i
      exact (h.rapid_deriv hs (hv.mono fun g => g _) d _).trans (.mul .rfl (leading_ok d))
    · refine (h.small_deriv hs e (hv.mono fun g => g _) d).improve ?_
      fgrow [d.pos, small_ok d hl]
  · fgrow [wt_lower Freq.huge.pos (p1.mono (zero_lt_one.trans_le ·))]

end Rf
end

@[expose] section

namespace Rf

open Micro Ultra Set
open Freq (N)
open scoped FastInstances

variable {I : Type} {X : Indices} [Freq]

/-- Preliminary raw estimate on the relative derivative of the remainder. -/
def Mild (s : Hy (Sys I X)) (T : Hy ℝ) (r r' : Hy (ℝ → FSeq 3 I)) : Prop :=
  ∀ ⦃t : Hy ℝ⦄, Ev (t ∈ Icc 0 T) →
    OBall subpow (vsob (-0.465)) (r' t - s.lin N t (r t)) N⁻¹

/-- Like `Cheap`, but the response estimate is conditional. -/
structure Deferred (s : Hy (Sys I X)) (T : Hy ℝ) (extra : Prop)
    (m : Hy (ℝ → FSeq 3 I)) : Prop where
  raw {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → CheapAt (m t)
  resp : extra → CheapResponse s T m

/-- Deterministic residual estimate in Rf8: under the bootstrap
and amplitude bounds the surplus terms are cheap, the response estimate
assuming a preliminary improvement. -/
class ResidualAPI [Engine] : Prop where
  surplus_cheap {I : Type} [Fintype I] {X : Indices} [Freq] [Later]
      {s : Hy (Sys I X)} {T : Hy ℝ}
      {r r' : Hy (ℝ → FSeq 3 I)} {v v' : Hy (ℝ → Piece → FSeq 3 I)} :
    Good s → Ev (StrongHist N T r r') →
    (∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → Active (r t)) →
    Ev (RunPieces N T v v') →
    (∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → Amp s t (v t) (v' t)) →
    Deferred s T (Mild s T r r') (fun t => s.surplus N t (r t) (v t))

namespace Good

export ResidualAPI (surplus_cheap)

end Good

end Rf

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
