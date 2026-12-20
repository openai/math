module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.RuleDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.EnergyDefs
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Upper

/-!
# Free energy law from phase partitions
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology Quaternion RealInnerProductSpace

open Finset (subset_union_left subset_union_right)

variable {m u s : Finset ℕ} {t b x y : HMat ℕ} {c : Color} {p v : QRow ℕ}
variable {T : Tower} {W : Coh} {F : Pen T W.C} {B : Pen T W.C} {L X : HMat ℕ → W.G.Cut}
variable {d : ℕ} {M : Marks d} {i : Fin d} {ta tw : ℚ} {Q : HMat ℕ}

variable {ν : ℝ} {P : ℕ → Partition W} {a r ε : ℚ} {z : HMat ℕ}

public theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

public theorem rate_pos (n : ℕ) : 0 < rate n := by
  unfold rate; exact_mod_cast mesh_pos n

public theorem rate_limit : Tendsto rate atTop (𝓝 0) := by
  have h := (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine h.congr (fun n => ?_)
  simp [rate,mesh]

private theorem penalty_limit (a r : ℚ) :
    Tendsto (fun n => penalty (rate n) a r) atTop (𝓝 0) := by
  simpa [penalty] using ((((rate_limit.pow 2).add rate_limit).mul_const
    (1+(r:ℝ)^2)).mul_const ((a:ℝ)^2))

/-- Recover convergence even though the upper estimate contains
ε times the unknown moment. -/
private theorem recovery (f : ℚ → ℝ) (g : ℕ → ℝ) (a : ℚ) (R : ℝ)
    (opp : ∀ r, 0 ≤ f r + f (-r))
    (bound : ∀ n r, f r ≤ ((r:ℝ)+rate n) * g n + penalty (rate n) a r * R) :
    Tendsto g atTop (𝓝 (f 1)) ∧ ∀ r, f r = r * f 1 := by

  have lo : Tendsto (fun n => (f 1 - penalty (rate n) a 1 * R) / (1+rate n))
      atTop (𝓝 (f 1)) := by
    simpa using! (((penalty_limit a 1).mul_const R).const_sub (f 1)).div
      (rate_limit.const_add 1) (by simp)
  have hi : Tendsto (fun n => (f 1 + penalty (rate n) a (-1) * R) / (1-rate n))
      atTop (𝓝 (f 1)) := by
    simpa using! (((penalty_limit a (-1)).mul_const R).const_add (f 1)).div
      (rate_limit.const_sub 1) (by simp)
  have h : Tendsto g atTop (𝓝 (f 1)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
    · filter_upwards with n
      apply (div_le_iff₀ (add_pos one_pos (rate_pos n))).mpr
      have k := bound n 1
      push_cast at k
      linear_combination k
    · filter_upwards [rate_limit.eventually (gt_mem_nhds one_pos)] with n hn
      apply (le_div_iff₀ (sub_pos.mpr hn)).mpr
      have k := bound n (-1)
      push_cast at k
      linear_combination k + opp 1
  have b (r) : f r ≤ r * f 1 := by
    simpa using ge_of_tendsto (((rate_limit.const_add (r:ℝ)).mul h).add
      ((penalty_limit a r).mul_const R)) (Eventually.of_forall fun n => bound n r)
  refine ⟨h, fun r => le_antisymm (b r) ?_⟩
  have k := b (-r)
  push_cast at k
  linear_combination k + opp r


namespace RawSeq
variable [RuleService] [T.Laws] [W.Strict] [W.Metric] [W.TensorCompat] [W.Linear KB]
variable (w : RawSeq M B ta tw Q ν P)
include w

/-- Full signed-step law: degree equals the limit of weighted ranks. -/
theorem moment_limit
    (hb : b ∈ B.dom) (hX : Lex (B.slice M.free b) X)
    (hx : x ∈ (B.slice M.free b).dom)
    (hv : Row M.refs .E v) (i : Fin d) (a r : ℚ) :
    Tendsto (fun n => (r:ℝ) * moment M Q (P n) b X x i a v) atTop
      (𝓝 (diff ((B.slice M.free b).cutDeg X) x (r • (probe M a v).sq))) := by
  let e := (w.both.engine.rule.slice hb).engine
  obtain ⟨z,hz,hxz⟩ := w.root hx.2
  obtain ⟨k,hk⟩ := recovery
    (fun r => diff ((B.slice M.free b).cutDeg X) x (r • (probe M a v).sq))
    (fun n => moment M Q (P n) b X x i a v) a (len (B.gen.full z))
    (e.deg_opposite hX hx (row_probe w.marks hv a).sq)
    (fun n => (w.good n).upper w.toAmbient (mesh_pos n) hb hX hx hz hxz hv i a)
  rw [hk]
  exact k.const_mul _


theorem global_limit (hX : Lex B X) (hb : b ∈ B.dom)
    (hv : Row M.refs .E v) (i : Fin d) (a r : ℚ) :
    Tendsto (fun n => (r:ℝ) * ∑ k ∈ Finset.range (P n).n,
      weight M Q i a v ((P n).q k) * cellLen (cap (P n).p' X) k b) atTop
      (𝓝 (diff (B.cutDeg X) b (r • (probe M a v).sq))) := by
  have h := w.moment_limit hb (hX.slice M.free b) (zero_slice _ hb) hv i a r
  simpa only [moment, cellLen, cap, atSlice, zero_add,diff_slice] using h

theorem powered : Powered B M.markers M.free := by
  intro X hX y hy b x hb hx
  obtain ⟨v,a,r,hv,-,rfl⟩ := w.marks.step_free hy
  let i : Fin d := ⟨0,w.pos⟩
  refine tendsto_nhds_unique (w.global_limit hX (w.both.stable hb hx) hv i a r)
    ((w.global_limit hX hb hv i a r).congr (fun n => ?_))
  simp only [w.both.engine.cap_len_eq (w.good n).lex hX hb hx]

theorem vertical (hX : Lex B X) (hb : b ∈ B.dom) :
    Tendsto (fun n => ∑ k ∈ Finset.range (P n).n,
      ‖quat ((P n).q k)‖ ^ 2 * cellLen (cap (P n).p' X) k b) atTop
      (𝓝 (diff (B.cutDeg X) b (QMat.unitRow M.vl).sq)) := by
  simpa [probe, weight,inner_ref w.entry] using
    w.global_limit hX hb (.zero ..) ⟨0,w.pos⟩ 1 1


theorem slice_reference
    (hb : b ∈ B.dom) (hX : Lex (B.slice M.free b) X)
    (hx : x ∈ (B.slice M.free b).dom)
    (i : Fin d) (r : ℚ) :
    diff ((B.slice M.free b).cutDeg X) x (r • (QMat.unitRow (M.vr i)).sq) =
      r * len (X x) := by
  have h := w.moment_limit hb hX hx (w.marks.rowVR' i) i 0 r
  have c (n) := ((w.good n).chain.slice M.free b).cap_len hX hx
  simp only [moment,weight,probe,zero_smul,zero_add,inner_vr w.entry,one_mul,c] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem reference (hX : Lex B X) (hb : b ∈ B.dom) (i : Fin d) :
    diff (B.cutDeg X) b (QMat.unitRow (M.vr i)).sq = len (X b) := by
  simpa [diff_slice] using w.slice_reference hb (hX.slice M.free b) (zero_slice _ hb) i 1

theorem slice_vertical
    (hb : b ∈ B.dom) (h : Pair (B.slice M.free b) L X)
    (hx : x ∈ (B.slice M.free b).dom)
    (hr : 0 ≤ r) :
    (r:ℝ) * ν * (len (X x) - len (L x)) ≤
      diff ((B.slice M.free b).cutDeg X) x (r • (QMat.unitRow M.vl).sq) -
      diff ((B.slice M.free b).cutDeg L) x (r • (QMat.unitRow M.vl).sq) := by

  let i : Fin d := ⟨0,w.pos⟩
  have t := (w.moment_limit hb h.hi hx (.zero ..) i 1 r).sub
    (w.moment_limit hb h.lo hx (.zero ..) i 1 r)
  simp only [moment,weight,probe,one_smul,add_zero,inner_ref w.entry,← mul_sub] at t
  refine ge_of_tendsto t (Eventually.of_forall fun n => ?_)
  have ch := (w.good n).chain.slice M.free b
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hr)
  rw [← ch.cap_len h.hi hx, ← ch.cap_len h.lo hx, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_right ((w.good n).lower k (Finset.mem_range.mp hk))
    (sub_nonneg.mpr (ch.cap_len_mono hx (h.le hx) k))


theorem energy : Amp.Energy M B ν := by
  intro b hb
  dsimp only
  intro L X hlr hxr hll hxl hle i a c ha _
  let e := (w.both.engine.rule.slice hb).engine
  have h : Pair (B.slice M.free b) L X := ⟨⟨hlr,hll⟩,⟨hxr,hxl⟩,hle _⟩
  have h0 := zero_slice M.free hb
  have h1 := e.empty_mem (w.marks.rowVL.sq.width.rat_smul a)
  have v := w.slice_vertical hb h h0 ha
  have r := w.slice_reference hb h.hi h1 i (-c)
  have l := w.slice_reference hb h.lo h1 i (-c)
  rw [e.rule.rank h.hi h1 h0 (by simp)] at r
  rw [e.rule.rank h.lo h1 h0 (by simp)] at l
  simp only [diff,zero_add,neg_smul,Rat.cast_neg,← sub_eq_add_neg] at v r l
  linear_combination v - r + l

end RawSeq


namespace Pure
variable [W.Linear KB] (h : Pure F u Q) (e : Engine F m u t)
include h e

theorem upper (hX : Lex F X) (hb : b ∈ F.dom) (hx : Step u x) (r : ℚ) :
    diff (F.cutDeg X) b (r • x) ≤ r * ⟪x,Q⟫ * len (X b) := by
  obtain ⟨z,hz,hbz,k⟩ := h hb
  refine e.deg_test hX hb hx r _ ((W.slope (F.obj z)).call 0) (fun a _ => ?_)
  have hw := hx.width.rat_smul (a*r)
  have i := (e.grade_ambient hX (e.twist hb hw) (-⟪(a*r) • x,Q⟫)).trans
    (e.rule.mono (e.bottom e.rule.full.lex) (e.twist hb hw) (e.twist hz hw) (by gcongr) _)
  rw [e.rule.rank hX (e.twist hb hw) hb (by simp [(e.shift hw).2]),
    e.call_ambient (e.twist hz hw),k hw,neg_neg,sub_self, inner_rat_smul,Rat.cast_mul] at i
  linear_combination i

theorem gain (hX : Lex F X) (hb : b ∈ F.dom) (hx : Step u x) :
    diff (F.cutDeg X) b x = ⟪x,Q⟫ * len (X b) := by
  refine le_antisymm (by simpa using h.upper e hX hb hx 1) ?_
  have i := e.deg_opposite hX hb hx 1
  have j := h.upper e hX hb hx (-1)
  rw [one_smul] at i
  push_cast at j
  linear_combination i + j


theorem powered : Powered F m u := by
  intro X hX y hy b x hb hx
  beta_reduce
  rw [h.gain e hX (e.stable hb hx) hy,h.gain e hX hb hy,
    e.rule.rank hX (e.stable hb hx) hb (by simp [hx.2])]

end Pure

public theorem energyService [RuleService] : EnergyService where
  of_pure h p := p.powered h.engine
  of_seq w := ⟨w.powered,w.energy,fun hx _ => w.vertical hx,fun hx _ => w.reference hx⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
