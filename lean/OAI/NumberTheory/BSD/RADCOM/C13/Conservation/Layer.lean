module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.SingleService
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Center
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Energy

/-!
# Calibration on the grades of a cut
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Function
open scoped RealInnerProductSpace Topology
open QMat (unitRow)

variable {T : Tower} {W : Coh} [W.Linear KB] {d : ℕ} {M : Marks d}
  {A H B : Pen T W.C} {L X Y : HMat ℕ → W.G.Cut}
  {ta tw : ℚ} {a w t : Fin d → ℚ} {i : Fin d} {b Q x y : HMat ℕ}
  {ν : ℝ} {P : ℕ → Partition W}

variable {G : (HMat ℕ → W.G.Cut) → HMat ℕ → HMat ℕ}
  {p : ℕ → ℕ → HMat ℕ → W.G.Cut}

/-- Setup for calibrated partitions (even without calibration). -/
structure Scene (M : Marks d) (A H B : Pen T W.C) (ta tw : ℚ) (Q : HMat ℕ)
    (ν : ℝ) (G : (HMat ℕ → W.G.Cut) → HMat ℕ → HMat ℕ)
    (P : ℕ → Partition W) (a w : Fin d → ℚ) : Prop
    extends Run M B ta tw where
  base : Base M A H B ta tw Q
  tensor : TensorFacts M A H B ta tw Q
  pairing : Pairing M A H B ta tw G
  raw : RawSeq M B ta tw Q ν P
  energy : EnergyOutput M B ν P
  ha : ∀ i, ta < a i
  hw : ∀ i, tw < w i

structure Layer (M : Marks d) (A H B : Pen T W.C) (ta tw : ℚ) (Q : HMat ℕ)
    (ν : ℝ) (G : (HMat ℕ → W.G.Cut) → HMat ℕ → HMat ℕ)
    (P : ℕ → Partition W) (a w : Fin d → ℚ)
    (X : HMat ℕ → W.G.Cut) (p : ℕ → ℕ → HMat ℕ → W.G.Cut) : Prop
    extends Scene M A H B ta tw Q ν G P a w where
  flat : Flat B X
  lift (n k : ℕ) : Lift A H B (p n k) (Conservation.cap (P n).p' X k)


namespace Layer
variable (h : Layer M A H B ta tw Q ν G P a w X p)
include h

local notation "d₀" => M.diag a w
local notation "D(" n "," k ")" => cellDeg B (cap (Partition.p' (P n)) X) k
local notation "R(" n "," k ")" => cellLen (cap (Partition.p' (P n)) X) k
local notation "H(" n "," k ")" => cellGram G (p n) k d₀

theorem dMem : d₀ ∈ B.dom := h.diag h.ha h.hw

theorem dLeft : d₀ ∈ A.dom :=
  h.base.left.mem ⟨(M.width_diag ..).mono Finset.subset_union_left,
    (h.both.mixed h.dMem).2⟩

theorem pair (n k) : Pair B (cap (P n).p' X (k+1)) (cap (P n).p' X k) :=
  (h.raw.good n).chain.cap_pair (h.raw.good n).lex h.flat.lex k

theorem cellQuad (n k) : Quadratic B.dom (shifts M.markers M.free) D(n,k) :=
  (h.exp.quad (h.pair n k).hi).sub (h.exp.quad (h.pair n k).lo)
    (fun _ _ hb hx => h.exp.mono (h.pair n k) hb hx)

theorem len_eq (n k) : cellLen (p n) k d₀ = R(n,k) d₀ := by
  unfold cellLen
  rw [h.tensor.len (h.lift n k) h.dLeft,h.tensor.len (h.lift n (k+1)) h.dLeft]


theorem cell_pairing (n k) {y z} (hy : y ∈ M.markers) (hz : z ∈ M.markers)
    (i j) :
    q D(n,k) d₀
      ((unitRow y).cross (unitRow (M.mu i j)))
      ((unitRow z).cross (unitRow (M.vr i))) =
      ⟪qb j,H(n,k) y z⟫ := by
  unfold cellDeg cellGram
  rw [sub_q,h.pairing (h.lift n k) h.ha h.hw y hy z hz i j,
    h.pairing (h.lift n (k+1)) h.ha h.hw y hy z hz i j]
  simp [inner_sub_right]

theorem cell_zz (n k i) :
    (H(n,k)).diagonal (M.Z i) = q D(n,k) d₀ (horiz M i) (horiz M i) := by
  have hz := M.Z_mem_markers i
  simpa [horiz, Marks.vr,qb_zero,HMat.diagonal,real_inner_quat_def'] using
    (h.cell_pairing n k hz hz i 0).symm


theorem cell_reference (hb : b ∈ B.dom) (n k i) :
    diff D(n,k) b (unitRow (M.vr i)).sq = R(n,k) b := by
  unfold cellDeg cellLen
  rw [sub_diff,h.energy.reference (h.pair n k).hi hb i,
    h.energy.reference (h.pair n k).lo hb i]

theorem cell_cross (n k) (i : Fin d) {v}
    (hv : Row M.free .E v) :
    q D(n,k) d₀ ((unitRow (M.Y i)).cross v) ((unitRow (M.Y i)).cross v) =
      diff D(n,k) (d₀+(unitRow (M.Y i)).sq) v.sq - diff D(n,k) d₀ v.sq := by
  unfold cellDeg
  rw [sub_q,sub_diff,sub_diff,h.exp.cross (h.lift n k).both h.dMem (h.marks.rowY i) hv,
    h.exp.cross (h.lift n (k+1)).both h.dMem (h.marks.rowY i) hv]
  abel

theorem cell_yy (n k i) :
    (H(n,k)).diagonal (M.Y i) =
      R(n,k) (d₀+(unitRow (M.Y i)).sq) - R(n,k) d₀ := by
  have hy := M.Y_mem_markers i
  have hb := h.both.step h.dMem (h.marks.rowY i).sq.left
  rw [← h.cell_reference hb n k i, ← h.cell_reference h.dMem n k i,
    ← h.cell_cross n k i (h.marks.rowVR i)]
  simpa [Marks.vr,qb_zero,HMat.diagonal,real_inner_quat_def'] using
    (h.cell_pairing n k hy hy i 0).symm


theorem cell_refrow (n k i s) :
    q D(n,k) d₀ ((unitRow (M.Y i)).cross (refRow M i s)) (horiz M i) =
      ⟪quat s, H(n,k) (M.Y i) (M.Z i)⟫ := by
  have hy := h.marks.rowY i
  have hz := h.horiz_mem i
  have qd := h.cellQuad n k
  unfold refRow quat
  generalize (Finset.univ : Finset (Fin 4)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,QMat.cross_add]
    have hs (j) := (h.marks.rowMu i j).smul (s j)
    rw [qd.add_left h.dMem (h.both.cross hy (hs j))
      (h.both.cross hy (Row.sum fun j _ => hs j)) hz,ih,QMat.cross_rat_smul,
      qd.smul_left h.dMem (h.both.cross hy (h.marks.rowMu i j)) hz,
      horiz,h.cell_pairing n k (M.Y_mem_markers i) (M.Z_mem_markers i) i j,
      inner_add_left,real_inner_smul_left]

theorem q_sum (n) (hx : x ∈ shifts M.markers M.free) (hy : y ∈ shifts M.markers M.free) :
    ∑ k ∈ Finset.range (P n).n, q D(n,k) d₀ x y = q (B.cutDeg X) d₀ x y := by
  have f {b} (hb : b ∈ B.dom) := (h.raw.good n).chain.cap_deg h.both.bun h.flat.lex hb
  simp only [q,d2,diff,← Finset.mul_sum, Finset.sum_sub_distrib,
    f (h.both.stable (h.both.stable h.dMem hx) hy), f (h.both.stable h.dMem hx),
    f (h.both.stable h.dMem hy), f h.dMem]


/-- Cap-cell gain in any free positive direction is no larger than
full-cell gain, as follows by bounding cap-cell degree by a call.
Here we use just a bound on full-cell gain. -/
theorem cell_gain_le (n k) (hb : b ∈ B.dom) (hx : Step M.free x)
    (g : ℝ) (bound : ∀ t : ℚ, 0 ≤ t →
      cellDeg B (P n).p' k (b + t • x) - cellDeg B (P n).p' k b ≤ t*g) :
    diff D(n,k) b x ≤ g := by
  let C := call B ((P n).p' (k+1)) ((P n).p' k) 0 b - D(n,k) b
  have hi (t : ℚ) (ht : 0 ≤ t) : t * (diff D(n,k) b x - g) ≤ C := by
    have rg := h.raw.good n
    have ht' := hx.smul ht
    have h1 := (rg.chain.grade h.engine.interval rg.lex h.flat.lex
      (h.both.twist hb ht'.width) k 0).trans
      (h.engine.cell_slow rg.chain rg.lex hb ht'.width ht'.nonneg k 0)
    have f : Free B.dom M.markers M.free D(n,k) :=
      (h.free (h.pair n k).hi).sub (h.free (h.pair n k).lo)
    rw [mul_sub,← f.smul hb hx.width,diff]
    dsimp only [C]
    linear_combination h1 + bound t ht

  by_contra! hn
  obtain ⟨t,ht⟩ := exists_rat_gt (max 0 (C/(diff D(n,k) b x - g)))
  rw [max_lt_iff, div_lt_iff₀ (sub_pos.mpr hn)] at ht
  exact ht.2.not_ge (hi t (by exact_mod_cast ht.1.le))

/-- Small diagonal value of the graded quadratic form along
the error row. -/
theorem cell_err (n k) (hk : k < (P n).n) (i) :
    let v := (unitRow (M.Y i)).cross (err M i ((P n).q k))
    q D(n,k) d₀ v v ≤
      rate n ^ 2 * cellLen (P n).p' k (d₀ + (unitRow (M.Y i)).sq) := by
  have he := h.marks.rowErr i ((P n).q k)
  dsimp only
  rw [h.cell_cross n k i he]
  have lo : 0 ≤ diff D(n,k) d₀ (err M i ((P n).q k)).sq := by
    unfold cellDeg
    rw [sub_diff]
    exact sub_nonneg.mpr (h.engine.gain_mono (h.pair n k) h.dMem he.sq.width he.sq.nonneg)
  have hd := h.both.step h.dMem (h.marks.rowY i).sq.left
  refine (sub_le_self _ lo).trans (h.cell_gain_le n k hd he.sq _ (fun t ht => ?_))
  have ha : ∀ j, ta < (a + Pi.single i 1 : Fin d → ℚ) j := by
    intro j
    exact (h.ha j).trans_le (le_add_of_nonneg_right (by
      by_cases e : j = i <;> simp [e]))
  simpa [M.diag_add_single_y,mul_assoc] using
    (h.raw.good n).dispersion ha h.hw i k hk .zero t ht


omit h in
private theorem quad_error {V : Type} [AddCommGroup V] [Module ℚ V]
    {D : Set V} {L : Submodule ℚ V} {f : V → ℝ} {b x y : V} {ε : ℚ} {R : ℝ}
    (g : Quadratic D L f) (hb : b ∈ D) (hx : x ∈ L) (hy : y ∈ L)
    (he : 0 < ε) (hi : q f b x x ≤ (ε:ℝ)^2 * R) :
    |q f b x y| ≤ ε * (R + q f b y y) / 2 := by
  have hp (t : ℚ) := g.nonneg hb (L.add_mem hx (L.smul_mem t hy))
  have p := hp ε
  have m := hp (-ε)
  rw [g.add_self hb hx (L.smul_mem _ hy),g.smul_self hb hy,g.smul_right hb hx hy] at p m
  rw [Rat.cast_neg] at m
  have ht : 0 < (ε:ℝ) := by exact_mod_cast he
  refine abs_le.mpr ⟨le_of_mul_le_mul_left ?_ ht,le_of_mul_le_mul_left ?_ ht⟩
  · linear_combination p/2 + hi/2
  · linear_combination m/2 + hi/2


theorem cell_mixed (n k) (hk : k < (P n).n) (i) :
    |⟪quat ((P n).q k), H(n,k) (M.Y i) (M.Z i)⟫ -
      q D(n,k) d₀ (vert M i) (horiz M i)| ≤
      rate n * (cellLen (P n).p' k (d₀ + (unitRow (M.Y i)).sq) +
        q D(n,k) d₀ (horiz M i) (horiz M i)) / 2 := by
  have he := h.both.cross (h.marks.rowY i) (h.marks.rowErr i ((P n).q k))
  have hf := h.both.cross (h.marks.rowY i) (h.marks.rowRef i ((P n).q k))
  have hz := h.horiz_mem i
  have kq := h.cellQuad n k
  rw [← h.cell_refrow n k i, abs_sub_comm,
    show vert M i = (unitRow (M.Y i)).cross (err M i ((P n).q k)) +
      (unitRow (M.Y i)).cross (refRow M i ((P n).q k)) by
        rw [← QMat.cross_add,err,sub_add_cancel,vert],
    kq.add_left h.dMem he hf hz,add_sub_cancel_right]
  exact quad_error kq h.dMem he hz (mesh_pos n) (h.cell_err n k hk i)

theorem sum_zz (n i) :
    ∑ k ∈ Finset.range (P n).n, (H(n,k)).diagonal (M.Z i) =
      q (B.cutDeg X) d₀ (horiz M i) (horiz M i) := by
  simpa only [← h.cell_zz] using h.q_sum n (h.horiz_mem i) (h.horiz_mem i)


/-- The mixed pairing is the limit of the corresponding quaternionic
cell pairings against phases. -/
theorem limit_mixed (i) :
    Tendsto (fun n => ∑ k ∈ Finset.range (P n).n,
      ⟪quat ((P n).q k), H(n,k) (M.Y i) (M.Z i)⟫) atTop
      (𝓝 (q (B.cutDeg X) d₀ (vert M i) (horiz M i))) := by
  have hd := h.both.step h.dMem (h.marks.rowY i).sq.left
  rw [tendsto_iff_dist_tendsto_zero]
  have k : Tendsto (fun n => rate n *
      (len (B.gen.full (d₀ + (unitRow (M.Y i)).sq)) +
        q (B.cutDeg X) d₀ (horiz M i) (horiz M i)) / 2) atTop (𝓝 0) := by
    generalize len (B.gen.full _) + _ = c
    simpa using (rate_limit.mul_const c).div_const 2
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) k
  rw [Real.dist_eq, ← h.q_sum n (h.vert_mem i) (h.horiz_mem i),
    ← h.q_sum n (h.horiz_mem i) (h.horiz_mem i), ← Finset.sum_sub_distrib,
    ← (h.raw.good n).chain.sum_len hd, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_div]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun _ hk => h.cell_mixed n _ (Finset.mem_range.mp hk) i)


theorem limit_yy (i) :
    Tendsto (fun n => ∑ k ∈ Finset.range (P n).n,
      ‖quat ((P n).q k)‖^2 * (H(n,k)).diagonal (M.Y i)) atTop
      (𝓝 (q (B.cutDeg X) d₀ (vert M i) (vert M i))) := by
  have hd := h.both.step h.dMem (h.marks.rowY i).sq.left
  rw [vert,h.exp.cross h.flat h.dMem (h.marks.rowY i) h.marks.rowVL]
  simp only [h.cell_yy,mul_sub,Finset.sum_sub_distrib]
  exact (h.energy.vertical h.flat.lex hd).sub (h.energy.vertical h.flat.lex h.dMem)

end Layer

open scoped Quaternion

/-- Modeled contribution to the quadratic coefficient. -/
def score (a w : ℚ) (y z : ℕ) (s : ℍ) (R : ℝ) (g : HMat ℕ) : ℝ :=
  a * (‖s‖^2 * R) + w * R -
    (a:ℝ)^2 * (‖s‖^2 * g.diagonal y) -
    (w:ℝ)^2 * g.diagonal z -
    2 * a * w * ⟪s, g y z⟫


theorem Layer.limit (h : Layer M A H B ta tw Q ν G P a w X p) (i) :
    Tendsto (fun n => ∑ k ∈ Finset.range (P n).n,
      score (a i) (w i) (M.Y i) (M.Z i) (quat ((P n).q k))
        (cellLen (p n) k (M.diag a w)) (cellGram G (p n) k (M.diag a w))) atTop
      (𝓝 (lead M (B.cutDeg X) (M.diag a w) i (a i) (w i))) := by
  rw [lead,h.energy.reference h.flat.lex h.dMem i]
  have hl (n) := (h.raw.good n).chain.cap_len h.flat.lex h.dMem
  simp only [score, h.len_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hl, h.sum_zz]
  exact ((((h.energy.vertical h.flat.lex h.dMem).const_mul _).add
    tendsto_const_nhds).sub ((h.limit_yy i).const_mul _) |>.sub tendsto_const_nhds).sub
      ((h.limit_mixed i).const_mul _)

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
