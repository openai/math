module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.EnergyDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Chain
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Marked

/-!
# Upper estimate of free degree gains from one phase partition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology Quaternion RealInnerProductSpace

open Finset (subset_union_left subset_union_right)

variable {m u s : Finset ℕ} {t b x y : HMat ℕ} {c : Color} {p v : QRow ℕ}
variable {T : Tower} {W : Coh} {F : Pen T W.C} {B : Pen T W.C} {L X : HMat ℕ → W.G.Cut}
variable {d : ℕ} {M : Marks d} {i : Fin d} {ta tw : ℚ} {Q : HMat ℕ}

variable {ν : ℝ} {P : Partition W} {a r ε : ℚ} {z : HMat ℕ}

/-- A free-row test: a times λ plus a reference row. -/
def probe (M : Marks d) (a : ℚ) (v : QRow ℕ) :=
  a • QMat.unitRow M.vl + v

theorem row_probe (h : M.Valid) (hv : Row M.refs .E v) (a : ℚ) :
    Row M.free .E (probe M a v) :=
  (h.rowVL.smul _).add (hv.mono M.refs_subset_free)

/-- Weight of a cell, according to the probe and phase. -/
def weight (M : Marks d) (Q : HMat ℕ) (i : Fin d) (a : ℚ) (v : QRow ℕ)
    (s : Fin 4 → ℚ) : ℝ :=
  ⟪(a • refRow M i s + v).sq, Q⟫

private def bump (ε r : ℚ) := (1+ε⁻¹) * (1+r^2)

private theorem bump_nonneg (he : 0 < ε) (r : ℚ) : 0 ≤ bump ε r := by
  unfold bump
  positivity


private theorem square_bound (p v : QRow ℕ) (he : 0 < ε) (r : ℚ) :
    r • (p+v).sq ≤ (r+ε) • p.sq + bump ε r • v.sq := by
  have k := p.cross_le_rat (r • v) he
  rw [QMat.cross_rat_smul,QMat.sq_rat_smul] at k
  rw [QMat.sq_add,smul_add,smul_add]
  apply (add_le_add le_rfl k).trans
  rw [add_add_add_comm,← add_smul,smul_smul,← add_smul]
  refine add_le_add le_rfl (smul_le_smul_of_nonneg_right ?_ (QMat.sq_nonneg _))
  unfold bump
  nlinarith [sq_nonneg (r-1),inv_pos.mpr he]

private theorem probe_bound (M : Marks d) (i : Fin d) (a : ℚ) (v : QRow ℕ)
    (s : Fin 4 → ℚ) (he : 0 < ε) (r : ℚ) {t : ℚ} (ht : 0 ≤ t) :
    (t*r) • (probe M a v).sq ≤
      (t*(r+ε)) • (a • refRow M i s + v).sq +
        (t*bump ε r*a^2) • (err M i s).sq := by
  have k := smul_le_smul_of_nonneg_left
    (square_bound (a • refRow M i s + v) (a • err M i s) he r) ht
  have h : a • refRow M i s + v + a • err M i s = probe M a v := by
    rw [err,probe,smul_sub]
    abel
  rwa [h,smul_add,QMat.sq_rat_smul,smul_smul,smul_smul,smul_smul,smul_smul] at k


/-- Weighted sum of cell ranks on a free slice. -/
def moment (M : Marks d) (Q : HMat ℕ) (P : Partition W) (b : HMat ℕ)
    (X : HMat ℕ → W.G.Cut) (x : HMat ℕ) (i : Fin d) (a : ℚ) (v : QRow ℕ) :=
  ∑ k ∈ Finset.range P.n,
    weight M Q i a v (P.q k) * cellLen (cap (atSlice P.p' b) X) k x

/-- Dispersion penalty after cancellation of 1/ε. -/
def penalty (ε : ℝ) (a r : ℚ) :=
  (ε^2+ε) * (1+(r:ℝ)^2) * (a:ℝ)^2

namespace RawGood
variable (h : RawGood M B ta tw Q ν ε P)
include h

private theorem call_shift (hz : Root M ta tw z) (hy : y.Width M.refs) (k : ℕ) (s : ℝ) :
    call B (P.p' (k+1)) (P.p' k) s (z+y) =
      call B (P.p' (k+1)) (P.p' k) (s+⟪y,Q⟫) z := by
  obtain ⟨_,_,ha,hw,_,_,hl,hx,rfl⟩ := hz
  rw [add_assoc,h.shift ha hw k hl (hx.add hy),h.shift ha hw k hl hx,
    inner_add_left,← add_assoc,add_right_comm s]


variable [RuleService] [T.Laws] [W.Strict] [W.Metric] [W.TensorCompat] [W.Linear KB]
variable (amb : Ambient M B ta tw)
include amb

private theorem dispersion_root (hz : Root M ta tw z) (hy : y.Width M.free)
    (i : Fin d) {k : ℕ} (hk : k < P.n) {t : ℚ} (ht : 0 ≤ t) :
    cellDeg B P.p' k (z+y + t • (err M i (P.q k)).sq) - cellDeg B P.p' k (z+y)
      ≤ (t : ℝ) * (ε:ℝ)^2 * cellLen P.p' k z := by
  obtain ⟨_,_,ha,hw,l,x,hl,hx,rfl⟩ := hz
  have hm : (l+x).Width M.free :=
    (hl.mono subset_union_left).add (hx.mono subset_union_right)
  rw [add_assoc _ l x, add_assoc _ (l+x) y,
    amb.both.engine.len_eq h.lex (amb.diag ha hw) (amb.both.shift hm)]
  exact h.dispersion ha hw i _ hk (hm.add hy) _ ht


/-- Bound calls at the target width by comparing with a reference
twist of a dominating root. -/
private theorem call_bound (he : 0 < ε)
    (hb : b ∈ B.dom) (hz : Root M ta tw z) (hbz : b ≤ z)
    (hv : Row M.refs .E v) (i : Fin d) (a r : ℚ)
    {k : ℕ} (hk : k < P.n) {t : ℚ} (ht : 0 ≤ t) (s : ℝ) :
    call B (P.p' (k+1)) (P.p' k) s (b + (t*r) • (probe M a v).sq)
      ≤ call B (P.p' (k+1)) (P.p' k)
        (s + t*((r:ℝ)+ε)*weight M Q i a v (P.q k)) z +
        t * penalty ε a r * cellLen P.p' k z := by
  let e := amb.both.engine
  let y := (t*(r+ε)) • (a • refRow M i (P.q k) + v).sq
  have hy : y.Width M.refs :=
    (((amb.marks.rowRef' i _).smul a).add hv).sq.width.rat_smul _
  have hy' := hy.mono M.refs_subset_free
  have hzy := e.twist (amb.root_mem hz) hy'
  have ht' : 0 ≤ t*bump ε r*a^2 :=
    mul_nonneg (mul_nonneg ht (bump_nonneg he r)) (sq_nonneg _)
  have herr := (amb.marks.rowErr i (P.q k)).sq.smul ht'
  have hp := row_probe amb.marks hv a
  refine (e.rule.mono (h.chain.pair h.lex k)
    (e.twist hb (hp.sq.width.rat_smul _)) (e.twist hzy herr.width) ?_ s).trans ?_
  · rw [add_assoc]
    exact add_le_add hbz (probe_bound M i a v _ he r ht)

  · refine (e.cell_slow h.chain h.lex hzy herr.width herr.nonneg k s).trans (add_le_add ?_ ?_)
    · rw [h.call_shift hz hy k s, weight]
      dsimp only [y]
      rw [inner_rat_smul, Rat.cast_mul,Rat.cast_add]
    · refine (h.dispersion_root amb hz hy' i hk ht').trans (le_of_eq ?_)
      have eqn : ((t*bump ε r*a^2 : ℚ):ℝ) * (ε:ℝ)^2 =
          t * penalty ε a r := by
        have : (ε:ℝ) ≠ 0 := by exact_mod_cast he.ne'
        rw [bump,penalty]
        push_cast
        field_simp
      rw [eqn]


/-- Grade estimate for an arbitrary slice cut. -/
private theorem grade_bound (he : 0 < ε)
    (hb : b ∈ B.dom) (hX : Lex (B.slice M.free b) X)
    (hx : x ∈ (B.slice M.free b).dom)
    (hz : Root M ta tw z) (hxz : x+b ≤ z)
    (hv : Row M.refs .E v) (i : Fin d) (a r : ℚ)
    {k : ℕ} (hk : k < P.n) {t : ℚ} (ht : 0 ≤ t) :
    cellDeg (B.slice M.free b) (cap (atSlice P.p' b) X) k
      (x + (t*r) • (probe M a v).sq) ≤
      call B (P.p' (k+1)) (P.p' k) 0 z +
      t * (((r:ℝ)+ε) * (weight M Q i a v (P.q k) *
              cellLen (cap (atSlice P.p' b) X) k x)
        + penalty ε a r * cellLen P.p' k z) := by
  let e := (amb.both.engine.rule.slice hb).engine
  have hp (k) : Lex _ (atSlice P.p' b k) := (h.lex k).slice M.free b
  have hw := (row_probe amb.marks hv a).sq.width.rat_smul (t*r)
  let c := (t:ℝ) * ((r:ℝ)+ε) * weight M Q i a v (P.q k)
  have h1 := (h.chain.slice M.free b).grade e.interval hp hX (e.twist hx hw) k (-c)
  rw [e.cap_len_eq hp hX hx (e.shift hw)] at h1
  have h2 := h.call_bound amb he hx.2 hz hxz hv i a r hk ht (-c)
  rw [add_right_comm x b, neg_add_cancel] at h2
  have h3 := h1.trans h2
  unfold c at h3
  linear_combination h3


/-- Upper estimate, after amplification for a fixed partition. -/
theorem upper (he : 0 < ε)
    (hb : b ∈ B.dom) (hX : Lex (B.slice M.free b) X)
    (hx : x ∈ (B.slice M.free b).dom)
    (hz : Root M ta tw z) (hxz : x+b ≤ z)
    (hv : Row M.refs .E v) (i : Fin d) (a r : ℚ) :
    diff ((B.slice M.free b).cutDeg X) x (r • (probe M a v).sq) ≤
      ((r:ℝ)+ε) * moment M Q P b X x i a v +
      penalty ε a r * len (B.gen.full z) := by
  let e := (amb.both.engine.rule.slice hb).engine
  have hp := (row_probe amb.marks hv a).sq
  refine e.deg_test hX hx hp r _
    (∑ k ∈ Finset.range P.n, call B (P.p' (k+1)) (P.p' k) 0 z) (fun t ht => ?_)
  rw [← (h.chain.slice M.free b).cap_deg e.bun hX (e.twist hx (hp.width.rat_smul _)),
    ← h.chain.sum_len (amb.root_mem hz), moment, Finset.mul_sum ((Finset.range P.n)),
    Finset.mul_sum _ _ (penalty ε a r), ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ hk =>
    h.grade_bound amb he hb hX hx hz hxz hv i a r (Finset.mem_range.mp hk) ht

end RawGood
end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
