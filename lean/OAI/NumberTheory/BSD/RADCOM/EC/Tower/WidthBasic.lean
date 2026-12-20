module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support

/-! Elementary properties of supported widths and rank-one steps. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

namespace QMat

variable {ι κ : Type}

lemma cov_unitCol (i : ι) : (unitCol i).cov = HMat.diagId {i} := by
  rw [HMat.diagId_eq_sum, Finset.sum_singleton]

lemma sq_unitRow (i : ι) : (unitRow i).sq = HMat.diagId {i} := by
  rw [← cov_unitCol, ← sq_adj, adj_unitCol]

lemma cols_of_on_sq {M : QMat ι κ} {s} (h : M.sq.On s) : M.Cols s := by
  intro i j nz
  by_contra hj
  have hz := h.diagonal_eq_zero hj
  rw [← HMat.quad_unitCol, sq_quad] at hz
  have e : M * unitCol j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  exact nz (by simpa using congrArg (fun A : QMat ι Unit => A i ()) e)

end QMat

namespace HMat

variable {A B : HMat ℕ} {s t : Finset ℕ}

namespace Width

lemma mono (h : A.Width s) (hst : s ⊆ t) : A.Width t :=
  ⟨h.allowed,h.on.mono hst⟩

lemma zero : (0 : HMat ℕ).Width s := ⟨.zero, on_zero _⟩

lemma add (ha : A.Width s) (hb : B.Width s) : (A+B).Width s :=
  ⟨ha.allowed.add hb.allowed, ha.on.add hb.on⟩

lemma neg (h : A.Width s) : (-A).Width s :=
  ⟨h.allowed.neg,h.on.neg⟩

lemma sub (ha : A.Width s) (hb : B.Width s) : (A-B).Width s :=
  ⟨ha.allowed.sub hb.allowed, ha.on.sub hb.on⟩

lemma rat_smul (h : A.Width s) (q : ℚ) : (q • A).Width s :=
  ⟨h.allowed.rat_smul q, h.on.rat_smul q⟩

def submodule (s : Finset ℕ) : Submodule ℚ (HMat ℕ) where
  carrier := {A | A.Width s}
  zero_mem' := zero
  add_mem' := add
  smul_mem' q _ h := rat_smul h q

lemma nsmul (h : A.Width s) (n : ℕ) : (n • A).Width s :=
  (submodule s).nsmul_mem h n

lemma zsmul (h : A.Width s) (n : ℤ) : (n • A).Width s :=
  (submodule s).toAddSubgroup.zsmul_mem h n

lemma sum {α : Type*} {u : Finset α} {f : α → HMat ℕ}
    (h : ∀ i ∈ u, (f i).Width s) : (∑ i ∈ u, f i).Width s :=
  (submodule s).sum_mem h

lemma diagId (s : Finset ℕ) : (diagId s).Width s :=
  ⟨.diagId _, on_diagId _⟩

end Width

lemma Graded.exists_width (h : A.Allowed) : ∃ s, A.Width s :=
  let ⟨s,hs⟩ := exists_on A; ⟨s,h,hs⟩

open Filter in
lemma Graded.eventually_width (h : A.Allowed) :
    ∀ᶠ s in atTop, A.Width s :=
  A.eventually_on.mono fun _ hs => ⟨h,hs⟩

lemma Graded.pull_width (h : A.Allowed)
    {P : QMat ℕ ℕ} (hp : P.Allowed) (hps : P.Cols s) :
    (A.pull P).Width s :=
  ⟨h.pull hp, on_pull A hps⟩

namespace Step

lemma allowed (h : A.Step) : A.Allowed := by
  obtain ⟨c,u,q,hu,-,rfl⟩ := h
  exact hu.sq.rat_smul _

lemma nonneg (h : A.Step) : 0 ≤ A := by
  obtain ⟨c,u,q,-,hq,rfl⟩ := h
  exact smul_nonneg hq.le u.sq_nonneg

lemma width (h : A.Step) (hs : A.On s) : A.Width s :=
  ⟨h.allowed,hs⟩

lemma sq {c : Color} {u : QRow ℕ} (h : u.Ray c) : u.sq.Step :=
  ⟨c,u,1,h,one_pos,(one_smul _ _).symm⟩

lemma zero : (0 : HMat ℕ).Step := by
  simpa using sq (u := 0) (c := .E) .zero

lemma axis (i : ℕ) : (diagId {i}).Step := by
  rw [← QMat.sq_unitRow]
  exact sq (.unitRow i)

lemma rat_smul (h : A.Step) {r : ℚ} (hr : 0 ≤ r) : (r • A).Step := by
  rcases hr.eq_or_lt with e|hr
  · rw [← e, zero_smul]; exact zero
  obtain ⟨c,u,q,hu,hq,rfl⟩ := h
  exact ⟨c,u,r*q,hu,mul_pos hr hq,smul_smul ..⟩

lemma nsmul (h : A.Step) (n : ℕ) : (n • A).Step := by
  simpa only [Nat.cast_smul_eq_nsmul] using h.rat_smul (show 0 ≤ (n:ℚ) by positivity)

lemma pull (h : A.Step) {P : QMat ℕ ℕ} (hp : P.Allowed) :
    (A.pull P).Step := by
  obtain ⟨c,u,q,hu,hq,rfl⟩ := h
  refine ⟨c,u*P,q,hu.mul hp,hq,?_⟩
  rw [QMat.sq_mul]
  simp only [← Rat.cast_smul_eq_qsmul ℝ, smul_pull]

lemma exists_ray (h : A.Step) (hs : A.On s) :
    ∃ (c : Color) (u : QRow ℕ) (q : ℚ), u.Ray c ∧ u.Cols s ∧ 0 < q ∧ A = q • u.sq := by
  obtain ⟨c,u,q,hu,hq,rfl⟩ := h
  refine ⟨c,u,q,hu,QMat.cols_of_on_sq ?_,hq,rfl⟩
  simpa only [inv_smul_smul₀ hq.ne'] using hs.rat_smul q⁻¹

end Step

end HMat

lemma QMat.Graded.step {c : Color} {u : QRow ℕ} (h : u.Ray c) :
    u.sq.Step := .sq h

lemma QMat.Graded.width {c : Color} {u : QRow ℕ} {s} (h : u.Ray c) (hs : u.Cols s) :
    u.sq.Width s := ⟨h.sq,hs.sq⟩

end OAI.NumberTheory.BSD.RADCOM
