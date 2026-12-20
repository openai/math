module
public import Mathlib.Algebra.Order.Monoid.Prod
public import OAI.NumberTheory.BSD.RADCOM.C04.DigitIndex
public import OAI.NumberTheory.BSD.RADCOM.RatReal
public import OAI.NumberTheory.BSD.RADCOM.QMat.Primitive
public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04

open scoped Quaternion

variable {s s' : Finset ℕ} {G : Nat.Primes → Prop}

/-- Wall index. -/
abbrev WI := QRow ℕ × ℤ →₀ ℝ

namespace WI

/-- Weight of a wall index. -/
def wt : WI →ₗ[ℝ] HMat ℕ := Finsupp.linearCombination ℝ fun l => l.1.sq

lemma wt_eq (x : WI) : wt x = ∑ l ∈ x.support, x l • l.1.sq := by
  rw [wt, Finsupp.linearCombination_apply, Finsupp.sum]

@[simp] lemma wt_single (l : QRow ℕ × ℤ) (t : ℝ) :
    wt (Finsupp.single l t) = t • l.1.sq := by simp [wt]

def rats : AddSubgroup ℝ where
  carrier := {x | RatReal x}
  zero_mem' := RatReal.zero
  add_mem' := RatReal.add
  neg_mem' := RatReal.neg

@[simp] lemma mem_rats {x : ℝ} : x ∈ rats ↔ RatReal x := Iff.rfl

/-- Legal wall thicknesses. -/
abbrev Legal (s : Finset ℕ) (x : WI) :=
  IndexLegal rats (fun l : QRow ℕ × ℤ => l.1.Normed ∧ l.1.Cols s) x

lemma legal_single {v : QRow ℕ} (hn : v.Normed) (hc : v.Cols s) (j : ℤ)
    {t : ℝ} (ht : 0 ≤ t) (hr : RatReal t) :
    Legal s (Finsupp.single (v, j) t) :=
  IndexLegal.single ⟨hn, hc⟩ ht hr

-- Here to avoid heavy imports.
private lemma row_sq_nonneg (v : QRow ℕ) : 0 ≤ v.sq := by
  refine HMat.nonneg_iff.mpr fun x => ?_
  rw [HMat.quad, HMat.mat_sq, ← QMat.mul_assoc _ v.adj, QMat.mul_assoc _ v, ← QMat.adj_mul]
  rw [← QMat.scalar_entry_self (v*x), QMat.adj_scalar, ← QMat.scalar_mul,
      Quaternion.star_mul_self, QMat.tr_scalar]
  exact Quaternion.normSq_nonneg

lemma wt_nonneg {x : WI} (hx : 0 ≤ x) : 0 ≤ wt x := by
  rw [wt_eq]
  exact Finset.sum_nonneg fun l _ => smul_nonneg (hx l) (row_sq_nonneg _)

lemma wt_mono : Monotone wt := fun _ _ h => by
  rw [← sub_nonneg, ← map_sub]
  exact wt_nonneg (sub_nonneg.mpr h)

end WI

namespace IndexLegal

variable {x : WI}

lemma rat (hx : WI.Legal s x) (l) : RatReal (x l) := hx.mem l

lemma wi_mono (hx : WI.Legal s x) (h : s ⊆ s') : WI.Legal s' x :=
  hx.mono fun _ h' => ⟨h'.1, h'.2.mono h⟩

lemma wt_on (hx : WI.Legal s x) : (WI.wt x).On s := by
  rw [HMat.On]
  apply hx.induction (P := fun y => (WI.wt y).mat.On s)
  · simp
  · intro _ l t _ hl _ _ _ ih
    rw [map_add, WI.wt_single, HMat.mat_add, HMat.mat_smul, HMat.mat_sq]
    apply ih.add
    apply QMat.On.smul
    exact ⟨hl.2.adj.mul _, hl.2.mul _⟩

lemma wt_rat (hx : WI.Legal s x) : (WI.wt x).EntriesIn qRat := by
  apply hx.induction (P := fun y => (WI.wt y).mat.EntriesIn qRat)
  · simp
  · intro _ l t _ hl _ _ hr ih
    rw [map_add, WI.wt_single, HMat.mat_add, HMat.mat_smul, HMat.mat_sq]
    apply ih.add
    apply (hl.1.rat.adj.mul hl.1.rat).smul
    obtain ⟨q, rfl⟩ := WI.mem_rats.mp hr
    exact mem_qRat.mpr ⟨q, (qcoe_ratCast _).symm⟩

end IndexLegal

/-- Combined thickness index. -/
abbrev TI := WI × DI

namespace TI

/-- Combined weight (matrix and scalar). -/
def wt : TI →ₗ[ℝ] (HMat ℕ × ℝ) := WI.wt.prodMap DI.wt

@[simp] lemma wt_fst (x : TI) : (wt x).1 = WI.wt x.1 := rfl
@[simp] lemma wt_snd (x : TI) : (wt x).2 = DI.wt x.2 := rfl

@[simp] lemma wt_mk (w d) : wt (w, d) = (WI.wt w, DI.wt d) := rfl

lemma wt_mono : Monotone wt :=
  fun _ _ h => ⟨WI.wt_mono h.1, DI.wt_strictMono.monotone h.2⟩

lemma wt_nonneg {x : TI} (hx : 0 ≤ x) : 0 ≤ wt x :=
  map_zero wt ▸ wt_mono hx

structure Legal (G : Nat.Primes → Prop) (s : Finset ℕ) (x : TI) : Prop where
  wi : WI.Legal s x.1
  di : DI.Legal G x.2

namespace Legal

variable {x y : TI}

lemma nonneg (hx : Legal G s x) : 0 ≤ x := ⟨hx.wi.nonneg, hx.di.nonneg⟩

lemma mono (hx : Legal G s x) (h : s ⊆ s') : Legal G s' x :=
  ⟨hx.wi.wi_mono h, hx.di⟩

lemma zero : Legal G s 0 := ⟨IndexLegal.zero, IndexLegal.zero⟩

lemma add (hx : Legal G s x) (hy : Legal G s y) : Legal G s (x + y) :=
  ⟨hx.wi.add hy.wi, hx.di.add hy.di⟩

lemma sub (hx : Legal G s x) (hy : Legal G s y) (h : y ≤ x) : Legal G s (x - y) :=
  ⟨hx.wi.sub hy.wi h.1, hx.di.sub hy.di h.2⟩

lemma sup (hx : Legal G s x) (hy : Legal G s y) : Legal G s (x ⊔ y) :=
  ⟨hx.wi.sup hy.wi, hx.di.sup hy.di⟩

lemma inf (hx : Legal G s x) (hy : Legal G s y) : Legal G s (x ⊓ y) :=
  ⟨hx.wi.inf hy.wi, hx.di.inf hy.di⟩

lemma nsmul (hx : Legal G s x) (n : ℕ) : Legal G s (n • x) :=
  ⟨hx.wi.nsmul n, hx.di.nsmul n⟩

lemma sum {ι : Type*} {t : Finset ι} {f : ι → TI} (h : ∀ i ∈ t, Legal G s (f i)) :
    Legal G s (∑ i ∈ t, f i) :=
  Finset.sum_induction f (Legal G s) (fun _ _ => add) zero h

end Legal

/-- Single wall (designed for normalized rows). -/
def wall (v : QRow ℕ) (j : ℤ) : ℝ →+ TI where
  toFun t := (Finsupp.single (v, j) t, 0)
  map_zero' := by simp
  map_add' := by intros; simp

/-- Single digit entry. -/
def digit (p : Nat.Primes) : ℝ →+ TI where
  toFun t := (0, Finsupp.single p t)
  map_zero' := by simp
  map_add' := by intros; simp

variable (v : QRow ℕ) (j : ℤ) (p : Nat.Primes)

@[simp] lemma wall_fst (t) : (wall v j t).1 = Finsupp.single (v, j) t := rfl
@[simp] lemma wall_snd (t) : (wall v j t).2 = 0 := rfl
@[simp] lemma digit_fst (t) : (digit p t).1 = 0 := rfl
@[simp] lemma digit_snd (t) : (digit p t).2 = Finsupp.single p t := rfl

@[simp] lemma wt_wall (t) : wt (wall v j t) = (t • v.sq, 0) := Prod.ext (by simp) (by simp)
@[simp] lemma wt_digit (t) : wt (digit p t) = (0, t) := Prod.ext (by simp) (by simp)

lemma wall_nonneg {t} (ht : 0 ≤ t) : 0 ≤ wall v j t :=
  ⟨Finsupp.single_nonneg.mpr ht, le_rfl⟩

lemma digit_nonneg {t} (ht : 0 ≤ t) : 0 ≤ digit p t :=
  ⟨le_rfl, Finsupp.single_nonneg.mpr ht⟩

lemma wall_mono : Monotone (wall v j) := fun _ _ h => by
  rw [← sub_nonneg, ← map_sub]
  exact wall_nonneg _ _ (sub_nonneg.mpr h)

lemma digit_mono : Monotone (digit p) := fun _ _ h => by
  rw [← sub_nonneg, ← map_sub]
  exact digit_nonneg _ (sub_nonneg.mpr h)

variable {v j p}

lemma legal_wall (hn : v.Normed) (hc : v.Cols s) (j) {t} (ht : 0 ≤ t) (hr : RatReal t) :
    Legal G s (wall v j t) :=
  ⟨WI.legal_single hn hc j ht hr, IndexLegal.zero⟩

lemma legal_digit (hp : G p) {t} (ht : 0 ≤ t) : Legal G s (digit p t) :=
  ⟨IndexLegal.zero, DI.legal_single hp ht⟩

/-- Single wall, automatically normalizing the row. Label unchanged. -/
def wall' (v : QRow ℕ) (j : ℤ) : ℝ →+ TI where
  toFun t := wall v.normRow j (t * (v.normScale : ℝ)^2)
  map_zero' := by simp
  map_add' := by intros; rw [add_mul, map_add]

lemma wall'_apply (v : QRow ℕ) (j : ℤ) (t : ℝ) :
    wall' v j t = wall v.normRow j (t * (v.normScale : ℝ)^2) := rfl

@[simp] lemma wt_wall' (v : QRow ℕ) (j : ℤ) (t : ℝ) :
    wt (wall' v j t) = (t • v.sq, 0) := by
  have e : (v.normScale : ℝ)^2 • v.normRow.sq = v.sq := by
    calc _ = ((v.normScale : ℝ) • v.normRow).sq := by
              apply HMat.ext
              simp [pow_two, smul_smul]
         _ = _ := by rw [QMat.normScale_smul_normRow]
  rw [wall'_apply, wt_wall, ← smul_smul, e]

lemma wall'_eq (hn : v.Normed) (j : ℤ) : wall' v j = wall v j := by
  apply AddMonoidHom.ext
  intro t
  simp [wall'_apply, hn.normScale_eq, hn.normRow_eq]

lemma legal_wall' (hv : v.EntriesIn qRat) (hne : v ≠ 0) (hc : v.Cols s)
    (j) {t} (ht : 0 ≤ t) (hr : RatReal t) :
    Legal G s (wall' v j t) :=
  legal_wall (hv.normed_normRow hne) hc.normRow j (mul_nonneg ht (sq_nonneg _))
    (hr.mul ((RatReal.cast _).pow _))

end TI
end OAI.NumberTheory.BSD.RADCOM.C04
