module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Peak

/-!
# A distinguished quotient of one lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped ENNReal

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C}
variable {A : Act σ X} {B : Act σ Y} {D : Act σ Z}
variable {s : Set I} {b : Block I}
variable {S : Series σ} {t : Stats C}

open scoped Topology

namespace Series

/-- Point at positive slope contradicting exactness via packing.
The two properties are the array penalty and absolute continuity
on images. -/
structure Distinguished (S : Series σ) (t : Stats C) (A : Act σ X)
    (U : Subobject X) (j : ℤ) (c : ℝ) : Prop where
  inv : A.Inv ∅ U
  zero : t.r U.quot = 0
  mass : 0 < t.e U.quot
  fee : 0 < S.f t.e (A.quot U) j
  degree : ¬ ∀ b, j < S.lo b
  pos : 0 < c
  penalty (a : Tray C) {Z} (z : ((A.quot U).array a).Inv ∅ Z) :
    S.f t.e (((A.quot U).array a).quot Z) j + c * t.e.size Z ≤
      S.f t.e ((A.quot U).array a) j
  ac (ε : ℝ) (he : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Tray C) {Z},
    (A.array a).Inv ∅ Z →
    t.e.size (Z.push (a.map U.proj)) ≤ a.n * ε + K * t.r.size Z

variable [Uncountable I] [S.Bond C]

namespace Peak

variable {w : Bank t X} {j : ℤ} {c : ℝ} (p : S.Peak w A j c)

/-- Φ bound on full cuts of arrays. -/
lemma array_bound (a : Tray C) {V} (v : (A.array a).Inv ∅ V)
    (zero : t.r V.quot = 0) :
    S.f t.e ((A.array a).quot V) j - c * t.e V.quot ≤ a.n * p.M := by
  have full := (t.full_iff V).mp zero
  let r := a.rows X
  have z i : t.r (r.part i V).quot = 0 :=
    (t.full_iff _).mpr ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun i _ => t.size_le (r.part i V))).mp
      (by rw [(t.fin _).sum_size_part, full]; simp [t.r.tray, Tray.n]) i (Finset.mem_univ _))
  have h := A.align_array a ∅
  rw [← w.h.full r full]
  apply (sub_le_sub ((p.ex.array a).quot_rows p.ex.valid v h j)
    (mul_le_mul_of_nonneg_left (w.h.grade r V) p.pos.le)).trans
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (Finset.sum_le_sum (fun i _ => p.le_M (h.part v i) (z i))).trans_eq
    (by simp [Tray.n])

lemma distinguished (m : 0 < p.M) :
    ∃ U, S.Distinguished t A U j c := by
  obtain ⟨U,u,zero,attain⟩ := p.attain
  rw [gain,w.h.one_full ((t.full_iff _).mp zero)] at attain
  have fee : 0 < S.f t.e (A.quot U) j :=
    (m.trans_eq attain.symm).trans_le (sub_le_self _
      (mul_nonneg p.pos.le (t.e.nonneg _)))
  have ex := p.ex.quot u
  have deg := fun neg => fee.ne' (S.f_below ex.valid neg)
  have fin := t.small zero
  have mass : 0 < t.e U.quot := (t.e.nonneg _).lt_of_ne' fun e => fee.ne'
    (S.f_zero t.e ex.valid (by rw [← fin.ofReal,e,ENNReal.ofReal_zero]) j)
  have penalty (a : Tray C) {Z} (z : ((A.quot U).array a).Inv ∅ Z) :
      S.f t.e (((A.quot U).array a).quot Z) j + c * t.e.size Z ≤
        S.f t.e ((A.quot U).array a) j := by
    have pr := u.proj.array a
    have := (a.uniform U.proj).epi
    obtain ⟨i,-⟩ := pr.iso_pull z
    have full : t.r (Z.pull (a.map U.proj)).quot = 0 := by
      rw [t.r.iso i, t.r_quot, t.r.tray,zero,mul_zero]
      have := t.size_le Z
      rw [t.r.tray,zero,mul_zero] at this
      rw [this.antisymm (t.r.size_nonneg _),sub_self]
    have hi := p.array_bound a (z.pull pr) full
    rw [S.f_pull _ (p.ex.array a).valid pr z, t.e.iso i, ← attain] at hi
    have eq := (fin.tray a).val_sub Z
    rw [t.e.tray] at eq
    rw [S.f_array ex.valid]
    linarith only [hi, congrArg (c * ·) eq]
  refine ⟨U,u,zero,mass,fee,deg,p.pos,penalty,fun ε e => ?_⟩
  -- Absolute continuity by Bessel
  obtain ⟨K,k,b⟩ := p.ex.bessel_push w j _ (mul_pos p.pos e)
  refine ⟨K/c, div_nonneg k p.pos.le, fun a Z z => ?_⟩
  have pr := u.proj.array a
  have y := z.push pr
  apply le_of_mul_le_mul_left _ p.pos
  rw [mul_add, ← mul_assoc c (K/c), mul_div_cancel₀ _ p.pos.ne']
  linarith only [penalty a y, ((ex.array a).cut y).mid j, b a pr z]

end Peak

theorem Near.distinguished {w : Bank t X} {j}
    (near : S.Near w A j) (ex : S.Exact t.r A) (one : t.r X = 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ c : ℝ, 0 < c → c ≤ d → ∃ U, S.Distinguished t A U j c := by
  obtain ⟨d,dp,b⟩ := Peak.of_near near
  refine ⟨min d 1,lt_min dp zero_lt_one, fun c pos h => ?_⟩
  have p : S.Peak w A j c := ⟨ex,one,pos,h.trans (min_le_right ..)⟩
  exact p.distinguished (b _ (h.trans (min_le_left ..)) p)

theorem full_generic (W : RObj R C)
    (generic : ∃ b, ∀ j, t.r (S.hw W b j) = 0) :
    S.Exact t.r (Act.full σ W) := by
  obtain ⟨b,g⟩ := generic
  refine ⟨Act.valid_full .., t.fin _, fun j => ?_⟩
  rw [fExt, ← (t.fin _).ofReal, t.r.iso (S.cohFull W b j), g, ENNReal.ofReal_zero]

end Series

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
