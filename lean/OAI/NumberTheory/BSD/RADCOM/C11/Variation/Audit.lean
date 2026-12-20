module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Pipeline
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Variance
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Hessian
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Mean
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls

/-! Control of the Hessian error via an audit and raw variation. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open C11 C11.Quat.Display OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} [C.Tensor] [C.Length] [C.Complete] {W : C.Ob}
variable {β : Beta} {P : PairData β.val}
variable {I : Type} [Fintype I] [Nonempty I]


abbrev σ := Unit × Bool

def expand (x : QCol (I × Bool)) : QCol (I × σ) :=
  QMat.select (fun p : I × σ => (p.1,p.2.2)) * x

omit [Nonempty I] in
lemma expand_norm (x : QCol (I × Bool)) :
    ‖expand x‖^2 = ‖x‖^2 := by
  rw [← sum_norm_sq, ← sum_norm_sq x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← letter_norm_sq (separate x i)]
  congr 2
  ext1; simp [expand]

variable {M : Match Unit Unit}

lemma raw_audit (hp : P.Laws) (hm : M.Valid) (x y : QCol (I × Bool)) :
    P.diff I x.cov y.cov = P.raw M I (expand x).cov (expand y).cov := by
  classical
  have hw := hm.weight_total (I := I)
  rw [finsum_eq_sum_of_fintype, Fintype.sum_unique] at hw
  let l : I → Unit := default
  have hr : P.raw M I = QEuler.pull (M.proj l) (P.diff (I × Unit)) := by
    rw [PairData.raw, P.wordHess_eq_sum, P.wordMean_eq_sum _ hm, Fintype.sum_unique,
        Fintype.sum_unique, hw, one_smul, one_smul, PairData.wordSlope, ← QEuler.pull_corr]
    exact (map_sub (QEuler.pull _) _ _).symm
  let e : I × Unit ≃ I := Equiv.prodPUnit I
  have eq (x : QCol (I × Bool)) :
      QMat.select (e.prodCongr (Equiv.refl Bool)) * x = M.proj l * expand x := by
    ext1 p
    rcases p with ⟨⟨i,⟨⟩⟩, _|_⟩ <;> simp [Match.proj, Match.index_apply, expand, e]
  rw [hr, ← PairData.diff_reindex hp e, QEuler.pull_cov, QEuler.pull_cov, eq, eq]

variable {w : Quat W σ} {d : w.Display}

lemma strong (var : Variational.{1}) (hp : P.Laws)
    (hd : d.Good β P M) (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    (d.one I).Strong β (P.raw M I) := by
  have hs := P.raw_isSymm M hp I
  have h : (d.one I).Dual β ((Nat.card (W.word I).oneCol.I : ℝ) • P.raw M I) := hd.dual (W.word I).oneCol
  rw [show Nat.card (W.word I).oneCol.I = 1 by simp [Sheet.Ob.oneCol],
      Nat.cast_one, one_smul] at h
  exact (var (hd.base _) (hd.fit _) hs h).strong (hd.base _) (hd.fit _) hs

lemma stable (var : Variational.{1}) (hp : P.Laws) (hm : M.Valid) (hd : d.Good β P M)
    (i : I) (x y z : QCol (I × Bool))
    (hy : QMat.slot Bool i * y = 0)
    (hz : ∀ j, j ≠ i → QMat.slot Bool j * z = 0) :
    ∃ B : ℝ, ∀ t : ℝ, P.diff I (x + t • z).cov y.cov ≤ B := by
  classical
  have yi (b k) : y (i,b) k = 0 := by
    simpa [slot_mul] using congrArg (fun m : QCol Bool => m b k) hy
  cases subsingleton_or_nontrivial I with
  | inl h =>
    have y0 : y = 0 := by
      ext1 ⟨j,b⟩ k
      rw [Subsingleton.elim j i]
      exact yi _ _
    exact ⟨0, fun t => by simp [y0]⟩
  | inr h =>
    let J := {j // j ≠ i}
    let K := {j // ¬ j ≠ i}
    obtain ⟨j,hj⟩ := exists_ne i
    have : Nonempty J := ⟨⟨j,hj⟩⟩
    have : Nonempty K := ⟨⟨i,not_not.mpr rfl⟩⟩
    let e : J ⊕ K ≃ I := Equiv.sumCompl _
    obtain ⟨f,cyl⟩ := (hd.toBase.cyl hd.toFit e).1
    let s : J × σ → I × σ := fun p => (p.1,p.2)
    have inj : Function.Injective s := by
      intro p q h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (by exact (Prod.mk.inj h).2)
    let A := QMat.select s
    have eq : A.adj * (A * expand y) = expand y := by
      obtain ⟨t,ht⟩ := (Set.finite_range s).exists_finset_coe
      rw [← QMat.mul_assoc, QMat.adj_mul_select inj ht.symm]
      ext1 ⟨k,b⟩ u
      rw [QMat.diagId_mul_apply]
      split
      · rfl
      next h =>
        have hi : k = i := by
          by_contra hn
          apply h
          change _ ∈ (t : Set (I × σ))
          rw [ht]; exact ⟨(⟨k,hn⟩,b),rfl⟩
        simp [hi, expand, yi]
    have eqt (t : ℝ) : A * expand (x + t • z) = A * expand x := by
      ext1 ⟨k,b⟩ u
      have zi : z (k,b.2) u = 0 := by
        simpa [slot_mul] using congrArg (fun m : QCol Bool => m b.2 u) (hz k k.2)
      simp [A,s,expand,zi]
    refine ⟨((d.one J).h (A * expand x)).sigma * ((d.one J).h (A * expand y)).sigma, fun t => ?_⟩
    rw [raw_audit hp hm, ← eqt t]
    conv_lhs => rw [← eq]
    exact cyl.upper_lift (strong var hp hd J) (strong var hp hd I) (QMat.select_mul_adj inj) _ _

public theorem auditBound (var : Variational.{1}) : AuditBound := by
  intro C _ _ _ β P hp aud
  obtain ⟨M,W,w,d,hm,hd,ha⟩ := aud
  constructor
  · intro I _ _ x y
    classical
    cases nonempty_fintype I
    have hu (z) : (d.letterLaw z).ms ≤ P.err * ‖z‖^4 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, ← letter_norm_sq, ← pow_mul]
      exact ha _
    have hb (z : QCol (I × Bool)) :
        ((d.one I).h (expand z)).sigma ≤ √P.err * ‖z‖^2 := by
      have g := (hd.base _).good_h (hd.fit (W.word I).oneCol) (expand z)
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hp.err_nonneg, g.sigma_sq, ← g.slope_ms,
        ← expand_norm, ← pow_mul]
      exact hd.toBase.ms_bound hd.toFit hp.err_nonneg hu (expand z)
    rw [raw_audit hp hm]
    have h := strong var hp hd I
    refine (h.euler _ _).trans ((h.upper _ _).trans ?_)
    refine (mul_le_mul (hb _) (hb _) (Deg.sigma_nonneg _) (by positivity)).trans ?_
    apply le_of_eq
    conv_rhs => rw [← Real.sq_sqrt hp.err_nonneg]
    ring
  · intro I _ _ i
    cases nonempty_fintype I
    exact stable var hp hm hd i

end OAI.NumberTheory.BSD.RADCOM.Variation
