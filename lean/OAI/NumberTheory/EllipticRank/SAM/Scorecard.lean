module
public import OAI.NumberTheory.EllipticRank.SAM.Cue
public import OAI.NumberTheory.RankCircuits.HX.Meet

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open Keys Flag
variable {c : Clock G} {I D A : NSA.Obj.{0}} {X Z : C.Obj}
variable {m k : ℕˢ} [G.Small (HFin m)] [G.Small (HFin k)]

variable {q : ℕˢ} [G.Small (HFin q)]

abbrev Setlist (q : ℕˢ) (I D : NSA.Obj.{0}) (m : ℕˢ) :=
  HFin q ⟶ᵢ Choir I D m

@[internal]
def stack (M : Setlist q I D m) : Choir I D (q*m) :=
  ★(fun k => M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

namespace Rig
variable (r : Rig I D c X Z)

open scoped Classical

/-- Residual cut after first n blocks. -/
def pool (U : (Stage X k).Sub) (n : ℕˢ) (M : Setlist q I D m) :=
  U ⊓ ⋀ₕ j, if hval j < n then (r.run k (M j)).ker else ⊤

@[legal] theorem legal_pool : Legal (r.pool (k:=k) (q:=q) (m:=m)) := by unfold pool; legal

variable (U : (Stage X k).Sub) (M : Setlist q I D m)

theorem pool_low (n) : r.pool U n M ≤ U := inf_le_left

theorem le_pool (W : (Stage X k).Sub) (n) :
    W ≤ r.pool U n M ↔ W ≤ U ∧ ∀ j, hval j < n → W ≤ (r.run k (M j)).ker := by
  rw [pool,le_inf_iff,Sub.le_meet_iff]
  refine and_congr_right' (forall_congr' fun j => ?_)
  split <;> simp [*]

theorem pool_zero : r.pool U 0 M = U := by
  apply le_antisymm (r.pool_low ..)
  rw [le_pool]
  exact ⟨le_rfl,fun j h => False.elim (by standardize with h; omega)⟩

theorem pool_stable (s : (r.u.pack k).Stable U) (n) :
    (r.u.pack k).Stable (r.pool U n M) := by
  intro a
  rw [le_pool]
  obtain ⟨w,g⟩ := (r.le_pool U M _ n).mp le_rfl
  exact ⟨(Hom.image_mono _ w).trans (s a), fun j h =>
    (Hom.image_mono _ (g j h)).trans ((r.run_lock _).ker a)⟩

theorem pool_congr {M N : Setlist q I D m} {n} (e : ∀ j, hval j < n → M j = N j) :
    r.pool U n M = r.pool U n N := by
  unfold pool; congr 2
  funext j; split
  · rw [e j ‹_›]
  · rfl

theorem pool_step (j) :
    r.pool U (hval j + 1) M = r.pool U (hval j) M ⊓ (r.run k (M j)).ker := by
  apply eq_of_forall_le_iff; intro W
  rw [le_pool, le_inf_iff, le_pool, and_assoc]
  simp [show ∀ i : HFin q, hval i < hval j + 1 ↔ hval i < hval j ∨ i = j by standardize; omega,
    or_imp,forall_and]

variable [G.Small (HFin (q*m))]

theorem to_pool : U ⊓ (r.run k (stack M)).ker ≤ r.pool U q M := by
  rw [le_pool]
  refine ⟨inf_le_left,fun j _ => inf_le_right.trans ?_⟩
  refine Sub.le_iff.mpr fun x h => ?_
  rw [Hom.mem_ker] at h ⊢
  ext t
  obtain ⟨v,e⟩ : ∃ v, stack M v = M j t := by
    standardize; exact ⟨finProdFinEquiv (j,t),by simp⟩
  have a := congrArg (fun y => El.eval y v) h
  simpa (disch := licit) [run,e] using a

theorem pool_income (i) :
    stock U i - stock (r.pool U q M) i ≤ ((r.run k (stack M)).image U).dim := by
  rw [stock,stock,sub_le_iff_le_add',
    ←(r.run k (stack M)).dim_inf_ker_add_image (left X i ⊓ U),inf_assoc]
  exact add_le_add (Sub.dim_mono (inf_le_inf le_rfl (r.to_pool ..)))
    (Sub.dim_mono (Hom.image_mono _ inf_le_right))

end Rig

variable [G.Small (HFin (q*m))]
variable [Testable A] [Nonempty A]

/-- Telescope heat inequalities via stock at index cooled for number
of remaining rows. Then `pool_income` and `band_bound` to get payout. -/
theorem tally {p : ℝˢ} (l : 0 ≤ p) (u : p ≤ 1) (qm : G.res q ≼ₐ[c.d] 1)
    (r : Rig I D c X Z) (R : A ⟶ᵢ Setlist q I D m)
    (T : A ⟶ᵢ Choir I D (q*m)) (eq : ∀ a, T a = stack (R a))
    (b : G.R)
    (step : ∀ U : (Stage X k).Sub, (r.u.pack k).Stable U →
      ∀ (j : HFin q) (i : Stop k),
      ravg (fun a => stock (r.pool U (hval j+1) (R a)) i -
        rexpect (cool p m i) (stock (r.pool U (hval j) (R a)))) ≤ₐ[c.d] b) :
    Cue r k T p (G.res q * b) := by
  intro U s i
  let v (n : ℕˢ) :=
    ravg fun a => rexpect (cool p ((q-n)*m) i) (stock (r.pool U n (R a)))
  have lv : Legal v := by unfold v; legal
  have cost (j : HFin q) : v (hval j+1) - v (hval j) ≤ₐ[c.d] b := by
    unfold v
    have e : (q-hval j)*m = (q-(hval j+1))*m + m := by
      standardize; rw [show q-j.val=q-(j.val+1)+1 by omega, add_mul,one_mul]
    let h t a := stock (r.pool U (hval j + 1) (R a)) t -
        rexpect (cool p m t) (stock (r.pool U (hval j) (R a)))
    have lh : Legal h := by unfold h; legal
    have g : rexpect (cool p ((q-(hval j+1))*m) i) (fun t => ravg (h t)) ≤ₐ[c.d] b := by
      focus_sum; intro; exact step U s j _
    unfold ravg rexpect at g; rw [reval_comm _ _ lh] at g
    apply AlmostLE.trans _ g
    focus_sum; intro a
    rw [e,cool_add _ _ _ _ _]
    focus_sum; intro; exact AlmostLE.of_le le_rfl

  have gain : v q - v 0 ≤ₐ[c.d] G.res q * b := by
    rw [←lv.sum_step]
    conv_rhs => rw [←hcard_hFin q, ←Scale.sum_const]
    have km : G.res (hcard (HFin q)) ≼ₐ[c.d] 1 := by rwa [hcard_hFin]
    focus_sum
    exact cost

  apply AlmostLE.trans _ gain
  apply AlmostLE.of_le
  have last : v q = ravg fun a => stock (r.pool U q (R a)) i := by
    unfold v
    focus_sum; intro; rw [show (q-q)*m=0 by standardize; simp,cool_zero _ _ _]
  have start : v 0 = rexpect (cool p (q*m) i) (stock U) := by
    unfold v; rw [show q-0=q by standardize; simp]
    simp [Rig.pool_zero]
  have x : stock U i - v q ≤ ravg (fun a => ((r.run k (T a)).image U).dim) := by
    rw [last]; focus_sum; intro
    rw [eq]; exact r.pool_income ..
  have y : rexpect (cool p (q*m) i) (fun j => (band X j i ⊓ U).dim) ≤ stock U i - v 0 := by
    rw [start]; focus_sum +ae; intro j h
    exact band_bound U (cool_support l u _ _ _ h)
  linarith only [x,y]

end OAI.NumberTheory.EllipticRank.SAM
