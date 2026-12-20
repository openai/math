module
public import OAI.Algebra.Order.MultiplicationBounds
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Rate
import OAI.NumberTheory.RankCircuits.Place.Weak

/-!
# p-integral frame algebra
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open OAI.NumberTheory.RankCircuits Tape First Set

variable {K : NF} {r : Nat.Primes}

/-- Intersection of all r-valuation rings on K. -/
def semi (K : NF) (r : Nat.Primes) : Subring KB where
  carrier := {x | x ∈ K ∧ ∀ v : Abs (some r), v.abs x ≤ 1}
  zero_mem' := ⟨zero_mem _, by simp⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' hx hy :=
    ⟨add_mem hx.1 hy.1, fun v => (v.nonarch ..).trans (max_le (hx.2 v) (hy.2 v))⟩
  mul_mem' hx hy :=
    ⟨mul_mem hx.1 hy.1, fun v => by
      rw [map_mul]; exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (hx.2 v) (v.abs.nonneg _) (hy.2 v)⟩
  neg_mem' hx :=
    ⟨neg_mem hx.1, fun v => by rw [AbsoluteValue.map_neg]; exact hx.2 v⟩

lemma semi_mem {x} (hx : x ∈ K) (hi : IsIntegral ℤ x) : x ∈ semi K r := by
  refine ⟨hx, fun v => ?_⟩
  obtain ⟨σ,hσ⟩ := v.isEmb
  rw [hσ]
  exact finEmb_norm_le_one σ ⟨_,hi⟩

namespace semi

variable {m n : Type*} [DecidableEq m] [Fintype m]

lemma inv {A : Matrix m m KB} (h : ∀ i j, A i j ∈ semi K r)
    (d : ∀ v : Abs (some r), v.abs A.det = 1) (i j) : A⁻¹ i j ∈ semi K r := by
  have det {X : Matrix m m KB} (hX : ∀ i j, X i j ∈ semi K r) : X.det ∈ semi K r := by
    rw [Matrix.det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem ..) (prod_mem fun _ _ => hX ..)
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  refine mul_mem ⟨inv_mem (det h).1, fun v => by simp [d]⟩ (det fun x y => ?_)
  rw [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _
  · exact h ..

private lemma focus (v : Sector K (some r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ K, v.lift.abs (y-1) ≤ ε ∧
      ∀ u : Sector K (some r), u ≠ v → u.lift.abs y ≤ ε := by
  obtain ⟨σ,rfl⟩ := Emb.av_surjective v
  obtain ⟨y,h,h'⟩ := weak_single (p := r) σ 1 (by simp) (fun _ => ε) (fun _ => hε)
  refine ⟨↑(y : K), (y : K).property, ?_, fun u => ?_⟩
  · have hy := (h σ rfl).le
    rw [← map_sub] at hy
    exact ((σ.av.abs_lift ((y : K)-1)).trans_le hy)
  · obtain ⟨τ,rfl⟩ := Emb.av_surjective u
    intro hne
    rw [AV.abs_lift]
    exact (h' τ fun e => hne (AV.abs_injective e)).le

/-- Semilocal splitting from individual local splittings. -/
lemma rightInverse [Fintype n] {A : Matrix m n KB}
    (H : ∀ v : Abs (some r), ∃ B : Matrix n m KB, (∀ i j, B i j ∈ K) ∧
      (∀ i j, v.abs (B i j) ≤ 1) ∧ A * B = 1) :
    ∃ B : Matrix n m KB, A * B = 1 ∧ ∀ i j, B i j ∈ semi K r := by
  classical
  suffices aux : ∀ s : Finset (Sector K (some r)), ∃ B : Matrix n m KB, A * B = 1 ∧
      (∀ i j, B i j ∈ K) ∧ (∀ v ∈ s, ∀ i j, v.lift.abs (B i j) ≤ 1) by
    obtain ⟨B,e,k,p⟩ := aux Finset.univ
    refine ⟨B,e,fun i j => ⟨k i j, fun v => ?_⟩⟩
    rw [← AV.restr_eq_iff.mp (AV.restr_lift (v.restr K)) _ (k i j)]
    exact p _ (Finset.mem_univ _) i j
  intro s
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨B,k,_,e⟩ := H Classical.ofNonempty
      exact ⟨B,e,k,by simp⟩
  | @insert v s hv ih =>
      obtain ⟨B,eb,kb,pb⟩ := ih
      obtain ⟨C,kc,pc,ec⟩ := H v.lift
      obtain ⟨d,hd⟩ := (finite_range (fun z : Sector K (some r) × n × m =>
        z.1.lift.abs ((C-B) z.2.1 z.2.2))).bddAbove
      have d0 : 0 < max d 1 := by positivity
      have small (u : Sector K (some r)) {x} (hx : u.lift.abs x ≤ (max d 1)⁻¹) (i j) :
          u.lift.abs (x * (C-B) i j) ≤ 1 := by
        rw [map_mul]
        exact (mul_le_mul hx ((hd ⟨(u,i,j),rfl⟩).trans (le_max_left _ 1))
          (u.lift.abs.nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ d0.ne')
      obtain ⟨y,ky,hy,hy'⟩ := focus v (inv_pos.mpr d0)
      refine ⟨B + y • (C-B), ?_, fun i j =>
        add_mem (kb i j) (mul_mem ky (sub_mem (kc i j) (kb i j))), ?_⟩
      · rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,eb,ec]
        simp
      intro u hu i j
      rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      rcases Finset.mem_insert.mp hu with rfl|hu
      · rw [show B i j + y * (C-B) i j = C i j + (y-1) * (C-B) i j by rw [Matrix.sub_apply]; ring]
        exact (u.lift.nonarch ..).trans (max_le (pc ..) (small u hy ..))
      · exact (u.lift.nonarch ..).trans
          (max_le (pb u hu ..) (small u (hy' u (ne_of_mem_of_not_mem hu hv)) ..))

end semi

lemma integralAt {M : WeightPlan} {d e : Dim M} {A : IMat d e}
    (h : ∀ᶠ k in limFilter, ∀ x y, A k x y ∈ semi K r) :
    A.IntegralAt K r :=
  ⟨h.mono fun _ hk x y => (hk x y).1, h.mono fun _ hk v x y =>
    (hk x y).2 (Emb.av (r := some r) v)⟩

variable {E : Curve} {ι : Type} [Fintype ι]

lemma Slot.prod_mem {s : Slot ι} (R : Subring KB) {A : s.Ops KB}
    (h : ∀ i x y, A i x y ∈ R) (x y) : s.prod A x y ∈ R := by
  rw [prod_apply]
  split
  · exact R.prod_mem fun _ _ => h ..
  · exact zero_mem _

namespace Page

lemma jets_semi (K : NF) (r : Nat.Primes) (P : E.Point KB) (m i j) :
    jets K P m (some r) i j ∈ semi K r :=
  semi_mem (E.jetRows_field ..) (E.jetRows_integral ..)

variable {T : First} [DecidableEq ι] (p : Page T E ι)

/-- Inverse basis matrix. -/
def unframe (q : Option Nat.Primes) (I : Finset ι) (P : ι → E.Point KB) : IMat p.dim p.dim :=
  fun k => (p.frame q I P k)⁻¹

lemma unframe_mul (q I P) :
    (p.unframe q I P).mul (p.frame q I P) = IMat.one _ := by
  funext k
  rw [IMat.mul, unframe, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (p.frame_unit ..))]
  unfold IMat.one
  congr
  exact Subsingleton.elim ..

lemma frame_semi (r I P k x y) :
    p.frame (some r) I P k x y ∈ semi T.K r := by
  apply Slot.prod_mem
  intro i a b
  rw [ops]; split
  · exact jets_semi ..
  · rw [Matrix.one_apply]; split
    · exact one_mem _
    · exact zero_mem _

lemma frame_int (r I P) : (p.frame (some r) I P).IntegralAt T.K r :=
  integralAt (.of_forall (p.frame_semi r I P))

lemma slice_int (r I P S) : (p.slice (some r) I P S).IntegralAt T.K r := by
  refine integralAt (.of_forall fun k x y => ?_)
  rw [slice, mask_apply]
  split
  · exact p.frame_semi ..
  · exact zero_mem _

lemma unframe_int (hg : E.Good r) (I P) : (p.unframe (some r) I P).IntegralAt T.K r := by
  refine integralAt (.of_forall fun k x y => ?_)
  rw [unframe, frame, Slot.inv_prod _ (p.ops_unit _ _ _ _)]
  apply Slot.prod_mem
  intro i a b
  rw [ops]; split
  · exact semi.inv (jets_semi _ _ _ _) (E.jetRows_det_abs _ _ _ _ hg (by simp)) a b
  · rw [inv_one,Matrix.one_apply]; split
    · exact one_mem _
    · exact zero_mem _

end Page

end OAI.NumberTheory.BSD.RADCOM.Jet
