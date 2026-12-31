module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Scene

/-! Local derivations and their cost bound by wiring. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

variable {ι Ω A R I J K : Type} [Ring A]

variable [Algebra ℚ A]

namespace Market
variable (w : Market ι A Ω)
  {S T : Scene ι A R} {f g : Signal A R} {t : Entry ι A R}

structure Coupon (S : Scene ι A R) (z : Ω) where
  u : Signal A R
  b : Bag ι A R
  q : ℚ
  r : A
  mem : InScene S b
  reads : Reads b u
  loc : ∀ a ∈ b, w.loc a.2.1 = z
  right : z ≠ w.loc (.mark 0) → r = 1

variable {w} {z : Ω}

def Coupon.out (c : w.Coupon S z) := c.q • (c.u * AddMonoidAlgebra.single 0 c.r)

variable (w)

/-- Derivation to the given credit. -/
def Can (S : Scene ι A R) (z : Ω) (f : Signal A R) (d : ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (c : J → w.Coupon S z),
    (∀ j, d ≤ w.total (c j).b) ∧ f = ∑ j, (c j).out

def Derive (S : Scene ι A R) (t : Entry ι A R) (δ : ℝ := 0) :=
  ∀ n : ℕ, w.Can S (w.loc t.2.1) (t.1 ^ n) (n * w.weight t.2 - δ)

variable {w}

theorem coupon_frame (c : J → w.Coupon S z) :
    w.Frame S (.single z (fun j => w.total (c j).b)) (fun j => (c j).u) (fun j => (c j).b) := by
  refine ⟨fun _ => Coupon.mem _,fun _ => Coupon.reads _,fun _ => rfl,?_⟩
  intro i j a e
  rcases eq_or_ne (w.loc a.2.1) z with h|h
  · rw [(Format.single_eqAt ..).mp e h]
  have hh (k) : a ∉ (c k).b := fun ha => h ((c k).loc _ ha)
  rw [Multiset.count_eq_zero.mpr (hh _), Multiset.count_eq_zero.mpr (hh _)]

theorem Derive.price {δ} (h : w.Derive S t δ) (fin : S.Finite) (legal : Legal (insert t S)) :
    w.P (insert t S) ≤ w.P S + δ := by
  obtain ⟨I,F,u,chart⟩ := w.chart fin
  rw [(chart.insert t).eq legal]
  obtain ⟨bs,hb,-⟩ := chart
  choose J inst c bound expr using h
  let C (a : Sigma J) := c a.1 a.2
  refine le_trans ?_ (add_le_add (hb.prod (coupon_frame C)).lower le_rfl)
  apply w.rates.wire (R := Sigma J)
  let tag (n : ℕ) : J n ↪ Sigma J := ⟨Sigma.mk n, sigma_mk_injective⟩
  refine {
    site := w.loc t.2.1
    menu j := Finset.univ.map (tag j.1.2)
    pick j a := ((j.1.1,a),j.2)
    coeff a := (C a).q
    left _ := 1
    right a := (C a).r
    left_one _ _ := rfl
    right_one e _ := Coupon.right _ e
    local_menu j k eq := by rw [(Format.single_eqAt ..).mp eq.1.2 rfl]
    local_pick _ _ _ _ _ _ _ eq same := ⟨⟨eq.1.1,(Format.single_eqAt ..).mpr same⟩,eq.2⟩
    fee j a ha := ?_
    signal j := ?_
  }
  · obtain ⟨k,-,rfl⟩ := Finset.mem_map.mp ha
    change F.s j.1.1 + (j.1.2 * w.weight t.2) + w.row.s j.2 ≤
      F.s j.1.1 + w.total (c j.1.2 k).b + w.row.s j.2 + δ
    linarith [bound j.1.2 k]
  · dsimp only
    rw [expr, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Coupon.out, mul_smul_comm, ← mul_assoc, AddMonoidAlgebra.coeff_smul_apply,
      AddMonoidAlgebra.coeff_mul_single_zero, one_mul]
    rfl

theorem Derive.free (h : w.Derive S t) (fin : S.Finite) (legal : Legal (insert t S)) :
    w.P (insert t S) ≤ w.P S := by simpa using h.price fin legal

namespace Can

variable {d : ℝ}

theorem weaken (h : w.Can S z f d) {e} (he : e ≤ d) : w.Can S z f e := by
  obtain ⟨_,_,_,k,rfl⟩ := h
  exact ⟨_,‹_›,_,fun j => he.trans (k j),rfl⟩

theorem zero : w.Can S z 0 d :=
  ⟨Empty, inferInstance, Empty.elim, nofun, by simp⟩

theorem one : w.Can S z 1 0 := by
  let c : w.Coupon S z := ⟨1, 0, 1, 1, .zero, .one, by simp, fun _ => rfl⟩
  refine ⟨Unit, inferInstance, fun _ => c, fun _ => w.total_zero.ge, ?_⟩
  simp [Coupon.out,c,AddMonoidAlgebra.one_def]

theorem add (h : w.Can S z f d) (k : w.Can S z g d) : w.Can S z (f + g) d := by
  obtain ⟨I,_,c,hc,rfl⟩ := h
  obtain ⟨J,_,b,hb,rfl⟩ := k
  exact ⟨I ⊕ J, inferInstance, Sum.elim c b, fun | .inl i => hc i | .inr j => hb j,
    by rw [Fintype.sum_sum_type]; rfl⟩

theorem sum (s : Finset I) {u : I → Signal A R} (h : ∀ i, w.Can S z (u i) d) :
    w.Can S z (∑ i ∈ s, u i) d := by
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert _ _ ha ih => rw [Finset.sum_insert ha]; exact (h _).add ih

theorem smul (h : w.Can S z f d) (q : ℚ) : w.Can S z (q • f) d := by
  obtain ⟨I,_,c,hc,rfl⟩ := h
  refine ⟨I, ‹_›, fun i => { c i with q := q * (c i).q }, hc, ?_⟩
  simp [Finset.smul_sum,Coupon.out,mul_smul]

theorem right (h : w.Can S (w.loc (.mark 0)) f d) (r : A) :
    w.Can S (w.loc (.mark 0)) (f * AddMonoidAlgebra.single 0 r) d := by
  obtain ⟨I,_,c,hc,rfl⟩ := h
  refine ⟨I, ‹_›, fun i => { c i with r := (c i).r * r, right := fun h => (h rfl).elim }, hc, ?_⟩
  simp [Finset.sum_mul,Coupon.out,mul_assoc,AddMonoidAlgebra.single_mul_single]

theorem left {o : Offer ι} (h : w.Can S (w.loc o.1) g d) (k : (f,o) ∈ S) :
    w.Can S (w.loc o.1) (f * g) (w.weight o + d) := by
  obtain ⟨I,_,c,hc,rfl⟩ := h
  let a : Bag ι A R := .replicate 1 (f,o)
  have ra : Reads a f := by simpa only [pow_one] using Reads.pow (f,o) 1
  let C (i) : w.Coupon S (w.loc o.1) := { c i with
    u := f * (c i).u
    b := a + (c i).b
    mem := (InScene.replicate k 1).add (c i).mem
    reads := ra.prod (c i).reads
    loc t ht := by
      rcases Multiset.mem_add.mp ht with h|h
      · rw [(Multiset.mem_replicate.mp h).2]
      · exact (c i).loc _ h
  }
  refine ⟨I, ‹_›, C, ?_, ?_⟩
  · have ha : w.total a = w.weight o := by rw [total_rep]; simp
    intro i
    change _ ≤ w.total (a + _)
    rw [total_add,ha]
    exact add_le_add le_rfl (hc i)
  · simp [Finset.mul_sum,C,Coupon.out,mul_assoc]

end Can

end Market
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
