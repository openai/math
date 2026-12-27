module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Offset
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Concrete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.StdScale

/-!
# Rank polynomial for projective coefficient sections

The numerical formula we will need for motions, including twists
on a **forest** of nonnull seams. In particular the single negative
edge terms, required for the pin/edge slots, do not cost any separate
intersection estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GM

open P2
open scoped Classical

variable {I J : Type} (b : ℝ) (μ : Letter → ℝ)
variable (x : Wrd I) (D : TT I)

def mat : Matrix I I ℝ :=
  D.twist.rrMatrix + Matrix.diagonal fun i => x.margin μ i + Leg.charge (D.leg i)

def val [Fintype I] : ℝ :=
  Fintype.card x.ι * (mat μ x D).det / b ^ Fintype.card I

lemma val_eq [Fintype I] [DecidableEq I] :
    val b μ x D = Fintype.card x.ι * (mat μ x D).det / b ^ Fintype.card I := by
  unfold val
  congr!

lemma diag (i) :
    mat μ x D i i = D.twist.width i + x.margin μ i + Leg.charge (D.leg i) := by
  simp [mat, add_assoc]

lemma off {i j} (h : i ≠ j) :
    mat μ x D i j = √(rrEnergy (D.twist.seam i j)) := by
  simp [mat, h, Twist.rrMatrix_off _ h]

lemma val_null [Fintype I] (h : D.twist.seam.Null) : val b μ x D =
    Fintype.card x.ι *
      (∏ i, (D.twist.width i + x.margin μ i + Leg.charge (D.leg i))) / b ^ Fintype.card I := by
  rw [← Matrix.det_diagonal, val]
  congr 3
  ext i j
  obtain rfl | ne := eq_or_ne i j
  · simp [diag]
  · simp [off _ _ _ ne, ne, RREnergy.eq_zero.mpr (h i j)]

lemma val_scale [Fintype I] {c : ℝ} (hc : 0 < c) (D' : TT I)
    (hw : ∀ i, D'.twist.width i = c * D.twist.width i)
    (hs : D'.twist.seam = c • D.twist.seam)
    (hl : ∀ i, Leg.charge (D'.leg i) = c * Leg.charge (D.leg i)) :
    val b μ (x.shift (Real.log c)) D' = c ^ Fintype.card I * val b μ x D := by
  have : mat μ (x.shift (Real.log c)) D' = c • mat μ x D := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    obtain rfl | ne := eq_or_ne i j
    · simp [diag, hw, hl, WW.margin_shift, Real.exp_log hc, mul_add]
    · rw [off _ _ _ ne, off _ _ _ ne, hs]
      simp [Seam.rrEnergy_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
  rw [val, val, this, Matrix.det_smul]
  change (Fintype.card x.ι : ℝ) * _ / _ = _
  ring

open Function.Embedding

def sumTwist (r : Pole) (D : TT I) (E : TT J) : TT (I ⊕ J) :=
  (D.inflate r inl).boxplus r (E.inflate r inr)

variable (y : Wrd J) (E : TT J) (r : Pole)

@[simp] lemma seam_ll (i i' : I) :
    (sumTwist r D E).twist.seam (Sum.inl i) (Sum.inl i') = D.twist.seam i i' := by
  simp [sumTwist]

  exact SeamTuple.extend_apply ..

@[simp] lemma seam_rr (j j' : J) :
    (sumTwist r D E).twist.seam (Sum.inr j) (Sum.inr j') = E.twist.seam j j' := by
  simp [sumTwist]
  exact SeamTuple.extend_apply ..

@[simp] lemma seam_lr (i : I) (j : J) :
    (sumTwist r D E).twist.seam (Sum.inl i) (Sum.inr j) = 0 := by simp [sumTwist]

@[simp] lemma seam_rl (j : J) (i : I) :
    (sumTwist r D E).twist.seam (Sum.inr j) (Sum.inl i) = 0 := by simp [sumTwist]

@[simp] lemma leg_l (i : I) :
    (sumTwist r D E).leg (Sum.inl i) = D.leg i := by
  simp [sumTwist, Function.extend_apply']
  exact inl.injective.extend_apply ..

@[simp] lemma width_l [Finite I] [Finite J] (i : I) :
    (sumTwist r D E).twist.width (Sum.inl i) = D.twist.width i := by
  simp [sumTwist, Twist.boxplus]

  exact Twist.width_inflate ..

@[simp] lemma leg_r (j : J) :
    (sumTwist r D E).leg (Sum.inr j) = E.leg j := by
  simp [sumTwist, Function.extend_apply']
  exact inr.injective.extend_apply ..

@[simp] lemma width_r [Finite I] [Finite J] (j : J) :
    (sumTwist r D E).twist.width (Sum.inr j) = E.twist.width j := by
  simp [sumTwist, Twist.boxplus]
  exact Twist.width_inflate ..

def sumWord (x : Wrd I) (y : Wrd J) : Wrd (I ⊕ J) :=
  x.reaxis Sum.inl * y.reaxis Sum.inr

@[simp] lemma margin_l (i : I) :
    (sumWord x y).margin μ (Sum.inl i) = x.margin μ i := by
  rw [sumWord, WW.margin_mul, WW.margin_reaxis _ _ _ Sum.inl_injective,
    WW.margin_of_notMem μ (y.reaxis _) _ (by simp), add_zero]

@[simp] lemma margin_r (j : J) :
    (sumWord x y).margin μ (Sum.inr j) = y.margin μ j := by
  rw [sumWord, WW.margin_mul, WW.margin_reaxis _ _ _ Sum.inr_injective,
    WW.margin_of_notMem μ (x.reaxis _) _ (by simp), zero_add]

lemma mat_sum [Finite I] [Finite J] :
    mat μ (sumWord x y) (sumTwist r D E) =
      Matrix.fromBlocks (mat μ x D) 0 0 (mat μ y E) := by
  ext p q
  rcases p with i|j <;> rcases q with i'|j'
  · obtain rfl | ne := eq_or_ne i i'
    · simp [diag]
    · simp [off, ne]
  · simp [off]
  · simp [off]
  · obtain rfl | ne := eq_or_ne j j'
    · simp [diag]
    · simp [off, ne]

lemma val_sum [Fintype I] [Fintype J] :
    val b μ (sumWord x y) (sumTwist r D E) =
      val b μ x D * val b μ y E := by
  have : Fintype.card (sumWord x y).ι = Fintype.card x.ι * Fintype.card y.ι :=
    Fintype.card_prod ..
  rw [val_eq, mat_sum, Matrix.det_fromBlocks_zero₂₁, this, Fintype.card_sum,
    val, val, pow_add, Nat.cast_mul, div_mul_div_comm]
  ring

open SimpleGraph

private lemma nocycle {G : SimpleGraph I} {H : SimpleGraph J}
    (e : I ↪ J) (hg : G.IsAcyclic)
    (adj : ∀ i i', H.Adj (e i) (e i') ↔ G.Adj i i')
    (cl : ∀ i j, H.Adj (e i) j → ∃ i', e i' = j)
    (i : I) (p : H.Walk (e i) (e i)) : ¬p.IsCycle := by
  let f : G →g H := ⟨e, (adj _ _).mpr⟩
  have lift {u v} (w : H.Walk u v) {i k} (hu : u = f i) (hv : v = f k) :
      ∃ x : G.Walk i k, x.map f = w.copy hu hv := by
    induction w generalizing i k with
    | nil =>
      obtain rfl := e.injective (hu.symm.trans hv)
      subst_vars
      exact ⟨.nil, rfl⟩
    | cons h _ ih =>
      subst_vars
      obtain ⟨_,rfl⟩ := cl _ _ h
      obtain ⟨x,hx⟩ := ih rfl rfl
      refine ⟨.cons ((adj _ _).mp h) x, ?_⟩
      rw [Walk.map_cons, hx]
      rfl
  obtain ⟨x,hx⟩ := lift p rfl rfl
  change x.map f = p at hx
  rw [← hx]
  exact fun h => hg _ h.of_map

lemma acyclic_sum {D : TT I} {E : TT J}
    (hD : D.twist.graph.IsAcyclic) (hE : E.twist.graph.IsAcyclic) :
    (sumTwist r D E).twist.graph.IsAcyclic := by
  rintro (i|j)
  · exact nocycle inl hD (by simp) (by rintro _ (_|_) <;> simp) i
  · exact nocycle inr hE (by simp) (by rintro _ (_|_) <;> simp) j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GM
