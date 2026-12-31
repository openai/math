module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Extract

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

/-- A literal isomorphism from per-slot data. -/
def mkIso (A B : Bundle s) (e : B.Slot ≃ A.Slot)
    (grade : ∀ j, (A.wire (e j)).grade = (B.wire j).grade)
    (time : ∀ j, A.time (e j) = B.time j)
    (wire : ∀ i j, (A.wire (e j)).basis i ≃ (B.wire j).basis i)
    (score : ∀ i j a, (B.scores j).val i (wire i j a) = (A.scores (e j)).val i a) :
    Iso A B := by
  let row i := (A.tuple i).trans ((Equiv.piCongrLeft' _ e.symm).trans
    ((Equiv.piCongrRight (wire i)).trans (B.tuple i).symm))
  have reads : ∀ i a j, B.tuple i (row i a) j = wire i j (A.tuple i a (e j)) := by
    intro i a j
    let v := fun j ↦ wire i j (A.tuple i a (e j))
    exact congrFun ((B.tuple i).apply_symm_apply v) j
  exact ⟨e, grade,time,wire,row,reads, by
    intro i a
    let := Fintype.ofFinite A.Slot
    let := Fintype.ofFinite B.Slot
    simp only [Bundle.score,reads,score,finsum_eq_sum_of_fintype]
    exact e.sum_comp (fun j ↦ (A.scores j).val i (A.tuple i a j))⟩

namespace Port

variable (r : Port)

def time (low : Bool) := if low then r.lo else r.hi

def score (d : Option ℕ) (low : Bool) := if low then r.inScore d else r.outScore d

lemma score_continuous (d : Option ℕ) (low : Bool) : Continuous (r.score d low) := by
  unfold score; split
  · exact inScore_continuous ..
  · exact outScore_continuous ..

end Port

namespace Frame

variable (f : Frame s)
variable (M : Osc p L) (d : Penalty) (n : Var → ℕ) (low : Bool)

/-- Endpoint bundle. With low=true and n=c.1, this is f.lhs M d c. -/
abbrev ports : Bundle s :=
  .split (fun o : M.dom ↦ f.space (n o))
    (fun o ↦ (M.port o).time low)
    (fun o ↦ f.scores _ _ ((M.port o).score_continuous (d o) low))

lemma ports_grade : (f.ports M d n low).grade = M.dom.card := by
  change (∑ᶠ _o : M.dom, 1) = _
  simp [finsum_eq_sum_of_fintype]

lemma ports_score (i : s.ι) (a : (f.ports M d n low).Row i) :
    (f.ports M d n low).score i a =
      ∑ o : M.dom, (M.port o).score (d o) low (f.pos i (a o)) :=
  finsum_eq_sum_of_fintype _

lemma lhs_grade (c : Caps) : (f.lhs M d c).grade = M.dom.card :=
  ports_grade f M d c.1 true

lemma rhs_grade (c : Caps) : (f.rhs M d c).grade = M.dom.card :=
  ports_grade f M d c.2 false


/-- Iso removing a permutation of variables. Parameters d,n configured
on renamed variables. -/
def renameIso (e : Equiv.Perm Var) :
    Iso (f.ports (M.rename e) d n low) (f.ports M (d ∘ e) (n ∘ e) low) :=
  mkIso _ _ (Equiv.subtypeEquiv e (by simp))
    (by intros; rfl)
    (by
      intro j
      change ((M.rename e).port (e j)).time _ = _
      rw [Osc.rename_port,Equiv.symm_apply_apply])
    (fun _ _ ↦ Equiv.refl _)
    (by
      intro i j a
      change (M.port j).score (d (e j)) low (f.pos _ a) =
        ((M.rename e).port (e j)).score (d (e j)) low (f.pos _ a)
      rw [Osc.rename_port,Equiv.symm_apply_apply])

lemma foot_rename (e : Equiv.Perm Var) (i : s.ι)
    (a : (f.ports (M.rename e) d n low).Row i) :
    f.foot (M.rename e).dom n i a =
      (f.foot M.dom (n ∘ e) i ((f.renameIso M d n low e).row i a)).mapDomain e := by
  ext o
  obtain ⟨o,rfl⟩ := e.surjective o
  rw [Finsupp.mapDomain_apply_of_injective e.injective,foot_apply,foot_apply]
  by_cases ho : o ∈ M.dom
  · rw [dite_eq_left (by simpa using ho),dite_eq_left ho]
    rfl
  · rw [dite_eq_right (by simpa using ho),dite_eq_right ho]

def emptyIso : Iso (f.ports (Osc.empty : Osc p L) d n low) .one :=
  mkIso _ _
    { toFun := Empty.elim
      invFun := fun j ↦ ((Finset.notMem_empty _) j.property).elim
      left_inv := fun j ↦ Empty.elim j
      right_inv := fun j ↦ ((Finset.notMem_empty _) j.property).elim }
    (fun j ↦ Empty.elim j) (fun j ↦ Empty.elim j)
    (fun _ j ↦ Empty.elim j) (fun _ j ↦ Empty.elim j)

/-- Singleton bundle iso removed. -/
def singleIso (o : Var) (r : Port) (Z : L → Poly p Var) :
    Iso (f.ports (Osc.single o r Z) d n low)
      (.leaf (f.space (n o)) (r.time low)
        (f.scores _ _ (r.score_continuous (d o) low))) :=
  mkIso _ _
    { toFun := fun _ ↦ ⟨o,by simp⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun j ↦ Subtype.ext (by simpa using (show o = j.val from
        (Finset.mem_singleton.mp j.property).symm)) }
    (fun _ ↦ rfl)
    (by
      intro j
      change ((Osc.single o r Z).port o).time _ = _
      rw [Osc.single_port])
    (fun _ _ ↦ Equiv.refl _)
    (by
      intro i j a
      change _ = ((Osc.single o r Z).port o).score _ _ _
      rw [Osc.single_port]
      rfl)

lemma foot_single (o : Var) (r : Port) (Z : L → Poly p Var) (i : s.ι)
    (a : (f.ports (Osc.single o r Z) d n low).Row i) :
    f.foot (Osc.single o r Z).dom n i a =
      Finsupp.single o ((f.singleIso d n low o r Z).row i a).val := by
  ext x
  rw [foot_apply]
  by_cases he : o = x
  · subst x
    rw [dite_eq_left (by simp), Finsupp.single_eq_same]
    rfl
  · simp [Ne.symm he]

variable (M' : Osc p L)

def unionEquiv {S T : Finset Var} (h : Disjoint S T) :
    (S ⊕ T) ≃ ↥(S ∪ T : Finset Var) :=
  (Equiv.Set.union (Finset.disjoint_coe.mpr h)).symm.trans
    (Equiv.subtypeEquiv (.refl _) (by simp))

def unionIso (h : Disjoint M.dom M'.dom) :
    Iso (f.ports (M.union M') d n low)
      (f.ports M d n low ⊗ᵦ f.ports M' d n low) := by
  have hl : M.Sub (M.union M') := Osc.sub_union_left
  have hr := (Osc.compat_of_disjoint h).sub_union_right
  refine mkIso _ _ (unionEquiv h) (by rintro (_|_) <;> rfl) ?_
    (fun _ ↦ Sum.rec (fun _ ↦ Equiv.refl _) (fun _ ↦ Equiv.refl _)) ?_
  · rintro (j|j)
    · change ((M.union M').port j).time _ = _
      rw [hl.port _ j.2]
      rfl
    · change ((M.union M').port j).time _ = _
      rw [hr.port _ j.2]
      rfl
  · rintro i (j|j) a
    · change _ = ((M.union M').port j).score _ _ _
      rw [hl.port _ j.2]
      rfl
    · change _ = ((M.union M').port j).score _ _ _
      rw [hr.port _ j.2]
      rfl

lemma foot_union (h : Disjoint M.dom M'.dom) (i : s.ι)
    (a : (f.ports (M.union M') d n low).Row i) :
    f.foot (M.union M').dom n i a =
      f.foot M.dom n i ((f.unionIso M d n low M' h).row i a).1 +
      f.foot M'.dom n i ((f.unionIso M d n low M' h).row i a).2 := by
  ext o
  rw [Finsupp.add_apply,foot_apply,foot_apply,foot_apply]
  by_cases hl : o ∈ M.dom
  · rw [dite_eq_left (by simp [hl]),dite_eq_left hl,dite_eq_right (Finset.disjoint_left.mp h hl),add_zero]
    rfl
  rw [dite_eq_right hl,zero_add]
  by_cases hr : o ∈ M'.dom
  · rw [dite_eq_left (by simp [hr]),dite_eq_left hr]
    rfl
  · simp [hl,hr]

variable (d' : Penalty) (n' : Var → ℕ)

/-- Row restriction from larger caps, allowing a score change. -/
def restrict (h : ∀ o ∈ M.dom, n o ≤ n' o) :
    Route (f.ports M d n low) (f.ports M d' n' low) :=
  let cast (i : s.ι) (o : M.dom) : Fin (n o * f.k i + 1) → Fin (n' o * f.k i + 1) :=
    Fin.castLE (Nat.succ_le_succ (Nat.mul_le_mul_right _ (h _ o.2)))
  ⟨.refl _,fun _ ↦ rfl,fun _ ↦ rfl,cast,fun i a o ↦ cast i o (a o),fun _ _ _ ↦ rfl⟩

lemma foot_restrict (h : ∀ o ∈ M.dom, n o ≤ n' o) (i : s.ι)
    (a : (f.ports M d n low).Row i) :
    f.foot M.dom n' i ((f.restrict M d n low d' n' h).row i a) =
      f.foot M.dom n i a := by
  ext
  rw [foot_apply,foot_apply]
  split <;> rfl

lemma score_restrict (h : ∀ o ∈ M.dom, n o ≤ n' o) (i : s.ι)
    (a : (f.ports M d n low).Row i)
    (hs : ∀ o ∈ M.dom, ∀ x ∈ Set.Icc (0:ℝ) (n o),
      (M.port o).powerScore (d o) x ≤ (M.port o).powerScore (d' o) x) :
    (f.ports M d n low).score i a ≤
      (f.ports M d' n' low).score i ((f.restrict M d n low d' n' h).row i a) := by
  rw [ports_score,ports_score]
  apply Finset.sum_le_sum
  intro o _
  have hpow := hs o o.2 _ (f.pos_mem _ _ (a o))
  unfold Port.score Port.inScore Port.outScore
  split_ifs <;> first | exact hpow | exact le_rfl

end Frame

namespace Port

variable {r : Port}

lemma powerScore_none (x : ℝ) : r.powerScore none x = r.bPower * x := rfl

lemma powerScore_eq {n : ℕ} {x : ℝ} (hx : x ≤ n) :
    r.powerScore (some n) x = r.powerScore none x := by
  simp [powerScore,hx]

lemma Good.powerScore_le (h : r.Good) (d : Option ℕ) (x : ℝ) :
    r.powerScore d x ≤ r.powerScore none x := by
  cases d with
  | none => exact le_rfl
  | some n =>
    change r.bPower * min x n + r.base * (x - min x n) ≤ r.bPower * x
    have hh := mul_le_mul_of_nonneg_right
      (show r.base ≤ r.bPower by linarith [h.power])
      (sub_nonneg.mpr (min_le_left x (n : ℝ)))
    linarith

end Port

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
