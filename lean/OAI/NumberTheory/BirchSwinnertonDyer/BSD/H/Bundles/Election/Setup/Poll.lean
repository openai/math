module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Election.Ballot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.LimitScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete

/-!
# Ultralimit of ballots: cylinders and relaxed degrees
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

namespace Election

namespace Setup

variable (P : Setup) {X Y Z : P.R}

/-! ### Common ambient -/

instance : CountablyIncomplete P.u := by
  obtain ⟨ε,-,he,h⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  apply CountablyIncomplete.of_sets (fun n ↦ {v | v.t.err ≤ ε n})
  · intro n
    exact P.error.eventually (ge_mem_nhds (he n))
  · rw [Set.eq_empty_iff_forall_notMem]
    intro v hv
    exact v.t.err_pos.not_ge (ge_of_tendsto' h (Set.mem_iInter.mp hv))

def w (v : Ballot P) := v.t.w

abbrev U := Ultra.scaled (fun _ ↦ P.G) P.u P.w

theorem scaled : P.U.ScaledBy P.w :=
  Ultra.scaled_scaledBy (.of_forall fun v ↦ v.t.wnn)

theorem approaches : P.U.Approaches (fun v ↦ tensorLeft v.t.S) := by
  apply Ultra.scaled_approaches
  intro A
  apply tendsto_const_nhds.congr
  intro v
  change len A = P.w v * len (v.t.S ⊗ A)
  rw [len_tensor, Trial.len_S, w, Trial.w_mul]

/-- Common ambient. -/
abbrev I := P.U.UL

/-- Embedding of old category. -/
abbrev lift : P.G ⥤ P.I := P.U.into _ P.approaches.lands

theorem len_lift : P.lift.LenPres := P.approaches.lenPres

theorem lands : P.U.Lands (fun v ↦ v.t.M) :=
  fun X ↦ P.approaches.lands (P.F.obj X)

/-- Realize arrays in the ambient. Defeq `P.F ⋙ P.lift`. -/
abbrev J : P.R ⥤ P.I := P.U.into _ P.lands

theorem len_J (X : P.R) : len (P.J.obj X) = P.m X := P.len_lift _

abbrev LC (X : P.R) := Subobject (P.J.obj X)
abbrev Family (X : P.R) := ∀ v : Ballot P, v.t.Cut X

def cut (A : P.Family X) : P.LC X := P.U.cut (P.J.obj X) A

theorem onto : Function.Surjective (P.cut (X := X)) :=
  P.U.cut_surjective (P.J.obj X)

theorem tends (A : P.Family X) :
    Tendsto (fun v : Ballot P ↦ v.t.Q (A v)) P.u (𝓝 (size (P.cut A))) :=
  P.scaled.tendsto_size (P.J.obj X) A

theorem top_size (X : P.R) : size (⊤ : P.LC X) = P.m X := by
  rw [SharedCat.size_top, len_J]

def old (a : P.Cut X) : P.LC X := a.fmap P.lift

theorem old_size (a : P.Cut X) : size (P.old a) = size a := P.len_lift.size_fmap a

theorem old_cut (a : P.Cut X) : P.old a = P.cut (fun v ↦ v.t.old a) := by
  rw [old, Ultra.fmap_into]
  exact congrArg (P.cut (X := X)) (funext fun v ↦ (Subobject.top_tensor ..).symm)

theorem cut_inf (A B : P.Family X) :
    P.cut (fun v ↦ A v ⊓ B v) = P.cut A ⊓ P.cut B := P.U.cut_inf (P.J.obj X) A B

theorem cut_pull (f : X ⟶ Y) (B : P.Family Y) :
    P.cut (fun v ↦ (B v).pull (v.t.M.map f)) = (P.cut B).pull (P.J.map f) :=
  P.U.cut_pull (P.J.obj X) (P.J.obj Y) (fun v ↦ v.t.M.map f) B

/-! ### Cylinders -/

theorem cyl_ex :
    ∃ z, Cyl.IsUltra P.lands (fun v ↦ v.t.c) z ∧
      (∀ {X} (Y) (a : P.LC X), size (z.left Y a) = size a * P.m Y) :=
  Cyl.exists_ultra P.lands (fun v ↦ v.t.c) P.scaled P.m (fun v ↦ v.t.left)

def cyl : Cyl P.J := P.cyl_ex.choose

theorem cyl_size (Y : P.R) (a : P.LC X) :
    size (P.cyl.left Y a) = size a * P.m Y :=
  P.cyl_ex.choose_spec.2 Y a

theorem cut_left (Y : P.R) (A : P.Family X) :
    P.cut (fun v ↦ v.t.c.left Y (A v)) = P.cyl.left Y (P.cut A) :=
  (P.cyl_ex.choose_spec.1.left Y A).symm

theorem cut_right (X : P.R) (B : P.Family Y) :
    P.cut (fun v ↦ v.t.c.right X (B v)) = P.cyl.right X (P.cut B) :=
  (P.cyl_ex.choose_spec.1.right X B).symm

theorem left_old (Y : P.R) (a : P.Cut X) :
    P.cyl.left Y (P.old a) = P.old (P.c.left Y a) := by
  rw [P.old_cut, P.old_cut, ← P.cut_left]
  exact congrArg (P.cut (X := X ⊗ Y)) (funext fun v ↦ v.t.left_old Y a)

theorem right_old (X : P.R) (a : P.Cut Y) :
    P.cyl.right X (P.old a) = P.old (P.c.right X a) := by
  rw [P.old_cut, P.old_cut, ← P.cut_right]
  exact congrArg (P.cut (X := X ⊗ Y)) (funext fun v ↦ v.t.right_old X a)

theorem cut_rect (A : P.Family X) (B : P.Family Y) :
    P.cut (fun v ↦ v.t.c.rect (A v) (B v)) = P.cyl.rect (P.cut A) (P.cut B) := by
  simp only [Cyl.rect, P.cut_inf, P.cut_left, P.cut_right]

theorem rect_old (a : P.LC X) (b : P.Cut Y) :
    size (P.cyl.rect a (P.old b)) = size a * size b := by
  obtain ⟨A,rfl⟩ := P.onto a
  rw [P.old_cut, ← P.cut_rect]
  refine tendsto_nhds_unique (P.tends _) ?_
  refine ((P.tends A).mul_const _).congr ?_
  intro v
  rw [Trial.Q, Trial.Q, Trial.rect_old, mul_assoc]

/-! ### Relaxed degrees -/

theorem tight (x : P.Mark X) :
    SlopeTight P.u P.w (fun v ↦ v.t.d x) := by
  obtain ⟨r,-,h⟩ := Trial.bounds x
  refine ⟨-r, r, tendsto_const_nhds.congr fun v ↦ ?_, tendsto_const_nhds.congr fun v ↦ ?_⟩
  · rw [(h v.t).1, mul_zero]
  · rw [(h v.t).2, mul_zero]

theorem system_ex :
    ∃ s : Scheme P.D P.J, ∀ {X} (x : P.Mark X),
      Relaxed P.w (P.J.obj X) (fun v ↦ v.t.d x) (s.degree x) :=
  Scheme.exists_relaxed P.lands (fun v ↦ v.t.scheme) P.scaled (fun x ↦ (P.tight x).ui)

def system := P.system_ex.choose

abbrev δ (x : P.Mark X) : Degree (P.LC X) := P.system.degree x

theorem relaxed (x : P.Mark X) :
    Relaxed P.w (P.J.obj X) (fun v ↦ v.t.d x) (P.δ x) :=
  P.system_ex.choose_spec x

theorem δ_top (x : P.Mark X) : (P.δ x).val ⊤ = (P.d x).val ⊤ := by
  refine tendsto_nhds_unique (P.relaxed x).tendsto_top ?_
  refine tendsto_const_nhds.congr fun v ↦ ?_
  rw [Trial.top, w, Trial.w_mul]

theorem lower (x : P.Mark X) (A : P.Family X)
    {f : Ballot P → ℝ} {r : ℝ} (h : Tendsto f P.u (𝓝 r))
    (le : ∀ᶠ v : Ballot P in P.u, (v.t.d x).Rat (A v) ∧ f v ≤ v.t.w * (v.t.d x).val (A v)) :
    ↑r ≤ P.δ x (P.cut A) :=
  (P.relaxed x).le A h le

theorem recover (x : P.Mark X) {a} (ha : (P.δ x).Rat a) :
    ∃ A : P.Family X, P.cut A = a ∧
      (∀ᶠ v : Ballot P in P.u, (v.t.d x).Rat (A v)) ∧
      Tendsto (fun v : Ballot P ↦ v.t.w * (v.t.d x).val (A v)) P.u (𝓝 ((P.δ x).val a)) :=
  (P.relaxed x).recover ha

theorem neutral (X : P.R) (a) : P.δ (P.base X) a ≤ 0 := by
  by_cases h : P.δ (P.base X) a = ⊥
  · exact h.le.trans bot_le
  have hr : (P.δ (P.base X)).Rat a := h
  obtain ⟨A,rfl,rat,t⟩ := P.recover _ hr
  rw [← hr.coe]
  apply WithBot.coe_le_coe.mpr
  have e := P.error.mul (P.tends A)
  rw [zero_mul] at e
  refine le_of_tendsto_of_tendsto t e ?_
  filter_upwards [rat] with v hv
  rw [Trial.Q, mul_left_comm v.t.err]
  apply mul_le_mul_of_nonneg_left _ v.t.wnn
  exact ((Degree.support_iff.mp (v.t.base_support X)) (A v) hv).2

theorem δ_old (x : P.Mark X) (a : P.Cut X) :
    P.d x a ≤ P.δ x (P.old a) := by
  by_cases h : P.d x a = ⊥
  · exact h.le.trans bot_le
  have hr : (P.d x).Rat a := h
  rw [← hr.coe, P.old_cut]
  apply P.lower _ _ tendsto_const_nhds
  exact .of_forall fun v ↦ ⟨v.t.rat_old x hr, by rw [v.t.val_old x hr, Trial.w_mul]⟩

theorem old_rat {x : P.Mark X} {a} (ha : (P.d x).Rat a) :
    (P.δ x).Rat (P.old a) :=
  ne_bot_of_le_ne_bot ha (P.δ_old x a)

theorem δ_left (x : P.Mark X) (y : P.Mark Y) {a} (ha : (P.δ x).Rat a) :
    ↑((P.δ x).val a * P.m Y + size a * (P.δ y).val ⊤) ≤
      P.δ (P.mul x y) (P.cyl.left Y a) := by
  obtain ⟨A,rfl,rat,t⟩ := P.recover x ha
  rw [← P.cut_left, P.δ_top]
  apply P.lower _ _ ((t.mul_const _).add ((P.tends A).mul_const _))
  filter_upwards [rat] with v hv
  refine ⟨v.t.rat_left x y hv, ?_⟩
  rw [Trial.Q, v.t.val_left x y hv, mul_add, ← mul_assoc, ← mul_assoc]

theorem δ_right (x : P.Mark X) (y : P.Mark Y) {a} (ha : (P.δ y).Rat a) :
    ↑((P.δ y).val a * P.m X + size a * (P.δ x).val ⊤) ≤
      P.δ (P.mul x y) (P.cyl.right X a) := by
  obtain ⟨A,rfl,rat,t⟩ := P.recover y ha
  rw [← P.cut_right, P.δ_top]
  apply P.lower _ _ ((t.mul_const _).add ((P.tends A).mul_const _))
  filter_upwards [rat] with v hv
  refine ⟨v.t.rat_right x y hv, ?_⟩
  rw [Trial.Q, v.t.val_right x y hv, mul_add, ← mul_assoc, ← mul_assoc]

theorem variation (x y : P.Mark X) {a b} (ha : (P.d x).Rat a) (hb : (P.δ x).Rat b) :
    ∃ r : ℝ, ↑((P.δ x).val b - ((P.d x).val a - (P.d y).val a) - r * dist b (P.old a)) ≤
      P.δ y b := by
  obtain ⟨r,-,hr⟩ := Trial.variation x y
  have ha' := (P.ready.rat_iff x y a).mp ha
  obtain ⟨A,rfl,rat,t⟩ := P.recover x hb
  have d : Tendsto (fun v : Ballot P ↦ v.t.w * dist (A v) (v.t.old a)) P.u
      (𝓝 (dist (P.cut A) (P.old a))) := by
    rw [P.old_cut]
    exact P.scaled.tendsto_dist (P.J.obj X) A (fun v ↦ v.t.old a)
  refine ⟨r, P.lower _ _ ((t.sub_const _).sub (d.const_mul r)) ?_⟩
  filter_upwards [rat] with v hv
  refine ⟨((hr v.t).rat _).mp hv, ?_⟩
  have h := mul_le_mul_of_nonneg_left
    (le_of_abs_le ((hr v.t).dist hv (v.t.rat_old x ha))) v.t.wnn
  rw [v.t.val_old x ha, v.t.val_old y ha', ← mul_sub, mul_sub, Trial.w_mul] at h
  linarith only [h]

theorem δ_rat (x y : P.Mark X) {b} (hb : (P.δ x).Rat b) :
    (P.δ y).Rat b :=
  Degree.rat_of_le (P.variation x y (P.d x).rat_top hb).choose_spec

theorem δ_difference (x y : P.Mark X) {a} (ha : (P.d x).Rat a) :
    (P.δ x).val (P.old a) - (P.δ y).val (P.old a) = (P.d x).val a - (P.d y).val a := by
  have ha' := (P.ready.rat_iff x y a).mp ha
  have hx := P.old_rat ha
  have hy := P.old_rat ha'
  obtain ⟨_,h⟩ := P.variation x y ha hx
  obtain ⟨_,h'⟩ := P.variation y x ha' hy
  rw [← hy.coe, WithBot.coe_le_coe, dist_self] at h
  rw [← hx.coe, WithBot.coe_le_coe, dist_self] at h'
  linarith only [h,h']

end Setup
end Election
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
