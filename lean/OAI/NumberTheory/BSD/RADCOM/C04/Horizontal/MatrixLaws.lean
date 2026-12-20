module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Kit
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.MatOps
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Kunneth
import OAI.NumberTheory.BSD.RADCOM.LitMult.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Move
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Global
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic

/-!
# Matrix calculus: coherence of frame joins and valid operators
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HFrame

open Filter Budget Mold AG
open scoped Pointwise

variable (E : Curve) {A B C : HMat ℕ} {s t u : Finset ℕ} {D : ℕ}

/-! ## Entry calculation

Retain join target as explicit argument; otherwise dependent mold
indices differ across two sides of matrix identities.
-/

private theorem join_vec {C : HMat ℕ}
    (x : (sh E A).ix D → KB) (y : (sh E B).ix D → KB) :
    (join E A B C D).mulVec (fun i => x i.1 * y i.2) =
      (fr E C D).coord ((fr E A D).synth x * (fr E B D).synth y) := by
  funext k
  change (∑ i : (sh E A).ix D × (sh E B).ix D,
    (fr E C D).coord ((fr E A D).sec i.1 * (fr E B D).sec i.2) k * (x i.1 * y i.2)) = _
  simp only [Fintype.sum_prod_type, Frame.synth_apply, Finset.sum_mul]
  simp only [Finset.mul_sum,
    smul_mul_smul_comm, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem eval
    (fa : (fr E A D).For (E.dLine D A))
    (fb : (fr E B D).For (E.dLine D B))
    {x y} (hx : x ∈ (E.dLine D A).sects) (hy : y ∈ (E.dLine D B).sects) (k) :
    (join E A B C D).mulVec (fun i =>
      (fr E A D).coord x i.1 * (fr E B D).coord y i.2) k =
    (fr E C D).coord (x * y) k := by
  rw [join_vec, fa.synth_coord hx, fb.synth_coord hy]

private theorem sec_mul
    (fa : (fr E A D).For (E.dLine D A))
    (fb : (fr E B D).For (E.dLine D B))
    (h : E.dLine D (A+B) = E.dLine D A + E.dLine D B) (i j) :
    (fr E A D).sec i * (fr E B D).sec j ∈ (E.dLine D (A+B)).sects :=
  h ▸ Line.mul_mem (fa.sec_mem i) (fb.sec_mem j)

lemma emp : HMat.PD 0 ∅ := HMat.pd_empty.mpr rfl

private lemma emp_sec : 1 ∈ (E.dLine D 0).sects := by
  rw [E.dLine_zero]
  exact Line.one_mem

variable [FrameAPI] [Kit]

/-! ## Global admissibility -/

lemma global_join_eq (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t) (hc : C = A+B) :
    (join E A B C).Global ⊤ := by
  subst C
  refine ⟨⟨(good E ha).mul (good E hb), good E (ha.add_union hb), ?_,
    (Kit.join E ha hb).based, ?_, ?_⟩, _, (Kit.join E ha hb).pays⟩
  · rw [grade_mul, grade E ha, grade E hb, grade E (ha.add_union hb),
      Finset.card_union_of_disjoint h]
  · filter_upwards [frame_for E ha, frame_for E hb, frame_for E (ha.add_union hb),
      E.eventually_dLine_add (A := A) hb.allowed] with D fa fb fc e
    rw [proj]
    ext k ij
    exact congrFun (fc.proj_mulVec_coord (sec_mul E fa fb e ij.1 ij.2)) k
  · filter_upwards [frame_for E ha, frame_for E hb] with D fa fb
    rw [id_mul, Mat.ten_apply, proj, proj]
    ext k ij
    exact eval E fa fb (fa.sec_mem ij.1) (fb.sec_mem ij.2) k

lemma global_join (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t) :
    (join E A B (A+B)).Global ⊤ :=
  global_join_eq E ha hb h rfl

lemma global_unit : (unit E).Global ⊤ := by
  refine ⟨⟨good_one, good E emp, (grade E emp).symm, (Kit.unit E).based, ?_, ?_⟩,
    _, (Kit.unit E).pays⟩
  · filter_upwards [frame_for E emp] with D f
    rw [proj]
    ext i j
    exact congrFun (f.proj_mulVec_coord (emp_sec E)) i
  · simp [id_one]

/-! ## Range -/

section
omit [Kit]

lemma range_join [Curve.WidthRank] (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t) :
    ∀ᶠ D in divFilter,
      LinearMap.range ((sh E (A+B)).id D).mulVecLin ≤
      LinearMap.range (join E A B (A+B) D).mulVecLin := by
  filter_upwards [frame_for E ha, frame_for E hb, frame_for E (ha.add_union hb),
    E.eventually_dLine_add (A := A) hb.allowed] with D fa fb fc e
  have sp : (E.dLine D (A+B)).sects.restrictScalars KB =
      (E.dLine D A).sects.restrictScalars KB * (E.dLine D B).sects.restrictScalars KB := by
    rw [e]
    refine E.sects_mul_width kbI color ?_ ?_ h
    · rw [← Nat.cast_smul_eq_nsmul ℝ]; exact ha.on.smul _
    · rw [← Nat.cast_smul_eq_nsmul ℝ]; exact hb.on.smul _
  have le : (E.dLine D (A+B)).sects.restrictScalars KB ≤
      (LinearMap.range (join E A B (A+B) D).mulVecLin).comap (fr E (A+B) D).coord := by
    rw [sp]
    apply Submodule.mul_le.mpr
    intro x hx y hy
    exact ⟨_, funext (eval E fa fb hx hy)⟩
  rintro _ ⟨v, rfl⟩
  rw [proj, Matrix.mulVecLin_apply, Frame.proj_mulVec]
  exact le (fc.synth_mem v)

omit [FrameAPI] in
lemma range_unit :
    ∀ᶠ D in divFilter,
      LinearMap.range ((sh E 0).id D).mulVecLin ≤
      LinearMap.range (unit E D).mulVecLin := by
  filter_upwards with D
  rw [proj]
  have h : reg E 0 = .ofFrames 0 (fun _ => ⟨1, .one E.world⟩) := by
    rw [reg_eq E emp, funext (E.frame_zero)]
    rfl
  unfold unit fr sh
  rw [h]
  change LinearMap.range (Frame.one E.world).proj.mulVecLin ≤
    LinearMap.range (Matrix.of (fun (_ : Fin 1) (_ : Unit) => (1 : KB))).mulVecLin
  intro v _
  exact ⟨fun _ => v 0, by ext i; simp [Matrix.mulVec, dotProduct, Subsingleton.elim i 0]⟩

/-! ## Coherence -/

lemma join_unit (ha : A.PD s) :
    join E 0 A A ⊚ₘ (unit E).ten (sh E A).id ≈ₘ (sh E A).lunit := by
  filter_upwards [frame_for E ha, frame_for E emp] with D fa f
  ext k ij
  rw [← Move.lunit_mat, Move.mat_tgt, Mat.comp_apply, Mat.ten_apply, proj]
  exact (eval E f fa (emp_sec E) (fa.sec_mem ij.2) k).trans (by rw [one_mul]; rfl)

end

lemma join_swap (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t) :
    join E B A (A+B) ⊚ₘ (sh E A).swap (sh E B) ≈ₘ join E A B (A+B) := by
  filter_upwards [(Move.swap _ _).comp_mat
    (global_join_eq E hb ha h.symm (add_comm ..)).toGood] with D hd
  ext k ij
  refine (hd k ij).trans ?_
  exact congrArg (fun s => (fr E (A+B) D).coord s k)
    (mul_comm ((fr E B D).sec ij.2) ((fr E A D).sec ij.1))

lemma join_assoc (ha : A.PD s) (hb : B.PD t) (hc : C.PD u)
    (hst : Disjoint s t) (hsu : Disjoint s u) (htu : Disjoint t u) :
    join E (A+B) C (A+B+C) ⊚ₘ (join E A B (A+B)).ten (sh E C).id ≈ₘ
    (join E A (B+C) (A+B+C) ⊚ₘ (sh E A).id.ten (join E B C (B+C))) ⊚ₘ
      (sh E A).assoc (sh E B) (sh E C) := by
  have hj := global_join_eq E ha (hb.add_union hc)
    (Finset.disjoint_union_right.mpr ⟨hst, hsu⟩) (add_assoc ..)
  have hg := hj.toGood.comp
    ((Mat.good_id (good E ha)).ten (global_join E hb hc htu).toGood)
  filter_upwards [(Move.assoc _ _ _).comp_mat hg,
    frame_for E ha, frame_for E hb, frame_for E hc,
    frame_for E (ha.add_union hb), frame_for E (hb.add_union hc),
    E.eventually_dLine_add (A := A) hb.allowed, E.eventually_dLine_add (A := B) hc.allowed]
    with D h fa fb fc fab fbc e₁ e₂
  ext k ij
  apply Eq.trans _ (h k ij).symm
  rw [Mat.comp_apply, Mat.comp_apply, Mat.ten_apply, Mat.ten_apply, proj, proj]
  refine (eval E fab fc (sec_mul E fa fb e₁ ij.1.1 ij.1.2) (fc.sec_mem ij.2) k).trans ?_
  rw [mul_assoc]
  exact (eval E fa fbc (fa.sec_mem ij.1.1) (sec_mul E fb fc e₂ ij.1.2 ij.2) k).symm

/-! ## Tensor squares -/

omit [Kit] in
lemma mat_join {s' t' : Finset ℕ} {A' B' : HMat ℕ} {f g k : Op E}
    (ha : A.PD s) (hb : B.PD t) (ha' : A'.PD s') (hb' : B'.PD t')
    (hf : Runs E A A' f) (hg : Runs E B B' g)
    (h : ∀ᶠ D in divFilter, ∀ x ∈ (E.dLine D A).sects, ∀ y ∈ (E.dLine D B).sects,
      k D (x * y) = f D x * g D y) :
    mat E (A+B) (A'+B') k ⊚ₘ join E A B (A+B) ≈ₘ
      join E A' B' (A'+B') ⊚ₘ (mat E A A' f).ten (mat E B B' g) := by
  filter_upwards [frame_for E ha, frame_for E hb, frame_for E (ha.add_union hb),
    frame_for E ha', frame_for E hb', E.eventually_dLine_add (A := A) hb.allowed,
    hf, hg, h] with D fa fb fab fa' fb' e hf hg h
  ext p ij
  refine (congrFun (fab.mat_mulVec_coord (fr E (A'+B') D) (k D)
    (sec_mul E fa fb e ij.1 ij.2)) p).trans ?_
  rw [h _ (fa.sec_mem _) _ (fb.sec_mem _)]
  exact (eval E fa' fb' (hf _ (fa.sec_mem ij.1)) (hg _ (fb.sec_mem ij.2)) p).symm

/-! ## Operators -/

@[expose] def Pos (A : HMat ℕ) : Prop := ∃ s, A.PD s

lemma Pos.good (ha : Pos A) : (sh E A).Good ⊤ :=
  ha.elim fun _ ha => HFrame.good E ha

@[expose] def comp {E} (g f : Op E) : Op E :=
  fun D => (g D).comp (f D)

/-- Conditions for passing to literal action in any coordinate-equipped system. -/
structure Valid (A B : HMat ℕ) (f : Op E) : Prop where
  src : Pos A
  tgt : Pos B
  run : Runs E A B f
  ok : (mat E A B f).Global ⊤

lemma valid (ha : A.PD s) (hb : B.PD t) (hst : s.card = t.card)
    {f : Op E} {c : ℝ} (hf : Runs E A B f ∧ Cost (mat E A B f) c) :
    Valid E A B f := by
  refine ⟨⟨_, ha⟩, ⟨_, hb⟩, hf.1,
    ⟨good E ha, good E hb, by rw [grade E ha, grade E hb, hst], hf.2.based, ?_, ?_⟩, _, hf.2.pays⟩
  · filter_upwards [frame_for E ha, frame_for E hb, hf.1] with D fa fb h
    rw [proj]
    exact fa.proj_mul_mat fb h
  · filter_upwards [frame_for E ha] with D fa
    rw [proj]
    exact fa.mat_mul_proj _ _

lemma valid_pull {P : QMat ℕ ℕ} (ha : A.PD s) (hb : (A.pull P).PD t) (hst : s.card = t.card)
    (hp : P.Integral True color color) :
    Valid E A (A.pull P) (pull E A P) :=
  valid E ha hb hst (Kit.pull E ha hb hp)

open CategoryTheory Space in
lemma valid_deck {u : pt KB ⟶ E.world} (ha : A.PD s) (hu : IsOfFinAddOrder u) :
    Valid E A A (deck E A u) :=
  valid E ha ha rfl (Kit.deck E ha hu)

variable {E}

lemma valid_mul {m : LitMult E} (ha : A.PD s) (hb : B.PD s) (hm : LitMult.Adm (B-A) m) :
    Valid E A B (mul m) :=
  hm.elim fun _ hm => valid E ha hb rfl (Kit.mul ha hb hm)

lemma valid_mul' {d : HMat ℕ} {m : LitMult E} (ha : A.PD s) (hb : (A-d).PD s)
    (hm : LitMult.Adm d m) :
    Valid E (A-d) A (mul m) :=
  valid_mul hb ha (by rwa [sub_sub_cancel])

variable {f g : Op E}

omit [Kit]

lemma Pos.mat_congr (ha : Pos A) (B)
    (h : ∀ᶠ D in divFilter, ∀ x ∈ (E.dLine D A).sects, f D x = g D x) :
    mat E A B f ≈ₘ mat E A B g := by
  obtain ⟨_, ha⟩ := ha
  filter_upwards [h, frame_for E ha] with D h fa
  exact fa.mat_congr _ h

lemma Valid.mat_comp (hf : Valid E A B f) (C) (g : Op E) :
    mat E B C g ⊚ₘ mat E A B f ≈ₘ mat E A C (comp g f) := by
  obtain ⟨_, ha⟩ := hf.src
  obtain ⟨_, hb⟩ := hf.tgt
  filter_upwards [frame_for E ha, frame_for E hb, hf.run] with D fa fb h
  exact fa.mat_mul fb h _ _

lemma Valid.comp (hg : Valid E B C g) (hf : Valid E A B f) :
    Valid E A C (comp g f) where
  src := hf.src
  tgt := hg.tgt
  run := (hg.run.and hf.run).mono fun _ h x hx => h.1 _ (h.2 x hx)
  ok := (hg.ok.comp hf.ok).congr (hf.mat_comp C g)

/-! ## Finite-level inputs for transfer -/

lemma Valid.pair_kernel (hf : Valid E A B f) (hg : Valid E A B g)
    (h : ∀ᶠ D in divFilter, ∀ x ∈ (E.dLine D A).sects, f D x = 0 → g D x = 0 → x = 0) :
    ∀ᶠ D in divFilter, ∀ v,
      (mat E A B f D).mulVec v = 0 → (mat E A B g D).mulVec v = 0 →
      ((sh E A).id D).mulVec v = 0 := by
  obtain ⟨_, ha⟩ := hf.src
  obtain ⟨_, hb⟩ := hf.tgt
  filter_upwards [frame_for E ha, frame_for E hb, hf.run, hg.run, h] with D fa fb hf hg h v
  rw [mat_apply, Frame.mat_mulVec, mat_apply, Frame.mat_mulVec, proj, Frame.proj_mulVec]
  intro hv hv'
  have ha := fa.synth_mem v
  rw [h _ ha, map_zero]
  · rw [← fb.synth_coord (hf _ ha), hv, map_zero]
  · rw [← fb.synth_coord (hg _ ha), hv', map_zero]

open LitMult

variable {ι : Type} [Fintype ι] {d : HMat ℕ} {m : LitMult E}
  {e : ι → HMat ℕ} {x : ι → LitMult E}

lemma range_sup (ha : (A-d).PD s) (he : ∀ i, (A-e i).PD s)
    (h : ImgLE A d m e x) :
    ∀ᶠ D in divFilter, LinearMap.range (mat E (A-d) A (mul m) D).mulVecLin ≤
      Finset.univ.sup fun i => LinearMap.range (mat E (A-e i) A (mul (x i)) D).mulVecLin := by
  filter_upwards [frame_for E ha, eventually_all.mpr (fun i => frame_for E (he i)), h]
    with D fa fe h
  rintro _ ⟨v, rfl⟩
  obtain ⟨g, hg, eq⟩ := h _ (fa.synth_mem v)
  rw [Matrix.mulVecLin_apply, mat_apply, Frame.mat_mulVec, HFrame.mul,
    LinearMap.mulLeft_apply, eq, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi : (fr E A D).coord (x i D * g i) ∈
      LinearMap.range (mat E (A-e i) A (mul (x i)) D).mulVecLin :=
    ⟨_, (fe i).mat_mulVec_coord _ _ (hg i)⟩
  exact (Finset.le_sup (f := fun i => LinearMap.range
    (mat E (A-e i) A (mul (x i)) D).mulVecLin) (Finset.mem_univ i)) hi

end OAI.NumberTheory.BSD.RADCOM.HFrame
