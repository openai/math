module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeAdd
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
public import OAI.NumberTheory.BSD.RADCOM.Region.Tangent
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.TintDensity
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! # Geometry and capacities in a shape

* Decomposition of rational nonnegative widths as costs of faces
* Large and critical completions; capacity API
* Density of rational widths; step costs span the strictly positive cone
-/

public noncomputable section

/-! ## Decomposition of rational widths

Every nonnegative rational width is exactly the cost of a face. Use a single
PSD pivot repeatedly; this also ensures independence of the walls.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C05.Shape

open scoped Quaternion

private theorem pivot {A : HMat ℕ} (ha : 0 ≤ A) (x : QCol ℕ) (v : QRow ℕ)
    (t : ℝ) (hv : A.mat * x = v.adj) (ht : t • (v * x) = 1) :
    0 ≤ A - t • v.sq ∧ (A - t • v.sq).mat * x = 0 := by
  let B := A - t • v.sq
  have hb : B.mat = A.mat - t • (v.adj * v) := rfl
  have hx : B.mat * x = 0 := by
    rw [hb, QMat.sub_mul, hv, QMat.smul_mul, QMat.mul_assoc, ← QMat.mul_smul, ht,
      QMat.mul_one, sub_self]
  refine ⟨HMat.nonneg_iff.mpr ?_, hx⟩
  intro z
  change 0 ≤ B.quad z
  let y := z - x * (t • (v * z))
  have eq : A.mat * y = B.mat * z := by
    dsimp only [y]
    rw [hb, QMat.mul_sub, ← QMat.mul_assoc, hv, QMat.sub_mul, QMat.smul_mul,
      QMat.mul_assoc, QMat.mul_smul]
  have hx' : x.adj * B.mat = 0 := by
    simpa using congrArg QMat.adj hx
  have hy : y.adj * B.mat = z.adj * B.mat := by
    dsimp only [y]
    rw [QMat.adj_sub, QMat.adj_mul, QMat.sub_mul, QMat.mul_assoc, hx', QMat.mul_zero, sub_zero]
  have : 0 ≤ A.quad y := HMat.nonneg_iff.mp ha _
  rw [HMat.quad, QMat.mul_assoc, eq, ← QMat.mul_assoc, hy] at this
  exact this

private theorem exists_pos_diagonal {A : HMat ℕ} (ha : 0 ≤ A) (hn : A ≠ 0) :
    ∃ i, 0 < A.diagonal i := by
  by_contra! h
  apply hn
  apply HMat.ext_apply
  intro i j
  have e : A.mat * QMat.unitCol j = 0 := by
    rw [← HMat.quad_eq_zero ha, HMat.quad_unitCol]
    exact (h j).antisymm (HMat.diagonal_nonneg ha j)
  rw [← QMat.mul_unitCol_apply A.mat j i (), e]
  rfl

variable {k : Kinds} {s : Shape k} {A : HMat ℕ}

private theorem exists_wall (h : s.Valid false A) (ha : 0 ≤ A) (hn : A ≠ 0) :
    ∃ w : Wall ℤ, s.Step false w ∧ 0 < w.t ∧
      0 ≤ A - w.wt ∧ (A - w.wt).mat.rank < A.mat.rank ∧
      ¬w.v.RowLE (A - w.wt).mat := by
  obtain ⟨i, hi⟩ := exists_pos_diagonal ha hn
  let x := QMat.unitCol i
  let v := QMat.unitRow i * A.mat
  have hv : A.mat * x = v.adj := by simp [v, x]
  let t := (A.diagonal i)⁻¹
  have ht : t • (v * x) = 1 := by
    apply QMat.ext
    rintro ⟨⟩ ⟨⟩
    dsimp only [x, v, t]
    rw [QMat.smul_apply, QMat.one_apply, ite_eq_left rfl, QMat.mul_unitCol_apply,
      QMat.unitRow_mul_apply, ← HMat.coe_diagonal, ← Quaternion.coe_smul,
      smul_eq_mul, inv_mul_cancel₀ hi.ne', Quaternion.coe_one]
  have ne : v * x ≠ 0 := by
    intro hz
    rw [hz, smul_zero] at ht
    have := congrArg QMat.rank ht
    simp at this
  have vn : v ≠ 0 := fun hz => ne (by rw [hz, QMat.zero_mul])
  have vl : v.RowLE A.mat := QMat.mul_rowLE ..
  have hr : RatReal t := by
    obtain ⟨q, hq⟩ := mem_qRat.mp (h.entries.diagonal i)
    exact RatReal.inv ⟨q, Quaternion.coe_injective ((qcoe_ratCast q).trans hq)⟩
  have tp : 0 < t := inv_pos.mpr hi
  let w : Wall ℤ := ⟨v, 0, t⟩
  have ray : s.Ray v :=
    ⟨vl.trans h.rowLE, vn, k i, (QMat.Graded.unitRow i).mul h.width.mat⟩
  have hw : s.Step false w := ⟨ray, hr, tp.le⟩
  obtain ⟨hb, bx⟩ := pivot ha x v t hv ht
  have nl : ¬v.RowLE (A - w.wt).mat := fun e => ne (e.mul_eq_zero bx)
  refine ⟨w, hw, tp, hb, ?_, nl⟩
  have le : (A - w.wt).mat.RowLE A.mat :=
    HMat.rowLE_of_le hb (sub_le_self _ (smul_nonneg tp.le v.sq_nonneg))
  by_contra! ge
  exact nl (vl.trans (le.symm_of_rank_le ge))

/-- Every nonnegative rational width occurs as the cost of a face. -/
theorem Valid.exists_face (h : s.Valid false A) (ha : 0 ≤ A) :
    ∃ F, s.IsFace F ∧ F.cost = A := by
  classical
  induction e : A.mat.rank using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hz : A = 0
    · exact ⟨∅, face_empty _, by simp [hz]⟩
    obtain ⟨w, hw, ht, hb, hr, nl⟩ := exists_wall h ha hz
    obtain ⟨F, hf, hc⟩ := ih _ (e ▸ hr) (h.sub_wt hw) hb rfl
    have hn : ¬w.v.RowLE F.cost.mat := hc.symm ▸ nl
    refine ⟨insert w F, hf.insert hw ht hn, ?_⟩
    rw [Face.cost_insert (hf.notMem hn), hc, add_sub_cancel]

/-! ### Steps -/

/-- Sum of wall costs. -/
inductive Steps (s : Shape k) (rw : Bool) : HMat ℕ → Prop
  | zero : s.Steps rw 0
  | tail {A : HMat ℕ} {w : Wall ℤ} (h : s.Steps rw A) (hw : s.Step rw w) :
      s.Steps rw (A + w.wt)

variable {rw : Bool} {B : HMat ℕ} {w : Wall ℤ}

theorem Step.steps (h : s.Step rw w) : s.Steps rw w.wt := by
  simpa only [zero_add] using Steps.zero.tail h

namespace Steps

theorem valid (h : s.Steps rw A) : s.Valid rw A := by
  induction h with
  | zero => exact .zero
  | tail _ hw ih => exact ih.add_wt hw

theorem nonneg (h : s.Steps rw A) : 0 ≤ A := by
  induction h with
  | zero => exact le_rfl
  | tail _ hw ih => exact add_nonneg ih (smul_nonneg hw.nonneg (QMat.sq_nonneg _))

theorem ofRat (rw : Bool) (h : s.Steps false A) : s.Steps rw A := by
  induction h with
  | zero => exact .zero
  | tail _ hw ih => exact ih.tail (hw.ofRat _)

theorem add (h : s.Steps rw A) (g : s.Steps rw B) : s.Steps rw (A + B) := by
  induction g with
  | zero => rwa [add_zero]
  | tail _ hw ih =>
    rw [← add_assoc]
    exact ih.tail hw

theorem sum {ι : Type*} {f : ι → HMat ℕ} {I : Finset ι} (h : ∀ i ∈ I, s.Steps rw (f i)) :
    s.Steps rw (∑ i ∈ I, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem smul (h : s.Steps true A) {r : ℝ} (hr : 0 ≤ r) : s.Steps true (r • A) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | @tail _ w _ hw ih =>
    have hx : s.Step true {w with t := r * w.t} :=
      ⟨hw.ray, trivial, mul_nonneg hr hw.nonneg⟩
    rw [smul_add, Wall.wt, smul_smul]
    exact ih.tail hx

theorem reach (h : s.Steps rw (B - A)) {P : HMat ℕ → Prop} (hA : P A)
    (step : ∀ ⦃X w⦄, s.Steps rw (X - A) → s.Step rw w →
      s.Steps rw (B - (X + w.wt)) → P X → P (X + w.wt)) :
    P B := by
  suffices ∀ C, s.Steps rw C → s.Steps rw (B - (A + C)) → P (A + C) by
    simpa only [add_sub_cancel] using this _ h (by rw [add_sub_cancel, sub_self]; exact .zero)
  intro C hc
  induction hc with
  | zero => rw [add_zero]; exact fun _ => hA
  | @tail X w hx hw ih =>
    rw [← add_assoc]
    intro g
    apply step (by simpa using hx) hw g
    apply ih
    simpa [← sub_sub] using g.tail hw

end Steps

theorem IsFace.steps {F : Face} (h : s.IsFace F) : s.Steps false F.cost :=
  .sum fun _ hw => (h.step' hw).steps

theorem Valid.steps (h : s.Valid false A) (ha : 0 ≤ A) : s.Steps false A := by
  obtain ⟨_, hf, rfl⟩ := h.exists_face ha
  exact hf.steps

theorem steps_self (s : Shape k) : s.Steps false s.I :=
  (s.valid_self _).steps s.nonneg

end OAI.NumberTheory.BSD.RADCOM.C05.Shape

/-!
## Capacities, large and critical completions

Interface to `RegionTheory` in the face/shape language.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C05.Shape

open Filter Topology

variable {k : Kinds} {s t : Shape k} {F G P Q : Face} {A B : HMat ℕ} {rw rw' : Bool}

theorem IsFace.isCost (h : s.IsFace F) : s.I.IsCost F.cost :=
  ⟨s.nonneg, h.cost_nonneg, h.valid_cost.rowLE⟩

theorem IsFace.valid_tcompress (h : s.IsFace F) (ha : s.Valid rw A) :
    s.Valid rw (s.I.tcompress F.cost A) :=
  ⟨h.isCost.tcompress_rowLE _, (s.width.ofRat rw).tcompress
    (h.valid_cost.width.ofRat rw) ha.width⟩

theorem Point.rank (h : s.Point F) : F.cost.mat.rank = s.dim := h.face.rank.trans h.card

theorem Curve.rank (h : s.Curve F) : F.cost.mat.rank + 1 = s.dim := by rw [h.face.rank, h.card]

/-! ### Large and critical -/

theorem Large.face (h : s.Large F P A) : s.IsFace F := h.point.face.subset h.subset

theorem Large.refines (h : s.Large F P A) : P.Refines F := .of_subset h.subset

theorem Large.mono_width (h : s.Large F P A) (hle : F.cost.TLe B A) :
    s.Large F P B :=
  ⟨h.point, h.subset, hle.trans h.tle⟩

theorem Large.mono (h : s.Large F P A) (hg : F ⊆ G) (hp : G ⊆ P) :
    s.Large G P A :=
  ⟨h.point, hp, h.tle.mono ((h.point.face.subset hp).subset_rowLE hg)⟩

theorem Critical.face (h : s.Critical F P A) : s.IsFace F := h.large.face

theorem Critical.refines (h : s.Critical F P A) : P.Refines F := h.large.refines

theorem Critical.congr (h : s.Critical F P A) (he : F.cost.TEq A B) :
    s.Critical F P B :=
  ⟨h.point, h.subset, he.symm.trans h.teq⟩

theorem Critical.mono (h : s.Critical F P A) (hg : F ⊆ G) (hp : G ⊆ P) :
    s.Critical G P A :=
  ⟨h.point, hp, h.teq.mono ((h.point.face.subset hp).subset_rowLE hg)⟩

theorem critical_empty :
    s.Critical ∅ P A ↔ s.Point P ∧ P.cost = A := by
  constructor
  · intro h
    have he := h.teq.symm
    rw [Face.cost_empty, HMat.teq_zero_cost] at he
    exact ⟨h.point, he⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨hp, Finset.empty_subset _, .refl ..⟩

section Sum

variable [DecidableEq (Wall ℤ)]

theorem Apart.large (h : s.Apart t) (hf : s.Large F P A) (hg : t.Large G Q B) :
    (s + t).Large (F ∪ G) (P ∪ Q) (A + B) := by
  refine ⟨h.point hf.point hg.point, Finset.union_subset_union hf.subset hg.subset, ?_⟩
  rw [h.cost_union hf.point.face hg.point.face]
  have hu := h.face hf.face hg.face
  exact (hf.tle.mono (hu.subset_rowLE Finset.subset_union_left)).add
    (hg.tle.mono (hu.subset_rowLE Finset.subset_union_right))

theorem Apart.critical (h : s.Apart t) (hf : s.Critical F P A) (hg : t.Critical G Q B) :
    (s + t).Critical (F ∪ G) (P ∪ Q) (A + B) := by
  refine ⟨h.point hf.point hg.point, Finset.union_subset_union hf.subset hg.subset, ?_⟩
  rw [h.cost_union hf.point.face hg.point.face]
  have hu := h.face hf.face hg.face
  exact (hf.teq.mono (hu.subset_rowLE Finset.subset_union_left)).add
    (hg.teq.mono (hu.subset_rowLE Finset.subset_union_right))

end Sum

/-! ### Capacity -/

variable [HMat.RegionTheory]

theorem cap_empty (s : Shape k) (A) : s.cap ∅ A = s.I.relDelta A := by
  rw [cap, Face.cost_empty, HMat.capacity_zero_cost]

theorem cap_empty_self (s : Shape k) : s.cap ∅ s.I = 1 := by
  rw [cap_empty, HMat.relDelta_self s.nonneg]

theorem Valid.cap_empty_pos (ha : s.Valid rw A) : 0 < s.cap ∅ A ↔ s.I.Strict A := by
  rw [cap_empty, HMat.relDelta_pos s.nonneg ha.rowLE]

theorem Apart.cap_union [DecidableEq (Wall ℤ)] (h : s.Apart t)
    (hf : s.IsFace F) (hg : t.IsFace G) (ha : s.Valid rw A) (hb : t.Valid rw' B) :
    (s + t).cap (F ∪ G) (A + B) = s.cap F A * t.cap G B := by
  rw [cap, h.cost_union hf hg]
  exact hf.isCost.capacity_sum hg.isCost h ha.rowLE hb.rowLE

namespace IsFace

theorem cap_nonneg (h : s.IsFace F) (A) : 0 ≤ s.cap F A := h.isCost.capacity_nonneg A

theorem cap_pos (h : s.IsFace F) (ha : s.Valid rw A) :
    0 < s.cap F A ↔ s.I.TStrict F.cost A :=
  h.isCost.capacity_pos ha.rowLE

theorem cap_self_pos (h : s.IsFace F) : 0 < s.cap F s.I := h.isCost.capacity_self_pos

theorem cap_pos_refines (h : s.IsFace F) (g : s.IsFace G) (r : G.Refines F)
    (hp : 0 < s.cap F A) : 0 < s.cap G A :=
  h.isCost.capacity_pos_mono_cost g.isCost (h.refines_rowLE g r) hp

theorem cap_pos_of_empty (h : s.IsFace F) (hp : 0 < s.cap ∅ A) : 0 < s.cap F A :=
  (face_empty _).cap_pos_refines h (Face.refines_empty _) hp

theorem continuous_cap (h : s.IsFace F) : Continuous (s.cap F) :=
  h.isCost.continuous_capacity

theorem cap_mono (h : s.IsFace F) : Monotone (s.cap F) :=
  fun _ _ => h.isCost.capacity_mono

theorem cap_mono_tle (h : s.IsFace F) (hle : F.cost.TLe A B) : s.cap F A ≤ s.cap F B :=
  h.isCost.capacity_mono_tle hle

theorem cap_congr (h : s.IsFace F) (he : F.cost.TEq A B) : s.cap F A = s.cap F B :=
  h.isCost.capacity_congr he

theorem cap_smul (h : s.IsFace F) (A) {r : ℝ} (hr : 0 ≤ r) :
    s.cap F (r • A) = r ^ (s.dim - F.card) * s.cap F A := by
  rw [← h.rank]
  exact h.isCost.capacity_smul A hr

theorem cap_growth (h : s.IsFace F) :
    ∃ K : ℝ, 0 < K ∧ ∀ A, s.cap F A ≤ K * ‖A‖ ^ (s.dim - F.card) := by
  rw [← h.rank]
  exact h.isCost.capacity_growth

end IsFace

namespace Point

theorem cap_eq (h : s.Point F) (A) : s.cap F A = s.I.relDelta F.cost :=
  h.face.isCost.capacity_point h.rank A

theorem cap_const (h : s.Point F) (A B) : s.cap F A = s.cap F B :=
  (h.cap_eq _).trans (h.cap_eq _).symm

theorem cap_pos (h : s.Point F) (A) : 0 < s.cap F A :=
  (h.cap_const s.I A) ▸ h.face.cap_self_pos

theorem teq (h : s.Point F) (ha : s.Valid rw A) (hb : s.Valid rw' B) :
    F.cost.TEq A B :=
  h.face.isCost.teq_point h.rank ha.rowLE hb.rowLE

theorem critical (h : s.Point F) (ha : s.Valid rw A) : s.Critical F F A :=
  ⟨h, le_rfl, h.teq ha h.face.valid_cost⟩

/-- Capacity on a subface of a point, at the point's cost. -/
theorem cap_cost (h : s.Point P) (hf : F ⊆ P) (B) :
    s.cap F P.cost = s.cap P B := by
  classical
  let G := P \ F
  have hu : F ∪ G = P := Finset.union_sdiff_of_subset hf
  have d : Disjoint F G := Finset.disjoint_sdiff
  have he : P.cost = F.cost + G.cost := hu ▸ Face.cost_union d
  have ff := h.face.subset hf
  have fg : s.IsFace G := h.face.subset Finset.sdiff_subset
  have fu : s.IsFace (F ∪ G) := hu.symm ▸ h.face
  rw [h.cap_eq, he, ← ff.isCost.capacity_critical fg.isCost (fu.disjoint_of_union d)]
  apply ff.cap_congr
  simpa only [zero_add] using
    F.cost.teq_self_zero.add (HMat.TEq.refl _ G.cost)

end Point

theorem Large.cap_le (h : s.Large F P A) (B) : s.cap F A ≤ s.cap P B :=
  (h.face.cap_mono_tle h.tle).trans_eq (h.point.cap_cost h.subset B)

theorem Critical.cap_eq (h : s.Critical F P A) (B) : s.cap F A = s.cap P B :=
  (h.face.cap_congr h.teq).trans (h.point.cap_cost h.subset B)

theorem Critical.cap_pos (h : s.Critical F P A) : 0 < s.cap F A :=
  (h.point.cap_pos A).trans_eq (h.cap_eq A).symm

section Insert

variable [DecidableEq (Wall ℤ)] {w : Wall ℤ}

/-- Capacity along the line of a transverse wall. -/
theorem IsFace.cap_line (h : s.IsFace (Insert.insert w F)) (hw : w ∉ F) (A) :
    ∃ c, ∀ r : ℝ, s.cap F (A + r • w.wt) = s.cap (Insert.insert w F) A * max (c + r) 0 := by
  have hm := Finset.mem_insert_self w F
  unfold cap
  rw [Face.cost_insert hw, add_comm w.wt]
  exact h.of_insert.isCost.capacity_ray_smul A (h.step hm).ray.rowLE
    (h.not_rowLE_of_insert hw) (h.pos hm)

theorem IsFace.cap_cut (h : s.IsFace (Insert.insert w F)) (hw : w ∉ F) (A) :
    s.cap F (A - w.wt) = max (s.cap F A - s.cap (Insert.insert w F) A) 0 := by
  have hm := Finset.mem_insert_self w F
  unfold cap
  rw [Face.cost_insert hw, add_comm w.wt]
  exact h.of_insert.isCost.capacity_ray_cut A (h.step hm).ray.rowLE
    (h.not_rowLE_of_insert hw) (h.pos hm)

/-- If P is large over F, then along a chain within P, removing a wall
and decreasing width correspondingly leaves zero capacity over the new face. -/
theorem Large.cap_cut (h : s.Large F P A) (hf : F ⊆ G)
    (hw : w ∉ G) (hg : insert w G ⊆ P) : s.cap G (A - w.wt) = 0 := by
  have hGP := (Finset.subset_insert w G).trans hg
  have hG := h.mono hf hGP
  apply le_antisymm _ (hG.face.cap_nonneg _)
  have hle : G.cost.TLe (A - w.wt) (P.cost - w.wt) := by
    simpa only [sub_eq_add_neg] using hG.tle.add (HMat.TLe.refl _ (-w.wt))
  apply (hG.face.cap_mono_tle hle).trans
  rw [(h.point.face.subset hg).cap_cut hw, h.point.cap_cost hGP A, h.point.cap_cost hg A,
    sub_self, max_self]

theorem Large.cap_erase (h : s.Large F P A) (hw : w ∈ P) (hn : w ∉ F) :
    s.cap (P.erase w) (A - w.wt) = 0 :=
  h.cap_cut (Finset.subset_erase.mpr ⟨h.subset, hn⟩) (Finset.notMem_erase _ _)
    (Finset.insert_erase hw).le

end Insert

/-! ### Existence -/

/-- Critical completions exist for rational widths of positive capacity. -/
theorem IsFace.exists_critical (h : s.IsFace F) (ha : s.Valid false A)
    (hp : 0 < s.cap F A) : ∃ P, s.Critical F P A := by
  classical
  obtain ⟨G, g, he⟩ := (h.valid_tcompress ha).exists_face (h.isCost.isCost_tcompress hp).nonneg
  have hd : Disjoint F.cost.mat.rowSpace G.cost.mat.rowSpace := by
    rw [he]
    exact h.isCost.disjoint_tcompress A
  have d := h.disjoint g hd
  refine ⟨F ∪ G, ⟨h.union g hd, ?_⟩, Finset.subset_union_left, ?_⟩
  · rw [Finset.card_union_of_disjoint d, ← h.rank, ← g.rank, he]
    exact h.isCost.rank_tcompress hp
  · rw [Face.cost_union d, he]
    simpa only [zero_add] using
      (F.cost.teq_self_zero.add (HMat.teq_tcompress F.cost ha.rowLE)).symm

theorem IsFace.exists_large (h : s.IsFace F) (ha : s.Valid rw A) :
    ∃ P, s.Large F P A := by
  obtain ⟨r, hr, le⟩ := HMat.exists_le_rat_smul_of_rowLE s.nonneg ha.rowLE
  have hp : 0 < s.cap F (r • s.I) := by
    have rp : 0 < (r : ℝ) := by exact_mod_cast hr
    rw [← Rat.cast_smul_eq_qsmul ℝ, h.cap_smul _ rp.le]
    exact mul_pos (pow_pos rp _) h.cap_self_pos
  obtain ⟨P, hc⟩ := h.exists_critical ((s.valid_self _).rat_smul r) hp
  exact ⟨P, hc.large.mono_width (.of_le le)⟩

theorem IsFace.exists_point (h : s.IsFace F) : ∃ P, s.Point P ∧ F ⊆ P := by
  obtain ⟨P, hc⟩ := h.exists_critical (s.valid_self _) h.cap_self_pos
  exact ⟨P, hc.point, hc.subset⟩

theorem exists_point (s : Shape k) : ∃ P, s.Point P ∧ P.cost = s.I := by
  have h := face_empty s
  obtain ⟨P, hc⟩ := h.exists_critical (s.valid_self _) h.cap_self_pos
  exact ⟨P, critical_empty.mp hc⟩

theorem Curve.exists_insert [DecidableEq (Wall ℤ)] (h : s.Curve F) :
    ∃ w, w ∉ F ∧ s.Point (Insert.insert w F) := by
  obtain ⟨P, hp, le⟩ := h.face.exists_point
  have : ¬ P ⊆ F := fun l => by
    have := Finset.card_le_card l
    rw [hp.card, ← h.card] at this
    omega
  obtain ⟨w, wm, wn⟩ := Finset.not_subset.mp this
  exact ⟨w, wn, h.node.point_insert (hp.face.subset (Finset.insert_subset wm le)) wn⟩

end OAI.NumberTheory.BSD.RADCOM.C05.Shape

/-!
## Density and real steps in a shape

The rational widths are dense. Every real width strictly positive
in the shape is a sum of step costs (rows remain rational).
-/

namespace OAI.NumberTheory.BSD.RADCOM.C05.Shape

open Filter Topology

variable {k : Kinds} {s : Shape k} {A : HMat ℕ}

/-- Space of real widths in the shape. -/
@[expose] def space (s : Shape k) : Submodule ℝ (HMat ℕ) where
  carrier := {A | s.Valid true A}
  zero_mem' := Valid.zero
  add_mem' := Valid.add
  smul_mem' r _ h := Valid.real_smul h r

@[simp] theorem mem_space : A ∈ s.space ↔ s.Valid true A := Iff.rfl

instance (s : Shape k) : FiniteDimensional ℝ s.space := by
  obtain ⟨p, hp⟩ := Kinds.exists_fits_coord s
  have h : s.space ≤ HMat.supported p :=
    fun _ ha => ((mem_space.mp ha).mono hp).coord.on
  exact FiniteDimensional.of_injective _ (Submodule.inclusion_injective h)

theorem Valid.mem_closure (h : s.Valid true A) : A ∈ closure {B | s.Valid false B} := by
  obtain ⟨p, hp⟩ := A.exists_on
  have h0 : A ∈ closure {B | k.Width false B ∧ B.On p} :=
    h.width.mem_closure (fun _ => (Color.closure_coeff .E).ge) hp
  have hc : Continuous (fun B : HMat ℕ => B.pull s.I.mat.rowProj) := by fun_prop
  rw [← HMat.pull_rowProj h.rowLE]
  refine Set.MapsTo.closure ?_ hc h0
  rintro B ⟨hb, -⟩
  exact ⟨QMat.rowLE_rowProj.mp (B.pull_rowLE _), hb.pull s.width.mat.rowProj⟩

theorem closure_valid (s : Shape k) :
    closure {B | s.Valid false B} = {B | s.Valid true B} :=
  Set.Subset.antisymm
    (closure_minimal (fun _ h => h.real) s.space.closed_of_finiteDimensional)
    (fun _ h => h.mem_closure)

private theorem interior_closure_subset {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {U : Set V} (h : Convex ℝ U) :
    interior (closure U) ⊆ U := by
  intro x hx
  apply interior_subset
  refine (h.interior_closure_eq_interior_of_nonempty_interior ?_) ▸ hx
  rw [h.interior_nonempty_iff_affineSpan_eq_top]
  apply top_unique
  rw [← (h.closure.interior_nonempty_iff_affineSpan_eq_top.mp ⟨x, hx⟩)]
  exact affineSpan_le.mpr <|
    closure_minimal (subset_affineSpan _ _) (affineSpan ℝ U).closed_of_finiteDimensional

variable [HMat.RegionTheory]

private theorem steps_of_strict_real (ha : s.Valid true A) (h : s.I.Strict A) :
    s.Steps true A := by
  let U := {x : s.space | s.Steps true x}
  have hc : Convex ℝ U :=
    fun _ hx _ hy _ _ h1 h2 _ => (Steps.smul hx h1).add (Steps.smul hy h2)
  let P := {x : s.space | 0 < s.cap ∅ x}
  have hct := (s.face_empty).continuous_cap
  have ho : IsOpen P :=
    isOpen_lt continuous_const (hct.comp continuous_subtype_val)
  have hA : (⟨A, ha⟩ : s.space) ∈ P := ha.cap_empty_pos.mpr h
  refine interior_closure_subset hc (interior_maximal ?_ ho hA)
  intro x hx
  rw [closure_subtype, mem_closure_iff_frequently]
  have hr := mem_closure_iff_frequently.mp (mem_space.mp x.prop).mem_closure
  have hp : ∀ᶠ B in 𝓝 (x : HMat ℕ), 0 < s.cap ∅ B := hct.continuousAt.eventually (lt_mem_nhds hx)
  refine (hr.and_eventually hp).mono ?_
  rintro B ⟨hb, bp⟩
  have hs := hb.steps ((hb.cap_empty_pos.mp bp).nonneg s.nonneg)
  exact ⟨⟨B, hb.real⟩, hs.ofRat true, rfl⟩

theorem Valid.steps_of_strict {rw : Bool} (ha : s.Valid rw A) (h : s.I.Strict A) :
    s.Steps rw A := by
  cases rw
  · exact ha.steps (h.nonneg s.nonneg)
  · exact steps_of_strict_real ha h

theorem Valid.frequently_above (ha : s.Valid true A) :
    ∃ᶠ B in 𝓝 A, s.Valid false B ∧ s.I.Strict (B - A) := by
  refine (mem_closure_iff_frequently (s := {B | s.Valid false B ∧ s.I.Strict (B - A)})).mp ?_
  have ht : Tendsto (fun t : ℝ => A + t • s.I) (𝓝[>] 0) (𝓝 A) := by
    have hc : Continuous (fun t : ℝ => A + t • s.I) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  apply isClosed_closure.mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hb := ha.add ((s.valid_self true).real_smul t)
  have hp : 0 < s.cap ∅ ((A + t • s.I) - A) :=
    (hb.sub ha).cap_empty_pos.mpr <| by
      rw [add_sub_cancel_left]
      exact HMat.strict_smul_self _ ht
  have hc : Continuous (fun B => s.cap ∅ (B - A)) :=
    (s.face_empty).continuous_cap.comp (continuous_id.sub continuous_const)
  rw [mem_closure_iff_frequently]
  refine ((mem_closure_iff_frequently.mp hb.mem_closure).and_eventually
    (hc.continuousAt.eventually (lt_mem_nhds hp))).mono ?_
  rintro B ⟨hB, hp⟩
  exact ⟨hB, (hB.real.sub ha).cap_empty_pos.mp hp⟩

theorem Valid.frequently_below (ha : s.Valid true A) :
    ∃ᶠ B in 𝓝 A, s.Valid false B ∧ s.I.Strict (A - B) := by
  have ht : Tendsto Neg.neg (𝓝 (-A)) (𝓝 A) := by simpa using continuous_neg.tendsto (-A)
  apply ht.frequently
  refine ha.neg.frequently_above.mono ?_
  rintro B ⟨hb, hs⟩
  exact ⟨hb.neg, by simpa [add_comm] using hs⟩

variable {F : Face} {rw : Bool}

/-- There are large completions with capacity arbitrarily close to target. -/
theorem IsFace.exists_large_cap (h : s.IsFace F) (ha : s.Valid rw A) {c : ℝ}
    (hc : s.cap F A < c) : ∃ P, s.Large F P A ∧ s.cap P A < c := by
  obtain ⟨r, rp, hp, he⟩ := h.isCost.exists_rat_padding A (sub_pos.mpr hc)
  have ha' := ha.real.add ((s.valid_self _).rat_smul r)
  have hc' : s.cap F (A + r • s.I) < c := by
    simpa only [cap, add_sub_cancel] using he
  obtain ⟨B, ⟨hb, hs⟩, hbp, hbc⟩ := (ha'.frequently_above.and_eventually
    (h.continuous_cap.continuousAt.eventually (Ioo_mem_nhds hp hc'))).exists
  obtain ⟨P, hk⟩ := h.exists_critical hb hbp
  have hle : A ≤ B := calc
    A ≤ A + r • s.I := le_add_of_nonneg_right (by
      rw [← Rat.cast_smul_eq_qsmul ℝ]
      exact smul_nonneg (by positivity) s.nonneg)
    _ ≤ B := sub_nonneg.mp (hs.nonneg s.nonneg)
  exact ⟨P, hk.large.mono_width (.of_le hle), (hk.cap_eq A).symm.trans_lt hbc⟩

theorem Valid.eventually_steps (h : s.Valid rw A) :
    ∀ᶠ r : ℚ in atTop, s.Steps rw (r • s.I - A) := by
  have hp : ∀ᶠ r : ℝ in atTop, 0 < s.cap ∅ (-A + r • s.I) :=
    (face_empty s).isCost.capacity_pos_add_ref (-A)
  filter_upwards [hp.ratCast_atTop] with r hr
  rw [Rat.cast_smul_eq_qsmul, add_comm] at hr
  have hv := ((s.valid_self rw).rat_smul r).sub h
  rw [← sub_eq_add_neg] at hr
  exact hv.steps_of_strict (hv.cap_empty_pos.mp hr)

theorem Valid.exists_common_steps {B : HMat ℕ} (ha : s.Valid rw A) (hb : s.Valid rw B) :
    ∃ C, s.Valid rw C ∧ s.Steps rw (C - A) ∧ s.Steps rw (C - B) := by
  obtain ⟨r, hr⟩ := (ha.eventually_steps.and hb.eventually_steps).exists
  exact ⟨_, (s.valid_self _).rat_smul r, hr⟩

end OAI.NumberTheory.BSD.RADCOM.C05.Shape
