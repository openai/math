module

public import OAI.NumberTheory.BSD.C04.Face.Append
public import OAI.NumberTheory.BSD.C04.Face.Join
import OAI.NumberTheory.BSD.C04.Herm.Schur

/-!
# Tangent bases and capacity on splits

Capacity transforms with squared determinant (`QIso.scale`).
The raw values satisfy covariance because they are mixed finite differences
of determinant (`Free.val_add`); positivity test covariant e.g. by its
padding characterization. Block formulas work similarly. Schur version
at end.
-/

public section

namespace OAI.NumberTheory.BSD.Face

open Matrix

variable {ι κ σ τ R K : Type*}

private lemma vec_pad (c : Col ι) (e : ι ↪ κ) (K : Type*) [AddGroupWithOne K] :
    (c.pad e).vec K = vecPad e (c.vec K) := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨_,rfl⟩ := hj; simp
  · simp [vecPad_of_notMem _ hj, c.pad_apply_of_notMem e hj]

private lemma orth_iff [Field K] [Fintype ι] (U : Matrix κ ι K)
    {c d : Col ι} (h : c.Parallel d) :
    U *ᵥ c.vec K = 0 ↔ U *ᵥ d.vec K = 0 := by
  rcases h with rfl|rfl
  · rfl
  · simp [mulVec_neg]

variable [Finite ι] [Finite κ] [Finite σ] [Finite τ]
    [Field R] [LinearOrder R]

section
variable [IsStrictOrderedRing R]

lemma IsTangent.block [Field K]
    {F : Face ι R} {T : Matrix σ ι K} (hF : F.IsTangent T)
    {G : Face κ R} {U : Matrix τ κ K} (hG : G.IsTangent U) :
    (F.block G).IsTangent (fromBlocks T 0 0 U) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  refine (isTangent_iff ..).mpr ⟨row_indep_iff.mpr (fun v => ?_), ?_, ?_⟩
  · obtain ⟨x,hx⟩ := hF.surjective (v ∘ Sum.inl)
    obtain ⟨y,hy⟩ := hG.surjective (v ∘ Sum.inr)
    use Sum.elim x y
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hx, hy,
        zero_mulVec, zero_mulVec, _root_.add_zero, zero_add]
    ext (_|_) <;> rfl
  · intro w hw
    rcases (mem_support_block ..).mp hw with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
    · rw [orth_iff _ (v.col_pad_parallel _), vec_pad, vecPad_inl, fromBlocks_mulVec,
          Sum.elim_comp_inl, Sum.elim_comp_inr, hF.orth v hv, zero_mulVec, zero_mulVec,
          mulVec_zero, zero_add, zero_add]
      ext (_|_) <;> rfl
    · rw [orth_iff _ (v.col_pad_parallel _), vec_pad, vecPad_inr, fromBlocks_mulVec,
          Sum.elim_comp_inl, Sum.elim_comp_inr, hG.orth v hv, zero_mulVec, zero_mulVec,
          mulVec_zero, zero_add, zero_add]
      ext (_|_) <;> rfl
  · rw [Nat.card_sum, hF.card, hG.card, dim_block]

lemma gramDet_block [Field K] [StarRing K] (T : Matrix σ ι K) (U : Matrix τ κ K) :
    gramDet (fromBlocks T 0 0 U) = gramDet T * gramDet U := by
  rw [gramDet, ← Herm.block_one, Herm.push_block, Herm.det_block, gramDet, gramDet]

section Cost
variable [StarRing R] [TrivialStar R]

lemma cost_lift (F : Face ι R) (e : QEmb ι κ) :
    (F.lift e).cost = F.cost.lift e := by
  rw [cost_eq_weight, thick_lift, WallExp.weight_lift, cost_eq_weight]

lemma cost_pad (F : Face ι R) (e : ι ↪ κ) :
    (F.pad e).cost = F.cost.pad e := by
  rw [← lift_pad, cost_lift, Herm.lift_pad]

lemma cost_block (F : Face ι R) (G : Face κ R) :
    (F.block G).cost = F.cost.block G.cost := by
  rw [cost_eq_weight, thick_block, map_add, WallExp.weight_pad, WallExp.weight_pad,
    Herm.block_eq_pad_add_pad, cost_eq_weight, cost_eq_weight]

lemma cost_join (F : Face ι R) (G : Face κ R) (s : QIso (ι ⊕ κ) σ) :
    (s.joinFace F G).cost = s.join F.cost G.cost := by
  rw [← lift_block, cost_lift, cost_block, s.join_eq]

end Cost

end

variable [StarRing R] [StarOrderedRing R]

lemma val_lift (F : Face ι R) (A : Herm ι R) (e : QIso ι κ) :
    (F.lift e.toQEmb).val (A.lift e.toQEmb) = e.scale * F.val A := by
  induction F using Face.induction generalizing A with
  | empty => rw [lift_bot, val_bot, val_bot, Herm.det_lift]
  | append F w s ih hw hs =>
    rw [lift_add, ((F.free_lift ..).mpr hw).val_add (mul_pos hs (w.ratio_cast_pos e.toQEmb)),
        hw.val_add hs, mul_smul, ← Wall.lift_sq, ← Herm.lift_smul, ← Herm.lift_add, ih, ih, mul_sub]

lemma pd_lift (F : Face ι R) (A : Herm ι R) (e : QIso ι κ) :
    (F.lift e.toQEmb).PD (A.lift e.toQEmb) ↔ F.PD A := by
  rw [pd_iff_exists_pd_cost, pd_iff_exists_pd_cost]
  refine exists_congr fun t => ?_
  rw [cost_lift, ← Herm.lift_smul, ← Herm.lift_add, Herm.lift_pd]

lemma cap_lift (F : Face ι R) (A : Herm ι R) (e : QIso ι κ) :
    (F.lift e.toQEmb).cap (A.lift e.toQEmb) = e.scale * F.cap A := by
  by_cases h : F.PD A
  · rw [h.cap_eq_val, ((F.pd_lift A e).mpr h).cap_eq_val, val_lift]
  · rw [cap_of_not h, cap_of_not ((F.pd_lift A e).not.mpr h), mul_zero]

variable (F : Face ι R) (G : Face κ R) (A : Herm ι R) (B : Herm κ R)

lemma val_block : (F.block G).val (A.block B) = F.val A * G.val B := by
  induction F using Face.induction generalizing A with
  | empty =>
    induction G using Face.induction generalizing B with
    | empty =>
      rw [block_bot, pad_bot, val_bot, val_bot, val_bot, Herm.det_block]
    | append G w s ih hw hs =>
      rw [block_add_right, ((free_block_right ..).mpr hw).val_add hs,
          Wall.sq_pad, ← Herm.pad_smul, Herm.pad_inr, Herm.block_add_block, _root_.add_zero,
          ih, ih, hw.val_add hs, mul_sub]
  | append F w s ih hw hs =>
    rw [block_add_left, ((free_block_left ..).mpr hw).val_add hs,
        Wall.sq_pad, ← Herm.pad_smul, Herm.pad_inl, Herm.block_add_block, _root_.add_zero,
        ih, ih, hw.val_add hs, sub_mul]

lemma b_block : (F.block G).b = F.b * G.b := by
  simpa only [Herm.block_one, val_one] using F.val_block G 1 1

lemma pd_block : (F.block G).PD (A.block B) ↔ F.PD A ∧ G.PD B := by
  rw [((F.isTangent_tangent R).block (G.isTangent_tangent R)).pd_iff,
      Herm.push_block, Herm.pd_block_iff]
  rfl

lemma cap_block : (F.block G).cap (A.block B) = F.cap A * G.cap B := by
  rw [((F.isTangent_tangent R).block (G.isTangent_tangent R)).cap_eq, b_block,
      Herm.push_block, Herm.delta_block, gramDet_block, mul_div_mul_comm, mul_mul_mul_comm]
  rfl

variable (s : QIso (ι ⊕ κ) σ)

lemma val_join :
    (s.joinFace F G).val (s.join A B) = s.scale * (F.val A * G.val B) := by
  rw [← lift_block, s.join_eq, val_lift, val_block]

lemma pd_join :
    (s.joinFace F G).PD (s.join A B) ↔ F.PD A ∧ G.PD B := by
  rw [← lift_block, s.join_eq, pd_lift, pd_block]

lemma cap_join :
    (s.joinFace F G).cap (s.join A B) = s.scale * (F.cap A * G.cap B) := by
  rw [← lift_block, s.join_eq, cap_lift, cap_block]

end OAI.NumberTheory.BSD.Face

namespace OAI.NumberTheory.BSD.Face

open Matrix

section Schur

variable {ι κ σ τ R : Type*} [Fintype ι] [Field R] [StarRing R]

private lemma push_fromBlocks [Fintype κ]
    (A : Herm ι R) (C : Matrix ι κ R) (D : Herm κ R)
    (T : Matrix σ ι R) (U : Matrix τ κ R) :
    (A.fromBlocks C D).push (fromBlocks T 0 0 U) =
      (A.push T).fromBlocks (T * C * Uᴴ) (D.push U) := by
  apply Herm.mat_injective
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_assoc]

private lemma schur_fromBlocks [Fintype κ] [Finite σ] [TrivialStar R]
    (P : Herm σ R) (B : Matrix σ κ R) (D : Herm κ R) (U : Matrix τ κ R) :
    (P.fromBlocks (B * Uᴴ) (D.push U)).schurL =
      (D - P⁻¹.push Bᵀ).push U := by
  change D.push U - P⁻¹.push (B * Uᴴ)ᴴ = _
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Herm.push_sub, Herm.push_push]

private lemma res_fromBlocks
    (P : Herm σ R) (B : Matrix σ τ R) (D : Herm τ R) :
    (P.fromBlocks B D).res Sum.inl = P := rfl

variable [Finite κ] [Finite σ] [LinearOrder R] [StarOrderedRing R]
    {F : Face ι R} {T : Matrix σ ι R}

lemma IsTangent.cap_fromBlocks (h : F.IsTangent T) (G : Face κ R)
    (A : Herm ι R) (C : Matrix ι κ R) (D : Herm κ R) :
    (F.block G).cap (A.fromBlocks C D) =
      F.cap A * G.cap (D - (A.push T)⁻¹.push (T * C)ᵀ) := by
  let := Fintype.ofFinite κ
  have k := G.isTangent_tangent R
  rw [(h.block k).cap_eq, h.cap_eq, k.cap_eq, b_block, gramDet_block, push_fromBlocks,
      Herm.delta_schurL, schur_fromBlocks, res_fromBlocks, mul_div_mul_comm]
  ring

lemma IsTangent.pd_fromBlocks (h : F.IsTangent T) (G : Face κ R)
    (A : Herm ι R) (C : Matrix ι κ R) (D : Herm κ R) :
    (F.block G).PD (A.fromBlocks C D) ↔
      F.PD A ∧ G.PD (D - (A.push T)⁻¹.push (T * C)ᵀ) := by
  rw [← cap_pos_iff, h.cap_fromBlocks, mul_pos_iff,
      or_iff_left_of_imp (fun hn => (not_lt_of_ge (cap_nonneg F A) hn.1).elim),
      cap_pos_iff, cap_pos_iff]

end Schur

end OAI.NumberTheory.BSD.Face
