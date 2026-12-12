import OAI.Geometry.Manifold.Surface

/-!
Alternating arcs parametrize the boundary circle of each polygon. The collar formulas agree with
these parametrizations on both sides of each endpoint.
-/

namespace OAI.Geometry.ExoticSphere.BoundaryFraming

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface
open Real
open scoped ContDiff
noncomputable section
namespace ArcCoordinates
variable {n : ℕ} {x y : ℝ} {a b : ClosedBand}

abbrev ArcIndex (n : ℕ) := Fin (n+1)

abbrev next {n} : Equiv.Perm (ArcIndex n) := finRotate (n+1)

def arcCount (n : ℕ) : ℝ := 2*(n+1)

def angularStep (n : ℕ) : ℝ := 2*π / arcCount n

def circleParam (n : ℕ) (x : ℝ) := Circle.exp (angularStep n*x)

lemma arcCount_pos (n) : 0 < arcCount n := by unfold arcCount; positivity

lemma angularStep_pos (n) : 0 < angularStep n := by unfold angularStep; positivity [arcCount_pos n]

lemma angularStep_mul_arcCount (n) : angularStep n*arcCount n = 2*π :=
  div_mul_cancel₀ _ (arcCount_pos _).ne'

lemma circleParam_periodic (n v) : circleParam n (arcCount n+v) = circleParam n v := by
  unfold circleParam; rw [mul_add, angularStep_mul_arcCount, Circle.exp_add, Circle.exp_two_pi, one_mul]

lemma circleParam_zero (n) : circleParam n 0 = 1 := by unfold circleParam; simp

lemma localDiffeomorph_circleParam : realLine.LocalDiffeo circleStructure (circleParam n) := by
  rw [show circleParam n = Circle.exp ∘ (affine (angularStep n) 0
        (angularStep_pos _).ne') from funext fun u => congrArg Circle.exp (add_zero _).symm]
  exact SmoothStructure.LocalDiffeo.comp (affine _ _ _).isLocalDiffeomorph
    isLocalDiffeomorph_circle_exp

private lemma injOn_circleParam_Ico : InjOn (circleParam n) (Ico 0 (arcCount n)) := by
  intro x hx y hy k
  have h {x} (p : x ∈ Ico 0 (arcCount n)) : angularStep n*x ∈ Ico 0 (2*π) :=
    ⟨mul_nonneg (angularStep_pos _).le p.1, (mul_lt_mul_of_pos_left p.2 (angularStep_pos _)).trans_eq (angularStep_mul_arcCount _)⟩
  exact mul_left_cancel₀ (angularStep_pos _).ne' ((Circle.exp_injOn_Ico (a := 0) (b := 2*π)
        (by rw [sub_zero])) (h hx) (h hy) k)

private lemma injOn_circleParam_Ioc : InjOn (circleParam n) (Ioc 0 (arcCount n)) := by
  intro x hx y hy k
  have h {x} (p : x ∈ Ioc 0 (arcCount n)) : angularStep n*x ∈ Ioc 0 (2*π) :=
    ⟨mul_pos (angularStep_pos n) p.1, (mul_le_mul_of_nonneg_left p.2 (angularStep_pos _).le).trans_eq (angularStep_mul_arcCount _)⟩
  exact mul_left_cancel₀ (angularStep_pos _).ne' ((Circle.exp_injOn_Ioc (a := 0) (b := 2*π)
        (by rw [sub_zero])) (h hx) (h hy) k)

variable (i j : ArcIndex n)

def index (i : ArcIndex n) : ℝ := i.val

def offset (i : ArcIndex n) : ℝ := 2*index i

def normalizedParam (x : ClosedBand) : ℝ := (x.val+1)/2

lemma normalizedParam_mem (a : ClosedBand) : 0 ≤ normalizedParam a ∧ normalizedParam a ≤ 1 := by
  unfold normalizedParam; constructor <;> linarith only [a.2.1, a.2.2]

lemma index_le : index i ≤ n := by unfold index; exact_mod_cast (show i.val ≤ n by omega)

lemma index_nonneg : 0 ≤ index i := by unfold index; positivity

lemma offset_nonneg : 0 ≤ offset i := by unfold offset; linarith only [index_nonneg i]

lemma offset_le : offset i ≤ arcCount n-2 := by unfold offset arcCount; linarith only [index_le i]

lemma normalizedParam_injective : Injective normalizedParam :=
  fun x y e => Subtype.ext (by linarith only [show (x.val+1)/2 = (y.val+1)/2 from e])

@[simp] lemma normalizedParam_left : normalizedParam (ClosedBand.left 0) = 0 := by
  rw [normalizedParam, ClosedBand.left_val]; norm_num

@[simp] lemma normalizedParam_right : normalizedParam (ClosedBand.right 0) = 1 := by
  rw [normalizedParam, ClosedBand.right_val]; norm_num

lemma normalizedParam_surjective (x : ℝ) (h : x ∈ Icc (0 : ℝ) 1) : ∃ y, normalizedParam y = x := by
  refine ⟨⟨2*x-1, by linarith only [show 0 ≤ x from h.1], by linarith only [show x ≤ 1 from h.2]⟩,
      ?_⟩
  change ((_ -1+1 : ℝ)/2) = _; ring

@[simp] lemma offset_first : offset (0 : ArcIndex n) = 0 := by simp [offset, index]

lemma offset_last (h : i.val = n) : offset i+2 = arcCount n := by
  unfold offset index arcCount; rw [h]; ring

lemma offset_next (h : i.val < n) : offset (next i) = offset i+2 := by
  cases i with
  | mk x e => unfold next offset index; rw [finRotate_of_lt (show x<n from h)]; simp only [Nat.cast_add, Nat.cast_one]; ring

lemma next_last (h : i.val = n) : next i = 0 := by
  obtain E : i = Fin.last n := Fin.ext h; exact E ▸ finRotate_last

lemma circleParam_next (v : ℝ) :
    circleParam n (offset i+2+v) = circleParam n (offset (next i)+v) := by
  by_cases I : i.val = n; rw [next_last i I, offset_first, zero_add, offset_last i I, circleParam_periodic]; rw [offset_next i (by omega)]

variable (x : ClosedBand)

def pieceArc (i : ArcIndex n) (x : ClosedBand) := circleParam n (offset i + normalizedParam x)

def bandArc (i : ArcIndex n) (x : ClosedBand) := circleParam n (offset i+1+normalizedParam x)

lemma pieceParam_mem : (offset i+normalizedParam x) ∈ Ico 0 (arcCount n) :=
  ⟨add_nonneg (offset_nonneg _) (normalizedParam_mem
        x).1, by linarith only [offset_le i, (normalizedParam_mem x).2]⟩

lemma bandParam_mem : (offset i+1+normalizedParam x) ∈ Ioc 0 (arcCount n) :=
  ⟨by linarith only [offset_nonneg i, (normalizedParam_mem x).1], by linarith only [offset_le i, (normalizedParam_mem x).2]⟩

lemma offset_separated (h : i < j) : offset i+2 ≤ offset j := by
  have l : index i+1 ≤ index j := by unfold index; exact_mod_cast (show i.val+1≤j.val from h)
  unfold offset; linarith only [l]

lemma index_param_injective (h : offset i+normalizedParam a = offset j+normalizedParam b) :
    (i, a) = (j, b) := by
  rcases lt_trichotomy i j with t|t|t <;> try subst t
  · linarith only [offset_separated i j t, h, (normalizedParam_mem a).2, (normalizedParam_mem b).1]
  · exact Prod.ext rfl (normalizedParam_injective (by linarith only [h]))
  linarith only [offset_separated j i t, h, (normalizedParam_mem a).1, (normalizedParam_mem b).2]

lemma pieceArc_injective (k : pieceArc i a = pieceArc j b) : (i, a) = (j, b) :=
  index_param_injective _ _ (injOn_circleParam_Ico (pieceParam_mem ..) (pieceParam_mem ..) k)

lemma bandArc_injective (k : bandArc i a = bandArc j b) : (i, a) = (j, b) :=
  index_param_injective _ _
    (by linarith only [injOn_circleParam_Ioc (bandParam_mem i a) (bandParam_mem j b) k])

lemma pieceArc_eq_bandArc (k : pieceArc i a = bandArc j b) :
    (i = j ∧ a = ClosedBand.right 0 ∧ b = ClosedBand.left 0) ∨ (i = next j ∧ a = ClosedBand.left 0 ∧
        b = ClosedBand.right 0) := by
  by_cases h : (offset j + 1 + normalizedParam b) < arcCount n
  · have H :=
      injOn_circleParam_Ico (pieceParam_mem ..) (show _ from (⟨(bandParam_mem j b).1.le, h⟩ :
            offset j+1+normalizedParam b ∈ Ico 0 (arcCount n))) k
    rcases lt_trichotomy i j with t|t|t
    · linarith only [offset_separated i j t, (normalizedParam_mem a).2, (normalizedParam_mem b).1, H]
    · subst t; left
      refine ⟨rfl, normalizedParam_injective (by rw [normalizedParam_right]; linarith only [H, (normalizedParam_mem a).2, (normalizedParam_mem b).1]), normalizedParam_injective (by rw [normalizedParam_left]; linarith only [H, (normalizedParam_mem a).2, (normalizedParam_mem b).1])⟩
    right; have t' := offset_separated j i t
    have W := offset_next j (by have k : j.val < i.val := t; have k' := i.isLt; omega)
    have K : offset i = offset (next j) := by linarith only [H,t',W,(normalizedParam_mem b).2,(normalizedParam_mem a).1]
    refine ⟨Prod.mk.inj (index_param_injective i (next j) (a := a) (b := a) (by rw [K])) |>.1, normalizedParam_injective (by rw [normalizedParam_left]; linarith only [H, t', (normalizedParam_mem a).1, (normalizedParam_mem b).2]),
             normalizedParam_injective (by rw [normalizedParam_right]; linarith only [H,t',(normalizedParam_mem a).1,(normalizedParam_mem b).2])⟩
  have w : b = ClosedBand.right 0 := normalizedParam_injective (by rw [normalizedParam_right]; push Not at h; linarith only [offset_le j, (normalizedParam_mem b).2, h])
  subst b
  right; have E : (i, a) = (next j, ClosedBand.left 0) := pieceArc_injective i (next j) (k.trans ?_)
  · exact ⟨(Prod.mk.inj E).1, (Prod.mk.inj E).2, rfl⟩
  unfold bandArc pieceArc; rw [normalizedParam_right, normalizedParam_left, add_assoc]; convert! circleParam_next j 0 using 1; congr 1; ring

variable (n) in
lemma circleParam_surjective (a : Circle) : ∃ x ∈ Ico 0 (arcCount n), circleParam n x = a := by
  have f (r : ℝ) (h : 0 ≤ r) (t : r < 2*π) :
      ∃ x ∈ Ico 0 (arcCount n), circleParam n x = Circle.exp r := by
    have e := angularStep_pos n
    refine ⟨r/angularStep n, ⟨div_nonneg h e.le, (div_lt_iff₀ e).mpr ?_⟩, ?_⟩
    · rw [mul_comm, angularStep_mul_arcCount]; exact t
    exact congrArg Circle.exp (by field_simp : angularStep n*(r/angularStep n) = r)
  let r := argument a; have e : Circle.exp r = a := Circle.exp_arg _
  rcases le_or_gt 0 r with k|k
  · obtain ⟨x, w, v⟩ := f r k (by linarith only [pi_pos, show r ≤ π from Complex.arg_le_pi _]); exact ⟨_, w, v.trans e⟩
  obtain ⟨x, w, v⟩ := f (r+2*π) (by linarith only [show -π < r from Complex.neg_pi_lt_arg _, pi_pos]) (by linarith only [k]); exact ⟨_, w, v.trans ((Circle.exp_add_two_pi _).trans e)⟩

variable (n) in
theorem arcs_cover (a : Circle) :
    ∃ (i : ArcIndex n) (x : ClosedBand), pieceArc i x = a ∨ bandArc i x = a := by
  obtain ⟨s, ⟨hs, h⟩, rfl⟩ := circleParam_surjective n a
  let k : ℕ := ⌊s/2⌋₊
  have p : ↑k ≤ s/2 := Nat.floor_le (by positivity )
  have i : s/2 < k+1 := Nat.lt_floor_add_one _
  let z : ArcIndex n := ⟨k, by
    have e : (k:ℝ) < (↑(n+1):ℝ) := by push_cast; unfold arcCount at h; linarith only [p,h]
    exact_mod_cast e⟩
  have E : offset z = 2 * k := rfl
  rcases le_or_gt s (offset z+1) with k|k
  · obtain ⟨u, U⟩ :=
      normalizedParam_surjective (s-offset z) ⟨by linarith only [E, p], by linarith only [k]⟩
    exact ⟨z, u, Or.inl (congrArg (circleParam n) (by linarith only [U] : offset z+normalizedParam u = s))⟩
  obtain ⟨u, U⟩ :=
    normalizedParam_surjective (s-(offset z+1)) ⟨by linarith only [k], by linarith only [i, E]⟩
  exact ⟨z, u, Or.inr (congrArg (circleParam n) (by linarith only [U] : offset z+1+normalizedParam u = s))⟩

def pieceCollar (w : ℝ) := circleParam n (offset i - w/2)

def bandCollar (w : ℝ) := circleParam n (offset i+1+w/2)

lemma normalizedParam_leftHalf (u : Half) : normalizedParam (ClosedBand.left u) = u.val/2 := by
  change ((u.val-1)+1)/2 = _; ring

lemma normalizedParam_rightHalf (u : Half) : normalizedParam (ClosedBand.right u) = 1-u.val/2 := by
  rw [normalizedParam, ClosedBand.right_apply]; ring

lemma pieceCollar_left (u : Half) :
    pieceCollar i (Band.neg u).val = pieceArc i (ClosedBand.left u) := by
  rw [pieceArc, pieceCollar, Band.neg_val, normalizedParam_leftHalf]; ring_nf

lemma pieceCollar_right (u : Half) :
    pieceCollar (next i) (Band.pos u).val = bandArc i (ClosedBand.right u) := by
  rw [pieceCollar, bandArc, sub_eq_add_neg, ← circleParam_next, normalizedParam_rightHalf]; rw [Band.pos_val]; ring_nf

lemma bandCollar_left (u : Half) :
    bandCollar i (Band.neg u).val = pieceArc i (ClosedBand.right u) := by
  rw [pieceArc, bandCollar, Band.neg_val, normalizedParam_rightHalf]; ring_nf

lemma bandCollar_right (u : Half) :
    bandCollar i (Band.pos u).val = bandArc i (ClosedBand.left u) := by
  rw [bandArc, bandCollar, Band.pos_val, normalizedParam_leftHalf]

lemma localDiffeomorph_pieceCollar :
    bandAtlas.LocalDiffeo circleStructure (pieceCollar i ∘ Subtype.val) := by
  rw [show pieceCollar i = circleParam n ∘ (affine (- (1/2)) (offset i) (by norm_num)) from funext
      fun u => congrArg _ (show offset i-u/2=-(1/2)*u+offset i from by ring)]
  exact SmoothStructure.LocalDiffeo.comp (localDiffeo_val (-1) 1) (SmoothStructure.LocalDiffeo.comp
      (affine _ _ _).isLocalDiffeomorph localDiffeomorph_circleParam)

lemma localDiffeomorph_shift (j : ℝ) :
    bandAtlas.LocalDiffeo circleStructure (fun x => circleParam n (offset i+j+x.val/2)) := by
  rw [show (fun x : Band => circleParam n (offset i+j+x.val/2)) = circleParam n ∘
      (affine (1/2) (offset i+j) (by norm_num)) ∘ Subtype.val from
    funext fun x => congrArg _ (show offset i+j+x.val/2=(1/2)*x.val+(offset i+j) from by ring)]
  exact SmoothStructure.LocalDiffeo.comp (localDiffeo_val (-1) 1) (SmoothStructure.LocalDiffeo.comp
      (affine _ _ _).isLocalDiffeomorph localDiffeomorph_circleParam)

lemma localDiffeomorph_bandCollar :
    bandAtlas.LocalDiffeo circleStructure (bandCollar i ∘ Subtype.val) :=
  localDiffeomorph_shift i 1

lemma continuous_pieceArc : Continuous (pieceArc i) := by
  unfold pieceArc circleParam normalizedParam; fun_prop

lemma continuous_bandArc : Continuous (bandArc i) := by
  unfold bandArc circleParam normalizedParam; fun_prop

lemma localDiffeomorph_pieceArc :
    bandAtlas.LocalDiffeo circleStructure (pieceArc i ∘ ClosedBand.into) := by
  rw [show pieceArc i ∘ ClosedBand.into = fun x => circleParam n
      (offset i+(1/2)+x.val/2) from funext fun x => congrArg (circleParam n)
      (show offset i+(x.val+1)/2 = _ from by ring)]
  exact localDiffeomorph_shift i _

lemma localDiffeomorph_bandArc :
    bandAtlas.LocalDiffeo circleStructure (bandArc i ∘ ClosedBand.into) := by
  rw [show bandArc i ∘ ClosedBand.into = fun x => circleParam n (offset i+(3/2)+x.val/2) from funext
      fun x => congrArg (circleParam n) (show offset i+1+(x.val+1)/2 = _ from by ring)]
  exact localDiffeomorph_shift i _

end ArcCoordinates
end

end OAI.Geometry.ExoticSphere.BoundaryFraming
