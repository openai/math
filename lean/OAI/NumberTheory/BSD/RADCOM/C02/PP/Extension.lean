module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Metric
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.OnForms

/-! # Extension to final spaces -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP



/-! ## Lipschitz extension helpers -/

section
variable {α β γ : Type*} [MetricSpace β] [MetricSpace γ]

structure Fill (i : α → β) (f : α → γ) where
  val : β → γ
  continuous : Continuous val
  map (x) : val (i x) = f x

variable [CompleteSpace γ] {i : α → β}

def fill (hi : DenseRange i) (f : α → γ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ x y, dist (f x) (f y) ≤ K * dist (i x) (i y)) : Fill i f := by
  let := PseudoMetricSpace.induced i inferInstance
  have hui : Isometry i := Isometry.of_dist_eq (fun _ _ => rfl)
  have hl : LipschitzWith ⟨K,hK⟩ f := LipschitzWith.of_dist_le_mul h
  have he := (uniformContinuous_uniformly_extend hui.isUniformInducing hi
    hl.uniformContinuous).continuous
  exact ⟨_, he, fun x => IsDenseInducing.extend_eq _ hl.continuous x⟩

def fillSq (hi : DenseRange i) (f : α → γ) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ x y, a * dist (f x) (f y) ^ 2 ≤ b * dist (i x) (i y) ^ 2) : Fill i f :=
  fill hi f (Real.sqrt (b/a)) (Real.sqrt_nonneg _) fun x y => by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
    rw [mul_pow, Real.sq_sqrt (div_nonneg hb ha.le), div_mul_eq_mul_div, le_div_iff₀' ha]
    exact h x y

end

section
variable {α β γ δ A B C D : Type*}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
variable {f : α → A} {g : β → B} {h : γ → C} {k : δ → D}

lemma extend₂ (hf : DenseRange f) (hg : DenseRange g)
    {P : A → B → Prop} (hc : IsClosed {x : A × B | P x.1 x.2})
    (hp : ∀ a b, P (f a) (g b)) (x y) : P x y :=
  (hf.prodMap hg).induction_on
    (p := fun x => P x.1 x.2) (x,y) hc (fun _ => hp ..)

lemma extend₃ (hf : DenseRange f) (hg : DenseRange g) (hh : DenseRange h)
    {P : A → B → C → Prop} (hc : IsClosed {x : A × B × C | P x.1 x.2.1 x.2.2})
    (hp : ∀ a b c, P (f a) (g b) (h c)) (x y z) : P x y z :=
  (hf.prodMap (hg.prodMap hh)).induction_on
    (p := fun x => P x.1 x.2.1 x.2.2) (x,y,z) hc (fun _ => hp ..)

lemma extend₄ (hf : DenseRange f) (hg : DenseRange g) (hh : DenseRange h) (hk : DenseRange k)
    {P : A → B → C → D → Prop} (hc : IsClosed {x : A × B × C × D | P x.1 x.2.1 x.2.2.1 x.2.2.2})
    (hp : ∀ a b c d, P (f a) (g b) (h c) (k d)) (x y z w) : P x y z w :=
  (hf.prodMap (hg.prodMap (hh.prodMap hk))).induction_on
    (p := fun x => P x.1 x.2.1 x.2.2.1 x.2.2.2) (x,y,z,w) hc (fun _ => hp ..)

end


namespace Target
open OAI.NumberTheory.HeckeWeil.AR Layout Obj

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws]

lemma densePut : DenseRange (put (E := E) (A := A) (L := L)) :=
  (reach_final E).denseRange

lemma extend₁ {p : Space E A L → Prop} (h : IsClosed {x | p x})
    (k : ∀ P, p (put P)) (x) : p x :=
  densePut.induction_on x h k

lemma dist_put (P Q : Obj E A L) :
    dist (put P) (put Q) = (reach_final E).d P Q := rfl
lemma put_zero : put (0 : Obj E A L) = 0 := (reach_final E).map_zero
lemma put_inf (P Q : Obj E A L) : put (P ⊓ Q) = put P ⊓ put Q :=
  (reach_final E).map_inf ..
lemma put_sup (P Q : Obj E A L) : put (P ⊔ Q) = put P ⊔ put Q :=
  (reach_final E).map_sup ..
lemma put_lift (P : Obj E A L) (t) : put (P.lift t) = shift (put P) t :=
  (reach_final E).map_lift ..
lemma put_len (P : Obj E A L) : len (put P) = finalVal E P := (reach_final E).len_map _
lemma put_mono {P Q : Obj E A L} (h : P ≤ Q) : put P ≤ put Q := (reach_final E).map_mono h

/-! ## Operations -/

def motionFill (e : Iso A B) (r : L.Hom M) :
    Fill put (fun P : Obj E A L => put (P.move e r)) :=
  fill densePut _ 1 zero_le_one (fun _ _ => by
    rw [one_mul, dist_put, dist_put, Reach.d_move])

def motion (e : Iso A B) (r : L.Hom M) : Space E A L → Space E B M :=
  (motionFill e r).val

abbrev act (g : A.Gate B) (r : L.Hom M) : Space E A L → Space E B M :=
  motion (.gate g) r

lemma motion_put (e : Iso A B) (r : L.Hom M) (P : Obj E A L) :
    motion e r (put P) = put (P.move e r) :=
  (motionFill e r).map _

lemma act_put (g : A.Gate B) (r : L.Hom M) (P : Obj E A L) :
    act g r (put P) = put (P.gate g r) :=
  motion_put ..

def tensorFill :
    Fill (Prod.map put put) (fun x : Obj E A L × Obj E B M => put (x.1.ten x.2)) :=
  fill (densePut.prodMap densePut) _ 2 (by norm_num) fun ⟨P,Q⟩ ⟨R,S⟩ => by
    refine (dist_triangle _ (put (P.ten S)) _).trans ?_
    dsimp
    rw [dist_put, dist_put, d_ten, ten_d, Prod.dist_eq, two_mul]
    exact add_le_add (le_max_right ..) (le_max_left ..)

def tensor (x : Space E A L) (y : Space E B M) : Space E (A.prod B) (L ++ₗ M) :=
  tensorFill.val (x, y)

lemma tensor_put (P : Obj E A L) (Q : Obj E B M) :
    tensor (put P) (put Q) = put (P.ten Q) :=
  tensorFill.map (P,Q)

def plusFill (b : Bal A B) :
    Fill (Prod.map put put) (fun x : Obj E A L × Obj E B L => put (x.1.sum b x.2)) :=
  fillSq (densePut.prodMap densePut) _ (mass (A.sum B)) (mass (A.sum B))
    (mass_pos _) (mass_pos _).le fun ⟨P,Q⟩ ⟨R,S⟩ => by
      dsimp
      rw [dist_put, Reach.d_sum, mass_sum, add_mul, Prod.dist_eq, ← dist_put, ← dist_put]
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ dist_nonneg (le_max_left ..) _) (mass_pos A).le)
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ dist_nonneg (le_max_right ..) _) (mass_pos B).le)

def plus (b : Bal A B) (x : Space E A L) (y : Space E B L) : Space E (A.sum B) L :=
  (plusFill b).val (x, y)

lemma plus_put (b : Bal A B) (P : Obj E A L) (Q : Obj E B L) :
    plus b (put P) (put Q) = put (P.sum b Q) :=
  (plusFill b).map (P,Q)

def leftFill (b : Bal A B) :
    Fill put (fun P : Obj E (A.sum B) L => put (P.proj (.std b))) :=
  fillSq densePut _ _ _ (mass_pos _) (mass_pos _).le fun _ _ => Reach.d_proj ..

def rightFill (b : Bal A B) :
    Fill put (fun P : Obj E (A.sum B) L => put (P.ker (.std b))) :=
  fillSq densePut _ _ _ (mass_pos _) (mass_pos _).le fun _ _ => Reach.d_ker ..

def left (b : Bal A B) : Space E (A.sum B) L → Space E A L := (leftFill b).val
def right (b : Bal A B) : Space E (A.sum B) L → Space E B L := (rightFill b).val

lemma left_put (b : Bal A B) (P : Obj E (A.sum B) L) :
    left b (put P) = put (P.proj (.std b)) := (leftFill b).map _
lemma right_put (b : Bal A B) (P : Obj E (A.sum B) L) :
    right b (put P) = put (P.ker (.std b)) := (rightFill b).map _

lemma continuous_motion (e : Iso A B) (r : L.Hom M) :
    Continuous (motion (E := E) e r) :=
  (motionFill e r).continuous

lemma continuous_act (g : A.Gate B) (r : L.Hom M) :
    Continuous (act (E := E) g r) :=
  continuous_motion ..

lemma continuous_left (b : Bal A B) :
    Continuous (left (E := E) (L := L) b) := (leftFill b).continuous

lemma continuous_right (b : Bal A B) :
    Continuous (right (E := E) (L := L) b) := (rightFill b).continuous

variable {α : Type*} [TopologicalSpace α]

lemma continuous_tensor {x : α → Space E A L} {y : α → Space E B M}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a => tensor (x a) (y a)) :=
  tensorFill.continuous.comp (hx.prodMk hy)

lemma continuous_plus (b : Bal A B)
    {x : α → Space E A L} {y : α → Space E B L} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a => plus b (x a) (y a)) :=
  (plusFill b).continuous.comp (hx.prodMk hy)

/-! ## Motion -/

lemma motion_dist (e : Iso A B) (r : L.Hom M) :
    ∀ x y : Space E A L, dist (motion e r x) (motion e r y) = dist x y := by
  refine extend₂ densePut densePut (isClosed_eq ?_ ?_) ?_
  · exact ((continuous_motion ..).comp continuous_fst).dist
      ((continuous_motion ..).comp continuous_snd)
  · exact continuous_fst.dist continuous_snd
  · intro P Q
    rw [motion_put, motion_put, dist_put, dist_put, Reach.d_move]

lemma motion_isometry (e : Iso A B) (r : L.Hom M) :
    Isometry (motion (E := E) e r) :=
  Isometry.of_dist_eq (motion_dist e r)

lemma motion_inf (e : Iso A B) (r : L.Hom M) :
    ∀ x y : Space E A L, motion e r (x ⊓ y) = motion e r x ⊓ motion e r y := by
  refine extend₂ densePut densePut (isClosed_eq ?_ ?_) ?_
  · exact (continuous_motion ..).comp (continuous_fst.inf continuous_snd)
  · exact ((continuous_motion ..).comp continuous_fst).inf
      ((continuous_motion ..).comp continuous_snd)
  · intro P Q
    rw [← put_inf, motion_put, motion_put, motion_put, move_inf, put_inf]

lemma motion_sup (e : Iso A B) (r : L.Hom M) :
    ∀ x y : Space E A L, motion e r (x ⊔ y) = motion e r x ⊔ motion e r y := by
  refine extend₂ densePut densePut (isClosed_eq ?_ ?_) ?_
  · exact (continuous_motion ..).comp (continuous_fst.sup continuous_snd)
  · exact ((continuous_motion ..).comp continuous_fst).sup
      ((continuous_motion ..).comp continuous_snd)
  · intro P Q
    rw [← put_sup, motion_put, motion_put, motion_put, move_sup, put_sup]

lemma motion_shift (e : Iso A B) (r : L.Hom M) (x : Space E A L) (t) :
    motion e r (shift x t) = shift (motion e r x) t := by
  revert x
  refine extend₁ (isClosed_eq ?_ ?_) ?_
  · exact (continuous_motion ..).comp (continuous_id.shift continuous_const)
  · exact (continuous_motion ..).shift continuous_const
  · intro P
    rw [← put_lift, motion_put, motion_put, move_lift, put_lift]

lemma motion_zero (e : Iso A B) (r : L.Hom M) :
    motion e r (0 : Space E A L) = 0 := by
  rw [← put_zero, motion_put, move_zero, put_zero]

lemma act_id : ∀ x : Space E A L, act (.refl A) (.refl L) x = x := by
  refine extend₁ (isClosed_eq (continuous_act ..) continuous_id) ?_
  intro P
  rw [act_put, gate_id]

lemma act_trans (g : A.Gate B) (h : B.Gate C) (r : L.Hom M) (s : M.Hom N) :
    ∀ x : Space E A L, act (g.trans h) (r.trans s) x = act h s (act g r x) := by
  refine extend₁ (isClosed_eq (continuous_act ..)
    ((continuous_act ..).comp (continuous_act ..))) ?_
  intro P
  rw [act_put, act_put, act_put, gate_trans]

lemma tensor_zero : tensor (0 : Space E A L) (0 : Space E B M) = 0 := by
  rw [← put_zero, ← put_zero (A := B), tensor_put, ten_zero, put_zero]

lemma tensor_unit :
    ∀ x : Space E A L, act (.runit A) (.right L) (tensor x 0) = x := by
  refine extend₁ (isClosed_eq ((continuous_act ..).comp
    (continuous_tensor continuous_id continuous_const)) continuous_id) ?_
  intro P
  rw [← put_zero, tensor_put, act_put, ten_unit]

lemma tensor_swap :
    ∀ (x : Space E A L) (y : Space E B M),
      act (.swap A B) (.swap L M) (tensor x y) = tensor y x := by
  refine extend₂ densePut densePut (isClosed_eq
    ((continuous_act ..).comp (continuous_tensor continuous_fst continuous_snd))
    (continuous_tensor continuous_snd continuous_fst)) ?_
  intro P Q
  rw [tensor_put, tensor_put, act_put, swap]

lemma tensor_act (g : A.Gate C) (h : B.Gate D)
    {L' M' : Layout τ} (r : L.Hom L') (s : M.Hom M') :
    ∀ (x : Space E A L) (y : Space E B M),
      act (g.prod h) (r.append s) (tensor x y) = tensor (act g r x) (act h s y) := by
  refine extend₂ densePut densePut (isClosed_eq
    ((continuous_act ..).comp (continuous_tensor continuous_fst continuous_snd))
    (continuous_tensor ((continuous_act ..).comp continuous_fst)
      ((continuous_act ..).comp continuous_snd))) ?_
  intro P Q
  rw [tensor_put, act_put, act_put, act_put, tensor_put, gate_prod]

lemma tensor_assoc :
    ∀ (x : Space E A L) (y : Space E B M) (z : Space E C N),
      act (.assoc A B C) (.assoc L M N) (tensor (tensor x y) z) = tensor x (tensor y z) := by
  refine extend₃ densePut densePut densePut (isClosed_eq
    ((continuous_act ..).comp (continuous_tensor
      (continuous_tensor continuous_fst continuous_snd.fst) continuous_snd.snd))
    (continuous_tensor continuous_fst
      (continuous_tensor continuous_snd.fst continuous_snd.snd))) ?_
  intro P Q R
  rw [tensor_put, tensor_put, tensor_put, tensor_put, act_put, ten_assoc]

lemma tensor_dist :
    ∀ (x x' : Space E A L) (y : Space E B M),
      dist (tensor x y) (tensor x' y) = dist x x' := by
  refine extend₃ densePut densePut densePut (isClosed_eq
    ((continuous_tensor continuous_fst continuous_snd.snd).dist
      (continuous_tensor continuous_snd.fst continuous_snd.snd))
    (continuous_fst.dist continuous_snd.fst)) ?_
  intro P P' Q
  rw [tensor_put, tensor_put, dist_put, dist_put, ten_d]

lemma tensor_shift (x : Space E A L) (t) (y : Space E B M) :
    tensor (shift x t) y = shift (tensor x y) t := by
  revert x y
  refine extend₂ densePut densePut (isClosed_eq
    (continuous_tensor (continuous_fst.shift continuous_const) continuous_snd)
    ((continuous_tensor continuous_fst continuous_snd).shift continuous_const)) ?_
  intro P Q
  rw [← put_lift, tensor_put, tensor_put, lift_ten, put_lift]

lemma tensor_inf :
    ∀ (x : Space E A L) (y y' : Space E B M),
      tensor x (y ⊓ y') = tensor x y ⊓ tensor x y' := by
  refine extend₃ densePut densePut densePut (isClosed_eq
    (continuous_tensor continuous_fst (continuous_snd.fst.inf continuous_snd.snd))
    ((continuous_tensor continuous_fst continuous_snd.fst).inf
      (continuous_tensor continuous_fst continuous_snd.snd))) ?_
  intro P Q Q'
  rw [← put_inf, tensor_put, tensor_put, tensor_put, ten_inf, put_inf]

lemma act_inf (g : A.Gate B) (r : L.Hom M) (x y : Space E A L) :
    act g r (x ⊓ y) = act g r x ⊓ act g r y := motion_inf ..

lemma inf_tensor (x x' : Space E A L) (y : Space E B M) :
    tensor (x ⊓ x') y = tensor x y ⊓ tensor x' y := by
  rw [← tensor_swap y, tensor_inf, act_inf, tensor_swap, tensor_swap]

lemma tensor_sup :
    ∀ (x : Space E A L) (y y' : Space E B M),
      tensor x (y ⊔ y') = tensor x y ⊔ tensor x y' := by
  refine extend₃ densePut densePut densePut (isClosed_eq
    (continuous_tensor continuous_fst (continuous_snd.fst.sup continuous_snd.snd))
    ((continuous_tensor continuous_fst continuous_snd.fst).sup
      (continuous_tensor continuous_fst continuous_snd.snd))) ?_
  intro P Q Q'
  rw [← put_sup, tensor_put, tensor_put, tensor_put, ten_sup, put_sup]

lemma act_sup (g : A.Gate B) (r : L.Hom M) (x y : Space E A L) :
    act g r (x ⊔ y) = act g r x ⊔ act g r y := motion_sup ..

lemma sup_tensor (x x' : Space E A L) (y : Space E B M) :
    tensor (x ⊔ x') y = tensor x y ⊔ tensor x' y := by
  rw [← tensor_swap y, tensor_sup, act_sup, tensor_swap, tensor_swap]

/-! ## Plus -/

lemma plus_zero (b : Bal A B) : plus b (0 : Space E A L) 0 = 0 := by
  rw [← put_zero, ← put_zero (A := B), plus_put, sum_zero, put_zero]

lemma plus_shift (b : Bal A B) (x : Space E A L) (y : Space E B L) (t) :
    plus b (shift x t) (shift y t) = shift (plus b x y) t := by
  revert x y
  refine extend₂ densePut densePut (isClosed_eq
    (continuous_plus b (continuous_fst.shift continuous_const)
      (continuous_snd.shift continuous_const))
    ((continuous_plus b continuous_fst continuous_snd).shift continuous_const)) ?_
  intro P Q
  rw [← put_lift, ← put_lift, plus_put, plus_put, sum_lift, put_lift]

lemma plus_len (b : Bal A B) :
    ∀ (x : Space E A L) (y : Space E B L),
      mass (A.sum B) * len (plus b x y) = mass A * len x + mass B * len y := by
  refine extend₂ densePut densePut (isClosed_eq
    (continuous_const.mul (continuous_plus b continuous_fst continuous_snd).len)
    ((continuous_const.mul continuous_fst.len).add (continuous_const.mul continuous_snd.len))) ?_
  intro P Q
  rw [plus_put, put_len, put_len, put_len, (regular_final E).sum_eq]

lemma plus_inf (b : Bal A B) :
    ∀ (x x' : Space E A L) (y y' : Space E B L),
      plus b (x ⊓ x') (y ⊓ y') = plus b x y ⊓ plus b x' y' := by
  refine extend₄ densePut densePut densePut densePut (isClosed_eq
    (continuous_plus b (continuous_fst.inf continuous_snd.fst)
      (continuous_snd.snd.fst.inf continuous_snd.snd.snd))
    ((continuous_plus b continuous_fst continuous_snd.snd.fst).inf
      (continuous_plus b continuous_snd.fst continuous_snd.snd.snd))) ?_
  intro P P' Q Q'
  rw [← put_inf, ← put_inf, plus_put, plus_put, plus_put, sum_inf, put_inf]

lemma plus_dist (b : Bal A B) :
    ∀ (x x' : Space E A L) (y y' : Space E B L),
      mass (A.sum B) * dist (plus b x y) (plus b x' y') ^ 2 =
        mass A * dist x x' ^ 2 + mass B * dist y y' ^ 2 := by
  refine extend₄ densePut densePut densePut densePut (isClosed_eq
    (continuous_const.mul (((continuous_plus b continuous_fst continuous_snd.snd.fst).dist
      (continuous_plus b continuous_snd.fst continuous_snd.snd.snd)).pow _))
    ((continuous_const.mul ((continuous_fst.dist continuous_snd.fst).pow _)).add
      (continuous_const.mul ((continuous_snd.snd.fst.dist continuous_snd.snd.snd).pow _)))) ?_
  intro P P' Q Q'
  rw [plus_put, plus_put, dist_put, dist_put, dist_put, Reach.d_sum]

lemma tensor_plus (b : Bal A B) :
    ∀ (x : Space E A L) (y : Space E B L) (t : Space E C M),
      motion (.prodAdd C A B) (.refl _) (tensor t (plus b x y)) =
        plus (Bal.rfl.prod b) (tensor t x) (tensor t y) := by
  refine extend₃ densePut densePut densePut (isClosed_eq
    ((continuous_motion ..).comp (continuous_tensor continuous_snd.snd
      (continuous_plus b continuous_fst continuous_snd.fst)))
    (continuous_plus _ (continuous_tensor continuous_snd.snd continuous_fst)
      (continuous_tensor continuous_snd.snd continuous_snd.fst))) ?_
  intro P Q T
  rw [plus_put, tensor_put, tensor_put, tensor_put, plus_put, motion_put,
    move_refl_right, ten_sum]

lemma plus_mix (b : Bal A B)
    (x x' : Space E A L) (y y' : Space E B L) (u v : Space E C M) :
    mass (A.sum B) * dist (tensor u (plus b x y)) (tensor v (plus b x' y')) ^ 2 =
      mass A * dist (tensor u x) (tensor v x') ^ 2 +
      mass B * dist (tensor u y) (tensor v y') ^ 2 := by
  apply mul_left_cancel₀ (mass_ne C)
  rw [← motion_dist (.prodAdd C A B) (.refl _), tensor_plus, tensor_plus]
  simpa only [mass_sum, mass_prod, mul_add, mul_assoc, add_mul] using
    plus_dist (Bal.rfl.prod b) (tensor u x) (tensor v x') (tensor u y) (tensor v y')

/-! ## Density between given bounds -/

lemma extend_interval {p : Space E A L → Prop} {lo hi : Obj E A L}
    (h : IsClosed {x | p x}) (le : lo ≤ hi)
    (k : ∀ P, lo ≤ P → P ≤ hi → p (put P))
    (x) (lower : put lo ≤ x) (upper : x ≤ put hi) : p x := by
  have a : ∀ y, p (y ⊓ put hi ⊔ put lo) := by
    refine extend₁ (h.preimage
      ((continuous_id.inf (continuous_const (y := put hi))).sup
        (continuous_const (y := put lo)))) ?_
    intro P
    rw [← put_inf, ← put_sup]
    exact k _ le_sup_right (sup_le inf_le_right le)
  simpa only [inf_eq_left.mpr upper, sup_eq_left.mpr lower] using a x

lemma put_anchor (t : ℝ) :
    put ((0 : Obj E A L).lift t) = anchor t := by rw [anchor, put_lift, put_zero]

lemma split (b : Bal A B) {s t : ℝ} (z : Space E (A.sum B) L)
    (h : InCap s t z) :
    z ⊔ plus b (anchor s) (anchor t) = plus b (left b z) (anchor t) ∧
    z ⊓ plus b (anchor s) (anchor t) = plus b (anchor s) (right b z) := by
  have st := len_mono (h.1.trans h.2)
  rw [anchor, anchor, len_shift, len_shift, (reach_final E).rate_one,
    one_mul, one_mul, add_le_add_iff_left] at st
  rw [InCap, ← put_anchor, ← put_anchor] at h
  obtain ⟨hl,hu⟩ := h
  revert z
  refine extend_interval ?_ (lift_mono 0 st) ?_
  · exact (isClosed_eq (continuous_id.sup continuous_const)
      (continuous_plus _ (continuous_left _) continuous_const)).inter
      (isClosed_eq (continuous_id.inf continuous_const)
        (continuous_plus _ continuous_const (continuous_right _)))
  · intro P hp hp'
    rw [← sum_zero b, ← sum_lift] at hp hp'
    rw [← put_anchor, ← put_anchor, left_put, right_put,
      plus_put, plus_put, plus_put, ← put_sup, ← put_inf]
    exact ⟨congrArg put (splitting hp hp').1, congrArg put (splitting hp hp').2⟩

end Target
end OAI.NumberTheory.BSD.RADCOM.PP
