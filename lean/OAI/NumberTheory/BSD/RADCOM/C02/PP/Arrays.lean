module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Web
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Stacks

/-! # Stacks and mixing on the web -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

namespace Target
open OAI.NumberTheory.HeckeWeil.AR

open OAI.NumberTheory.HeckeWeil.G Layout

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C Z : Rows ι} {L M N : Layout τ}
variable (I J : Slots)
variable {E : Env X} [E.Laws]

lemma act_dist (g : A.Gate B) (r : L.Hom M) (x y : Space E A L) :
    dist (act g r x) (act g r y) = dist x y := motion_dist ..

lemma put_stack_aux (P Q : I → Obj E A L) :
    mass (arrayRows I A) * dist (put (Obj.stack I P)) (put (Obj.stack I Q)) ^ 2 =
      ∑ j, mass A * dist (put (P j)) (put (Q j)) ^ 2 := by
  induction I using slots_induction with
  | base I e =>
    rw [Obj.stack_base I _ e, Obj.stack_base I _ e, ← act_put, ← act_put,
      act_dist, slots_base I e, ← (Iso.gate (arrayBase I A e)).mass_eq]
  | step I J e ih =>
    rw [Obj.stack_step I J _ e, Obj.stack_step I J _ e, ← act_put, ← act_put,
      act_dist, slots_step I J e, ← (Iso.gate (arrayStep I J A e)).mass_eq,
      ← plus_put, ← plus_put, plus_dist, ih]

lemma put_stack_dist (P Q : I → Obj E A L) :
    Fintype.card I * dist (put (Obj.stack I P)) (put (Obj.stack I Q)) ^ 2 =
      ∑ j, dist (put (P j)) (put (Q j)) ^ 2 := by
  apply mul_left_cancel₀ (mass_ne A)
  rw [← mul_assoc, mul_comm (mass A), ← mass_array, put_stack_aux, ← Finset.mul_sum]

lemma denseArray : DenseRange (fun P : I → Obj E A L => fun j => put (P j)) :=
  DenseRange.piMap (f := fun _ => put) (fun _ => densePut)

def arrayFill : Fill (fun P : I → Obj E A L => fun j => put (P j))
    (fun P => put (Obj.stack I P)) :=
  fillSq (denseArray I) _ (Fintype.card I) (Fintype.card I)
    (Nat.cast_pos.mpr Fintype.card_pos) (by positivity) fun P Q => by
      rw [put_stack_dist, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist (fun j => put (P j)) (fun j => put (Q j)) j) _

def array : (I → Space E A L) → Space E (arrayRows I A) L :=
  (arrayFill I).val

lemma array_put (P : I → Obj E A L) :
    array I (fun j => put (P j)) = put (Obj.stack I P) :=
  (arrayFill I).map _

lemma continuous_array : Continuous (array I (E := E) (A := A) (L := L)) :=
  (arrayFill I).continuous

lemma continuous_pack {α : Type*} [TopologicalSpace α] {x : α → I → Space E A L}
    (hx : ∀ j, Continuous (fun a => x a j)) :
    Continuous (fun a => array I (x a)) :=
  (continuous_array I).comp (continuous_pi hx)

lemma extend_array {p : (I → Space E A L) → Prop} (h : IsClosed {x | p x})
    (k : ∀ P : I → Obj E A L, p (fun j => put (P j))) (x) : p x :=
  (denseArray I).induction_on x h k

lemma array_inf : ∀ x y : I → Space E A L,
    array I (fun j => x j ⊓ y j) = array I x ⊓ array I y := by
  refine extend₂ (denseArray I) (denseArray I) (isClosed_eq ?_ ?_) ?_
  · exact continuous_pack I (fun j => ((continuous_apply j).comp continuous_fst).inf
      ((continuous_apply j).comp continuous_snd))
  · exact ((continuous_array I).comp continuous_fst).inf
      ((continuous_array I).comp continuous_snd)
  · intro P Q
    simp only [← put_inf, array_put, Obj.stack_inf]

lemma array_sup : ∀ x y : I → Space E A L,
    array I (fun j => x j ⊔ y j) = array I x ⊔ array I y := by
  refine extend₂ (denseArray I) (denseArray I) (isClosed_eq ?_ ?_) ?_
  · exact continuous_pack I (fun j => ((continuous_apply j).comp continuous_fst).sup
      ((continuous_apply j).comp continuous_snd))
  · exact ((continuous_array I).comp continuous_fst).sup
      ((continuous_array I).comp continuous_snd)
  · intro P Q
    simp only [← put_sup, array_put, Obj.stack_sup]

lemma array_shift (x : I → Space E A L) (t) :
    array I (fun j => shift (x j) t) = shift (array I x) t := by
  revert x
  refine extend_array I (isClosed_eq ?_ ?_) ?_
  · exact continuous_pack I (fun j => (continuous_apply j).shift continuous_const)
  · exact (continuous_array I).shift continuous_const
  · intro P
    simp only [← put_lift, array_put, Obj.stack_lift]

lemma array_dist : ∀ x y : I → Space E A L,
    dist (array I x) (array I y) ^ 2 = (∑ j, dist (x j) (y j) ^ 2) / Fintype.card I := by
  refine extend₂ (denseArray I) (denseArray I) (isClosed_eq ?_ ?_) ?_
  · exact (((continuous_array I).comp continuous_fst).dist
      ((continuous_array I).comp continuous_snd)).pow _
  · refine Continuous.div_const (continuous_finsetSum _ (fun j _ => ?_)) _
    exact (((continuous_apply j).comp continuous_fst).dist
      ((continuous_apply j).comp continuous_snd)).pow _
  · intro P Q
    rw [array_put, array_put, eq_div_iff (Nat.cast_pos.mpr Fintype.card_pos).ne',
      mul_comm, put_stack_dist]

lemma ctrl_array (g : I → A.Gate B) (r : L.Hom M) : ∀ x : I → Space E A L,
    act (.ctrl I g) r (array I x) = array I (fun j => act (g j) r (x j)) := by
  refine extend_array I (isClosed_eq ?_ ?_) ?_
  · exact (continuous_act ..).comp (continuous_array I)
  · exact continuous_pack I (fun j => (continuous_act ..).comp (continuous_apply j))
  · intro P
    simp only [array_put, act_put, Obj.ctrl_stack]

lemma perm_array (e : I ≃ J) : ∀ x : I → Space E A L,
    act (permGate I J A e) (.refl _) (array I x) = array J (fun k => x (e.symm k)) := by
  refine extend_array I (isClosed_eq ?_ ?_) ?_
  · exact (continuous_act ..).comp (continuous_array I)
  · exact continuous_pack J (fun _ => continuous_apply _)
  · intro P
    rw [array_put, act_put, Obj.perm_stack]
    exact (array_put J _).symm

lemma fuse_array (x : I → J → Space E A L) :
    act (fuseGate I J A) (.refl _) (array I (fun i => array J (x i))) =
      array (I.prod J) (fun p => x p.1 p.2) := by
  have d : DenseRange (fun P : I → J → Obj E A L => fun i j => put (P i j)) :=
    DenseRange.piMap (fun _ => denseArray J)
  refine d.induction_on x (isClosed_eq ?_ ?_) ?_
  · exact (continuous_act ..).comp (continuous_pack I (fun i =>
      (continuous_array J).comp (continuous_apply i)))
  · exact continuous_pack _ (fun p => (continuous_apply p.2).comp (continuous_apply p.1))
  · intro P
    simp only [array_put, act_put, Obj.fuse_stack]

lemma array_tensor : ∀ (x : I → Space E A L) (y : Space E B M),
    act (assocGate I A B) (.refl _) (tensor (array I x) y) =
      array I (fun j => tensor (x j) y) := by
  refine extend₂ (denseArray I) densePut (isClosed_eq ?_ ?_) ?_
  · exact (continuous_act ..).comp (continuous_tensor
      ((continuous_array I).comp continuous_fst) continuous_snd)
  · exact continuous_pack I (fun j => continuous_tensor
      ((continuous_apply j).comp continuous_fst) continuous_snd)
  · intro P Q
    simp only [array_put, tensor_put, act_put, Obj.stack_ten]

lemma array_const : ∀ x : Space E A L,
    array I (fun _ => x) = act (.refl _) (.left L) (tensor 0 x) := by
  refine extend₁ (isClosed_eq ?_ ?_) ?_
  · exact continuous_pack I (fun _ => continuous_id)
  · exact (continuous_act ..).comp (continuous_tensor continuous_const continuous_id)
  · intro P
    rw [array_put, ← put_zero, tensor_put, act_put, Obj.stack_const]

/-! ## Motion -/

lemma motion_trans (e : Iso A B) (f : Iso B C) (r : L.Hom M) (s : M.Hom N) :
    ∀ x : Space E A L,
      motion f s (motion e r x) = motion (e.trans f) (r.trans s) x := by
  refine extend₁ (isClosed_eq ((continuous_motion ..).comp (continuous_motion ..))
    (continuous_motion ..)) ?_
  intro P
  rw [motion_put, motion_put, motion_put, Obj.move_trans]

lemma motion_tensor (e : Iso A C) :
    ∀ (x : Space E A L) (y : Space E B M),
      tensor (motion e (.refl _) x) y =
        motion (e.prod (.refl _)) (.refl _) (tensor x y) := by
  refine extend₂ densePut densePut (isClosed_eq
    (continuous_tensor ((continuous_motion ..).comp continuous_fst) continuous_snd)
    ((continuous_motion ..).comp (continuous_tensor continuous_fst continuous_snd))) ?_
  intro P Q
  rw [motion_put, tensor_put, tensor_put, motion_put,
    ← show (Hom.refl L).append (.refl M) = .refl _ by ext i; cases i <;> rfl,
    ← Obj.ten_move, Obj.move_id]

lemma motion_congr {e f : Iso A B} (h : e.hom = f.hom)
    {r s : L.Hom M} (k : r = s) (x : Space E A L) :
    motion e r x = motion f s x := by rw [Iso.ext h, k]

abbrev blend (g : I.GLQ) : Space E (arrayRows I A) L → Space E (arrayRows I A) L :=
  motion (.mix I g) (.refl _)

lemma blend_id (x : Space E (arrayRows I A) L) :
    blend I (.refl ..) x = x :=
  Eq.trans (b := act (.refl _) (.refl _) x)
    (motion_congr (by exact Mat.mix_id _) rfl x) (act_id x)

lemma blend_trans (g h : I.GLQ) (x : Space E (arrayRows I A) L) :
    blend I (g.trans h) x = blend I h (blend I g x) := by
  unfold blend
  rw [motion_trans]
  apply motion_congr
  · exact Mat.mix_trans ..
  · rfl

lemma blend_act (g : I.GLQ) (f : A.Gate B) (r : L.Hom M)
    (x : Space E (arrayRows I A) L) :
    blend I g (act ((Rows.Gate.refl (Rows.copy ι I)).prod f) r x) =
      act ((Rows.Gate.refl (Rows.copy ι I)).prod f) r (blend I g x) := by
  unfold blend act
  rw [motion_trans, motion_trans]
  apply motion_congr
  · exact Mat.mix_gate ..
  · ext; rfl

lemma blend_tensor (g : I.GLQ) (x : Space E (arrayRows I A) L) (y : Space E B M) :
    blend I g (act (assocGate I A B) (.refl _) (tensor x y)) =
      act (assocGate I A B) (.refl _) (tensor (blend I g x) y) := by
  unfold blend act
  rw [motion_tensor, motion_trans, motion_trans]
  apply motion_congr
  · exact Mat.mix_assoc ..
  · rfl

lemma fuse_blend (g : I.GLQ) (x : Space E (arrayRows I (arrayRows J A)) L) :
    act (fuseGate I J A) (.refl _) (blend I g x) =
      blend (I.prod J) (extendGL I J g) (act (fuseGate I J A) (.refl _) x) := by
  unfold blend act
  rw [motion_trans, motion_trans]
  apply motion_congr
  · exact Mat.fuse_mix ..
  · rfl

lemma blend_const (g : I.GLQ) : ∀ x : Space E A L,
    blend I g (array I (fun _ => x)) = array I (fun _ => x) := by
  refine extend₁ (isClosed_eq
    ((continuous_motion ..).comp (continuous_pack I (fun _ => continuous_id)))
    (continuous_pack I (fun _ => continuous_id))) ?_
  intro P
  rw [array_put, blend, motion_put, Obj.mix_stack_const]

/-! ## Loose data -/

open Mark

instance : LooseData (web E) where
  lstk I := array I
  lmix I := blend I

lemma fuseMix : FuseMix (web E) := fun I J _ => fuse_blend I J

lemma point_stack (x : I → X A L) (hx : ∀ j, E.Gen (x j)) :
    E.Gen (X.stack I x) ∧
    point E (X.stack I x) = lstk I (fun j => point E (x j)) := by
  refine ⟨E.gen_stack I x hx, ?_⟩
  change _ = array I _
  rw [point_gen (E.gen_stack I x hx)]
  simp only [point_gen (hx _), array_put, Obj.stack_atom]

lemma point_mix (g : I.GLQ) {x : X (arrayRows I A) L} (hx : E.Gen x) :
    E.Gen (X.mix I g x) ∧
    point E (X.mix I g x) = lmix I (A := row A L) g (point E x) := by
  have k : E.Gen (X.mix I g x) := hx.iso (.mix I g)
  refine ⟨k, ?_⟩
  rw [point_gen k, point_gen hx]
  change _ = blend I g _
  rw [blend, motion_put, Obj.move_refl_right, Obj.iso_atom]

end Target
end OAI.NumberTheory.BSD.RADCOM.PP
