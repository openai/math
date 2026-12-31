module

public import OAI.NumberTheory.Langlands.DG.Snoc
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

variable (C : DGCat.{0}) {W X Y Z : C.Obj}

theorem doubleInd
    (P : ∀ X Y, ℤ → C.bar.edge X Y → Prop)
    (zero : ∀ X Y d, P X Y d 0)
    (add : ∀ X Y d a b, P X Y d a → P X Y d b → P X Y d (a+b))
    (point : ∀ X (q : ℚ), P X X 0 (q • C.bar.point X))
    (single : ∀ X Y i (f : C.hom X Y), Deg i f → P X Y (i-1) (C.single f))
    (cons : ∀ T X Y Z i j (f : C.hom Y Z) (g : C.hom X Y) a, Deg i f →
      P T Y j (C.cons g a) → P T Z (i-1+j) (C.cons f (C.cons g a)))
    {d} {a : C.bar.edge X Y} (ha : Deg d a) : P X Y d a := by
  let Q X Y j a := P X Y j a ∧ ∀ Z i (f : C.hom Y Z), Deg i f → P X Z (i-1+j) (C.cons f a)
  refine (barInd (fun X Y j a _ => Q X Y j a) ?_ ?_ ?_ ?_ _ _ _ _ ha).1
  · exact fun _ _ _ => ⟨zero ..,fun _ _ _ _ => by rw [map_zero]; exact zero ..⟩
  · exact fun _ _ _ _ _ _ _ h h' => ⟨add _ _ _ _ _ h.1 h'.1,fun _ _ _ hf => by
      rw [map_add]
      exact add _ _ _ _ _ (h.2 _ _ _ hf) (h'.2 _ _ _ hf)⟩
  · exact fun _ _ => ⟨point ..,fun _ _ _ hf => by
      rw [map_smul, add_zero, cons_point, ← map_smul]
      exact single _ _ _ _ (hf.smul _)⟩
  · exact fun _ _ _ _ _ _ _ hg _ h => ⟨h.2 _ _ _ hg,fun _ _ _ hf =>
      cons _ _ _ _ _ _ _ _ _ hf (h.2 _ _ _ hg)⟩

def endMerge (v : C.hom W X) : C.bar.duo X Y →ₗ[ℚ] C.bar.edge W Y :=
  Gr.foldDuo fun _ => C.snoc.compl₂ (C.comp.flip v ∘ₗ C.eta.on)

theorem endMerge_join (v : C.hom W X) (a : C.bar.edge Y Z) (b : C.bar.edge X Y) :
    C.endMerge v (C.bar.join a b) = C.snoc a (C.comp (C.eta.on b) v) := by
  unfold endMerge PreShape.join Ch.joinDuo
  rw [Gr.fold_joinDuo]
  rfl

theorem endMerge_consDuo (v : C.hom W X) (f : C.hom Y Z) (z : C.bar.duo X Y) :
    C.endMerge v (C.consDuo f z) = C.cons f (C.endMerge v z) := by
  induction z using C.bar.join_induction with
  | add _ _ h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | join => rw [consDuo_join, endMerge_join, endMerge_join, snoc_cons]

private def DRule (i : ℤ) (a : C.bar.edge X Y) (v : C.hom W X) : Prop :=
  (C.bar.edge _ _).d (C.snoc a v) = C.snoc ((C.bar.edge _ _).d a) v -
    sign i • (C.snoc a ((C.hom _ _).d v) + C.endMerge v (C.bar.delta a))

private theorem rule_single {i} {f : C.hom X Y} (hf : Deg i f) (v : C.hom W X) :
    C.DRule (i-1) (C.single f) v := by
  have e := C.d_cons hf v (C.bar.point W)
  rw [cons_point, cons_point, d_single] at e
  unfold DRule
  rw [d_single, (C.prim_single _).delta, map_add, endMerge_join, eta_single, snoc_point,
    endMerge_join, C.eta.on_point, map_zero, LinearMap.zero_apply, map_zero, add_zero,
    ← C.cons_point f, snoc_cons, snoc_point, e, map_neg C.snoc, LinearMap.neg_apply,
    ← C.cons_point ((C.hom _ _).d f), snoc_cons, snoc_cons, snoc_point, snoc_point,
    sub_eq_add_neg i, sign_add, sign_neg, sign_one, mul_neg_one, neg_smul, sub_neg_eq_add,
    smul_add, map_neg, smul_neg, sub_neg_eq_add, add_assoc]

private theorem endMerge_cons (v : C.hom W X) (f : C.hom Y Z) (b : C.bar.edge X Y)
    (hb : C.bar.eps b = 0) :
    C.endMerge v (C.bar.delta (C.cons f b)) =
      C.cons f (C.endMerge v (C.bar.delta b)) := by
  rw [delta_cons, map_add, endMerge_join, C.eta_cons _ _ hb, map_zero,
    LinearMap.zero_apply, map_zero, zero_add, endMerge_consDuo]

private theorem rule_cons {T i j} {f : C.hom Y Z} (hf : Deg i f) (g : C.hom X Y)
    (a : C.bar.edge T X) (v : C.hom W T)
    (h : C.DRule j (C.cons g a) v) :
    C.DRule (i-1+j) (C.cons f (C.cons g a)) v := by
  unfold DRule at *
  rw [snoc_cons, snoc_cons, C.d_cons hf, ← snoc_cons, h, C.d_cons hf,
    endMerge_cons _ _ _ _ (C.eps_cons ..),
    map_add C.snoc, map_sub C.snoc, map_neg C.snoc, map_smul C.snoc, map_smul C.snoc,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.smul_apply]
  rw [C.snoc_cons ((C.hom _ _).d f), C.snoc_cons f, C.snoc_cons (C.comp f g), C.snoc_cons f,
    sign_add, sub_eq_add_neg i, sign_add, sign_neg, sign_one, mul_neg_one, neg_mul, neg_smul,
    sub_neg_eq_add, map_sub, map_smul, map_add, smul_sub, smul_smul]
  abel

theorem d_snoc {i} {a : C.bar.edge X Y} (ha : Deg i a) (v : C.hom W X) :
    (C.bar.edge _ _).d (C.snoc a v) = C.snoc ((C.bar.edge _ _).d a) v -
      sign i • (C.snoc a ((C.hom _ _).d v) + C.endMerge v (C.bar.delta a)) := by
  refine C.doubleInd (fun X Y j a => ∀ x : C.hom W X, C.DRule j a x)
    ?_ ?_ ?_ ?_ ?_ ha v
  · intro _ _ _ _
    rw [DRule, map_zero, LinearMap.zero_apply, map_zero, map_zero, map_zero,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero, map_zero, add_zero,
      smul_zero, sub_zero]
  · intro _ _ _ _ _ h h' x
    specialize h x; specialize h' x
    unfold DRule at *
    rw [map_add, LinearMap.add_apply, map_add, h, h', map_add, map_add,
      LinearMap.add_apply, LinearMap.add_apply, map_add, map_add,
      sub_add_sub_comm, ← smul_add, add_add_add_comm]
  · intro _ _ _
    rw [DRule, map_smul, LinearMap.smul_apply, snoc_point, map_smul, d_single, map_smul,
      C.bar.d_point, smul_zero, map_zero, LinearMap.zero_apply, zero_sub, sign_zero,
      one_smul, LinearMap.smul_apply, snoc_point, map_smul, C.bar.delta_point, map_smul,
      endMerge_join, C.eta.on_point, map_zero, LinearMap.zero_apply, map_zero, smul_zero,
      add_zero, smul_neg]
  · exact fun _ _ _ _ hf => C.rule_single hf
  · exact fun _ _ _ _ _ _ _ _ _ hf h _ => C.rule_cons hf _ _ _ (h _)

end DGCat
end OAI.NumberTheory.Langlands.DG
