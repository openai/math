module

public import OAI.NumberTheory.Langlands.DG.DGCat.WordRec.BarRec
public import OAI.NumberTheory.Langlands.DG.BarInd

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

@[elab_as_elim] theorem Shape.join_induction (K : Shape) {i k} {motive : K.duo i k → Prop}
    (u : K.duo i k)
    (join : ∀ j p (x : K.edge j k), Deg p x → ∀ q (y : K.edge i j),
      Deg q y → motive (K.join x y))
    (add : ∀ a b, motive a → motive b → motive (a+b)) : motive u :=
  Gr.duo_induction (motive := motive) u
    (by
      have h := join i 0 0 (Deg.zero ..) 0 0 (Deg.zero ..)
      rw [map_zero] at h
      exact h) join add

namespace DGCat

variable (C : DGCat.{0}) {W X Y Z : C.Obj}

def snocRec (W : C.Obj) : C.WordRec where
  W X Y := Gr.pure 0 (C.hom W X →ₗ[ℚ] C.bar.edge W Y)
  start _ := C.single
  step _ _ _ := LinearMap.llcomp ℚ _ _ _ ∘ₗ C.cons

def snoc : C.bar.edge X Y →ₗ[ℚ] C.hom W X →ₗ[ℚ] C.bar.edge W Y :=
  (C.snocRec W).fold

theorem snoc_point (v : C.hom W X) : C.snoc (C.bar.point X) v = C.single v := by
  have h : C.snoc (C.bar.point X) = (C.single (X := W)) := (C.snocRec W).fold_point X
  rw [h]

theorem snoc_cons (f : C.hom Y Z) (a : C.bar.edge X Y) (v : C.hom W X) :
    C.snoc (C.cons f a) v = C.cons f (C.snoc a v) := by
  have h : C.snoc (C.cons f a) = C.cons f ∘ₗ (C.snoc (W := W) a) :=
    (C.snocRec W).fold_cons f a
  rw [h, LinearMap.comp_apply]

theorem snoc_deg {i n} {a : C.bar.edge X Y} {v : C.hom W X} (ha : Deg i a) (hv : Deg n v) :
    Deg (i + (n-1)) (C.snoc a v) := by
  revert v
  refine barInd (fun X Y i a _ => ∀ {v : C.hom W X}, Deg n v →
    Deg (i + (n-1)) (C.snoc a v)) ?_ ?_ ?_ ?_ _ _ _ _ ha
  · simp
  · intro _ _ _ _ _ _ _ h h' v hv
    rw [map_add, LinearMap.add_apply]
    exact (h hv).add (h' hv)
  · intro _ _ v hv
    rw [zero_add, map_smul, LinearMap.smul_apply, snoc_point]
    exact (C.deg_single hv).smul _
  · intro _ _ _ _ _ _ _ hf _ h v hv
    rw [snoc_cons, add_assoc]
    exact C.cons_deg hf (h hv)

def snocDuo (v : C.hom W X) : C.bar.duo X Y →ₗ[ℚ] C.bar.duo W Y :=
  Gr.foldDuo (fun _ => C.bar.join.compl₂ (C.snoc.flip v))

theorem snocDuo_join (v : C.hom W X) (a : C.bar.edge Y Z) (b : C.bar.edge X Y) :
    C.snocDuo v (C.bar.join a b) = C.bar.join a (C.snoc b v) := by
  unfold snocDuo PreShape.join Ch.joinDuo
  rw [Gr.fold_joinDuo]
  rfl

theorem snocDuo_consDuo (v : C.hom W X) (f : C.hom Y Z) (z : C.bar.duo X Y) :
    C.snocDuo v (C.consDuo f z) = C.consDuo f (C.snocDuo v z) := by
  induction z using C.bar.join_induction with
  | add _ _ h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | join => rw [consDuo_join, snocDuo_join, snocDuo_join, consDuo_join]

theorem delta_snoc (a : C.bar.edge X Y) (v : C.hom W X) :
    C.bar.delta (C.snoc a v) =
      C.snocDuo v (C.bar.delta a) + C.bar.join (C.snoc a v) (C.bar.point W) := by
  induction a using C.bar_ind with
  | point =>
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, C.bar.delta_point,
      snoc_point, (C.prim_single _).delta, smul_add, map_smul, snocDuo_join, snoc_point,
      map_smul, LinearMap.smul_apply]
  | add _ _ _ _ h h' =>
    rw [map_add, LinearMap.add_apply, map_add, h, h', map_add, map_add,
      map_add, LinearMap.add_apply]
    exact add_add_add_comm ..
  | cons _ _ _ _ _ _ _ h =>
    rw [snoc_cons, delta_cons, h, map_add, consDuo_join, delta_cons, map_add,
      snocDuo_join, snoc_cons, snocDuo_consDuo, add_assoc]

end DGCat
end OAI.NumberTheory.Langlands.DG
