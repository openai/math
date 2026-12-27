module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Basis

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

/-!
# Permuting axes of box systems

The path operations including columns and rows commute with axis
permutation. The base and loop reindex strictly.
-/

namespace BSD.P2.Box

variable {I J K P : Type*} {r : P} (e : I ≃ J)

@[simp] lemma reindex_id (D : Box I r) : reindex (Equiv.refl _) D = D := rfl

lemma reindex_reindex (e' : J ≃ K) (D : Box I r) :
    reindex e' (reindex e D) = reindex (e.trans e') D := rfl

@[simp] lemma reindex_symm (D : Box I r) :
    reindex e.symm (reindex e D) = D := by ext; simp

@[simp] lemma symm_reindex (D : Box J r) :
    reindex e (reindex e.symm D) = D := by ext; simp

@[simp] lemma reindex_base : reindex e (base : Box I r) = base := rfl

@[simp] lemma live_reindex (D : Box I r) :
    (reindex e D).live = e '' D.live := by
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  simp

lemma reindex_eq {e' : I ≃ J} (D : Box I r)
    (h : Set.EqOn e e' D.live) : reindex e D = reindex e' D := by
  ext j
  by_cases hj : D (e.symm j) = r
  · rw [reindex_apply,hj,reindex_apply]
    by_contra hj'
    have hi : e.symm j = e'.symm j := e.injective (by rw [h (Ne.symm hj')]; simp)
    exact hj' (hi ▸ hj.symm)
  · rw [reindex_apply,reindex_apply]
    exact congrArg _ (e'.injective (by rw [← h hj]; simp))

lemma reindex_mono [Preorder P] : Monotone (reindex (r := r) e) :=
  fun _ _ h i => h (e.symm i)

lemma reindex_update (D : Box I r) (i p) :
    reindex e (D.update i p) = (reindex e D).update (e i) p := by
  classical
  ext j
  obtain ⟨_,rfl⟩ := e.surjective j
  simp [update_apply]

variable [AddCommGroup P] [Lattice P] [Mass P ℝ] {D E F : Box I r} {i : I}

lemma Split.reindex (h : Split i D E F) :
    Split (e i) (reindex e D) (reindex e E) (reindex e F) :=
  ⟨by simpa using h.unary,
   fun _ hj => h.left_off _ (mt e.symm_apply_eq.mp hj),
   fun _ hj => h.right_off _ (mt e.symm_apply_eq.mp hj)⟩

lemma reindex_step (i : I) (s : Node P) :
    reindex e (step i s) = step (e i) s := reindex_update e base _ _

lemma Valid.reindex {u} (h : Valid u D E) :
    Valid (reindex e u) (reindex e D) (reindex e E) :=
  fun i => h (e.symm i)

variable {C : Type*} [Category C] [Preadditive C] (W : Box J r ⥤ C)

/-- Change axes of a system. -/
@[instance_reducible]
def rename : Box I r ⥤ C := (reindex_mono e).functor ⋙ W

variable [Binary W]

instance : Binary (rename e W) where
  vanishes D i h := Binary.vanishes (V := W) (reindex e D) (e i) (by simpa)
  split h := Binary.split (V := W) (h.reindex e)

lemma Split.proj_rename (h : Split i D E F) :
    h.proj (rename e W) = (h.reindex e).proj W := rfl

lemma Valid.eval_rename {u} (h : Valid u D E) :
    h.eval (rename e W) = (h.reindex e).eval W := by
  induction u using route_induction generalizing D with
  | empty => rw [eval_base]; exact (eval_base W (h.reindex e)).symm
  | cons i s u ih =>
      rw [eval_cons, ih, Split.proj_rename, ← Split.eval_node]
      let a := s.split.update D i
      let le := le_update_self.mpr (valid_cons.mp h).1
      change inc W (reindex_mono e le) ≫ _ = _
      erw [eval_eval, inc_eval]
      apply eval_congr
      change step (e i) (a.reindex e).node ++ _ =
        Box.reindex e (step i s) ++ Box.reindex e u
      have hn : (a.reindex e).node = s := by ext <;> simp [Split.node]
      rw [hn,reindex_step]


/-- Presentation coordinates correspond. -/
def indexReindex (D : Box I r) : D.Index ≃ (reindex e D).Index where
  toFun d := ⟨fun i => d (e.symm i)⟩
  invFun d := ⟨fun i => ⟨(d (e i)).val, by simpa using (d (e i)).isLt⟩⟩
  left_inv d := Index.ext_val (fun i => congrArg (fun j => (d j).val) (e.left_inv i))
  right_inv d := Index.ext_val (fun i => congrArg (fun j => (d j).val) (e.right_inv i))

@[simp] lemma indexReindex_val (d : D.Index) (j) :
    (indexReindex e D d j).val = (d (e.symm j)).val := rfl

variable [Positive r] [IsOrderedAddMonoid P] [Fresh P]

lemma cpath_reindex (d : D.Index) :
    cpath _ (indexReindex e D d) = reindex e (cpath _ d) := rfl

lemma dpath_reindex (d : D.Index) :
    dpath _ (indexReindex e D d) = reindex e (dpath _ d) := rfl

lemma c_rename (k : D.Index) :
    c (rename e W) D k = c W _ (indexReindex e D k) :=
  (valid_c D k).eval_rename e W

lemma d_rename (k : D.Index) :
    d (rename e W) D k = d W _ (indexReindex e D k) :=
  (valid_d D k).eval_rename e W

end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
