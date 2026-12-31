module

public import OAI.NumberTheory.Langlands.DG.CurrySpec

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Curry

open Shape Shape.Box Diag

variable {K L : Shape} {D : DGCat} {f g h : K.Obj → Diag L D}


abbrev vertices (f : K.Obj → Diag L D) : (K.tensor L).Obj → D.Obj :=
  fun z => (f z.1).ob z.2

abbrev One (f g : K.Obj → Diag L D) := (K.tensor L).Co D (vertices f) (vertices g)
abbrev Two (f g : K.Obj → Diag L D) := K.Co (L ⤇ D) f g

theorem pair_ext {p q : One f g}
    (e : ∀ {i k j l} (a : K.edge i k) (x : L.edge j l), val p (pair K L a x) = val q (pair K L a x)) :
    p = q := by
  apply ext_co
  rintro ⟨i,j⟩ ⟨k,l⟩ y
  induction y using Gr.tensor_induction with
  | pair => apply e
  | add _ _ h k => rw [map_add,map_add,h,k]

structure Flat (p : Two f g) (q : One f g) : Prop where
  eq {i k j l} (a : K.edge i k) (x : L.edge j l) : val q (pair K L a x) = eval (val p a) x

variable {p p' : Two f g} {q q' : One f g}

theorem Flat.add (e : Flat p q) (e' : Flat p' q') : Flat (p+p') (q+q') := by
  refine ⟨fun _ _ => ?_⟩
  rw [map_add,LinearMap.add_apply,e.eq,e'.eq,map_add,LinearMap.add_apply,map_add,
      LinearMap.add_apply]

theorem Flat.smul (e : Flat p q) (r : ℚ) : Flat (r • p) (r • q) := by
  refine ⟨fun _ _ => ?_⟩
  rw [map_smul,LinearMap.smul_apply,e.eq,map_smul,LinearMap.smul_apply,map_smul,
      LinearMap.smul_apply]

theorem Flat.unique_right (e : Flat p q) (e' : Flat p q') : q = q' :=
  pair_ext fun _ _ => by rw [e.eq,e'.eq]

theorem Flat.unique_left (e : Flat p q) (e' : Flat p' q) : p = p' :=
  ext_co fun _ _ _ => hom_ext fun _ => by rw [← e.eq,← e'.eq]

theorem Flat.deg (e : Flat p q) (m) : Deg m q ↔ Deg m p := by
  constructor
  · intro h
    apply deg_co.mpr
    intro i k n a ha
    refine deg_co_iff.mp (deg_co.mpr ?_)
    intro j l r x hx
    change Deg _ (eval (val p a) x)
    rw [← e.eq,add_assoc]
    exact h.val (ha.pair hx)

  · intro h
    apply deg_co.mpr
    rintro ⟨i,j⟩ ⟨k,l⟩
    apply Gr.tensor_ofDeg
    intro n a ha r x hx
    rw [e.eq, ← add_assoc]
    exact deg_eval (h.val ha) hx

theorem exists_flat_right (p : Two f g) : ∃ q, Flat p q := by
  induction p using Gr.induction with
  | add _ _ h k =>
    obtain ⟨_,h⟩ := h
    obtain ⟨_,k⟩ := k
    exact ⟨_,h.add k⟩
  | pure m p hp =>
    refine ⟨mkCo (Gr.combine (eval ∘ₗ val p)) m ?_, ⟨fun _ _ => ?_⟩⟩
    · rintro ⟨i,j⟩ ⟨k,l⟩
      apply Gr.tensor_ofDeg
      intro n a ha r x hx
      rw [Gr.combine_pair,← add_assoc]
      exact deg_eval (hp.val ha) hx
    · rw [val_mkCo,Gr.combine_pair]
      rfl


set_option backward.isDefEq.respectTransparency.types false in
theorem exists_flat_left (q : One f g) : ∃ p : Two f g, Flat p q := by
  induction q using Gr.induction with
  | add _ _ h k =>
    obtain ⟨_,h⟩ := h
    obtain ⟨_,k⟩ := k
    exact ⟨_,h.add k⟩
  | pure m q hq =>
    let φ (i k) : K.edge i k →ₗ[ℚ] (L ⤇ D).hom (f i) (g k) :=
      co.symm.toLinearMap ∘ₗ coMap (fun j l => (pair K L).compr₂ (val (i := (i,j)) (j := (k,l)) q)) m (by
        intro n a ha _ _ r x hx
        simp only [LinearMap.compr₂_apply,add_assoc]
        exact hq.val (ha.pair hx))
    have e {i k j l} (a : K.edge i k) (x : L.edge j l) :
        eval (φ _ _ a) x = val q (pair K L a x) := by
      change val (co (co.symm _)) x = _
      rw [LinearEquiv.apply_symm_apply,val_coMap, LinearMap.compr₂_apply]
    refine ⟨mkCo (φ _ _) m ?_, ⟨fun _ _ => by rw [val_mkCo,e]⟩⟩
    intro i k n a ha
    refine deg_co_iff.mp (deg_co.mpr ?_)
    intro j l r x hx
    change Deg _ (eval (φ _ _ a) x)
    rw [e,add_assoc]
    exact hq.val (ha.pair hx)

def flat : Two f g ≃ₗ[ℚ] One f g where
  toFun p := (exists_flat_right p).choose
  invFun q := (exists_flat_left q).choose
  left_inv p := (exists_flat_left _).choose_spec.unique_left (exists_flat_right p).choose_spec
  right_inv q := (exists_flat_right _).choose_spec.unique_right (exists_flat_left q).choose_spec
  map_add' _ _ := (exists_flat_right _).choose_spec.unique_right
    ((exists_flat_right _).choose_spec.add (exists_flat_right _).choose_spec)
  map_smul' _ _ := (exists_flat_right _).choose_spec.unique_right
    ((exists_flat_right _).choose_spec.smul _)

theorem flat_flat (p : Two f g) : Flat p (flat p) := (exists_flat_right p).choose_spec

theorem deg_flat {m} : Deg m (flat p) ↔ Deg m p := (flat_flat p).deg m

theorem flat_pair (p : Two f g) {i k j l} (a : K.edge i k) (x : L.edge j l) :
    val (flat p) (pair K L a x) = eval (val p a) x := (flat_flat p).eq ..

end Curry
end OAI.NumberTheory.Langlands.DG
