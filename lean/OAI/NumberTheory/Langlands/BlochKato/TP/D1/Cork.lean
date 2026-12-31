module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Pierce
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay

/-!
# Two orthogonal pins and two nulls give an iso
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio DC Function
variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
 {R : Type} [Ring R] {F G : Fabric R D} {J K : Set D}
 {a b c d e d' e' : D}

structure Cork (F : Fabric R D) (J : Set D) (a b d e : D) : Prop where
  monic : F.Monic J a
  waive : F.Waive (insert a J) b
  eqn : e + a = d-b
  vanA (i) : (F.slot J (d-a)).Van i
  vanB (i) : (F.slot J (d-b)).Van i

namespace Cork

variable (p : Cork F J a b d e)

include p
lemma pierce : Pierce F J a (d-b) e := ⟨p.monic,p.eqn⟩

lemma le : d-b ≤ d := sub_le_self _ p.waive.monic.nonneg

lemma crop : Bijective ((F.cut J a d).H 0) :=
  ⟨inj_of_van ((p.monic.short d).exact_H 0) (p.vanA _),
    surj_of_van ((p.monic.short d).exact_H_δ 0 1 rfl) (p.vanA _)⟩

lemma back : Bijective ((F.up (insert a J) p.le).H 0) :=
  Hom.quasi_of_bijective _ (p.waive.bij_of p.le (by simp)) _

lemma residue : Bijective p.pierce.δ :=
  ⟨p.pierce.inj (p.vanB _),p.pierce.epi (p.vanB _)⟩

@[no_expose] def iso : (F.slot J d).H 0 ≃ₗ[R] (F.slot J e).H 1 :=
  (LinearEquiv.ofBijective _ p.crop).trans
    ((LinearEquiv.ofBijective _ p.back).symm.trans (.ofBijective _ p.residue))

lemma eval {x y}
    (h : ((F.cut J a d).H 0) x = ((F.up (insert a J) p.le).H 0) y) :
    p.iso x = p.pierce.δ y := by
  rw [iso,LinearEquiv.trans_apply,LinearEquiv.trans_apply]
  let e := LinearEquiv.ofBijective _ p.back
  change p.pierce.δ (e.symm (((F.cut J a d).H 0) x)) = _
  rw [h]
  exact congrArg _ (e.symm_apply_apply y)

lemma op (q : Cork G J a b d' e') {r} (f : F.Op G J r)
    (h : d+r ≤ d') (k : e+r ≤ e') (x) :
    q.iso (((f.map h).H 0) x) = ((f.map k).H 1) (p.iso x) := by
  obtain ⟨y,eq⟩ := p.back.2 (((F.cut J a d).H 0) x)
  have h' : d-b+r ≤ d'-b := by
    rw [sub_add_eq_add_sub]
    exact sub_le_sub_right h b
  rw [p.eval eq.symm, ← p.pierce.op q.pierce f h' k]
  apply q.eval
  let s := Set.subset_insert a J
  have e1 : (G.cut J a d').comp (f.map h) =
      ((f.cut s).map h).comp (F.cut J a d) :=
    (f.restrict_map (G.covers_subset s) (F.covers_subset s) h).symm
  rw [← LinearMap.comp_apply, ← Hom.comp_H, e1,Hom.comp_H, LinearMap.comp_apply, ← eq]
  have e2 := ((f.cut s).pre p.le h).trans ((f.cut s).post h' q.le).symm
  rw [← LinearMap.comp_apply, ← Hom.comp_H,e2,Hom.comp_H]
  rfl

omit [IsOrderedAddMonoid D] p in
private lemma thenH {N} (u : F.To J d K e) (v : F.To K e N d') (i x) :
    (v.map.H i) ((u.map.H i) x) = ((u.trans v).map.H i) x := by
  have eq : v.map.comp u.map = (u.trans v).map := by ext; exact u.map_trans v _
  rw [← eq,Hom.comp_H]
  rfl

lemma step (q : Cork F K a b d' e') (u : F.To J d K d') (v : F.To J e K e')
    (w : F.To J (d-b) K (d'-b))
    (z : F.To (insert a J) d (insert a K) d')
    (z' : F.To (insert a J) (d-b) (insert a K) (d'-b)) (x) :
    q.iso ((u.map.H 0) x) = (v.map.H 1) (p.iso x) := by
  obtain ⟨y,eq⟩ := p.back.2 (((F.cut J a d).H 0) x)
  rw [p.eval eq.symm, ← p.pierce.move q.pierce v w z']
  apply q.eval
  have t := congrArg (z.map.H 0) eq
  exact (thenH u (F.to_res (Set.subset_insert a K) d') _ _).trans
    (((thenH (F.to_res (Set.subset_insert a J) d) z _ _).symm.trans t.symm).trans
      ((thenH (F.to_up _ p.le) z _ _).trans (thenH z' (F.to_up _ q.le) _ _).symm))

lemma grow (q : Cork F J a b d' e') (h : d ≤ d') (k : e ≤ e') (x) :
    q.iso (((F.up J h).H 0) x) = ((F.up J k).H 1) (p.iso x) :=
  p.step q (F.to_up J h) (F.to_up J k) (F.to_up J (sub_le_sub_right h b))
    (F.to_up _ h) (F.to_up _ (sub_le_sub_right h b)) x

lemma inlay (q : Cork F K a b d e) (h : J ⊆ K) (x) :
    q.iso (((F.res h d).H 0) x) = ((F.res h e).H 1) (p.iso x) :=
  p.step q (F.to_res h _) (F.to_res h _) (F.to_res h _)
    (F.to_res (Set.insert_subset_insert h) _) (F.to_res (Set.insert_subset_insert h) _) x

end Cork

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
