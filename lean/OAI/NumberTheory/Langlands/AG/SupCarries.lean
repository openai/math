module

public import OAI.NumberTheory.Langlands.AG.SupOp
public import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-!
# Carrier change of coordinates
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space locus

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable {X Y Z U T : Space k}
variable {i : Y ⟶ X} {s t u : Set X.Pt}

def Carries.send (hi : Carries i s) : Op i →ₗ[ℚ] SupOp s :=
  Op.postₗ hi.map hi.map_incl

def SupOp.mult (h : s ∩ t ⊆ u) :
    SupOp s →ₗ[ℚ] SupOp t →ₗ[ℚ] SupOp u :=
  (bind (w := ptMap (incl s) ⁻¹' t) (s := u) (t := s) (fun p hp => h ⟨locus.mem p,hp⟩)).compl₂ (pull (incl s) rfl)

lemma SupOp.mult_apply (h : s ∩ t ⊆ u) (a) (b) :
    mult h a b = bind (w := ptMap (incl s) ⁻¹' t)
      (fun p hp => h ⟨locus.mem p,hp⟩) a (pull (incl s) rfl b) := rfl

variable [BMLaws (Space k)] [CycleAPI k]

namespace Carries

lemma bijective_send (hi : Carries i s) : Function.Bijective hi.send :=
  Op.post_bijective (of_closed hi.closed).rep hi.bequiv hi.map_incl

lemma send_self (hs : IsClosed s) (a) : (of_closed hs).send a = a := by
  suffices ∀ (f : locus s ⟶ locus s) (e : f ≫ incl s = incl s), a.post f e = a from
    this _ (of_closed hs).map_incl
  intro f e
  have : f = 𝟙 _ := by rw [← cancel_mono (incl s),e,Category.id_comp]
  subst f
  exact a.post_id (of_closed hs).rep

lemma send_base (hi : Carries i s) {f : T ⟶ X} {g : U ⟶ Y} {j : U ⟶ T}
    (sq : IsPullback g j i f) {s'} (e : ptMap f ⁻¹' s = s') (hj : Carries j s') (a : Op i) :
    hj.send (a.base sq) = SupOp.pull f e (hi.send a) := by
  suffices ∀ {i j} (sq : IsPullback g j i f)
      {b : Y ⟶ locus s} (eb : b ≫ incl s = i)
      {c : U ⟶ locus s'} (ec : c ≫ incl s' = j)
      (pb : BProper b) (α : Op i),
      SupOp.pull f e (α.post b eb) = (α.base sq).post c ec from
    (this sq hi.map_incl hj.map_incl hi.bequiv.proper a).symm
  rintro _ _ sq _ rfl _ rfl pb α
  refine α.post_base pb (of_closed hi.closed).rep (EO.change f e) ?_ rfl sq
  apply IsPullback.of_bot sq _ (EO.change f e)
  rw [← cancel_mono (incl s), Category.assoc, Category.assoc,
    (EO.change f e).w, sq.w, Category.assoc]

lemma send_post (hi : Carries i s) {j : Z ⟶ X} (hj : Carries j t)
    (h : s ⊆ t) (f : Y ⟶ Z) (e : f ≫ j = i) (a : Op i) :
    hj.send (a.post f e) = SupOp.enlarge h (hi.send a) := by
  have r := (of_closed hj.closed).rep
  have hf : BProper f := (show BProper (f ≫ j) from e ▸ hi.proper).of_comp hj.rep
  have hh : BProper (locus.sub h) := (show BProper (locus.sub h ≫ incl t) by
    rw [sub_incl]; exact (of_closed hi.closed).proper).of_comp r
  refine (a.post_post hf hj.bequiv.proper r e hj.map_incl (by
    rw [Category.assoc,hj.map_incl,e])).trans ?_
  refine Eq.trans ?_ (a.post_post hi.bequiv.proper hh r hi.map_incl (sub_incl h) (by
    rw [Category.assoc,sub_incl,hi.map_incl])).symm
  congr 1
  rw [← cancel_mono (incl t),Category.assoc,Category.assoc,sub_incl,hj.map_incl,hi.map_incl,e]

lemma send_thenAs (hi : Carries i s) {j : Z ⟶ Y} {v} (hj : Carries j v)
    {l : Z ⟶ X} (e : j ≫ i = l) (hl : Carries l t)
    {w} (hw : IsClosed w) (ew : ptMap hi.map ⁻¹' w = v)
    (h : w ⊆ ptMap (incl s) ⁻¹' t) (a : Op i) (b : Op j)
    (c : SupOp w) (hc : SupOp.pull hi.map ew c = hj.send b) :
    hl.send (a.thenAs b e) = SupOp.bind h (hi.send a) c := by
  subst l
  rw [SupOp.bind_apply]
  let sq := EO.change _ ew
  let m := EO.change_map hi.map ew
  have d : m ≫ (incl w ≫ incl s) = incl v ≫ i := by
    rw [← Category.assoc,sq.w,Category.assoc,hi.map_incl]
  have e : hj.map ≫ (incl v ≫ i) = j ≫ i := by rw [← Category.assoc,hj.map_incl]
  have hm : BProper m := hi.bequiv.proper.base sq.flip
  have p : (hi.send a).thenOp c = ((a.thenOp b).post _ e).post m d := by
    refine (a.post_thenAs c hi.bequiv.proper (of_closed hi.closed).rep (of_closed hw).rep
      sq hi.map_incl rfl rfl d).trans ?_
    change c.base sq = b.post _ hj.map_incl at hc
    rw [hc,a.thenAs_post b hi.rep hj.bequiv.proper (of_closed hj.closed).rep _ _ rfl e]
  rw [p]
  let m' := locus.map (incl s) (t := t) h
  have d' : m' ≫ incl t = incl w ≫ incl s := locus.map_incl _ _
  have r := (of_closed hl.closed).rep
  have hm' : BProper m' := (show BProper (m' ≫ incl t) by
    rw [d']; exact (of_closed hw).proper.comp (of_closed hi.closed).proper).of_comp r
  have d₂ : (m ≫ m') ≫ incl t = incl v ≫ i := by rw [Category.assoc,d',d]
  have e₂ : (hj.map ≫ m ≫ m') ≫ incl t = j ≫ i := by rw [Category.assoc,d₂,e]
  rw [Op.post_post _ hm hm' r _ _ d₂,Op.post_post _ hj.bequiv.proper (hm.comp hm') r _ _ e₂]
  change (a.thenOp b).post _ hl.map_incl = _
  rfl

lemma send_mult (hi : Carries i s) {j : Z ⟶ Y} (ht : IsClosed t)
    (hj : Carries j (ptMap i ⁻¹' t))
    {l : Z ⟶ X} (e : j ≫ i = l) (hl : Carries l (s ∩ t))
    (a : Op i) (b : Op j) (c : SupOp t)
    (hc : SupOp.pull i rfl c = hj.send b) :
    hl.send (a.thenAs b e) = SupOp.mult .rfl (hi.send a) c := by
  have ew : ptMap hi.map ⁻¹' (ptMap (incl s) ⁻¹' t) = ptMap i ⁻¹' t := by
    ext x
    simp only [Set.mem_preimage,← ptMap_comp,hi.map_incl]
  rw [SupOp.mult_apply]
  apply send_thenAs hi hj e hl (ht.preimage (by fun_prop)) ew
  rw [SupOp.pull_pull _ _ _ _ (by rw [hi.map_incl])]
  refine Eq.trans ?_ hc
  rfl

end Carries

namespace SupOp

set_option backward.isDefEq.respectTransparency.types false in
lemma pull_mult (hs : IsClosed s) (ht : IsClosed t) (hu : IsClosed u)
    (h : s ∩ t ⊆ u) (f : Y ⟶ X) {s' t' u'}
    (es : ptMap f ⁻¹' s = s') (et : ptMap f ⁻¹' t = t')
    (eu : ptMap f ⁻¹' u = u') (h' : s' ∩ t' ⊆ u') (a) (b) :
    pull f eu (mult h a b) = mult h' (pull f es a) (pull f et b) := by
  have w := (EO.change f es).w
  have ew : ptMap (EO.change_map f es) ⁻¹' (ptMap (incl s) ⁻¹' t) =
      ptMap (incl s') ⁻¹' t' := by
    subst t'
    ext x
    simp only [Set.mem_preimage,← ptMap_comp,w]
  rw [mult_apply,mult_apply,pull_bind hu hs (show IsClosed (ptMap (incl s) ⁻¹' t) by exact ht.preimage (by fun_prop))
    _ f eu es ew
    (fun p hp => h' ⟨locus.mem p,hp⟩)]
  congr 1
  have eb : ptMap (incl s' ≫ f) ⁻¹' t = ptMap (incl s') ⁻¹' t' := by
    subst t'
    ext x
    simp only [Set.mem_preimage,ptMap_comp]
  rw [pull_pull _ _ _ _ eb,pull_pull _ _ _ _ (w.symm ▸ eb)]
  congr 2

end SupOp
end OAI.NumberTheory.Langlands.AG
