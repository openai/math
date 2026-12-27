module
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel

/-!
# Forgetting support and regrouping fibers

* A map `p : T ⟶ Y` gives a projection of fibers `forgetTo`, and
  if part of a short exact sequence `Z ⟶ T ⟶ Y`, this projection
  is part of one too, with kernel `loop Z`.
* `regroup`: For `h : X ⟶ T` and a decomposition `T ≅ Y ⊞ Z`,
  giving maps `f : X ⟶ Y` and `g : X ⟶ Z`, we have
  `fiber h ≅ fiber(fiber f → Z)`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber
open _root_.CochainComplex

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]
  {X T Y Z : CochainComplex C ℤ}
  (h : X ⟶ T) (f : X ⟶ Y) (g : X ⟶ Z)
  (p : T ⟶ Y) (q : T ⟶ Z)
  (hf : h ≫ p = f) (hg : h ≫ q = g)

/-- Forget part of the support. -/
abbrev forgetTo : mappingFiber h ⟶ mappingFiber f :=
  map h f (𝟙 X) p (by rw [hf, Category.id_comp])

/-- Include a loop with support in part of the target. -/
abbrev support (r : Z ⟶ T) : loop Z ⟶ mappingFiber h :=
  map _ h 0 r (by simp)

lemma ses_forgetTo (r : Z ⟶ T) (hr : IsSES r p) :
    IsSES (support h r) (forgetTo h f p hf) :=
  isSES_map (.zero_id X) hr

lemma support_eq (r : Z ⟶ T) :
    support h r = loopMap r ≫ ι h := by
  simp only [support, loopMap, ι, ← map_comp, Category.id_comp, Category.comp_id]

@[reassoc]
lemma homologyMap_δ' (r : Z ⟶ T) (i j : ℤ) (hij : i + 1 = j) :
    homologyMap r i ≫ δ' h i j hij =
      loopH Z i j hij ≫ homologyMap (support h r) j := by
  rw [δ', loopH_natural_assoc, ← homologyMap_comp, support_eq]

/-- Regroup into nested fibers. -/
def regroup : mappingFiber h ⟶ mappingFiber (π f ≫ g) :=
  lift _ (forgetTo h f p hf) (fun i j hj => snd h i j hj ≫ q.f j) <| by
    intro i k j hik hji
    rw [d_snd_assoc h i k j hik hji, ← hg]
    simp [forgetTo]

@[reassoc (attr := simp)]
lemma regroup_π :
    regroup h f g p q hf hg ≫ π _ = forgetTo h f p hf :=
  lift_π ..

@[reassoc (attr := simp)]
lemma regroup_f_fst (i : ℤ) :
    (regroup h f g p q hf hg).f i ≫ fst (π f ≫ g) i =
      (forgetTo h f p hf).f i :=
  lift_f_fst ..

@[reassoc (attr := simp)]
lemma regroup_f_snd (i j : ℤ) (hj : j + 1 = i) :
    (regroup h f g p q hf hg).f i ≫ snd (π f ≫ g) i j hj =
      snd h i j hj ≫ q.f j :=
  lift_f_snd ..

section
variable (r : Z ⟶ T) (rp : r ≫ p = 0) (rq : r ≫ q = 𝟙 Z)

include rp in
lemma support_forgetTo : support h r ≫ forgetTo h f p hf = 0 := by
  simp [support, forgetTo, ← map_comp, rp]

include rp rq in
@[reassoc]
lemma support_regroup :
    support h r ≫ regroup h f g p q hf hg = ι (π f ≫ g) := by
  ext i
  apply hom_ext _ (i-1) (by omega)
  · rw [comp_f, Category.assoc, regroup_f_fst, ← comp_f,
      support_forgetTo h f p hf r rp, zero_f, ι_f_fst]
  · rw [comp_f, Category.assoc, regroup_f_snd, support, map_f_snd_assoc,
      ← comp_f, rq, id_f, Category.comp_id, ι_f_snd]

include rp rq in
@[reassoc]
lemma δ'_regroup (i j : ℤ) (hij : i + 1 = j) :
    homologyMap r i ≫ δ' h i j hij ≫ homologyMap (regroup h f g p q hf hg) j =
      δ' (π f ≫ g) i j hij := by
  rw [homologyMap_δ'_assoc, ← homologyMap_comp,
    support_regroup h f g p q hf hg r rp rq, δ']

include rq in
lemma isIso_regroup_of_ses (hr : IsSES r p) :
    IsIso (regroup h f g p q hf hg) :=
  (ses_forgetTo h f p hf r hr).isIso_middle (ses (π f ≫ g)) (𝟙 _) _ (𝟙 _)
    (by rw [Category.id_comp, support_regroup h f g p q hf hg r hr.zero rq])
    (by simp)
end

lemma isIso_regroup [IsIso (biprod.lift p q)] :
    IsIso (regroup h f g p q hf hg) := by
  let e := asIso (biprod.lift p q)
  have h₁ : e.inv ≫ p = biprod.fst := by simp [e]
  have h₂ : e.inv ≫ q = biprod.snd := by simp [e]
  apply isIso_regroup_of_ses h f g p q hf hg (biprod.inr ≫ e.inv) (by simp [h₂])
  exact (IsSES.biprod_inr Y Z).of_iso (Iso.refl _) e.symm (Iso.refl _)
    (by simp) (by simp [h₁])

section
variable {X' T' Y' Z' : CochainComplex C ℤ}
  (h' : X' ⟶ T') (f' : X' ⟶ Y') (g' : X' ⟶ Z')
  (p' : T' ⟶ Y') (q' : T' ⟶ Z')
  (hf' : h' ≫ p' = f') (hg' : h' ≫ q' = g')
  (a : X ⟶ X') (t : T ⟶ T') (b : Y ⟶ Y') (c : Z ⟶ Z')
  (hh : a ≫ h' = h ≫ t) (hab : a ≫ f' = f ≫ b) (hac : a ≫ g' = g ≫ c)
  (hp : t ≫ p' = p ≫ b) (hq : t ≫ q' = q ≫ c)

include hp in
@[reassoc]
lemma forgetTo_natural :
    map h h' a t hh ≫ forgetTo h' f' p' hf' =
      forgetTo h f p hf ≫ map f f' a b hab := by
  simp only [forgetTo, ← map_comp, Category.comp_id, Category.id_comp, hp]

@[reassoc]
lemma support_natural (r : Z ⟶ T) (r' : Z' ⟶ T') (hr : c ≫ r' = r ≫ t) :
    loopMap c ≫ support h' r' = support h r ≫ map h h' a t hh := by
  simp only [support, loopMap, ← map_comp, Category.id_comp, zero_comp, hr]

include hac hp hq in
@[reassoc]
lemma regroup_natural :
    map h h' a t hh ≫ regroup h' f' g' p' q' hf' hg' =
      regroup h f g p q hf hg ≫
        map (π f ≫ g) (π f' ≫ g') (map f f' a b hab) c (by simp [hac]) := by
  ext i
  apply hom_ext _ (i-1) (by omega)
  · simp only [comp_f, Category.assoc, map_f_fst, regroup_f_fst, regroup_f_fst_assoc]
    rw [← comp_f, ← comp_f,
      forgetTo_natural h f p hf h' f' p' hf' a t b hh hab hp]
  · simp only [comp_f, Category.assoc, map_f_snd, regroup_f_snd, map_f_snd_assoc,
      regroup_f_snd_assoc]
    rw [← comp_f, hq, comp_f]

end

/-- Regroup for an actual binary biproduct. -/
abbrev regroup₂ :=
  regroup (biprod.lift f g) f g biprod.fst biprod.snd (by simp) (by simp)

instance : IsIso (regroup₂ f g) :=
  isIso_regroup_of_ses _ _ _ _ _ _ _ _ biprod.inr_snd (.biprod_inr ..)

lemma ses_forgetTo₂ :
    IsSES (support (biprod.lift f g) biprod.inr)
      (forgetTo _ f biprod.fst (by simp)) :=
  ses_forgetTo _ _ _ _ _ (.biprod_inr ..)

end OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber
