module

public import OAI.NumberTheory.Langlands.External
import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-! # Pushforward of external products -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]

section
variable {A B C X Y Z : Space k} {f : A ⟶ C} {g : B ⟶ C} {a : A ⟶ B}
  {p : X ⟶ Z} {q : Y ⟶ Z} {b : X ⟶ Y}
  (α : Op f) (β : Op p)

lemma outer_post_right (hf : BRep f) (hb : BProper b) (hq : BRep q) (e : b ≫ q = p) :
    α.outer (β.post b e) =
      (α.outer β).post (prod.map (𝟙 _) b) (congrArg (prod.map f) e) := by
  subst p
  rw [outer, post_base _ hb hq _ (prod.map_snd_pb _ b) rfl (prod.map_snd_pb A (b ≫ q))]
  exact thenAs_post _ _ (hf.base (prod.map_fst_pb ..))
    (hb.base (prod.map_snd_pb ..)) (hq.base (prod.map_snd_pb ..)) ..

lemma outer_post_left (ha : BProper a) (hg : BRep g) (hp : BRep p) (e : a ≫ g = f) :
    (α.post a e).outer β =
      (α.outer β).post (prod.map a (𝟙 _)) (congrArg (prod.map · p) e) := by
  subst f
  rw [outer_flip _ _ hg hp,outer_flip _ _ (ha.rep.comp hg) hp,
    post_base _ ha hg _ (prod.map_fst_pb a _) rfl (prod.map_fst_pb (a ≫ g) X)]
  exact thenAs_post _ _ (hp.base (prod.map_snd_pb ..))
    (ha.base (prod.map_fst_pb ..)) (hg.base (prod.map_fst_pb ..)) ..

lemma outer_post (ha : BProper a) (hg : BRep g) (hb : BProper b) (hq : BRep q)
    (e : a ≫ g = f) (d : b ≫ q = p) :
    (α.post a e).outer (β.post b d) =
      (α.outer β).post (prod.map a b) (congrArg₂ prod.map e d) := by
  subst f p
  rw [outer_post_left _ _ ha hg hq, outer_post_right _ _ (ha.rep.comp hg) hb hq]
  exact post_post _ (BProper.prod_map (.id _) hb) (ha.prod_map (.id _)) (hg.prod_map hq) ..

lemma outer_smul (c d : ℚ) :
    (c • α).outer (d • β) = (c * d) • α.outer β := by
  erw [outer, outer, ← baseₗ_apply (α := c • α), ← baseₗ_apply (α := d • β),
    map_smul,map_smul, ← thenAsₗ_apply,map_smul,map_smul, LinearMap.smul_apply,
    mul_smul, smul_comm]
  rfl

end

variable {ι : Type} {X Y Z : ι → Space k}
    {f : ∀ i, X i ⟶ Z i} {g : ∀ i, Y i ⟶ Z i} {a : ∀ i, X i ⟶ Y i}
    (α : ∀ i, Op (f i))

lemma family_post [fi : Finite ι] (ha : ∀ i, BProper (a i)) (hg : ∀ i, BRep (g i))
    (e : ∀ i, a i ≫ g i = f i) :
    family (fun i => (α i).post (a i) (e i)) =
      (family α).post (pi.map a) (congrArg pi.map (funext e)) := by
  induction ι, fi using wide.induction with
  | empty =>
    have := pi.map_iso a isEmptyElim
    have := pi.map_iso g isEmptyElim
    rw [family_empty, family_empty,
      ← BEquiv.then_equiv (.iso (pi.map g)) (.iso (pi.map a)) _ (congrArg pi.map (funext e))]
    exact (thenEquiv_post (.iso _) ..).symm
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    have ra := BProper.pi_map fun j : wide.Tail i => ha j
    have rg := BRep.pi_map fun j : wide.Tail i => hg j
    erw [family_step _ i rfl, family_step α i rfl,
      ih i _ (fun j => ha j) (fun j => hg j),
      outer_post _ _ (ha i) (hg i) ra rg]
    exact post_base _ ((ha i).prod_map ra) ((hg i).prod_map rg)
      _ (pi.separate_pb i a) _ _

lemma family_smul [fi : Fintype ι] (c : ι → ℚ) :
    family (fun i => c i • α i) = (∏ i, c i) • family α := by
  classical
  induction ι, fi using wide.inductionF with
  | empty => rw [family_empty,family_empty,Finset.univ_eq_empty,Finset.prod_empty,one_smul]
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    rw [family_step _ i rfl, family_step α i rfl,
      Fintype.prod_eq_mul_prod_subtype_ne c i,
      ih i _ (fun j => c j), outer_smul, ← baseₗ_apply, map_smul]
    rfl

end OAI.NumberTheory.Langlands.AG.Op
