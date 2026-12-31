module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Labels
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FTensorGood

/-! # The projective bundle basis evaluation map -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

variable {K : Type} [Field K]

namespace FCx

variable {A B C : FCx K}

lemma compH (f : B.Hom C) (g : A.Hom B) (p i x) :
    ((f.comp g).fil p).H i x = (f.fil p).H i ((g.fil p).H i x) := by
  induction x using Cx.induction with
  | cls => rfl

lemma replace (r : (A.tensor C).Hom C) {f g : B.Hom C}
    {s} (h : Step.Between s f g) (k : (r.comp (A.id.tensor f)).Good) :
    (r.comp (A.id.tensor g)).Good := by
  obtain ⟨_,v⟩ := left_step A s h
  intro p i
  have eq (x) :
      ((A.id.tensor f).fil p).H i x = ((A.id.tensor g).fil p).H i x := by
    apply (swap_good A C p i).1
    rw [← compH,← compH,swap_tensor,swap_tensor,compH,compH,v.fil]
  have eq' : ((r.comp (A.id.tensor f)).fil p).H i = ((r.comp (A.id.tensor g)).fil p).H i := by
    ext; rw [compH,compH,eq]
  rw [← eq']
  exact k p i

lemma good_id (A : FCx K) : A.id.Good :=
  fun _ => Cx.Hom.qi_of_bijective _ fun _ => Function.bijective_id

end FCx

namespace DR

open CategoryTheory NumberTheory.Langlands.AG Space Axis FCx

variable {X Y Z X' Y' : Over (spec K)} {d : ℕ}

@[expose] public def evaluate (f : X ⟶ Y) (a : (δ K d).Hom (total X)) :=
  (totalPair X).pre (move f) a

public lemma evaluate_natural (f : X ⟶ Y) (g : X' ⟶ Y')
    (u : X' ⟶ X) (v : Y' ⟶ Y) (w : u ≫ f = g ≫ v)
    (a : (δ K d).Hom (total X)) :
    (move u).comp (evaluate f a).desc =
      (evaluate g ((move u).comp a)).desc.comp ((move v).tensor (δ K d).id) := by
  apply eq_tensor
  intro n i j e x y
  simp only [Hom.comp,LinearMap.comp_apply,tensor_pure,Pair.desc_pure]
  refine (move_pair u e _ _).trans ?_
  have m : (move u).f i ((move f).f i x) = (move g).f i ((move v).f i x) :=
    congrArg (fun b => Hom.f b i x)
      (show (move u).comp (move f) = (move g).comp (move v) by rw [move_comp,move_comp,w])
  exact congrArg (fun z => (totalPair X').pair e z _) m

public lemma evaluate_prod (f : X ⟶ Y) (g : X ⟶ Z) (a : (δ K d).Hom (total Z))
    (ha : a.Good) (h : (exterior f g).desc.Good) :
    (evaluate f ((move g).comp a)).desc.Good := by
  have w : (evaluate f ((move g).comp a)).desc =
      (exterior f g).desc.comp ((total Y).id.tensor a) := by
    apply eq_tensor
    intros
    simp only [Hom.comp,LinearMap.comp_apply,tensor_pure,Pair.desc_pure]
    rfl
  rw [w]
  exact h.comp ((good_id _).tensor ha)

public lemma evaluate_replace (f : X ⟶ Y) {a b : (δ K d).Hom (total X)}
    {F : First K} {L : Pic X.left} (ha : F.Labels L a) (hb : F.Labels L b)
    (h : (evaluate f a).desc.Good) : (evaluate f b).desc.Good := by
  let r := ((totalPair X).pre (move f) (total X).id).desc
  have w (c : (δ K d).Hom (total X)) :
      (evaluate f c).desc = r.comp ((total Y).id.tensor c) := by
    apply eq_tensor
    intros
    simp only [r,Hom.comp,LinearMap.comp_apply,tensor_pure,Pair.desc_pure]
    rfl
  rw [w] at h ⊢
  obtain ⟨_,s⟩ := ha.step hb
  exact replace r s h

public lemma evaluate_empty (f : X ⟶ Y) (a : (δ K d).Hom (total X))
    (e : IsEmpty Y.left.Pt) : (evaluate f a).desc.Good := by
  have x (n) : Subsingleton ((total X).X n) :=
    empty full ⟨fun t => e.false (ptMap f.left t)⟩ n
  have y (n) (z : ((total Y).tensor (δ K d)).X n) : z = 0 := by
    induction z using inductionT with
    | zero => rfl
    | add => simp [*]
    | tmul _ b _ =>
      obtain rfl : b = 0 := (empty full e _).allEq ..
      simp
  intro p
  exact Cx.Hom.qi_of_bijective _ fun i =>
    ⟨fun _ _ _ => Subtype.ext ((y i _).trans (y i _).symm),
     fun _ => ⟨0,Subtype.ext ((x i).allEq ..)⟩⟩

end DR
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
