module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.FamDia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Disjoint

/-!
# Mayer–Vietoris on diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

set_option autoImplicit false

namespace DG
variable {T U V T' U' V' : DG}
variable {i : T.Hom U} {p : U.Hom V} {i' : T'.Hom U'} {p' : U'.Hom V'}

lemma SES.fiberMap (h : SES i p) (h' : SES i' p')
    (a : T.Hom T') (b : U.Hom U') (c : V.Hom V')
    (e : ∀ x, b (i x) = i' (a x)) (e' : ∀ x, c (p x) = p' (b x)) :
    SES (a.fiberMap b i i' e) (b.fiberMap c p p' e') := by
  constructor
  · intro x y hxy
    rw [Prod.ext_iff] at hxy
    simp at hxy
    exact Prod.ext (h.injective hxy.1) (h'.injective hxy.2)
  · intro x
    refine Iff.trans Prod.ext_iff ((?_ : _ ↔ ∃ _, _).trans (exists_congr fun _ => Prod.ext_iff.symm))
    simp
    rw [h.exact _, h'.exact _]
    constructor
    · rintro ⟨⟨y,hy⟩,z,hz⟩
      exact ⟨(y,z),hy,hz⟩
    · rintro ⟨y,hf,hs⟩
      exact ⟨⟨_,hf⟩,_,hs⟩
  · intro x
    obtain ⟨y,hy⟩ := h.surjective x.1
    obtain ⟨z,hz⟩ := h'.surjective x.2
    exact ⟨(y,z), by simp [hy,hz]⟩

end DG

universe v u
variable {C : Type u} [Category.{v} C]
variable {T U V W : Theory C}

namespace Dia

lemma SES.evalFiber (q : T.Hom V) {D E F : Dia C} {a : D ⟶ᵈ E} {b : E ⟶ᵈ F}
    (s : SES a b) :
    DG.SES
      ((q.eval F).fiberMap (q.eval E) (b.eval T) (b.eval V) (q.eval_natural b))
      ((q.eval E).fiberMap (q.eval D) (a.eval T) (a.eval V) (q.eval_natural a)) :=
  (s.eval T).fiberMap (s.eval V) ..

lemma eval_bicart (D : Dia C)
    (p : T.Hom U) (q : T.Hom V) (i : U.Hom W) (j : V.Hom W)
    (h : ∀ k, DG.Bicart (p.app (D.X k)) (q.app (D.X k)) (i.app (D.X k)) (j.app (D.X k))) :
    DG.Bicart (p.eval D) (q.eval D) (i.eval D) (j.eval D) := by
  let prop (X) (_ : ℤ) := DG.Bicart (p.app X) (q.app X) (i.app X) (j.app X)
  have comm (E : Dia C) (he : E.Every prop) (x) :
      i.eval E (p.eval E x) = j.eval E (q.eval E x) := by
    refine eval_ext fun k => ?_
    simpa [Theory.Hom.get_eval] using (he k).comm (E.get _ x k)
  refine D.cellular'
    (fun E => DG.Bicart (p.eval E) (q.eval E) (i.eval E) (j.eval E)) prop h ?_ ?_ ?_
  · intro E _
    exact DG.Bicart.of_qi (comm E fun k => isEmptyElim k)
      (p.eval_qi E fun k => isEmptyElim k) (j.eval_qi E fun k => isEmptyElim k)
  · intro X n hx
    let E := of X
    exact (DG.Bicart.equiv
      ((E.up n).eval T) ((E.up n).eval U) ((E.up n).eval V) ((E.up n).eval W)
      (p.eval_natural _) (q.eval_natural _) (i.eval_natural _) (j.eval_natural _)
      (comm E fun _ => hx) (comm (E.raise n) fun _ => hx)
      (E.ev_up_bijective ..) (E.ev_up_bijective ..)
      (E.ev_up_bijective ..) (E.ev_up_bijective ..)).mp hx
  · intro D E F a b s _ he _ d f
    refine ⟨comm E he, ?_⟩
    exact (s.evalFiber q).triangle.qi_middle (s.evalFiber i).triangle _ _ _
      (by intro; ext <;> simp [Theory.Hom.eval_natural])
      (by intro; ext <;> simp [Theory.Hom.eval_natural])
      f.qi d.qi

lemma eval_nat_mv (D : Dia C)
    {F G H J : C ⥤ TopCat.{0}} (i : G ⟶ F) (j : H ⟶ F) (p : J ⟶ G) (q : J ⟶ H)
    (h : ∀ k, Sing.MV (p.app (D.X k)) (q.app (D.X k)) (i.app (D.X k)) (j.app (D.X k)))
    (M : Type) [AddCommGroup M] :
    DG.Bicart ((D.nat i).eval (Sing M)) ((D.nat j).eval (Sing M))
      ((D.nat p).eval (Sing M)) ((D.nat q).eval (Sing M)) :=
  D.eval_bicart ((Sing M).nat i) ((Sing M).nat j)
    ((Sing M).nat p) ((Sing M).nat q) (fun k => (h k).co M)

end Dia

open Function

lemma DG.pi_bijective_H {I : Type} {A : DG} {B : I → DG} {p : ∀ i, A.Hom (B i)}
    (h : Bijective (fun x i => p i x)) :
    Bijective (fun x i => (p i).H x) := by
  constructor
  · intro x y e
    obtain ⟨z,hz,zsub⟩ := A.exists_cl (x-y)
    have hi (i) : ∃ b, (B i).d b = p i z := by
      apply (DG.cl_eq_zero (show (B i).Cycle (p i z) from (p i).cycle hz)).mp
      rw [← (p i).H_cl _ hz, zsub, map_sub]
      exact sub_eq_zero.mpr (congrFun e i)
    choose b hb using hi
    obtain ⟨a,ha⟩ := h.2 b
    subst b
    rw [← sub_eq_zero, ← zsub, DG.cl_eq_zero]
    exact ⟨a, h.1 (funext fun i => by dsimp only; rw [← (p i).d_apply₀]; exact hb i)⟩
  · intro y
    choose b hb he using fun i => (B i).exists_cl (y i)
    obtain ⟨x,hx⟩ := h.2 b
    subst b
    have xc : A.Cycle x := by
      apply h.1
      funext i
      dsimp only
      rw [← (p i).d_apply₀, map_zero]
      exact hb i
    exact ⟨A.cl x xc, funext fun i => by dsimp only; rw [DG.Hom.H_cl]; exact he i⟩

namespace Dia

lemma eval_pi_bijective (D : Dia C) {I : Type} {F : I → Theory C} (p : ∀ i, T.Hom (F i))
    (h : ∀ k, Bijective (fun x i => (p i).app (D.X k) x)) :
    Bijective (fun x i => (p i).eval D x) := by
  constructor
  · intro x y e
    refine eval_ext fun k => (h k).1 (funext fun i => ?_)
    simpa [Theory.Hom.get_eval] using congrArg (fun z => D.get (F i) z k) (congrFun e i)
  · intro y
    choose x hx using fun k => (h k).2 (fun i => D.get (F i) (y i) k)
    refine ⟨D.pack T x, funext fun i => eval_ext fun k => ?_⟩
    simpa [Theory.Hom.get_eval] using congrFun (hx k) i

open Set _root_.Topology Topology

lemma B_nat_bijective (D : Dia C) {I : Type} [Finite I]
    {F : I → C ⥤ TopCat.{0}} {G : C ⥤ TopCat.{0}} (p : ∀ i, F i ⟶ G)
    (op : ∀ k i, IsOpenEmbedding ((p i).app (D.X k)))
    (cov : ∀ k, ⋃ i, range ((p i).app (D.X k)) = univ)
    (dis : ∀ k, Pairwise (fun i j =>
      Disjoint (range ((p i).app (D.X k))) (range ((p j).app (D.X k)))))
    (M : Type) [AddCommGroup M] :
    Bijective (fun x i => (D.nat (p i)).B M x) := by
  exact DG.pi_bijective_H <| D.eval_pi_bijective (fun i => (Sing M).nat (p i)) fun k =>
    DG.prodAll.toPi_bijective.comp
      (Sing.pull_bijective_disjoint (M := M) _ (op k) (cov k) (dis k))

end Dia

/-! Mayer–Vietoris over subsets of the base -/

open Set _root_.Topology Topology

variable {A : Type} [TopologicalSpace A] {s t : Set A}

namespace TopFam

abbrev patchFam (s : Set A) : TopFam A ⥤ TopFam s :=
  pullFunctor Subtype.val continuous_subtype_val

abbrev patchTot (s : Set A) : TopFam A ⥤ TopCat.{0} :=
  patchFam s ⋙ totalFunctor s

abbrev patchIncl (s : Set A) : patchTot s ⟶ totalFunctor A :=
  backNat _ _

abbrev incPatch (h : s ⊆ t) : patchTot s ⟶ patchTot t :=
  Functor.whiskerLeft (patchFam t) (backNat _ (continuous_inclusion h))

variable (X : TopFam A)

lemma patchIncl_embedding (s : Set A) : IsEmbedding ((patchIncl s).app X) :=
  (X.topPB_back _ _).isEmbedding_fst .subtypeVal

lemma incPatch_embedding (h : s ⊆ t) : IsEmbedding ((incPatch h).app X) :=
  (((patchFam t).obj X).topPB_back _ _).isEmbedding_fst (.inclusion h)

lemma patchIncl_range (s : Set A) : range ((patchIncl s).app X) = X.proj ⁻¹' s :=
  (X.topPB_back _ _).range_fst.trans (by rw [Subtype.range_val])

lemma incPatch_range (h : s ⊆ t) :
    range ((incPatch h).app X) = (Subtype.val ∘ ((patchFam t).obj X).proj) ⁻¹' s :=
  (((patchFam t).obj X).topPB_back _ _).range_fst.trans (by rw [range_inclusion]; rfl)

lemma mv_patch (hs : IsOpen s) (ht : IsOpen t) (h : s ∪ t = univ) :
    Sing.MV ((incPatch (show s ∩ t ⊆ s from inter_subset_left)).app X)
      ((incPatch inter_subset_right).app X)
      ((patchIncl s).app X) ((patchIncl t).app X) := by
  refine .of_cover (incPatch_embedding ..) (incPatch_embedding ..)
    (patchIncl_embedding ..) (patchIncl_embedding ..) (fun _ => rfl) ?_ ?_
  · rw [patchIncl_range, incPatch_range]
    exact fun x hx => ⟨hx, (((patchFam t).obj X).proj x).property⟩
  · rw [patchIncl_range, patchIncl_range, (hs.preimage X.continuous_proj).interior_eq,
      (ht.preimage X.continuous_proj).interior_eq, ← preimage_union, h, preimage_univ]

end TopFam

namespace Dia

variable (D : Dia (TopFam A))

abbrev patchT (s : Set A) : Dia (TopFam s) :=
  D.map (TopFam.patchFam s)

abbrev patchIncl (s : Set A) : (D.patchT s).totalT ⟶ᵈ D.totalT :=
  D.nat (TopFam.patchIncl s)

abbrev incPatch (h : s ⊆ t) : (D.patchT s).totalT ⟶ᵈ (D.patchT t).totalT :=
  D.nat (TopFam.incPatch h)

variable (M : Type) [AddCommGroup M]

lemma mv_patch (hs : IsOpen s) (ht : IsOpen t) (h : s ∪ t = univ) :
    DG.Bicart
      ((D.patchIncl s).eval (Sing M))
      ((D.patchIncl t).eval (Sing M))
      ((D.incPatch (show s ∩ t ⊆ s from inter_subset_left)).eval (Sing M))
      ((D.incPatch inter_subset_right).eval (Sing M)) :=
  D.eval_nat_mv _ _ _ _ (fun _ => TopFam.mv_patch _ hs ht h) _

lemma B_incPatch_bijective {I : Type} [Finite I] {u : I → Set A}
    (h : ∀ i, u i ⊆ s) (ho : ∀ i, IsOpen (u i))
    (hd : Pairwise (Disjoint on u)) (hc : ⋃ i, u i = s) :
    Bijective (fun x i => (D.incPatch (h i)).B M x) := by
  refine D.B_nat_bijective (fun i => TopFam.incPatch (h i)) ?_ ?_ ?_ M
  · intro k i
    refine ⟨TopFam.incPatch_embedding .., ?_⟩
    rw [TopFam.incPatch_range]
    exact (ho i).preimage (continuous_subtype_val.comp (TopFam.continuous_proj _))
  · intro k
    simp_rw [TopFam.incPatch_range]
    erw [← preimage_iUnion, hc]
    exact eq_univ_of_forall (fun _ => Subtype.property _)
  · intro k i j hij
    rw [TopFam.incPatch_range, TopFam.incPatch_range]
    exact (hd hij).preimage _

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
