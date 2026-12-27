module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RailDiff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Fast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rail.Core.RailExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesUniversal

/-!
# Absolute row cores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat

variable {C : Type*} [Category* C] [Preadditive C] {n : ℕ}
variable {D : Type*} [Category* D]

lemma diff_split {r : Rail n C} {E O} (e : Parts r.piece E) (o : Parts r.overlap O)
    (h : ∀ i, IsSplitEpi (r.right i)) :
    IsSplitEpi (r.diff e o) := by
  refine (isSplitEpi_iff_test _).mpr fun F _ => ?_
  rw [← r.diff_post e o F]
  exact Rail.epi_diff _ _ _ fun i =>
    show Epi (F.map (r.right i)) from by have := h i; infer_instance

lemma post_core [Preadditive D] [HasFiniteBiproducts C]
    {r : Rail n C} {K} {d : r.Legs K} (h : Rail.Core d)
    (s : ∀ i, IsSplitEpi (r.right i))
    (F : C ⥤ D) [F.Additive] :
    Rail.Core (d.post F) := by
  let e : Parts r.piece _ := Parts.coproduct .finite
  let o : Parts r.overlap _ := Parts.coproduct .finite
  have := diff_split e o s
  have k := (HasGInv.of_isSplitEpi (r.diff e o)).absKernel _ (h.isKernel e o)
  have abs : AbsKernel ((d.post F).ι (e.map F)) ((r.post F).diff (e.map F) (o.map F)) := by
    rw [Rail.Legs.ι_post, Rail.diff_post]
    exact k.map F
  exact .of_kernel _ _ abs.isLimit

/-- A precise core in the slow category gives a core in fast. -/
lemma fast_core [FDel C] {r : Rail n (Fast C)} {K} (d : r.Legs K)
    (k : Rail.Core (d.post (Fast.forget C)))
    (p : Rail.Precise (d.post (Fast.forget C))) :
    Rail.Core d where
  hom_ext e := Fast.Hom.ext (k.hom_ext (fun i => congrArg Fast.Hom.f (e i)))
  lift_exists v := by
    obtain ⟨f,h⟩ := k.lift_exists (v.post (Fast.forget C))
    exact ⟨⟨f,p.detect (fun i => (h i).symm ▸ (v.π i).fast)⟩,
      fun i => Fast.Hom.ext (h i)⟩

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Cell test for a kernel of strings of diagrams with split overlaps. -/
lemma core_test [Abelian D] [HasFiniteBiproducts C]
    {I : Type*} [Preorder I] [Finite I]
    {r : Rail n (I ⥤ C)} {K} (d : r.Legs K) (k : ∀ a, Rail.Core (d.app a))
    (s : ∀ a j, IsSplitEpi ((r.right j).app a))
    (F : C ⥤ D) [F.Additive]
    (c : Cell I) (i : ℤ)
    (piece : ∀ j, (c.cochain (r.piece j ⋙ F)).ExactAt i)
    (overlap : ∀ j, (c.cochain (r.overlap j ⋙ F)).ExactAt (i-1)) :
    (c.cochain (K ⋙ F)).ExactAt i := by
  let W := (Functor.whiskeringRight I _ _).obj F
  have h : Rail.Core (d.post W) :=
    .of_app (fun a => post_core (k a) (s a) F)
  refine h.cell_exact (fun j => ?_) c i piece overlap
  have inst a : Epi (((r.post W).right j).app a) :=
    show Epi (F.map ((r.right j).app a)) from by have := s a j; infer_instance
  exact NatTrans.epi_of_epi_app _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro
