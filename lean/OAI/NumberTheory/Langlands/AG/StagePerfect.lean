module

public import OAI.NumberTheory.Langlands.AG.StageTower
public import OAI.NumberTheory.Langlands.AG.Gr.Perfection
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.Torsor

/-! # Torsors after perfection -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {G X Y Z B : Space k} [Gr G]


lemma _root_.OAI.NumberTheory.Langlands.AG.ZarSurj.after_perfection [IsScheme Y] {f : X ⟶ Y}
    (hf : ZarSurj f) : ZarSurj (f.perfection p) := by
  apply zarSurj_perfect p
  intro A _ y q
  obtain ⟨s,hs,x,e⟩ := (hf ((perfection.proj p Y).app y) q).exists_away
  have := perfectRing_away p s
  obtain ⟨x,rfl⟩ := (PerfectEquiv.proj p X _).2 x
  have eq : (f.perfection p).app x = (Y.perfection p).map (toAway s) y := by
    apply (PerfectEquiv.proj p Y _).1
    rw [(perfection.proj p Y).naturality]
    exact e
  exact .of_away hs (fun ψ => ⟨(X.perfection p).map ψ x,
    by rw [(f.perfection p).naturality,eq,map_comp]⟩)

lemma Ac.IsTorsor.after_perfection [IsScheme X] [IsScheme Y] [IsScheme G] {a : Ac G X}
    {f : X ⟶ Y} (ht : a.IsTorsor f) :
    (a.perfection p).IsTorsor (f.perfection p) := by
  apply isTorsor_perfect p _ (ht.inv.perfection p) (ht.surj.after_perfection p)
  intro A _ x y e
  obtain ⟨g,hg,u⟩ := ht.unique ((Space.perfection.proj p X).app x)
    ((Space.perfection.proj p X).app y) (congrArg (Space.perfection.proj p Y).app e)
  obtain ⟨g,rfl⟩ := (PerfectEquiv.proj p G _).2 g
  exact ⟨g,(PerfectEquiv.proj p X _).1 hg,
    fun h eh => (PerfectEquiv.proj p G _).1
      (u _ (congrArg (Space.perfection.proj p X).app eh))⟩

variable (X Y) in
@[expose] def bisect : (X ×ₛ Y).perfection p ⟶ X.perfection p ×ₛ Y.perfection p :=
  prod.lift (prod.fst.perfection p) (prod.snd.perfection p)

instance [IsScheme X] [IsScheme Y] : IsIso (bisect p X Y) := by
  apply PerfectEquiv.isIso (p := p)
  intro A _
  constructor
  · intro x y e
    exact (PerfectEquiv.proj p _ _).1 (congrArg (prod.map (perfection.proj p X)
      (perfection.proj p Y)).app e)
  · rintro ⟨x,y⟩
    obtain ⟨z,e⟩ := (PerfectEquiv.proj p (X ×ₛ Y) A).2
      ((perfection.proj p _).app x,(perfection.proj p _).app y)
    exact ⟨z, Prod.ext ((PerfectEquiv.proj p _ _).1 (congrArg Prod.fst e))
      ((PerfectEquiv.proj p _ _).1 (congrArg Prod.snd e))⟩

lemma equiv_bisect (a : Ac G X) (b : Ac G Y) :
    ((a.prod b).perfection p).Equivariant ((a.perfection p).prod (b.perfection p)) (bisect p X Y) := by
  have f : (a.prod b).Equivariant a prod.fst := fun _ _ _ => rfl
  have g : (a.prod b).Equivariant b prod.snd := fun _ _ _ => rfl
  exact fun _ _ _ => Prod.ext (f.perfection p _ _) (g.perfection p _ _)


namespace Ac

variable {a : Ac G X} {b : Ac G Y}

lemma equiv_inv {e : X ≅ Y} (h : a.Equivariant b e.hom) :
    b.Equivariant a e.inv := by
  intro A g y
  apply ((isIso_iff_bijective e.hom).mp (inferInstance : IsIso e.hom) A).1
  rw [h]
  simp

lemma IsTorsor.iso_over [Zariski B] [Zariski Z] {f : X ⟶ B} {q : Y ⟶ Z}
    (ht : a.IsTorsor f) (hu : b.IsTorsor q)
    (e : X ≅ Y) (h : a.Equivariant b e.hom) :
    ∃ i : B ≅ Z, f ≫ i.hom = e.hom ≫ q := by
  obtain ⟨i,hi⟩ := ht.exists_desc (e.hom ≫ q) (fun _ g x => by
    simp only [comp_app,h g x,hu.inv g])
  obtain ⟨j,hj⟩ := hu.exists_desc (e.inv ≫ f) (fun _ g y => by
    simp only [comp_app,equiv_inv h g y,ht.inv g])
  refine ⟨⟨i,j,ht.surj.hom_ext ?_,hu.surj.hom_ext ?_⟩,hi⟩
  · rw [← Category.assoc,hi,Category.assoc,hj]; simp
  · rw [← Category.assoc,hj,Category.assoc,hi]; simp

end OAI.NumberTheory.Langlands.AG.Gr.Ac
