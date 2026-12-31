module

public import OAI.NumberTheory.Langlands.AG.GD.GDAcyclic
public import OAI.NumberTheory.Langlands.AG.GD.Product
import OAI.NumberTheory.Langlands.AG.GD.Cone
import OAI.NumberTheory.Langlands.AG.Pullback
import OAI.NumberTheory.Langlands.AG.Space.External
import OAI.NumberTheory.Langlands.AG.SheafBasic

/-! # Acyclicity under finite products -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {ι : Type} {X Y : ι → Space k}
  {G : ∀ i, GD (X i)}

open GD in
def GD.Cone.tuple {U S T : Space k} {c : U ⟶ T} {p : S ⟶ T}
    {f : U ⟶ pi X} {M : Map (pair c) (GD.tuple G) f} {y : ∀ i, S ⟶ X i}
    (z : ∀ i, Cone (M.trans (tupleProj G i)) p (y i)) :
    Cone M p (pi.lift y) where
  leg u s h i := (z i).leg u s h
  edge u s h :=
    ⟨funext fun i => ((z i).edge u s h).src, funext fun i => ((z i).edge u s h).tgt⟩
  natural φ u s h := funext fun i => (z i).natural φ u s h
  comp u v s h j := funext fun i => (z i).comp u v s h j

variable [BM (Space k)] [Biv (Space k)] [Finite ι]

lemma BAcyclic.pi {f : ∀ i, X i ⟶ Y i} (h : ∀ i, BAcyclic (f i)) :
    BAcyclic (pi.map f) :=
  Space.pi.map_stable (k := k) (fun f => BAcyclic f) (fun f _ => .of_iso f) (fun h k => h.comp k)
    (fun h e => h.base e) h

namespace GD

lemma Acyclic.tuple (h : ∀ i, Acyclic (G i)) : Acyclic (GD.tuple G) where
  obj :=
    letI := fun i => (h i).obj
    inferInstance
  arr :=
    letI := fun i => (h i).arr
    inferInstanceAs (Zariski (pi fun i => (G i).arr))
  src := BAcyclic.pi fun i => (h i).src
  lift hc M S _ p := by
    choose V a y ha z using fun i => (h i).lift hc (M.trans (tupleProj G i)) p
    let d := pi.lift fun _ : ι => 𝟙 S
    let b := pb.snd (pi.map a) d
    let r (i : ι) := pb.fst (pi.map a) d ≫ pi.π V i
    refine ⟨_, b, pi.lift (fun i => r i ≫ y i),
      (BAcyclic.pi ha).base (pb.isPullback ..), ⟨Cone.tuple ?_⟩⟩
    intro i
    have e : r i ≫ a i = b := hom_ext fun _ x => congrFun x.property i
    rw [← e,Category.assoc]
    exact (z i).some.pre (r i)

end OAI.NumberTheory.Langlands.AG.GD
