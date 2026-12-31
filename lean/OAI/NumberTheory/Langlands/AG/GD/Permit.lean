module

public import OAI.NumberTheory.Langlands.AG.PerfectionLocal
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.AG.GD.Action

/-!
# Groupoid maps tested on perfect rings
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD

open Langlands
open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {X Y : Space k} {G : GD X} {H : GD Y}

instance [PerfectLocal p X] [PerfectLocal p Y] [PerfectLocal p G.arr]
    {f : Y ⟶ X} (P : G.Action f) : PerfectLocal p P.gd.arr :=
  inferInstanceAs (PerfectLocal p (pb G.src f))

section Restrict
variable (G) (f : Y ⟶ X)

lemma restrict_boundary_square :
    IsPullback (G.restrictMap f).arr (prod.lift (G.restrict f).src (G.restrict f).tgt)
      (prod.lift G.src G.tgt) (prod.map f f) := by
  apply isPullback_of_app
  · ext A a : 2; exact Prod.ext a.edge.src a.edge.tgt
  · exact fun _ _ _ ha hx =>
      Restrict.Arrow.ext (congrArg Prod.fst hx) (congrArg Prod.snd hx) ha
  · exact fun _ a x h =>
      ⟨⟨x.1,x.2,a,congrArg Prod.fst h,congrArg Prod.snd h⟩,rfl,rfl⟩

instance [PerfectLocal p X] [PerfectLocal p Y] [PerfectLocal p G.arr] :
    PerfectLocal p (G.restrict f).arr :=
  (G.restrict_boundary_square f).perfectLocal p

end Restrict

structure Permit (G : GD X) (H : GD Y) (f : X ⟶ Y) where
  push {A : CommAlgCat.{0} k} [PerfectRing A p] (a : G.arr A) : H.arr A
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (a : G.arr A) :
    push (G.arr.map φ a) = H.arr.map φ (push a)
  src {A : CommAlgCat.{0} k} [PerfectRing A p] (a : G.arr A) :
    H.src.app (push a) = f.app (G.src.app a)
  tgt {A : CommAlgCat.{0} k} [PerfectRing A p] (a : G.arr A) :
    H.tgt.app (push a) = f.app (G.tgt.app a)
  comp {A : CommAlgCat.{0} k} [PerfectRing A p] (a b : G.arr A) (h) :
    push (G.comp a b h) = H.comp (push a) (push b) (by rw [src, tgt, h])

private def compHom (G : GD X) : pb G.tgt G.src ⟶ G.arr where
  app x := G.comp _ _ x.property
  naturality _ _ := (G.map_comp ..).symm

variable {p} {f : X ⟶ Y} [PerfectLocal p X] [PerfectLocal p G.arr]
  [Zariski Y] [Zariski H.arr] (P : Permit p G H f)

@[no_expose]
def Permit.issue : G.Map H f := by
  let F := PerfectLocal.lift p P.push P.map
  have s : F ≫ H.src = G.src ≫ f :=
    PerfectLocal.hom_ext p (fun _ _ a => by simpa [F] using P.src a)
  have t : F ≫ H.tgt = G.tgt ≫ f :=
    PerfectLocal.hom_ext p (fun _ _ a => by simpa [F] using P.tgt a)
  let u : pb G.tgt G.src ⟶ pb H.tgt H.src :=
    pb.lift (pb.fst .. ≫ F) (pb.snd .. ≫ F)
      (by rw [Category.assoc,Category.assoc,s,t,(pb.isPullback ..).w_assoc])
  have e : compHom G ≫ F = u ≫ compHom H := by
    apply PerfectLocal.hom_ext p
    rintro A _ ⟨⟨a,b⟩,h⟩
    change F.app (G.comp a b h) = H.comp (F.app a) (F.app b) _
    rw [PerfectLocal.lift_app,P.comp]
    congr 1 <;> simp [F]
  exact ⟨F,fun a => congrArg (·.app a) s,fun a => congrArg (·.app a) t,
    fun a b h => congrArg (·.app ⟨(a,b),h⟩) e⟩

lemma Permit.issue_app {A : CommAlgCat.{0} k} [PerfectRing A p] (a : G.arr A) :
    P.issue.arr.app a = P.push a :=
  PerfectLocal.lift_app p P.push P.map a

end OAI.NumberTheory.Langlands.AG.GD
