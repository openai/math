module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist.Foil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist.MistFraction
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Print

/-!
# Receipt for a peg pair

Suppose we have an old_years → new_years link as in
`Mist`. Then a graph match along it (old graph to new
pair image) yields a ratio agreement: in the new category
the peg is invertible, and the ratio gives the old action.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist
open Filter LatticeModifications Icarus
open scoped Ac

variable {I : Type} {U : UFrame I}

variable [Serre.Available.{0}]
variable {J : Type} {V : UFrame J} {K : Ac.{0}} [Tensor K]
variable {S : Beacon K U} {T : Beacon K V} {b : U.Branch V} {θ : Dispatch S T b}
variable {X Y : Straws I K}

namespace Link

variable {A A' : S.world} {D D' : T.world}
variable (l : Link θ) (p : Foil θ X A D) (q : Foil θ Y A' D')

private theorem marked {W : Straws I K} {x : S.Cuts W} {y : T.Cuts (cull b K W)}
    (t : Tracks θ x y)
    (u : Mor (S.send X) (S.send W)) (v : Mor (echo θ X) (echo θ W))
    (hu : u.range = S.fuse x) (hv : v.range = T.fuse y) :
    ((l.entry p).inv ≫ₐ l.α.map u ≫ₐ (l.η.app W).hom).range =
      (p.edge.inv ≫ₐ v).range := by
  rw [(l.entry p).inv_epic.range_seq, p.edge.inv_epic.range_seq,
      Mor.range_seq, ← l.exact.sub_range, hu, hv]
  exact l.cuts t

private theorem project {W : Straws I K} (m : Mor W Y)
    {u : Mor (S.send X) (S.send W)} {f : Mor (S.send X) (S.send Y)}
    (hu : u ≫ₐ S.send.map m = f) :
    ((l.entry p).inv ≫ₐ l.α.map u ≫ₐ (l.η.app W).hom) ≫ₐ
      ((echo θ).map m ≫ₐ q.edge.hom) = l.walk p q f := by
  have e : (l.η.app W).hom ≫ₐ ((echo θ).map m ≫ₐ q.edge.hom) =
      l.α.map (S.send.map m) ≫ₐ (l.entry q).hom := by
    rw [← Mor.seq_assoc]
    have t : (l.η.app W).hom ≫ₐ (echo θ).map m =
        l.α.map (S.send.map m) ≫ₐ (l.η.app Y).hom :=
      (l.η.natural _).symm
    rw [t,Mor.seq_assoc]; rfl
  rw [← hu,walk,l.α.map_seq]
  simp only [Mor.seq_assoc,e]

private theorem projected {W : Straws I K} (m : Mor W Y)
    (v : ∀ j, Mor ((echo θ X).rep j) ((echo θ W).rep j))
    (a : ∀ j, Mor (D.rep j) (D'.rep j))
    (h : ∀ᶠ j in V.f,
      v j ≫ₐ (T.f j).map ((Ac.eval _ (b.base j)).map m) ≫ₐ q.post j =
        p.post j ≫ₐ a j) :
    (p.edge.inv ≫ₐ T.plan.map (echo θ X) (echo θ W) v) ≫ₐ
      ((echo θ).map m ≫ₐ q.edge.hom) = T.plan.map D D' a := by
  apply p.edge.hom_epic.cancel.mp
  rw [Mor.seq_assoc p.edge.inv]
  rw [← Mor.seq_assoc, p.edge.hom_inv, Mor.aid_seq]
  change _ ≫ₐ T.plan.map (echo θ W) (echo θ Y)
    (fun j => (T.f j).map ((Ac.eval _ (b.base j)).map m)) ≫ₐ
      T.plan.map _ _ q.post = T.plan.map _ D p.post ≫ₐ _
  rw [← T.plan.map_seq, ← T.plan.map_seq, ← T.plan.map_seq]
  exact T.plan.map_congr_ae _ _ h

public theorem ticket
    (f : ∀ i, Mor ((S.send X).rep i) ((S.send Y).rep i))
    (a : ∀ j, Mor (D.rep j) (D.rep j))
    (n : ∀ j, Mor (D.rep j) (D'.rep j))
    {x : S.Cuts (bip X Y)} {y : T.Cuts (cull b K (bip X Y))}
    (h : Tracks θ x y)
    (old : ∀ᶠ i in U.f, (S.f i).graphSb (f i) = x i)
    (dst : ∀ᶠ j in V.f, ∃ (g : Mor ((echo θ X).rep j) ((echo θ X).rep j))
        (w : Mor ((echo θ X).rep j) ((echo θ Y).rep j)),
      g ≫ₐ p.post j = p.post j ≫ₐ a j ∧
      w ≫ₐ q.post j = p.post j ≫ₐ n j ∧
      icon (T.c j) g w = y j) :
    Ticket (l.walk p q (S.plan.map (S.send X) (S.send Y) f))
      (T.plan.map D D a) (T.plan.map D D' n) := by
  obtain ⟨g,hg⟩ := V.eventually_exists.mp dst
  obtain ⟨w,e⟩ := V.eventually_exists.mp hg
  let u := S.plan.map (S.send X) (S.send (bip X Y))
    (fun i => fork (S.c i) (aid _) (f i))
  let k := fun j => fork (T.c j) (g j) (w j)
  let v := T.plan.map (echo θ X) (echo θ (bip X Y)) k

  have hu : u.range = S.fuse x :=
    (S.plan.sub_range _ _ _).symm.trans (S.plan.sub_congr_ae _
      (old.mono fun i hi => ((graph (f i)).symm.trans hi :)))
  have hv : v.range = T.fuse y :=
    (T.plan.sub_range _ _ _).symm.trans (T.plan.sub_congr_ae _
      (e.mono fun _ he => he.2.2))

  refine (steady T.bulk).ticket
    (l := (echo θ).map (X := bip X Y) bip.fst ≫ₐ p.edge.hom)
    (r := (echo θ).map (X := bip X Y) bip.snd ≫ₐ q.edge.hom)
    ?_ ?_ ?_ ?_ (l.marked p h u v hu hv)
  · refine (l.project p p bip.fst (f := aid _) ?_).trans (by simp [walk])
    exact (S.plan.map_seq _ _ _ _ _).symm.trans
      ((S.plan.map_congr _ _ (fun i => fork_fst (aid _) (f i))).trans (S.plan.map_aid _))
  · apply l.project
    exact (S.plan.map_seq _ _ _ _ _).symm.trans
      (S.plan.map_congr _ _ (fun i => fork_snd (aid _) (f i)))
  · refine projected p p bip.fst k a (e.mono fun j he => ?_)
    rw [← Mor.seq_assoc, ← he.1]
    exact (congrArg (· ≫ₐ p.post j) (fork_fst (g j) (w j)) :)
  · refine projected p q bip.snd k n (e.mono fun j he => ?_)
    rw [← Mor.seq_assoc, ← he.2.1]
    exact (congrArg (· ≫ₐ q.post j) (fork_snd (g j) (w j)) :)

end Link

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist
