module

public import OAI.NumberTheory.Langlands.DG.Audible
public import OAI.NumberTheory.Langlands.DG.Graph.Carriage
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Traveling with a carriage

Suffices for a natural comparison of actor bifunctors to check
spectator insertion (as a rule on seed vertices and edges). We
don't need unit/associativity coherence of insertion rules.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Graph
open _root_.CategoryTheory
open scoped Ac

variable {A C D : Ac.{0}} [Tensor A] {Q : Graph}

-- notation bridge for Ac
structure Trace (Q : Graph) (C : Ac) where
  obj : Q.Obj → C
  say {x y} : Q.edge x y → Mor (obj x) (obj y)

abbrev Trace.post (v : Q.Trace C) (f : AF C D) : Q.Trace D where
  obj x := f (v.obj x)
  say e := f.map (v.say e)

abbrev Rep.trace {E : DGCat.{0}} [Stable E] (v : Q.Rep E.Obj) :
    Q.Trace E.triCat.ac := ⟨v.seat,v.speak⟩

namespace Carriage

/-- Compatibility of a seed realization with spectator rules. -/
def Rides (r : Q.Carriage A) (v : Q.Trace C) (s : ActionA C A) : Prop :=
  ∃ i : ∀ x a, IsoA (s (v.obj x) a) (v.obj (r.sit x a)),
    (∀ {x y} (e : Q.edge x y) a, s.map (v.say e) (aid a) ≫ₐ (i y a).hom =
      (i x a).hom ≫ₐ v.say (r.edge e a)) ∧
    (∀ x {a b} (g : Mor a b), s.map (aid _) g ≫ₐ (i x b).hom =
      (i x a).hom ≫ₐ v.say (r.push x g))

namespace Rides
variable {r : Q.Carriage A} {v : Q.Trace C} {s : ActionA C A} (k : r.Rides v s)
include k

lemma restrict {B : Ac.{0}} [Tensor B] (f : TFun B A) :
    (r.restrict f).Rides v (s.restrict f) := by
  obtain ⟨i,h,t⟩ := k
  exact ⟨fun x b => i x (f b),fun e a => by
    change s.map _ (f.map (aid a)) ≫ₐ _ = _
    rw [AF.map_aid]
    exact h e _,fun x _ _ g => t x (f.map g)⟩

lemma post {f : AF C D} {t : ActionA D A} (m : s.Move t f) :
    r.Rides (v.post f) t := by
  obtain ⟨i,h,u⟩ := k
  refine ⟨fun x a => (m.app (v.obj x) a).trans (f.iso (i x a)), ?_, ?_⟩
  · intro x y e a
    have nat : t.map (f.map (v.say e)) (aid a) ≫ₐ _ = _ ≫ₐ f.map _ := m.natural _ (aid a)
    dsimp only [Trace.post]
    rw [IsoA.trans_hom,IsoA.trans_hom,AF.iso_hom,AF.iso_hom,raₐ% nat,
      ← AF.map_seq,h,AF.map_seq,Mor.seq_assoc]
  · intro x a b g
    have nat : t.map (f.map (aid (v.obj x))) g ≫ₐ _ = _ ≫ₐ f.map _ :=
      m.natural (aid (v.obj x)) g
    rw [AF.map_aid] at nat
    dsimp only [Trace.post]
    rw [IsoA.trans_hom,IsoA.trans_hom,AF.iso_hom,AF.iso_hom,raₐ% nat,
      ← AF.map_seq,u,AF.map_seq,Mor.seq_assoc]

lemma iso {w : Q.Trace C} (j : ∀ x, IsoA (w.obj x) (v.obj x))
    (n : ∀ {x y} (e : Q.edge x y), w.say e ≫ₐ (j y).hom = (j x).hom ≫ₐ v.say e) :
    r.Rides w s := by
  obtain ⟨i,h,u⟩ := k
  let l x a := (s.right a).iso (j x)
  have p x a : (l x a).hom = s.map (j x).hom (aid a) := rfl
  let g x a := (l x a).trans ((i x a).trans (j _).symm)
  have m x a : (g x a).hom ≫ₐ (j _).hom = s.map (j x).hom (aid a) ≫ₐ (i x a).hom := by
    simp [g,p,Mor.seq_assoc]
  refine ⟨g,fun {x y} e a => ((j _).hom_isIso.cancel_right).mp ?_,
    fun x {a b} f => ((j _).hom_isIso.cancel_right).mp ?_⟩
  · rw [Mor.seq_assoc,m,← raₐ% s.map_seq,n,raₐ% s.map_seq,h,
      Mor.seq_assoc (g x a).hom,n,raₐ% m]
  · rw [Mor.seq_assoc,m,Mor.seq_assoc (g x a).hom,n,raₐ% m,← u,
      ← raₐ% s.map_seq,← raₐ% s.map_seq]
    simp
end Rides

variable {E G : DGCat.{0}} [Stable E] [Stable G]
  {X : Q.Rep E.Obj} {r : Q.Carriage A} {s : ActionA E.triCat.ac A}
  {t : ActionA G.triCat.ac A}

lemma Rides.rep {Y : Q.Rep E.Obj} (k : r.Rides X.trace s) (u : Y ≅ X) :
    r.Rides Y.trace s :=
  k.iso (fun x => acIso (Rep.isoAt u x)) (fun e => u.hom.naturality e)

lemma Rides.tune (k : r.Rides X.trace s)
    {f : AF E.triCat.ac G.triCat.ac} (l : r.Rides (X.trace.post f) t) :
    Nonempty (Tune X s t f) := by
  obtain ⟨i,h,u⟩ := k
  obtain ⟨j,n,v⟩ := l
  let g x a := (j x a).trans (f.iso (i x a)).symm
  have m x a : (g x a).hom ≫ₐ f.map (i x a).hom = (j x a).hom := by
    change ((j x a).hom ≫ₐ (f.iso (i x a)).inv) ≫ₐ (f.iso (i x a)).hom = _
    rw [Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]
  dsimp only [Trace.post,Rep.trace] at *
  refine ⟨⟨g,?_,?_⟩⟩
  · intro x y e a
    apply (f.map_isIso (i y a).hom_isIso).cancel_right.mp
    rw [Mor.seq_assoc,m,n,Mor.seq_assoc,← AF.map_seq,h,AF.map_seq,raₐ% m]
  · intro x a b e
    apply (f.map_isIso (i x b).hom_isIso).cancel_right.mp
    rw [Mor.seq_assoc,m,v,Mor.seq_assoc,← AF.map_seq,u,AF.map_seq,raₐ% m]

end Carriage
end OAI.NumberTheory.Langlands.DG.Graph
