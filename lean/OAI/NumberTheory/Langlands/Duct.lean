module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant
public import OAI.NumberTheory.Langlands.LatticeModifications.Clone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneRetake
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Solvent

/-!
# Motions over the same watercourse

To see that a diagram of seed changes commutes as far as represented
observations go, it suffices that the seed maps have the same object
function and the edges use a.e. the same shoots. This occurs for example
with successive literal inclusions. Although each cloning might disagree
on a small set of years, on the good years the composite uses a clone
paired with the original, constraining the final cloned arrow uniquely.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open DG _root_.CategoryTheory Filter Supply

variable {I : Type} {M : Machine I} {G : Graph} {H : Grove M}

namespace Grove

/-- Two maps coinciding except that the arrows need only
match a.e. -/
inductive Bywater (H : Grove M) : G.Map H.graph → G.Map H.graph → Prop
| mk {g : G.Obj → H.V} {u v : ∀ {x y}, G.edge x y → H.edge (g x) (g y)} :
    (∀ {x y} (e : G.edge x y), (u e).shoot.Same H.hedge.st.U (v e).shoot) →
    Bywater H ⟨g,u⟩ ⟨g,v⟩

namespace Bywater

variable {J K : Graph} {C : Type} [Category.{0} C] [Preadditive C]
variable {u v : G.Map H.graph}

lemma refl (u : G.Map H.graph) : H.Bywater u u := .mk fun _ => .refl ..

lemma pre {X : H.graph.Rep C} (w : H.Bywater u v)
    (p : H.Plants X) : X.pre u = X.pre v := by
  obtain ⟨s⟩ := w
  unfold Graph.Rep.pre
  congr 1
  funext _ _ e
  exact p.same _ _ (s e)

lemma box {X : (H.graph.box K).Rep C} (w : H.Bywater u v)
    (p : ∀ a, H.Plants (X.row a)) (r : J.Map K) :
    X.pre (u.box r) = X.pre (v.box r) := by
  obtain ⟨s⟩ := w
  unfold Graph.Rep.pre
  congr 1
  funext _ _ e
  cases e with
  | horizontal e a => exact (p (r.obj a)).same _ _ (s e)
  | vertical => rfl


lemma box_comp {F : Graph} {X : (H.graph.box K).Rep C}
    {w : F.Map H.graph} {e : G.Map F} (s : H.Bywater (e.comp w) u)
    (p : ∀ a, H.Plants (X.row a)) :
    X.pre ((e.box (.id _)).comp (w.box (.id _))) = X.pre (u.box (.id _)) := by
  rw [Graph.Map.box_comp]
  exact s.box p (.id _)

lemma box_square {F F' : Graph} {X : (H.graph.box K).Rep C}
    {w : F.Map H.graph} {e : G.Map F}
    {w' : F'.Map H.graph} {e' : G.Map F'} (s : H.Bywater (e.comp w) (e'.comp w'))
    (p : ∀ a, H.Plants (X.row a)) :
    X.pre ((e.box (.id _)).comp (w.box (.id _))) =
      X.pre ((e'.box (.id _)).comp (w'.box (.id _))) := by
  rw [Graph.Map.box_comp,Graph.Map.box_comp]
  exact s.box p (.id _)

end Bywater
end Grove

namespace Hedge.Includes

variable {R S : M.Revision}
variable {h : Hedge M} {k : Hedge (M.revise R)} {l : Hedge (M.revise S)}

lemma bywater (u : h.Includes k)
    (v : k.Includes (M := M.revise R) (R := S) l) :
    l.grove.Bywater (u.graph.comp v.graph) (u.trans v).graph := by
  constructor
  intro a b e
  change Shoot.Same (M := M.revise S) l.st.U _ _
  rw [← v.filter,← u.filter]
  have s := v.twin (u.grown a.property) (u.grown b.property) (e.shoot.clone R)
  rw [← u.filter] at s
  filter_upwards [u.twin a.property b.property e.shoot,s] with i p q
  exact (p.trans q).clone_eq.symm

end Hedge.Includes
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.DG.Graph.Map

lemma box_strip {A B C D K : Graph}
    {f : A.Map B} {g : B.Map C} {f' : A.Map D} {g' : D.Map C}
    (e : f.comp g = f'.comp g') :
    (f.box (.id K)).comp (g.box (.id K)) =
      (f'.box (.id K)).comp (g'.box (.id K)) := by
  rw [box_comp,box_comp,e]

end OAI.NumberTheory.Langlands.DG.Graph.Map

end
end

/-!
# A change of factor cabin

When changing the cabin inside each year we need a motion at the
level of individual arrows. Notation and geometry for this here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open DG Supply Filter
open scoped Ac

variable {I J : Type} {M N : Machine I}

/-- Move auxiliary factors and arrow entries, yearwise. -/
structure Duct (M N : Machine I) (X : ∀ i, M.N i → N.N i) where
  car (i) {g a b} : Car (M.R i) (M.bench i).A g a b →
    Car (N.R i) (N.bench i).A g (X i a) (X i b)

def Grain.duct {A B : I → Ac.{0}} (X : ∀ i, A i → B i) (a : Grain A) : Grain B :=
  ⟨a.w,a.width,fun i => X i (a.aux i)⟩

namespace Duct

variable {X : ∀ i, M.N i → N.N i}
variable (d : Duct M N X)

def retake (π : J → I) : Duct (M.retake π) (N.retake π) (fun j => X (π j)) where
  car j := d.car (π j)

def shoot {a b} (f : Shoot M a b) : Shoot N (a.duct X) (b.duct X) :=
  fun i => d.car i (f.val i)

structure Clear (h : Hedge M) (k : Hedge N) : Prop where
  station : h.st = k.st
  roles : h.roles = k.roles
  rank (i a) : (N.bench i).rank (X i a) = (M.bench i).rank a
  supports (i) {g a b} (f : Car (M.R i) (M.bench i).A g a b) :
    (M.bench i).s.Supports (h.region i) f.arr →
    (N.bench i).s.Supports (k.region i) (d.car i f).arr
  accepts (i) {g a b} (f : Car (M.R i) (M.bench i).A g a b) :
    h.guard.accepts i f → k.guard.accepts i (d.car i f)

namespace Clear
variable {d} {h : Hedge M} {k : Hedge N}
variable (r : d.Clear h k)
include r

lemma grown {a} (g : h.Grown a) : k.Grown (a.duct X) where
  usage := by rw [← r.station,← r.roles]; exact g.usage
  width := by rw [← r.station]; exact g.width
  bound := by
    rw [← r.station]
    obtain ⟨c,hc⟩ := g.bound
    exact ⟨c,hc.mono fun i t => (r.rank i _).le.trans t⟩

lemma legal {a b} {f : Shoot M a b} (g : h.Legal f) : k.Legal (d.shoot f) where
  width := by rw [← r.station]; exact g.width
  supports := by rw [← r.station]; exact g.supports.mono fun _ => r.supports _ _
  accepts := by rw [← r.station]; exact g.accepts.mono fun _ => r.accepts _ _

def graph : h.grove.graph.Map k.grove.graph where
  obj a := ⟨_,r.grown a.property⟩
  map e := ⟨_,r.legal e.legal⟩

def seeds {D : Type} [AddCommGroup D] (eff : D → Prop) :
    (h.grove.seeds eff).Map (k.grove.seeds eff) :=
  r.graph.box (.id _)

lemma widen {g : Guard M} {j : Guard N}
    (s : d.Clear (h.withGuard g) (k.withGuard j))
    (a : g.Narrower h.guard h.st.U) (b : j.Narrower k.guard k.st.U) :
    s.graph.comp (k.widen b) = (h.widen a).comp r.graph :=
  rfl

lemma replay {π : J → I}
    {h' : Hedge (M.retake π)} {k' : Hedge (N.retake π)}
    (s : (d.retake π).Clear h' k')
    (a : h.Reprise π h') (b : k.Reprise π k') :
    r.graph.comp b.graph = a.graph.comp s.graph :=
  rfl

end Clear


variable {R : M.Revision} {S : N.Revision}

/-- Ducts on two decks carry twin arrows to twins, yearwise. -/
def Paired (d' : Duct (M.revise R) (N.revise S) X) (i : I) (t : Tokens) : Prop :=
  ∀ ⦃g⦄, Housed t g → ∀ ⦃a b⦄ (f : Car (M.R i) (M.bench i).A g a b)
    (f' : Car (R i) (M.bench i).A g a b),
    f.Twin f' → (d.car i f).Twin (d'.car i f')


variable {d} {d' : Duct (M.revise R) (N.revise S) X}

lemma Clear.bywater {h : Hedge M} {k : Hedge N}
    {h' : Hedge (M.revise R)} {k' : Hedge (N.revise S)}
    (r : d.Clear h k) (s : d'.Clear h' k')
    (u : h.Includes h') (v : k.Includes k')
    (p : ∀ᶠ i in h.st.U.f, d.Paired d' i (h.st.K i).tokens) :
    k'.grove.Bywater (u.graph.comp s.graph) (r.graph.comp v.graph) := by
  constructor
  intro x y e
  change Shoot.Same (M := N.revise S) k'.st.U _ _
  rw [← v.filter,← r.station]
  filter_upwards [p, u.twin x.property y.property e.shoot,
    x.property.usage.valid, y.property.usage.valid] with i pi t a b
  exact (pi ((Housed.deg b).sub (Housed.deg a)) _ _ t).clone_eq.symm

end Duct
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
