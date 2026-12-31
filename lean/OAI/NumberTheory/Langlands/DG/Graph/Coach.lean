module

public import OAI.NumberTheory.Langlands.DG.Graph.Ride
public import OAI.NumberTheory.Langlands.DG.Graph.Dap
public import OAI.NumberTheory.Langlands.DG.Graph.QuiverBox
public import OAI.NumberTheory.Langlands.ModuleSlide

/-!
# Boxing the rule of carriage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Graph

open _root_.CategoryTheory Filter
open scoped Ac
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {A : Ac.{0}} [Tensor A] {G H : Graph}

abbrev saloon (G : Graph) (A : Ac.{0}) :=
  G.box ⟨A, Mor⟩

/-- Boxed carriage as folding map. -/
def Carriage.fold (r : G.Carriage A) : Map (G.saloon A) G where
  obj p := r.sit p.1 p.2
  map
    | .horizontal e a => r.edge e a
    | .vertical x f => r.push x f

variable {C D : DGCat.{0}} [Stable C] [Stable D]
    {X X' : G.Rep C.Obj} {Y : H.Rep C.Obj}

namespace Rep

/-- Boxed action. -/
def wheel (X : G.Rep C.Obj) (s : ActionA C.triCat.ac A) :
    (G.saloon A).Rep C.Obj where
  obj p := s (X.seat p.1) p.2
  map
    | .horizontal e a => s.map (X.speak e) (aid a)
    | .vertical x f => s.map (aid (X.seat x)) f

abbrev privateCat {x y : C.triCat.ac} (i : IsoA x y) :
    (show C.Obj from x) ≅ (show C.Obj from y) :=
  ⟨i.hom,i.inv,i.hom_inv,i.inv_hom⟩

end Rep

open Rep

variable {r : G.Carriage A} {s : ActionA C.triCat.ac A}

lemma Carriage.rides_iff :
    r.Rides X.trace s ↔ Nonempty (X.wheel s ≅ X.pre r.fold) := by
  constructor
  · rintro ⟨i,n,v⟩
    exact ⟨boxIso _ _ (fun x a => privateCat (i x a)) n v⟩
  · rintro ⟨i⟩
    exact ⟨fun x a => acIso (isoAt i (x,a)),fun e a => i.hom.naturality (BoxEdge.horizontal (H:=⟨A,Mor⟩) e a),
      fun x _ _ f => i.hom.naturality (BoxEdge.vertical (G:=G) (H:=⟨A,Mor⟩) x f)⟩

private lemma vertical (s : ActionA C.triCat.ac A)
    {x y : C.triCat.ac} {a b : A} (g : Mor x y) (f : Mor a b) :
    s.map (aid x) f ≫ₐ s.map g (aid b) = s.map g (aid a) ≫ₐ s.map (aid y) f := by
  rw [← s.map_seq,← s.map_seq]
  simp

private lemma horizontal (s : ActionA C.triCat.ac A) (a : A)
    {x y z w : C.triCat.ac} {f : Mor x y} {g : Mor y w}
    {u : Mor x z} {v : Mor z w} (h : f ≫ₐ g = u ≫ₐ v) :
    s.map f (aid a) ≫ₐ s.map g (aid a) = s.map u (aid a) ≫ₐ s.map v (aid a) := by
  rw [← s.map_seq,← s.map_seq,h]

lemma wheel_iso (s : ActionA C.triCat.ac A) (i : X ≅ X') :
    Nonempty (X.wheel s ≅ X'.wheel s) :=
  ⟨boxIso _ _ (fun x a => privateCat ((s.right a).iso (acIso (isoAt i x))))
    (fun e a => horizontal s a (i.hom.naturality e))
    (fun _ _ _ _ => vertical s _ _)⟩

lemma through_wheel {t : ActionA D.triCat.ac A}
    {F : C.Obj ⥤ D.Obj} [F.Additive]
    (h : s.Slide t (acFunctor F)) :
    Nonempty ((X.wheel s).post F ≅ (X.post F).wheel t) := by
  obtain ⟨m⟩ := h
  refine ⟨(boxIso ((X.post F).wheel t) ((X.wheel s).post F) (fun x a => privateCat (m.app (X.seat x) a))
    (fun e a => m.natural (X.speak e) (aid a)) ?_).symm⟩
  intro x a b f
  have n : t.map ((acFunctor F).map (aid (X.seat x))) f ≫ₐ _ = _ :=
    m.natural (aid (X.seat x)) f
  rw [AF.map_aid] at n
  exact n

def Dap.saloon (p : G.Dap H) (A : Ac.{0}) :
    (G.saloon A).Dap (H.saloon A) where
  ok x := p.ok x.1
  has
    | .horizontal e _ => p.has e
    | .vertical .. => True
  obj x h := (p.obj _ h,x.2)
  map
    | .horizontal e a, h, u, v => .horizontal (p.map e h u v) a
    | .vertical _ f, _, _, _ => .vertical _ f

variable {p : G.Dap H}

private lemma wheel_gloss (s : ActionA C.triCat.ac A) (g : p.Gloss X Y) :
    Nonempty ((p.saloon A).Gloss (X.wheel s) (Y.wheel s)) := by
  refine ⟨⟨fun x h => privateCat ((s.right x.2).iso (acIso (g.iso x.1 h))), ?_⟩⟩
  intro x y e h a b
  cases e with
  | horizontal e n => exact horizontal s n (g.nat e h a b)
  | vertical _ _ => exact vertical s _ _

omit [Stable C] in
private lemma gloss_iso {Z : H.Rep C.Obj} (g : p.Gloss X Y) (i : Y ≅ Z) :
    Nonempty (p.Gloss X Z) := by
  refine ⟨⟨fun x h => g.iso x h ≪≫ isoAt i _, ?_⟩⟩
  intro x y e h a b
  change _ ≫ _ ≫ i.hom.app _ = (_ ≫ i.hom.app _) ≫ _
  rw [← Category.assoc,g.nat e h,Category.assoc,i.hom.naturality,Category.assoc]

lemma Carriage.Rides.repaint {r : H.Carriage A} (h : r.Rides Y.trace s) (g : p.Gloss X Y) :
    Nonempty ((p.saloon A).Gloss (X.wheel s) (Y.pre r.fold)) :=
  gloss_iso (wheel_gloss s g).some (Carriage.rides_iff.mp h).some

omit [Tensor A] in
lemma Dap.Total.saloon {I} {l : Filter I} {T : I → Graph} {d : ∀ i, G.Dap (T i)}
    (h : Dap.Total l d) : Dap.Total l (fun i => (d i).saloon A) where
  ok _ := h.ok _
  has
    | .horizontal e _ => h.has e
    | .vertical .. => .of_forall fun _ => trivial

end OAI.NumberTheory.Langlands.DG.Graph
