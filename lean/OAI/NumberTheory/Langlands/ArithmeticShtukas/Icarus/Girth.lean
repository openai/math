module

import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Padder
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard

/-!
# Unit normalization on a lot
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications

namespace Icarus.Girth

open PIT Emission _root_.CategoryTheory DG Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type}

def Free (x : Lot K I) := x.hedge.guard = .any _

variable (x : Lot K I) (a : Aglet I)

theorem cohere (h : Free x) : x.hedge.Coherent := by
  unfold Hedge.Coherent
  rw [h]
  exact Eventually.of_forall fun _ => Guard.coherent_any

abbrev wire := x.grain (a.bed (fun _ => tUnit K))

theorem wire_grown (g : x.hedge.Ready a) : x.hedge.Grown (wire x a) := by
  refine ⟨g.usage,g.width,1,Eventually.of_forall fun i => ?_⟩
  exact (((x.M.bench i).iso_iff ..).mp ⟨(x.M.bench i).F.iso (x.wires i).unit.symm⟩).le.trans
    (x.M.bench i).rank_unit.le

def gamma (h : Free x) : x.hedge.Arrow (a.root _) (wire x a) :=
  ⟨_,Hedge.Legal.fromWire (H := x.hedge) (a := a.root _) (b := wire x a) rfl
    (fun i => (x.M.bench i).F.map (x.wires i).unit.hom)
    (Eventually.of_forall fun i => (x.M.bench i).s.supports_passive ..)
    (by rw [h]; exact Eventually.of_forall fun _ => trivial)⟩

def inv (h : Free x) : x.hedge.Arrow (wire x a) (a.root _) :=
  ⟨_,Hedge.Legal.fromWire (H := x.hedge) (b := a.root _) (a := wire x a) rfl
    (fun i => (x.M.bench i).F.map (x.wires i).unit.inv)
    (Eventually.of_forall fun i => (x.M.bench i).s.supports_passive ..)
    (by rw [h]; exact Eventually.of_forall fun _ => trivial)⟩

variable (h : Free x)

theorem pose :
    (gamma x a h).shoot.seq (inv x a h).shoot = Shoot.id x.M (a.root _) := by
  apply Shoot.ext
  intro i
  refine (Ent.ofEq_seq _ _ (x := (a.root _).atom i) (y := (wire x a).atom i)
    (z := (a.root _).atom i) rfl rfl
    ((x.M.bench i).F.map (x.wires i).unit.hom)
    ((x.M.bench i).F.map (x.wires i).unit.inv)).trans ?_
  erw [← AF.map_seq, IsoA.hom_inv, AF.map_aid]
  rfl

theorem rise :
    (inv x a h).shoot.seq (gamma x a h).shoot = Shoot.id x.M (wire x a) := by
  apply Shoot.ext
  intro i
  refine (Ent.ofEq_seq _ _ (x := (wire x a).atom i) (y := (a.root _).atom i)
    (z := (wire x a).atom i) rfl rfl
    ((x.M.bench i).F.map (x.wires i).unit.inv)
    ((x.M.bench i).F.map (x.wires i).unit.hom)).trans ?_
  erw [← AF.map_seq, IsoA.inv_hom, AF.map_aid]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
include h in
theorem wires (b : x.hedge.Basic) (u : x.grove.V) :
    ∃ n, ∃ (p : Fin n → x.hedge.Arrow u.val (wire x u.val.ag))
      (q : Fin n → x.hedge.Arrow (wire x u.val.ag) u.val),
      (Shoot.id x.M _).Same x.hedge.st.U (∑ i, (p i).shoot.seq (q i).shoot) := by
  obtain ⟨n,p,q,e⟩ := b.wires u.val u.property
  refine ⟨n, fun i => (p i).seq (cohere x h) (gamma x _ h),
    fun i => (inv x _ h).seq (cohere x h) (q i), ?_⟩
  simpa only [Hedge.Arrow.seq, Shoot.seq_assoc, left] using e
where
  left (g : Shoot x.M (u.val.ag.root _) u.val) :
      (gamma x _ h).shoot.seq ((inv x _ h).shoot.seq g) = g := by
    rw [← Shoot.seq_assoc, pose, Shoot.id_seq]

variable {a b : Aglet I}

def spin (f : x.hedge.Arrow (wire x a) (wire x b)) (h : Free x) :
    x.hedge.Arrow (a.root _) (b.root _) :=
  (gamma x _ h).seq (cohere x h) (f.seq (cohere x h) (inv x _ h))

abbrev unit (g : x.hedge.Ready a) : x.grove.V := ⟨_,g.root⟩
abbrev raw (g : x.hedge.Ready a) : x.grove.V := ⟨_,wire_grown _ _ g⟩

variable {C : Type} [SmallCategory C] [Preadditive C]
    {X : x.grove.graph.Rep C}

theorem image_id (p : x.grove.Plants X) (h : Free x) {i j}
    (f : x.grove.edge i j) (g : x.grove.edge j i)
    (w : f.shoot.seq g.shoot = Shoot.id _ _) :
    X.map f ≫ X.map g = 𝟙 _ :=
  (p.seq _ _ (.seq f (cohere x h) g) rfl).symm.trans (p.id _ w)

def vel (p : x.grove.Plants X) (h : Free x) (g : x.hedge.Ready a) :
    X.obj (unit x g) ≅ X.obj (raw x g) where
  hom := X.map (gamma x a h)
  inv := X.map (inv x a h)
  hom_inv_id := image_id x p h _ _ (pose x a h)
  inv_hom_id := image_id x p h _ _ (rise x a h)

theorem image_spin (p : x.grove.Plants X) (h : Free x)
    (ga : x.hedge.Ready a) (gb : x.hedge.Ready b)
    (f : x.grove.edge (raw x ga) (raw x gb)) :
    X.map (i := unit x ga) (j := unit x gb) (spin x f h) =
      (vel x p h ga).hom ≫ X.map f ≫ (vel x p h gb).inv := by
  let g : x.grove.edge (raw x gb) (unit x gb) := inv x b h
  change _ = _ ≫ X.map f ≫ X.map g
  rw [← p.seq _ _ (.seq f (cohere x h) g) rfl]
  exact p.seq (i := unit x ga) (j := raw x ga) (k := unit x gb) (gamma x a h)
    (.seq f (cohere x h) g) _ rfl

theorem vertical {J : DG.Graph} {X : (x.grove.graph.box J).Rep C}
    (p : ∀ d, x.grove.Plants (X.row d)) (r : X.Quiet) (g : x.hedge.Ready a)
    {d d'} (e : J.edge d d') :
    X.map (.vertical (G := x.grove.graph) (unit x g) e) ≫ (vel x (p d') h g).hom =
      (vel x (p d) h g).hom ≫ X.map (.vertical (G := x.grove.graph) (raw x g) e) :=
  r (i := unit x g) (j := raw x g) (gamma x a h) e

end Icarus.Girth
end OAI.NumberTheory.Langlands.ArithmeticShtukas
