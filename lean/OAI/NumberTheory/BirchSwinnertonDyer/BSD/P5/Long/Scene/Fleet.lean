module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.TierPrice

/-!
# Nonroot factors, and conclusion of the Classy estimate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene

open CategoryTheory P3.Stars P4
open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Rack
open Finset

variable {C : Type*} [Category* C] [Preadditive C]

section
variable {s : Scene} {k : ℕ}

lemma box_first (r j : s.Node) :
    BoxSector s.sheet (s.axis r) (s.first r j).set := by
  change BoxSector _ _ (s.g.early _ _)
  rw [s.g.early_wall]
  exact .interval_rev (s.here _) (s.here _) (Setting.wall_ord ..)

variable (b : s.Booth C) (w : s.Path k)

def Booth.last (j) := b.keep w 0 j * b.prev w j
def Booth.light (j) := 1 - b.last w j

lemma Booth.last_grove : b.Grove w.todo (b.last w) :=
  (b.keep_grove w _).mul (b.prev_grove _)

lemma Booth.light_grove : b.Grove w.todo (b.light w) :=
  fun _ h => .sub .one (b.last_grove w _ h)

end

lemma Cross.attach {ι M : Type*} [Monoid M] {s : Finset ι} {f : ι → M} (c : Cross s f f) :
    nprod s f = nprod univ (fun i : s => f i) := by
  rw [nprod_perm c (l := s.attach.toList.map Subtype.val)]
  · rw [List.map_map,attach_eq_univ]; rfl
  · rw [← Multiset.map_coe,coe_toList]
    exact Multiset.attach_map_val _

variable [RankCat C] [Price C] [RankAdd C]

namespace Studio
variable {I : Type} (g : Studio I C)
  {k : I → ℕ} (w : ∀ i, (g.s i).Path (k i))
  (L : ∀ i, Finset (g.s i).Node)
  (sub : ∀ i, L i ⊆ (w i).todo)

omit [RankAdd C] in
lemma horizon :
    g.Top (fun i => nprod (L i) ((g.b i).keep (w i) 0)) :=
  (g.q.classy_box _ g.m.market (fun i => BoxSector.biInter ((g.s i).here ((w i).r 0))
    (fun j (_ : j ∈ L i) => box_first _ j))).congr fun i => (g.b i).cut_meet ..

lemma prev :
    g.Top (fun i => nprod (L i) ((g.b i).prev (w i))) := by
  have z : g.Top (fun i => nprod (L i) (fun _ => 0)) :=
    ((Classy.id _).ite Classy.zero (fun i => (L i).card = 0)).congr fun i => by
      rw [nprod_const]
      split
      · next e => rw [e,pow_zero]; rfl
      · next e => rw [zero_pow e]
  exact (z.ite (g.resets (fun i => (w i).r 1) L) (fun i => k i = 0)).congr fun i => by
    split
    · exact nprod_congr (M := (g.b i).Op) fun _ _ => (_root_.ite_eq_left ‹_›).symm
    · exact nprod_congr (M := (g.b i).Op) fun _ _ => (_root_.ite_eq_right ‹_›).symm

include sub

lemma last :
    g.Top (fun i => nprod (L i) ((g.b i).last (w i))) :=
  ((g.horizon w L).mul (g.prev w L)).congr fun i =>
    ((((g.b i).keep_grove _ 0).mono (sub i)).separate (((g.b i).prev_grove _).mono (sub i))).symm

lemma light :
    g.Top (fun i => nprod (L i) ((g.b i).light (w i))) :=
  classy_one_sub (g.m.card L)
    (fun i => (((g.b i).last_grove _).mono (sub i)).self)
    ((g.via Sigma.fst).last _ _ (fun j : Subsets L => j.le.trans (sub _)))

variable (p : Page) (t : ∀ i, (w i).Watch p)
  (short : Sublin g.T (fun i => k i))

include short t

lemma dock :
    g.Top (fun i => nprod (L i) ((g.b i).dock (w i)) * (g.b i).cut ((w i).trace p)) := by
  let u : Run g p (fun i => ↥(L i)) :=
    ⟨fun i => ⟨k i,w i,t i,Subtype.val,Subtype.val_injective,fun j => sub i j.property⟩,short⟩
  exact u.dock.congr fun i => by
    rw [(((g.b i).dock_grove _).mono (sub i)).self.attach]
    rfl

omit sub in
lemma fleet :
    g.Top (fun i => (g.b i).fleet (w i) * (g.b i).cut ((w i).trace p)) :=
  classy_expand (g.m.card (fun i => (w i).todo)) _
    (fun i => ((g.b i).light_grove _).self)
    (fun i => ((g.b i).dock_grove _).self)
    (fun i => ((g.b i).light_grove _).cross ((g.b i).dock_grove _))
    ((g.via Sigma.fst).light _ _ (fun _ => sdiff_subset))
    ((g.via Sigma.fst).dock _ _ (fun j : Subsets (fun i => (w i).todo) => j.le) _ (fun j => t j.1) (short.comp _))

end Studio

lemma layers : Layers C :=
  ⟨Studio.wash,fun g p _ sh w _ t => g.fleet w p t sh⟩

theorem Studio.top_latch {I : Type} (g : Studio I C) :
    g.Top (fun i => (g.b i).latch) :=
  g.latch layers

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene
