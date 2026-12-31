module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Players
public import OAI.NumberTheory.Langlands.DG.Brand.BrandAcross

/-!
# Selvedge synchronization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open LatticeModifications Fock Press
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {W : Stock K S}
  {Y : Type} {P : Plate K Y}
  {σ : Type} {d : σ → ℕ}
  {A T : DGCat.{0}} [Stable A] [Stable T] {J : Type}
  {p : J → Price A.triCat} {q : J → Price (Probe.cat ℚ d T).triCat}
  {v : P.graph.Rep A.Obj} {F : Enh A (Probe.cat ℚ d T)}
  {R : Tincture W T}

attribute [local irreducible] DGCat.instCategoryObj
set_option backward.isDefEq.lazyProjDelta false
open DG.Brand
variable {a : Reel W.wired A.triCat} (s : Playbill a)

namespace Playbill

abbrev act (X) := s.showman (W.on X)
abbrev note (X : K) (x : A.Obj) : Brand A.Obj := sig ((s.e (W.on X)).app x)

lemma note_fits (X x) :
    Fits (s.note X x) ((s.act X).ob x) (a (W.on X) x) :=
  Brand.fits _

lemma note_map (X) {x y} (f : x ⟶ y) :
    Across (s.note X x) (s.note X y) ((s.act X).h.map f)
      (a.map (aid (W.on X)) f) :=
  (Brand.across _ _).mpr ((s.e _).hom.naturality f)

abbrev Copies {X Z} (f : W.arr X Z) (α : s.act X ⟶ s.act Z) : Prop :=
  ∀ x, Across (s.note X x) (s.note Z x) (atV α x)
    (a.map (f : Mor (W.on X) (W.on Z)) (𝟙 x))

lemma Taped.copy {s : Playbill a} (t : s.Taped) {X Z} (f : W.arr X Z) :
    ∃ α, s.Copies f α :=
  let ⟨α,h⟩ := t (f : Mor (W.on X) (W.on Z))
  ⟨α,fun x => (Brand.across _ _).mpr (h x)⟩


structure Selvedge (v : P.graph.Rep A.Obj) (staff : Staff W P) (c : P.Chain)
    (m : Stock.Tandem S) (p : K → Cell K Y → Brand A.Obj) : Prop where
  fits (X i) : Fits (p X i) ((s.act X).ob (v.obj i)) (v.obj (i.lay X))
  right (X) {i j} (g : P.edge i j) :
    Across (p X i) (p X j) ((s.act X).h.map (v.map g))
      (v.map (staff.send c m (aid (W.F X)) g))
  left {X Z} (f : W.arr X Z) {α} (b : s.Copies f α) {i} (g : P.edge i i)
      (id : v.map g = 𝟙 _) :
    Across (p X i) (p Z i) (atV α (v.obj i))
      (v.map (staff.send c m f g))

end Playbill

variable {e : Easel R v F} {m : Stock.Tandem S}

theorem Easel.Spins.selvedge (w : e.Spins m a) :
    ∃ p, s.Selvedge v e.staff e.chain m p := by
  obtain ⟨l,x⟩ := w.wire
  refine ⟨fun X i => s.note X (v.obj i) * sig (l (W.on X) i),
    fun X i => (s.note_fits ..).trans (Brand.fits _),
    fun X _ _ g => (s.note_map ..).trans ((Brand.across _ _).mpr (x (aid _) g)), ?_⟩
  intro X Z f α b i g id
  apply (b _).trans
  rw [← id]
  exact (Brand.across _ _).mpr (x f g)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
