module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tints
public import OAI.NumberTheory.Langlands.AF.AFPair
public import OAI.NumberTheory.Langlands.Arena
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Harbor
public import OAI.NumberTheory.Langlands.UFrame.Branch
import OAI.NumberTheory.Langlands.ULPlan.Batch
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.AFBasic

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open LatticeModifications Heart

variable [Serre.Available.{0}] {C : Ac.{0}} [Abel C]
  {I : Type} {U : UFrame I} {H : I → Heart}
  {E : AF C (step U H).C}
  {K : Ac.{0}}

/-- A through match of the active maps is exactly a subobject
match on their graphs, provided all passive wire maps match. -/
lemma tints_graph_iff
    (F : AF K C) (G : ∀ i, AF K (H i).C)
    (c : ∀ X, Clasp E (F X) (fun i => G i X))
    (he : E.Exact)
    (h : ∀ {X Y} (f : Mor X Y),
      (c X).Rel (c Y) (F.map f) (fun i => (G i).map f))
    {X Y} (f : Mor (F X) (F Y)) (g : ∀ i, Mor (G i X) (G i Y)) :
    (c (bip X Y)).Tints (F.graphSb f) (fun i => (G i).graphSb (g i)) ↔
      (c X).Rel (c Y) f g := by
  let r : (plan U H).RawFam K := ⟨G,fun X => (c X).ok⟩
  let u : AT (F.seq E) r.lim :=
    ⟨fun X => (c X).iso.hom,fun a => (Clasp.rel_iff ..).mp (h a)⟩
  have lt : E.sub (F.graphSb f) = (F.seq E).graphSb (E.map f) := by
    rw [AF.graphSb_as_ker,he.sub_ker,E.map_sub,E.map_seq,AF.graphSb_as_ker]
    rfl
  rw [Clasp.Tints,lt,Clasp.rel_iff]
  have rt := r.sub_graphSb X Y g
  constructor
  · intro ha
    exact ((u.graphSb_inc (E.map f) _).mp (ha.trans rt).le).symm
  · intro ha
    exact (u.graphSb_eq _ _ (c X).iso.hom_epic ha.symm).trans rt.symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open LatticeModifications Couture SSP Filter Topology

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {D : ChartBook Ω} {k : PackOn D K}
  {S T : WireSys K} (d : RankDress S k) (e : RankDress T k)
variable {J : Type} {V : UFrame J} [Serre.Available.{0}]

/-- Predicate crossing calibration along a lens leg from
one source port to an annual family at the second port. Tested on
active predicates, on all K wires. -/
@[expose] def Tone (c : SSP.Chart J d.position e.position)
    {l : Lens (d.armor.eye ()) V (fun _ => e.armor.eye ())}
    (a : l.From d.expand (fun _ => e.expand)) : Prop :=
  ∀ (X : K) (p : d.position.sys.pred X) (q : J → e.position.sys.pred X),
    (l.clasp (a.cross X)).Tints p q ↔
      Tendsto (fun j => dist ((c j).sp p) (q j)) V.f (𝓝 0)

lemma Tone.rel {c : SSP.Chart J d.position e.position}
    {l : Lens (d.armor.eye ()) V (fun _ => e.armor.eye ())}
    {a : l.From d.expand (fun _ => e.expand)}
    (h : Tone d e c a) {X Y : K} (f : d.position.stock.arr X Y)
    (g : J → e.position.stock.arr X Y) :
    l.Rel (a.cross X) (a.cross Y) f g ↔ Clears V c (fun _ => f) g :=
  (tints_graph_iff (U := V) (H := fun _ => (e.armor.socket ()).H) d.position.stock.F (fun _ => e.position.stock.F)
    (fun X => l.clasp (a.cross X)) l.scales.exact
    (fun k => a.map k) f g).symm.trans
      (h _ (d.position.graph f) (fun j => e.position.graph (g j)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open LatticeModifications Couture SSP Filter Topology

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {D : ChartBook Ω} {k : PackOn D K}
  {S T : WireSys K} (d : RankDress S k) (e : RankDress T k)
variable {J : Type} {V : UFrame J} [Serre.Available.{0}]

/-- Row lemma for packed warm plays. -/
theorem Tone.packed {c : SSP.Chart J d.position e.position}
    {l : Lens (d.armor.eye ()) V (fun _ => e.armor.eye ())}
    {a : l.From d.expand (fun _ => e.expand)} (h : Tone d e c a)
    (moves : c.Moves V) (m : Ω.Move)
    (f : Shelf d.console.w) (g : J → Shelf e.console.w)
    (clear : ClearsOne V c f g) :
    l.Rel (a.cross (tUnit K)) (a.cross (tUnit K))
      (press (salt d) m f) (fun j => press (salt e) m (g j)) :=
  (Tone.rel d e h _ _).mpr (moves m _ _ clear)

/-- Calibration is a row-ae property of the chart. -/
theorem Tone.congr {c c' : SSP.Chart J d.position e.position}
    {l : Lens (d.armor.eye ()) V (fun _ => e.armor.eye ())}
    {a : l.From d.expand (fun _ => e.expand)} (h : Tone d e c a)
    (g : c =ᶠ[V.f] c') : Tone d e c' a := by
  intro X p q
  rw [h X p q]
  exact tendsto_congr' (g.mono fun j e => by dsimp; rw [e])

variable {I : Type} {U : UFrame I}

omit [Serre.Available] in
/-- From rows to gate-data clearance, with typed bending. -/
theorem paste (b : U.Branch V) (c : SSP.Chart J d.position e.position)
    (X Y : I → K) (f : ∀ i, d.position.stock.arr (X i) (Y i))
    (g : ∀ j, e.position.stock.arr (X (b.base j)) (Y (b.base j)))
    (h : ∀ᶠ i in U.f,
      Clears (b.over i) c (fun _ => f i)
        (b.slice (fun i _ => e.position.stock.arr (X i) (Y i)) g i)) :
    Clears V c (fun j => f (b.base j)) g := by
  refine b.limits ?_
  refine h.mono fun i hh => Tendsto.congr' ?_ hh
  refine (b.back i).mono fun j e' => ?_
  subst i
  dsimp
  rw [b.slice_base]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
