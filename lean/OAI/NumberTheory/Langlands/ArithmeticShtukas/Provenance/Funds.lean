module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Whistle
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Deposit, and admission at old years, for physical routes

Supplement to Whistle for recognizing lifted graphs in matching
ambient coordinates.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications PIT Emission Supply Filter
open scoped Ac

variable [Serre.Available.{0}]

section

variable {C : Ac.{0}} [Abel C]
  {I : Type} {U : UFrame I} {H : I → Heart}
variable {E : AF C (Heart.step U H).C} {X Y : C} {R S : ∀ i, (H i).C}

private lemma tint_range (x : Heart.Clasp E X R) (y : Heart.Clasp E Y S)
    {f : Mor X Y} {g : ∀ i, Mor (R i) (S i)}
    (h : x.Rel y f g) (e : E.Exact) :
    y.Tints f.range (fun i => (g i).range) := by
  have t : x.Tints ⊤ (fun _ => ⊤) := by
    simp [Heart.Clasp.Tints, x.iso.hom_epic.range]
  simpa only [Mor.push_top] using t.push h e

end

section

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
variable {J : Type} {S : Script} {T : Theme J}
variable {x : Costume E S} {v : x.View}
variable {y : Costume.Yearly E T} {w : ∀ j, (y j).View}

abbrev funds (x : Costume E S) (v : x.View) (a : S.Record) (t : Tray) (u : Grade) :=
  ((x.eye v).eval.map (x.deposit a t u)).range

def graphCut (x : Costume E S) (v : x.View) {R : x.B.N} {X Y : K}
    (l : Mor R (x.wire X)) (r : Mor R (x.wire Y)) :
    (bands x v).pred (bip X Y) :=
  ((x.eye v).eval.map (l ≫ₐ x.wire.map bip.inl + r ≫ₐ x.wire.map bip.inr)).range

def mulCut (x : Costume E S) (v : x.View) (a : S.Record) (t : Tray)
    {i j k : Grade} (e : i + j = k) :=
  graphCut x v
    ((x.deposit a t i ⊗ₐ x.deposit a t j) ≫ₐ (x.wire.mul _ _).hom)
    ((x.gear a).mul e ≫ₐ x.deposit a t k)

def unitCut (x : Costume E S) (v : x.View) (a : S.Record) (t : Tray) :=
  graphCut x v x.wire.unit.hom ((x.gear a).unit.hom ≫ₐ x.deposit a t 0)

/--
Matching in ambient coordinates through all grades:
deposited ranges and (binary & nullary) multiplication graphs.
New deposits use old tray.
-/
structure Solvent (Z : Chime x v y w) (a : S.Record) (b : T.Records) : Prop where
  cash (u) :
    Z.rel (funds x v a a.tray u) (fun j => funds (y j) (w j) (b j) a.tray u)
  mul {r s t} (e : r + s = t) :
    Z.rel (mulCut x v a a.tray e)
      (fun j => mulCut (y j) (w j) (b j) a.tray e)
  unit :
    Z.rel (unitCut x v a a.tray) (fun j => unitCut (y j) (w j) (b j) a.tray)

variable {V : UFrame J} {g : x.Tour v y w} {a : S.Record} {b : T.Records}
variable {F : Foot ((x.year v).rod a) V ((y.years w).rod b)}
variable {Z : Chime x v y w}

private lemma rel_range
    (t : g.Ticket F)
    (h : ∀ X l r, g.wind.Tracks X l r → Z.rel l r)
    {R : x.B.N} {R' : ∀ j, (y j).B.N} {X : K}
    {f : Mor R (x.wire X)} {f' : ∀ j, Mor (R' j) ((y j).wire X)}
    {r : F.lens.Cross R R'}
    (hf : F.lens.Pas r (F.src.cross X) f f') :
    Z.rel ((x.eye v).eval.map f).range
      (fun j => (((y j).eye (w j)).eval.map (f' j)).range) := by
  rw [Lens.pas_iff_clasp] at hf
  exact h _ _ _ ((t.tracks_iff ..).mpr
    (tint_range _ _ hf F.lens.scales.exact))

private lemma rel_graph
    (t : g.Ticket F)
    (h : ∀ X l r, g.wind.Tracks X l r → Z.rel l r)
    {R : x.B.N} {R' : ∀ j, (y j).B.N} {X Y : K}
    {f : Mor R (x.wire X)} {f' : ∀ j, Mor (R' j) ((y j).wire X)}
    {g : Mor R (x.wire Y)} {g' : ∀ j, Mor (R' j) ((y j).wire Y)}
    {r : F.lens.Cross R R'}
    (hf : F.lens.Pas r (F.src.cross X) f f')
    (hg : F.lens.Pas r (F.src.cross Y) g g') :
    Z.rel (graphCut x v f g) (fun j => graphCut (y j) (w j) (f' j) (g' j)) :=
  rel_range t h
    ((hf.seq (F.src.map bip.inl)).add (hg.seq (F.src.map bip.inr)))

private lemma solvent_ticket (t : g.Ticket F)
    (h : ∀ X l r, g.wind.Tracks X l r → Z.rel l r) : Solvent Z a b where
  cash u := rel_range t h (t.deposit u)
  mul e := rel_graph t h (((t.deposit _).tensor (t.deposit _)).seq (F.src.mul ..))
    ((F.grade.mul e).seq (t.deposit _))
  unit := rel_graph t h F.src.unit (F.grade.unit.seq (t.deposit 0))

end

open Couture WireSys

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y : WireSys B.N} [Reamp.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {h : Hallway M g} {d : RankDress X.op M} {b : U.Branch V}
  {w : J → Look M Y} {p : Route I J X Y}

/--
Through an era of movement:
crystal and admitted records;
the deposited ranges and mul match at every grade.

Compare Whistle + Ensemble.hears.
-/
lemma solvent
    (s : h.Done d b w p) {k l s' f m n r}
    (a : (h.shift d b w p).Air k l s' f m n r) :
    ∀ᶠ i in U.f,
      Crystal (b.over i) (fun j => (w j).special.comp (p i j).op) ∧
      (h.tour d (b.over i) w (p i)).Admits (b.over i) (m i) n ∧
      Solvent (pipe h d b w p i) (m i) n := by
  filter_upwards [s, contests a] with i e c
  exact ⟨e.crystal, e.printed.accepts_iff.mp c.accept,
    solvent_ticket (e.printed.ticket _ _ c.accept)
      (fun _ _ _ => (h.tour_tracks ..).mp)⟩

/--
Shift represents this movement via these specs.

Can claim:
- Whistle: ensemble along these pipes.
- solvent along these pipes.
- piper, piper0 (unconditionally).
-/
def Funded (h : Hallway M g) (d : RankDress X.op M) (b : U.Branch V)
    (w : J → Look M Y) (p : Route I J X Y)
    (k : Shift (h.years (fun _ => h.look d)) b (h.years w)) : Prop :=
  k = h.shift d b w p ∧ h.Done d b w p

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
