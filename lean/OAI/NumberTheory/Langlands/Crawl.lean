module
public import OAI.NumberTheory.Langlands.Kiln
public import OAI.NumberTheory.Langlands.Carton

/-!
# The kiln shelves

Compute the glazes from the staked prices. These are effective,
not asymptotic formulas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {I D : Type} {M : Machine I}

lemma Office.quotePacket_cut (o : Office M D) (d : Option D) (b : Bool)
    (i : I) (p : Pkt (M.N i) Grade) :
    o.quotePacket d b i p =
      (p.targetCable (M.R i) (o.lamp i).eye).cut fun j =>
        o.quoteAtom d b i (p.term j) := by
  cases d with
  | none =>
    cases b
    · exact (p.targetCable (M.R i) (o.lamp i).eye).cut_full.symm
    · exact (p.targetCable (M.R i) (o.lamp i).eye).cut_empty.symm
  | some y => exact Plate.packet_target (o.duo.cut y b) p _

variable {J : Type} [Fintype J]

lemma Cable.cut_gap {C : Ac.{0}} [Abel C] [Measured C] {X : J → C} {x : C}
    (c : Cable X x) (s t : ∀ j, Sb (X j)) :
    gap (c.cut s) (c.cut t) = ∑ j, gap (s j) (t j) := by
  simpa only [gap_eq_bill] using c.assess_defect s t (len C)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Pier

open Filter LatticeModifications PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
variable {J : Type} [Fintype J] {q : Boat} {w : Height}
variable {x : J → q.Dish w} (p : Pier x)

lemma serveD (s : ∀ j, Sb (x j).d) {s'} (h : s' = p.d.lace.cut s) :
    p.gather.feeD s' = p.bp.lace.cut fun j => (x j).feeD (s j) := by
  rw [h]
  exact (p.bp.lace.cut_eq.mpr ⟨
    fun j => (p.inclD j).inc (p.d.lace.incl_push s j),
    fun j => (p.projD j).inc (p.d.lace.proj_push s j).le⟩).symm

lemma serveA (s : ∀ i j, Sb ((x j).a i))
    {s'} (h : ∀ i, s' i = (p.a i).lace.cut (s i)) :
    p.gather.feeA s' = p.bp.lace.cut fun j => (x j).feeA (fun i => s i j) := by
  rw [funext h]
  exact (p.bp.lace.cut_eq.mpr ⟨
    fun j => (p.inclA j).inc (.of_forall fun i => (p.a i).lace.incl_push (s i) j),
    fun j => (p.projA j).inc (.of_forall fun i => ((p.a i).lace.proj_push (s i) j).le)⟩).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Pier

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

namespace Trail
variable (c : a.Trail)

/-- Shelf cable in Hall. -/
abbrev rack (i : I) (p : a.DPacket i) :
    Cable (fun j => c.shardRoom i (p.term j)) (c.loft i p) :=
  (c.kilnShelf i p).lace

variable (d : Option D) (b : Bool) (i : I) (p : a.DPacket i)

lemma glazeD_rack :
    c.glazeD d b i p = (c.rack i p).cut fun j => c.crumbD d b i (p.term j) := by
  have serve := ((c.foam i).pier (a.j.level i) p).serveD
    (fun j => a.office.quoteAtom d b i (p.term j))
    (s' := a.office.quotePacket d b i p)
  exact serve (a.office.quotePacket_cut d b i p)

lemma glazeA_rack :
    c.glazeA d b i p = (c.rack i p).cut fun j => c.crumbA d b i (p.term j) := by
  let p' := (c.foam i).pA p
  have serve := ((c.foam i).pier (a.j.level i) p).serveA
    (fun j k => c.office.quoteAtom d b ⟨i,j⟩ ((p' j).term k))
    (s' := fun j => c.office.quotePacket d b ⟨i,j⟩ (p' j))
  exact serve (fun j => c.office.quotePacket_cut d b _ (p' j))

variable {d b i p}

/-- Success in pricing the crumbs by the plain word. -/
structure Seasoned (c : a.Trail) (d : Option D) (b : Bool) (i : I) : Prop where
  left (X : (c.foam i).N) (A : Tokens) :
    c.crumbD d b i ⟨deg A, X⟩ =
      (c.foam i).stake (a.j.level i) (deg A) X (c.moteD d b i A)
  right (X : (c.foam i).N) (A : Tokens) :
    c.crumbA d b i ⟨deg A, X⟩ =
      (c.foam i).stake (a.j.level i) (deg A) X (c.moteA d b i A)

namespace Seasoned
variable {c} (h : c.Seasoned d b i)

include h

lemma gap_cost {z : a.DAtom i} {A : Tokens} (e : deg A = z.g) :
    gap (c.crumbD d b i z) (c.crumbA d b i z) =
      (a.engine.bench i).rank z.aux * gap (c.moteD d b i A) (c.moteA d b i A) ∧
    gap (c.crumbA d b i z) (c.crumbD d b i z) =
      (a.engine.bench i).rank z.aux * gap (c.moteA d b i A) (c.moteD d b i A) := by
  rcases z with ⟨g,X⟩
  change deg A = g at e
  subst g
  erw [h.left, h.right]
  constructor <;> exact ((c.foam i).gap_stake _ _ _ _ _).trans (mul_comm ..)

lemma glaze_cost (hg : ∀ j, deg (word (p.term j)) = (p.term j).g) :
    gap (c.glazeD d b i p) (c.glazeA d b i p) =
      ∑ j, (a.engine.bench i).rank (p.term j).aux *
        gap (c.moteD d b i (word (p.term j))) (c.moteA d b i (word (p.term j))) ∧
    gap (c.glazeA d b i p) (c.glazeD d b i p) =
      ∑ j, (a.engine.bench i).rank (p.term j).aux *
        gap (c.moteA d b i (word (p.term j))) (c.moteD d b i (word (p.term j))) := by
  rw [c.glazeD_rack, c.glazeA_rack]
  constructor <;> refine ((c.rack i p).cut_gap _ _).trans ?_
  · exact Finset.sum_congr rfl fun j _ => (h.gap_cost (hg j)).1
  · exact Finset.sum_congr rfl fun j _ => (h.gap_cost (hg j)).2

end Seasoned

end Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
