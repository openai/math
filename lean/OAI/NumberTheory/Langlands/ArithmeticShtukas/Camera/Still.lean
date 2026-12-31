module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Drum.Desorb
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Resolve
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Speed
public import OAI.NumberTheory.Langlands.LatticeModifications.Delta

/-!
# Readings amplifying to payment

Still below the layer specifying the receipt. It is enough for
the actual y probes of a receipt to carry cash realized as the
collected plaque row, using active readings on batch wires. Also
the one-wire probes from the y meter should see the pose cut's
quotient at every such probe.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open _root_.CategoryTheory _root_.Filter
open LatticeModifications PIT Supply Cuisine Anchor UV Galley UV.Origin
open scoped Ac _root_.Topology

variable {K : Ac.{0}} [Tensor K] {σ : Store} {I : Type} {U : UFrame I}
    [Serre.Available.{0}] {x : Brine K σ U} {z : Galley.Bow x} {X Y : x.Spool}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {a : S.QuakeShape} {o : Origin l a} {Ω : Plaque S}
    {r s : Fleet l U z.v.lamp} {t : Recipe U z.v.lamp (Plaque S)}

namespace Drum

def debit (d : Drum z X) (t : Recipe U z.v.lamp (Plaque S)) (Ω : Plaque S) :=
  collect Ω (d.block t)

def Assessed (d : Drum z X) (t : Recipe U z.v.lamp (Plaque S)) (Ω : Plaque S) : Prop :=
  Abundant Ω (d.block t) (d.debit t Ω).β

end Drum

namespace Receipt

variable {G : Sweep.Grid} {D : Type} [SmallCategory D]
    {Room : Type} [SmallCategory Room] [Preadditive Room]
    (j : Receipt G x.Ws X (Plaque S) D Room)

def Charges (t : Recipe U z.v.lamp (Plaque S)) (Ω : Plaque S)
    (u : Pixel G) (w : Drum z (X ⊗ₒ (j.stamp u).y)) : Prop :=
  ∀ Z (ζ : IsoA (x.Ws.F Z) (w.debit t Ω).obj),
    (j.stamp u).t.Shows (j.stamp u).iload
      (encoded w.pen.iso ζ (w.debit t Ω).β)
      (fun m => (j.stamp u).fee.map (j.cash m))

def Silver (o : Origin l a) (s : Fleet l U z.v.lamp)
    (e : ∀ u, Drum z (j.stamp u).y) : Prop :=
  ∀ g, o.Valid g → ∃ c : j.Out, ∀ u Z (ζ : IsoA (x.Ws.F Z) ((e u).stop s g).quot),
    (j.stamp u).t.Reads (j.stamp u).iy (((e u).stop s g).proj ≫ₐ ζ.inv)
      ((j.stamp u).fee.map c.2)

theorem paid [x.Ws.Sound] [LengthComplete x.Ws.C]
    {q : ℕ → Finpartition Ω} (collar : Plaid.Collar Ω q)
    {n : ℕ → ℕ} (large : Tendsto n atTop atTop)
    {d : Drum z X} {e : ∀ u, Drum z (j.stamp u).y}
    (dx : d.Ripe o r) (ey : ∀ u, (e u).Ripe o s)
    (mult : ∀ u, d.Mult (e u))
    (promo : ∀ u, Promo o r s t d.width (e u).width d.a (e u).a)
    (price : ∀ u, (d.mul (e u) (mult u)).Assessed t Ω)
    (charges : ∀ u, j.Charges t Ω u (d.mul (e u) (mult u)))
    (silver : j.Silver o s e) :
    j.Paid q n := by
  let row u := (d.mul (e u) (mult u)).debit t Ω
  choose Z ez using fun u => x.Ws.essSurj (row u).obj
  let ζ u := (ez u).some
  let v : ∀ u, j.Note u := fun u => ⟨_,_,charges u _ (ζ u)⟩
  refine ⟨v,Photo.pays ?_ ((speedy o collar).rapid large)⟩
  refine ⟨d.foil dx,fun u => (e u).foil (ey u),
    fun u => Abundant.bill _ (ζ u) (price u), ?_, fun _ => le_rfl, ?_⟩
  · intro u m le
    erw [Abundant.ker _ (ζ u) (price u) le]
    exact d.stop_glb (e u) m _ (promo u)
  · intro g ok
    obtain ⟨c,h⟩ := silver g ok
    refine ⟨c,fun u => ?_⟩
    obtain ⟨_,⟨i⟩⟩ := x.Ws.essSurj ((e u).stop s g).quot
    refine ⟨_,_,?_,?_,h u _ i⟩
    · rw [Mor.ker_seq,i.inv_monic.ker, Mor.pull_bot,Sb.ker_proj]
      rfl
    · exact le_trans (x.Ws.len_eq _).ge ((len _).iso i).le

end Receipt
