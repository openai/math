module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Sales.Deliver

/-!
# Anchoring sail-mail

An a.e. row of sail-mail will anchor. That is: for any green arm
family, the family of ping («report») cuts is related by the junction
to the flag cut of the original claim.

For each arm reading use a second (EP) arm reading from Buoy to get
a bound on projected rank; these second readings give a second green
family, and Cargo issues its junction. So the required rank bound
in the chest lemma `Meets.receive` holds.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications

open scoped Ac
namespace Icarus.Atlas.Sales
open Place Display Carrier Peg

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V}
variable {n : x.Fleet} {k : x.Voyages} {i : I} {s : x.Store i}
variable {c : Cabin}

open Filter

section

omit [Wires.ExtensionKit] [GenericKit] [Serre.Available] [Brew] [Blend]

private theorem row_eq (b : U.Branch V) (i) :
    ∀ᶠ j in (b.over i).f, row b i j = j :=
  (b.back i).mono fun _ hj => ite_eq_left hj

universe u

private theorem focus_eq {A : J → Type u} (u : ∀ j, A j)
    {j k : J} (e : k = j) (v : A k) (h : u j = (e ▸ v : A j)) : u k = v := by
  cases e; exact h

/-- If an arm choice on a focused row is almost always possible,
realize it by a choice on the original family. -/
private theorem select {A : J → Type u} (a : ∀ j, A j)
    {f : J → J} {F : Filter J} (hf : ∀ᶠ j in F, f j = j)
    (P : ∀ j, A (f j) → Prop)
    (h : ∀ᶠ j in F, ∃ t, P j t) :
    ∃ u : ∀ j, A j, ∀ᶠ j in F, P j (u (f j)) := by
  classical
  let u (j : J) : A j :=
    if hj : f j = j then
      if hp : ∃ t, P j t then hj ▸ hp.choose else a j
    else a j
  refine ⟨u, ?_⟩
  filter_upwards [hf, h] with j hj hp
  have eu : u j = hj ▸ hp.choose := (dite_eq_left hj).trans (dite_eq_left hp)
  rw [focus_eq u hj _ eu]
  exact hp.choose_spec

end

variable {o : Order n s}
variable (b : o.Line c)
variable (p : ∀ j, o.Mail c (x.focus i j))

abbrev receipts (e) (a : x.Arms c) (j) :
    (x.glass e a (x.focus i j)).pred o.box :=
  Peg.ping x.valid (x.mark e _) c (a _) (p j)

variable {b p}

/-- Projection bound using a second arm family. -/
private theorem pick_arm {e} {a : x.Arms c} (ha : x.green i e a)
    (hp : ∀ᶠ j in (x.b.over i).f, Winds (b j) (p j)) :
    ∃ u : x.Arms c, x.green i e u ∧ ∀ᶠ j in (x.b.over i).f,
      rk ((x.glass e u _).map bip.fst ((x.wash e u _).sp (proposal (b j)))) ≤
        rk ((x.glass e a _).map bip.fst (receipts p e a j)) := by
  have use := select a (row_eq x.b i) fun j t =>
    (x.mark e _).Allows t ∧
    rk ((RX.glass x.t (x.mark e _) c t).map bip.fst
      ((RX.wash x.valid (x.mark e _) c t).sp (proposal (b j)))) ≤
      rk ((x.glass e a _).map bip.fst (receipts p e a j))
  obtain ⟨u,h⟩ := use (by
    filter_upwards [hp, (x.focus i).eventually_iff.mpr ha] with j hj hg
    obtain ⟨z,hz⟩ := (hj.win e).bound x.valid hg
    exact ⟨_,hz⟩)
  exact ⟨u, (x.focus i).eventually_iff.mp (h.mono fun _ hj => hj.left),
    h.mono fun _ hj => hj.right⟩

private theorem arrives (o : Order n s) {e} {a : x.Arms c} {θ : x.Wake i e a}
    (h : Tracks k s θ) :
    (x.aim θ).rel (o.src.send (x.now i) o.f)
      (fun j => (x.wash e a _).sp (cargo o c (x.focus i j))) := by
  have t := Focus.aimed (x.focus i) (h.lifted (o.src.send (x.now i) o.f))
  exact t

variable (b p)

theorem moored (opened : Open k n s)
    (meet : ∀ {e} {a : x.Arms c} {θ : x.Wake i e a}, Tracks k s θ → (o.span b).Meet θ)
    (hp : ∀ᶠ j in (x.b.over i).f, Winds (b j) (p j))
    {e} {a : x.Arms c} {θ : x.Wake i e a} (ha : x.green i e a) (h : Tracks k s θ) :
    (x.aim θ).rel (o.src.flag (x.now i) o.f)
      (receipts p e a) := by
  obtain ⟨u,green,bound⟩ := pick_arm ha hp
  obtain ⟨θ',h'⟩ := opened.tracks e u green
  exact Meets.receive (meet h) (q := receipts p e a) (f := o.f)
    (r := fun j => cargo o c (x.focus i j))
    (Focus.valid _ h.valid) (arrives o h)
    (hp.mono fun j hj => (hj.win e).ping_le x.valid (a (x.focus i j)))
    (Focus.valid _ h'.valid) (meet h') (arrives o h') bound

end Icarus.Atlas.Sales

end OAI.NumberTheory.Langlands.ArithmeticShtukas
