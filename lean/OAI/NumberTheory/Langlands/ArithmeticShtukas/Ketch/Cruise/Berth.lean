module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Sounding
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.HoistRun
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Landfall
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Tight

/-!
# Supplying the last leg
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory LatticeModifications Supply Emission Rush

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I}

variable {F : Type} [Field F] [NumberField F]
  {g : FieldSetup F} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {s : Script}

variable {x : Deck E S U}
  {b : U.Branch (stage V)} {W : J → ℝ} [Serre.Available.{0}]
  {σ : Seal.Mode}

variable {P : Lander.Plate l E s} {a : P.film.Tariff (bareDepot K σ)}
  {f : Face} {T : J → Terrain l y}

namespace Cruise

variable [Theme.GrowLaw] [CableKit] [BareLaw] [TicketKit]
variable {e : x.years.Buttons} {d : P.film.Dials} {N : ℕ → ℕ}

section

variable {i : S.Pad U}

omit [Theme.GrowLaw] [BareLaw] [TicketKit] in
private theorem lands {c : Cruise x b (shore P V W)}
    (h : a.Receipt e d N f f T W c.shift i 1) :
    ∃ n, c.shift.Boarded (P.film.finalPatch T) i n ∧
      (P.film.finalPatch T).Apt f f (i.roll b n) ∧
      (∀ j, n.tray j = ({(i.roll b n).card} : Supply.Deck (stage V)).tray j) ∧
      (∀ j, (n j).Sound) := by
  have hu := h.shot.delivers
  have hb := hu.board
  obtain ⟨γ, w⟩ := hu.wall
  obtain ⟨n', eq, tray, sound, ok⟩ := repair (hu.fits hb w).valid hb.ok
  have hn : c.shift.Boarded (P.film.finalPatch T) i n' :=
    ⟨ok, relink (hu.air hb).ignited.stable hb.links eq⟩
  exact ⟨n', hn, Theme.Farm.retime (γ := ⊤) (hu.fits hn w) (γ.valid w.time), tray, sound⟩

theorem direct (c : Cruise x b (shore P V W)) (ho : c.Open)
    (h : a.Receipt e d N f f T W c.shift i 1) :
    Nonempty (Sounding P c.helix a f T i (a.collect f f T W c.shift i)) := by
  obtain ⟨n, hn, hn', ht, sound⟩ := lands h
  refine ⟨n, hn', ht, sound, (c.reload i.data n).ferry σ f, ?_, ?_⟩
  · exact (c.reload i.data n).hoist ho (h.shot.delivers.air hn)
  · exact pay_emit (bareLaw K σ) h.shot hn

end

variable {I' : Type} {U' : UFrame I'} {S' : Theme I'}
variable {x' : Deck E S' U'} {b' : U'.Branch U}

theorem via [Lab.BookLaw] (c : Cruise x b (shore P V W)) (ho : c.Open)
    {k : Helix x' b' x}
    {i : S'.Pad U'} {m : S.Records}
    {G : ((x'.reload i.data).venue σ f).C ⟶ ((x.reload m).venue σ f).C}
    (hh : (k.reload i.data m).Hoist σ f G)
    (h : a.Receipt e d N f f T W c.shift (i.roll b' m) 1) :
    Nonempty (Sounding P (k.trans c.helix) a f T i
      (G.pull (a.collect f f T W c.shift (i.roll b' m)))) := by
  obtain ⟨n, hn, hn', ht, sound⟩ := lands h
  refine ⟨n, hn', ht, sound, G ≫ (c.reload m n).ferry σ f,
    hh.trans ((c.reload m n).catching ho (h.shot.delivers.air hn)), ?_⟩
  exact prefix_collect (bareLaw K σ) h hn G

end Cruise

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
