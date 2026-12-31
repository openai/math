module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Zone.Socket
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scroll.Slice
public import OAI.NumberTheory.Langlands.BlochKato.TP.SeamAPI.SeamAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Pass.OutputPass

/-!
# Wall-slot transfer
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED ED.Code ED.Torsion

namespace Slot

private theorem read {x : ENNReal} {r : ℝ} (h : Edges.Box.Has r x) : x.toReal = r := by
  rw [h.2, ENNReal.toReal_ofReal h.1]

open scoped NNReal
open Pad ED
variable {P D R V : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable [AddCommMonoid D] [Module ℝ≥0 D] [AddCommGroup V]
variable [CommRing R] [Algebra K0 R] [Division] [TorsionData]

variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R] [B.Resonates E] [B.FiniteLength E]
variable {c : Catalog D P} {μ : Mix D V} {h : V → ℝ} {m : ℕ → V → Mark R} {g : Turn V}
variable {I : Band} {s p : Cost P}

variable [Phases] [Edges.IntegralAPI]

open Aspect

theorem Zone.sheet (k : Zone A w B E c μ h m g I s p) (a : Fin 3 → P) :
    Sheet E (g.wall m) (B.ribbon I s (p + seat g.placed a)) (k.rim a)
      (fun Z ρ => ∃ d, Ready c μ h d g.u g.v ρ ∧
        Z = c.seam (B.ribbon I s) g.x g.y d (p + seat g.placed a)) := by
  have l := Edges.IntegralAPI.laws k.box k.valid
  exact {
    clean := l.clean a
    zero := SetLike.coe_injective (l.zero a)
    sup := fun u v => SetLike.coe_injective (l.sup a u v)
    compact := l.compact a
    volume := fun b => read (l.volume a b)
    joint := by
      rintro _ ρ ⟨d,hr,rfl⟩ b admit
      exact read (l.joint _ (k.socket_valid hr) a b admit)
    column := Edges.ColumnAPI.cut _ k.valid a
  }

theorem Feed.pass [Division.Laws] [TorsionLaws] [InfiniteLaws]
    (f : Feed A w B E c μ h m g) : Pass A w B E c μ h g (g.wall m) where
  toTransit := f.toTransit
  slice := f.scroll.slice g
  sheet {I s} hi hf q := by
    obtain ⟨p,a,hp,rfl⟩ := (ribbon_valid A w hi s).seat_row g.placed q
    let k : Zone A w B E c μ h m g I s p := ⟨f,hi,hf,hp⟩
    rw [k.rim_assign]
    exact k.sheet a

end Slot

theorem proveSlot [RadAPI] [SeamAPI] [Division] [TorsionData] [Phases]
    [Division.Laws] [TorsionLaws] [InfiniteLaws] [Edges.IntegralAPI] : SlotAPI := by
  constructor
  exact fun ex nonneg twins nn scroll width tri panels =>
    Slot.Pass.exhibit fun _ hz => Slot.Feed.pass {
      excellent := ex
      triangular := tri
      width := width
      panes := panels.panes
      gallery := SeamAPI.gallery ex tri width panels.panes
      twins := twins
      nn := nn
      hz := hz
      scroll := scroll
      panels := panels
      nonneg := nonneg
    }

end OAI.NumberTheory.Langlands.BlochKato.TP
