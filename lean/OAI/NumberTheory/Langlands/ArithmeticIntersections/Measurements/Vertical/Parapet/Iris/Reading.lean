module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Iris.Bound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Value
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Relay

/-!
# Well-defined coarse reading for compact elements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

namespace Iris

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {C : Cell Plane} {t s b : ℝ}
variable {x y : M.A w t} {X Y Z : Raw p Ls}
variable {u : World D}

open Gauze

/-- Reading by a compact representative. -/
def Reading (x : M.A w t) (y : Book N) (b : ℝ) : Prop :=
  ∃ v X, Band x v X ∧ Coarse v y X b

def Value (x : M.A w t) (y : Book N) : EReal :=
  ⨆ (b : ℝ) (_ : Reading x y b), (b : EReal)

variable {z : Book N} {y' : M.A w s}
variable [Engine] [Nontrivial N] [Good M]

lemma Reading.rel (h : Reading x z b) (k : M.rel x y') : Reading y' z b :=
  let ⟨_,_,g,r⟩ := h
  ⟨_,_,g.rel k,r⟩

lemma Reading.of_free (k : w.Free v) (h : Reading (M.map k.le x) z b) :
    Reading x z b :=
  let ⟨_,_,g,r⟩ := h
  ⟨_,_,g.trans k,r⟩

omit [Nontrivial N] in
private lemma compact_rename (hx : v.Compact X) (ρ : Perms Ω) :
    (v.rename ρ).Compact (Raw.rename ρ X) := by
  have h := (renameSend ρ).relay v
  obtain ⟨_,_,_,_,l,r⟩ := hx
  exact ⟨_,_,_,_,fun _ d => h.val (l _ d), fun _ d => h.val (r _ d)⟩

lemma Reading.map (h : Reading x z b) (k : w ≤ v) :
    Reading (M.map k x) z b := by
  obtain ⟨_,_,g,r⟩ := h
  obtain ⟨ρ,_,l,m⟩ := g.replay k
  exact ⟨_,_,⟨m,(compact_rename g.compact ρ).extend l⟩,(r.rename ρ).extend l⟩

variable [Bose.SlabAPI]

lemma Band.reading (h : Band x v X) :
    Reading x z b ↔ Coarse v z X b := by
  refine ⟨?_,fun k => ⟨_,_,h,k⟩⟩
  rintro ⟨_,_,g,r⟩
  obtain ⟨a,⟨q,rfl⟩,_⟩ := Book.exists_apt z z
  obtain ⟨_,k⟩ := h.bound.transport 0
  obtain ⟨ρ,_,l,m,e⟩ := (g.rel k).pair (h.rel k).toCover
  exact Coarse.of_free (((r.rename ρ).extend l).transport
    ((compact_rename g.compact ρ).extend l) (h.compact.extend m.le) e) m h.live.isOpen

lemma Band.value (h : Band x v X) (z) : Value x z = Gauze.value v z X := by
  simp only [Value,h.reading,Gauze.value]

lemma Bound.le_value_iff (hx : Bound x) : ↑b ≤ Value x z ↔ Reading x z b := by
  obtain ⟨_,_,h⟩ := hx.band
  rw [h.value,h.reading,Gauze.le_value_iff]

end Iris

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
