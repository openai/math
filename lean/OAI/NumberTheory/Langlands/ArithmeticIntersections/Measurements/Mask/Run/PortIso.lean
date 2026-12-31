module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.PortView
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Iso

/-!
Port identification between layout and oscillator bundles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Run

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {c : LocalScene p N} {m n : ℕ} (x : Run r t a c m n)

variable (φ : I → ℕ → ℝ) (u : L → ℝ)
variable (d : Panel I J W) (b : Caps)
local notation "D" => x.layout d b
local notation "P" => r.price t.degree n u φ

def socket : Wire I J ≃ ↥x.air.dom :=
  Equiv.ofBijective (fun w => ⟨x.wire w,x.wire_mem _ w⟩)
    ⟨fun _ _ e => x.wire.injective (congrArg Subtype.val e), by
      rintro ⟨o,ho⟩
      obtain ⟨w,rfl⟩ := (x.station_dom 0 o).mp ho
      exact ⟨w,rfl⟩⟩

/-- Low/high times match input/output; sign tells where to extract. -/
lemma switch (w) :
    let z := x.air.port (x.wire w)
    z.lo = -r.span n ∧ z.hi = r.span n ∧ z.rowFirst = w.2.1 := by
  rcases w with ⟨i,s,_|j⟩
  · obtain ⟨_,_,e⟩ := (x.flew 0 i s).port
    have h := x.long.good i s
    unfold air
    rw [e]
    dsimp only
    rw [h.port_lo,h.port_hi,h.rowFirst]
    simp only [x.long.sign]
    simp [VCut.lo,VCut.hi,Config.flight]
  · have e : x.air.port (x.wire (i,s,some j)) = _ := x.peg_port 0 (i,s,j)
    rw [e]
    exact ⟨x.lo .., x.hi .., x.first ..⟩

lemma knobs (w) :
    (P).row w = -(x.air.port (x.wire w)).bRow ∧
    (P).pow w = (x.air.port (x.wire w)).bPower := by
  rcases w with ⟨i,s,_|j⟩
  · obtain ⟨_,_,e⟩ := (x.flew 0 i s).port
    rw [air,e]
    dsimp only [VCut.port,Config.price]
    rw [VCut.line_row,VCut.line_power,x.long.speed_eq]
    dsimp only [Config.flight]
    constructor <;> ring
  · have e : x.air.port (x.wire (i,s,some j)) = _ := x.peg_port 0 (i,s,j)
    rw [e]
    dsimp only [port,depth,Config.price]
    constructor <;> ring

lemma rates (w z) :
    (P).inRate w * z = (x.air.port (x.wire w)).inScore none z ∧
    (P).outRate w * z = (x.air.port (x.wire w)).outScore none z := by
  rw [Price.inRate,Price.outRate,(x.knobs φ u w).1,(x.knobs φ u w).2,
    Port.inScore,Port.outScore,(x.switch w).2.2]
  split <;> exact ⟨rfl,rfl⟩

def inIso : Iso (c.frame.lhs x.air noPenalty b)
    ((D).input c.frame P (-r.span n)) where
  slot := x.socket
  grade _ := rfl
  time w := (x.switch w).1
  wire _ _ := Equiv.refl _
  row k := Equiv.piCongrLeft' (fun o : x.air.dom => Fin (b.1 o * c.frame.k k + 1)) x.socket.symm
  reads _ _ _ := rfl
  score _ _ := by
    refine Eq.trans ?_ (finsum_comp_equiv x.socket)
    exact finsum_congr (fun w => (x.rates φ u w _).1)

def outIso : Iso (c.frame.rhs x.air noPenalty b)
    ((D).output c.frame P (r.span n)) where
  slot := x.socket
  grade _ := rfl
  time w := (x.switch w).2.1
  wire _ _ := Equiv.refl _
  row k := Equiv.piCongrLeft' (fun o : x.air.dom => Fin (b.2 o * c.frame.k k + 1)) x.socket.symm
  reads _ _ _ := rfl
  score _ _ := by
    refine Eq.trans ?_ (finsum_comp_equiv x.socket)
    exact finsum_congr (fun w => (x.rates φ u w _).2)

end Run

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
