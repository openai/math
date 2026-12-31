module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arcs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Ticket
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena.Refit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena.Fleet

/-! Pricing ticketed arcs by lift choice. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ} {i : I}

variable {C : I → Ac.{0}} [∀ i, Abel (C i)]
namespace Gimbal
variable (p : Gimbal M D C)

variable [∀ i, Measured (C i)]

/-- Pure spectator module for the gimbal. Can be year-specific. -/
structure Ascent (z : M.N i) where
  F : AF (C i) (C i)
  exactF : F.Exact
  scale (t) : len _ (F t) = (M.bench i).rank z * len _ t
  belt (x) : IsoA (F (p.room x)) (p.room (side z x))
  high (x d) : (belt x).hom.push (F.sub (p.high d x)) = p.high d (side z x)
  low (x d) : (belt x).hom.push (F.sub (p.low d x)) = p.low d (side z x)
  shift {x y} {a} {f} : p.takes a f →
    p.takes (a.whiskL z) ((belt x).inv ≫ₐ F.map f ≫ₐ (belt y).hom)

def Ready (i : I) := ∀ z : M.N i, Nonempty (p.Ascent z)

variable (f : I → ℝ) (yaw : Vtx n → D) (k : ℕ)

/-- We can arrange this exact price. -/
def Quote (r : Arc M i n) (price : ℝ) :=
  ∃ e, p.Flies r e ∧ f i * (p.assay r yaw e).cost (len _) k = price

variable {p f yaw k}


lemma Quote.side (hp : p.Ready i) {r : Arc M i n} {price}
    (h : p.Quote f yaw k r price) (z : M.N i) :
    p.Quote f yaw k (r.side z) ((M.bench i).rank z * price) := by
  obtain ⟨a⟩ := hp z
  obtain ⟨e,he,rfl⟩ := h
  let g : p.Arrow (r.side z) := fun v w d =>
    (a.belt _).inv ≫ₐ a.F.map (e v w d) ≫ₐ (a.belt _).hom
  let c : Arena.Refit ((p.assay _ yaw e).fly a.F) (p.assay _ yaw g) := {
    via v := a.belt _
    high v := a.high _ _
    low v := a.low _ _
    edge v w d := by
      change a.F.map (e v w d) ≫ₐ _ = _ ≫ₐ (a.belt _).inv ≫ₐ _
      simp }
  refine ⟨g, fun v w d => a.shift (he ..), ?_⟩
  rw [← c.cost, Arena.fly_cost a.exactF ((M.bench i).rank_nonneg _) a.scale, mul_left_comm]

theorem quote_ticket (hp : p.Ready i) {q : Hop M i n} {base price}
    (t : Ticket (p.dose f) yaw k q base price) :
    p.Quote f yaw k (route q (p.mask i) base) price := by
  induction t with
  | issue q b ok => exact ⟨_,p.choose_flies ok _,rfl⟩
  | spur _ _ _ ih =>
    rw [route_boost]
    exact ih.side hp _

end Gimbal
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
