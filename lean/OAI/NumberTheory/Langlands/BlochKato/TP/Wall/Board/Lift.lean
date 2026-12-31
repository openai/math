module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Pass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.API

/-!
# Lifting integer orders on a flat plate
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Wall

open ED ED.Torsion ED.Code
variable [Division] [TorsionData] [Phases]
variable {R U : Type} [CommRing R] [Algebra K0 R]
variable [AddCommGroup U] [Lattice U] [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {w : Wall R} {B : Budget R U} {E : Point} [Module E.R R]

variable [B.Resonates E] [B.FiniteLength E]

open Slot

/-- A plate with numerical laws compatible with dilation. -/
structure Board (w : Wall R) (B : Budget R U) (E : Point) [Module E.R R]
    (r : Band → U → Rim) : Prop where
  closed : B.Closed
  sheet {I : Band} : I.Pos → ∀ p, ∃ pay, Sheet E w (B.wire I p) (r I p) pay
  zoom (I : Band) (p : U) (n : ℕ) (hn : 0 < n) :
    (r I p).Zoom (r (I.stretch n hn) (n • p)) n 1
  split {I J K : Band} : I.Pos → I.Split J K → ∀ p t,
    (r I p).retained t = (r J p).retained t + (r K p).retained t

variable {r : Band → U → Rim} (k : Board w B E r)
include k

omit [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [B.Resonates E] [B.FiniteLength E] in
theorem Board.closed_cut {I : Band} (hi : I.Pos) {p d : U} (hd : 0 ≤ d) {b : Bill}
    {x : R} (hx : ∀ ε : ℝ, 0 < ε → x ∈ w.addCut (B.wire I (p + ε • d)) b) :
    x ∈ w.addCut (B.wire I p) b := by
  refine ⟨k.closed hd (fun ε h => (hx ε h).1), fun t ht => ?_⟩
  obtain ⟨y,hy,rel⟩ := (hx 1 one_pos).2 t ht
  refine ⟨y,k.closed hd (fun ε h => ?_),rel⟩
  obtain ⟨z,hz,g⟩ := (hx ε h).2 t ht
  obtain ⟨_,m⟩ := k.sheet hi ((p + (1:ℝ) • d) ⊔ (p + ε • d))
  rwa [m.clean ht (B.wire_mono le_rfl le_sup_left hy) (B.wire_mono le_rfl le_sup_right hz)
    rel g]

omit [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [B.Resonates E] [B.FiniteLength E] in
theorem Board.integral (raw : Edges.RawLaws w) (η : DeckMod) :
    (w.integerShape B η).Integral E (fun I p => (r I p).retained) where
  zero hi p := by
    obtain ⟨_,m⟩ := k.sheet hi p
    simp only [integerShape,Finsupp.single_zero]
    exact m.zero
  mono {I J p q _ _} hj hi hle h := by
    obtain ⟨_,m⟩ := k.sheet hj q
    exact fun _ hx => m.anti (Finsupp.single_le_single.mpr h)
      (w.cut_mono (B.wire_mono hi hle) _ hx)
  closed := fun hi hd hx => k.closed_cut hi hd hx
  mul _ _ hx hy := by
    simp only [integerShape,Finsupp.single_add]
    exact raw.mul _ _ _ (fun _ hx _ hy => B.mul_mem_wire hx hy) _ _ _ hx _ hy
  mul_wire _ hx hy := w.cut_times _ (fun _ h => B.mul_mem_wire h hy) hx
  compact hi p _ := by
    obtain ⟨_,m⟩ := k.sheet hi p
    exact m.compact _
  dime {I} hi p b n hn := by
    obtain ⟨_,m⟩ := k.sheet (hi.stretch n hn) (n • p)
    simp only [integerShape]
    rw [m.volume,total_single]
    simpa only [mul_one, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne'] using
      (k.zoom I p n hn).retained (b / (n:ℝ))
  continuous _ _ := (Rim.continuous_retained _).continuousOn
  add hi hs p _ _ := k.split hi hs p _

theorem Board.ground [RadAPI] [IsReduced R] (raw : Edges.RawLaws w) (rad : B.Radial E)
    (slice : w.Slice B.toSpectrum) : w.Ground B E := by
  have f := fun η => (k.integral raw η).inflate rad
  refine ⟨slice, fun hi p => ?_, fun η => (f η).sound, fun η => (f η).level, ?_⟩
  · obtain ⟨_,m⟩ := k.sheet hi p
    exact m.clean
  intro I hi p ι _ g η v hv hr c hc
  obtain ⟨_,m⟩ := k.sheet hi p
  rw [shape,← (Nat.cast_one (R := ℝ)), (f _).level hi]
  exact m.column g η v hv hr c hc

end OAI.NumberTheory.Langlands.BlochKato.TP.Wall
