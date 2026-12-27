module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx
public import OAI.NumberTheory.BirchSwinnertonDyer.CATBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.GeomImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.MomentImpl.MomentImpl

/-! Bridge results APIs used in compression. `RailSaving` contradiction
and final induction are in a separate downstream module. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

open _root_.Filter Filter

variable {P Q : Type} {d : P → P → ℝ}

/-- Each modular metric stretches into a complete CAT(0) modular space. -/
theorem Allowed.realize (h : Allowed d) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : CAT.CAT0 X),
      Allowed (dist : X → X → ℝ) ∧
      ∃ f : P → X, ∀ p q, dist (f p) (f q) = d p q := by
  exact GeomImpl.realize h

theorem Allowed.nonneg (h : Allowed d) (p q : P) : 0 ≤ d p q := by
  obtain ⟨_,_,_,_,_,f,e⟩ := h.realize
  rw [← e]
  exact dist_nonneg

theorem Allowed.self (h : Allowed d) (p : P) : d p p = 0 := by
  obtain ⟨_,_,_,_,_,f,e⟩ := h.realize
  rw [← e, dist_self]

theorem Allowed.comm (h : Allowed d) (p q : P) : d p q = d q p := by
  obtain ⟨_,_,_,_,_,f,e⟩ := h.realize
  rw [← e, ← e]
  exact dist_comm ..

theorem Allowed.triangle (h : Allowed d) (p q r : P) : d p r ≤ d p q + d q r := by
  obtain ⟨_,_,_,_,_,f,e⟩ := h.realize
  rw [← e, ← e, ← e]
  exact dist_triangle ..


theorem Allowed.pull (h : Allowed d) (f : Q → P) :
    Allowed (fun a b => d (f a) (f b)) := by
  exact GeomImpl.pull h f

theorem Allowed.scale (h : Allowed d) {r : ℝ} (hr : 0 ≤ r) :
    Allowed (fun a b => r * d a b) := by
  exact GeomImpl.scale h hr

theorem isClosed_allowed (P : Type) :
    IsClosed {d : P → P → ℝ | Allowed d} := by
  exact GeomImpl.closed P

theorem Step.no_cube {k : ℕ} (h : Step k)
    {d : (Fin (k+1) → Bool) → (Fin (k+1) → Bool) → ℝ}
    (hd : Allowed d) {r : ℝ} (hr : 0 < r)
    (he : ∀ x y, d x y ^ 2 = ∑ i, if x i = y i then 0 else r) :
    False := by
  exact GeomImpl.no_cube h hd hr he

/-- Energy-template existence from a quadratic metric inequality.
Used in non-catalytic compression. -/
theorem energy_templates [Fintype P] [Nonempty P] {D S : Type}
    [Fintype D] [Fintype S] [DecidableEq S]
    (dem : D → Bool → P) (sup : S → Bool → P) (conn : WireConn sup)
    {p : D → ℝ} (hp : ∀ i, 0 < p i) {J J' : ℝ} (hn : 0 ≤ J) (hlt : J < J')
    (hineq : ∀ d : P → P → ℝ, Allowed d →
      (∑ i, p i * d (dem i false) (dem i true)^2) ≤
      J * ∑ e, d (sup e false) (sup e true)^2) :
    ∀ᶠ C in atTop, ∀ᶠ R in atTop, ∀ᶠ m in atTop, ∀ w,
      ∃ t : Template dem sup w, t.Efficient p J' C R m := by
  exact MomentImpl.energy_templates dem sup conn hp hn hlt hineq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
