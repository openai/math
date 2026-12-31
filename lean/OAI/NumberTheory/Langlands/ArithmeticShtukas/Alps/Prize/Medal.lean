module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.License
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Manufacture
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Burst
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs

/-!
# Prizes: renewal certificates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications PIT

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}

structure Prize (e : Edict M D ι) (n : ℕ) (K : Lab ι) : Prop where
  rise : e.Rise
  renew : e.GridRenew n
  produce (B : Playbill M D ι) : B.edict = e → B.Stocked n → B.Production K n

namespace Prize

open Filter Forge

/-- Axis program complete enough to use for any of
launching, grid renewal or constructing a pencil. -/
structure Offers (e : Edict M D ι) (p : Forge M) (θ : ℚ →+ Entry I D) : Prop where
  mark : p.mark = none
  bright : p.Bright θ e
  stock (E k) : p.Stock e.st e.guard E k

variable {e : Edict M D ι} {p : Forge M} {θ : ℚ →+ Entry I D}

lemma Offers.early (h : Offers e p θ) : p.Early e.st := by
  intro b eq
  rw [h.mark] at eq
  contradiction

variable [e.st.U.CI]

lemma Offers.backs (h : Offers e p θ) : p.Backs θ e :=
  h.bright.backs (UFrame.CI.exists_tendsto _).choose_spec

lemma Offers.stocks (h : Offers e p θ) : p.Stocks e.st e.guard := by
  intro E _
  obtain ⟨k,f⟩ := UFrame.CI.exists_tendsto e.st.U
  exact ⟨k,f,fun _ _ _ => h.stock _ _⟩

lemma Offers.burst (h : Offers e p θ) : p.Burst θ e fun _ => True :=
  h.backs.burst h.stocks h.early (fun ne => (ne h.mark).elim)

variable [BurstLaw] [WheelLaw] [DialLaw]
variable {α : Type} [Finite α] {n : ℕ} {K : Lab ι}

theorem win
    (basic : e.Basic)
    (pos : ∀ z, e.head.cone.Pos (Lab.qr z) →
      ∃ p θ, Offers e p θ ∧ p.n ≤ n ∧ e.head.lab (θ 1) = z)
    (rim : α → ℚ →+ Entry I D)
    (pick : ∀ a, ∃ p, Offers e p (rim a))
    (enters : (e.stencil 0 rim).route.Enters (Lab.orthant α) e.head.cone)
    (covers : (e.stencil 0 rim).Covers K) :
    Prize e n K where
  rise := by
    refine Surges.rise ?_ basic
    intro z hz
    obtain ⟨p,θ,h,_,g⟩ := pos z hz
    exact ⟨p,θ,h.burst,g⟩
  renew := by
    refine Resourced.gridRenew ?_ basic
    intro z hz
    obtain ⟨p,θ,h,le,g⟩ := pos z hz
    exact ⟨p,θ,le,g,h.stocks,h.backs⟩
  produce B eq h := by
    choose plan u using pick
    have f : Factory plan e rim :=
      ⟨fun a => (u a).stocks, fun a => (u a).backs⟩
    obtain ⟨_,x⟩ := f.wheel basic
    have cal := DialLaw.calibrated x basic
    rw [← eq] at cal enters covers
    let := Fintype.ofFinite α
    exact h.production cal.pencil enters covers

end Prize

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
