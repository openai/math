module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Pattern.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.Deposit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Footing

/-! # Paid stencil for a deposit -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications PIT Supply Wall Teller Filter

variable {R : Roster} {S : Wall.Shape R}

namespace Colors

def index (σ : Type) [Finite σ] : σ ↪ ℕ :=
  ⟨_, (Countable.exists_injective_nat σ).choose_spec⟩

section

variable {F : Face} (Q : Counter S F)

abbrev width (a : Q.footing.Ray) := Q.ledger.width a.val
abbrev fee (a : Q.footing.Ray) := Q.ledger.yaw a.val

def pattern (dim : ℕ) : Pattern Q.footing.Ray Q.Yaw where
  face := F
  index := index _
  dim _ := dim
  width := width Q
  fee a := {
    toFun := fun t => t • fee Q a
    map_add' := fun _ _ => add_smul ..
    map_zero' := zero_smul ..
  }

end

variable {I : Type} {M : Machine I} (w : Wharf M) (Q : Counter S w.st.F)
variable {v : Viewer M} (D : Deposit w.st v Q)

/-- Coin criteria to rig the paid abacus. -/
structure Credited (x : ∀ i, Ink Q.footing.Ray (M.R i)) : Prop where
  valued : ∀ᶠ i in w.st.U.f, ∀ r, 0 ≤ r → (M.bench i).rank ((x i).aux r) = r
  reel : ∃ r : Reel M Q.Yaw, ∀ a,
    r.Reliable D.award w.st (width Q a) (fee Q a) ∧
    (∀ᶠ i in w.st.U.f, ∀ k A,
      Forge.Chip (width Q a) none (w.st.K i) w.st.F (w.st.K i).tokens k A →
        let c := (x i).coin a k A
        (M.bench i).rank c.carrier = 1 ∧
        w.guard.accepts i (Forge.toCar i c) ∧
        r.pass (mesh k • width Q a) (mesh k • fee Q a) i A c)

variable {w Q D} {dim : ℕ}

lemma Credited.funds {x} (h : Credited w Q D x) (posted : D.Posted)
    (ok : Q.Healthy) (bound : D.orchard.dim ≤ dim) :
    (pattern Q dim).Funds (D.edict w) x where
  valued := h.valued
  paid := by
    obtain ⟨r, hr⟩ := h.reel
    refine ⟨fun a i k => r.pass (mesh k • width Q a) (mesh k • fee Q a) i, fun a => ?_⟩
    have l : Q.ledger.live (width Q a) (fee Q a) := ok.open_footing a.val a.property
    exact ⟨posted.bright l (hr a).1 bound, (hr a).2⟩

lemma stencil :
    (D.edict w).stencil 0 ((pattern Q dim).ray I) = Q.footing.stencil := by
  refine Lab.Stencil.ext Q.ledger.label_zero (funext fun a => ?_)
  change Q.ledger.label ((1 : ℚ) • width Q a) ((1 : ℚ) • fee Q a) = a.val
  rw [one_smul, one_smul]
  exact Ledger.label_self ..

lemma enters (ok : Q.Healthy) :
    Q.footing.stencil.route.Enters (Lab.orthant _) Q.ledger.heading.cone :=
  .of_maps (fun _ h => ok.tube_footing (Q.full_footing.stencil.enters.maps h))

end Colors
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
