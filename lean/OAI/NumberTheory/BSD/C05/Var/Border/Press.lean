module
public import OAI.NumberTheory.BSD.C05.Var.Border.Hatch
public import OAI.NumberTheory.BSD.C05.Var.Border.Cut
public import OAI.NumberTheory.BSD.C05.Var.Border.Stamp

/-!
# Stamp for a spectator

Work at a lot s, block b; put N=n+1≥2. Increment spectator width
by 1/N. Use N maps from source to target width to stamp cuts. We
record the needed properties here; for DSys take the wall monomials.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05.Setting

open Plot Term

/-- Number of copies as a real. -/
def copies (n : ℕ) : ℝ := (n+1 : ℕ)

theorem card_copies (n : ℕ) :
    (Fintype.card (Fin (n+1)) : ℝ) = copies n := by rw [Fintype.card_fin]; rfl

theorem copies_gt {n : ℕ} (hn : 0 < n) : 1 < copies n := by unfold copies; exact_mod_cast Nat.succ_lt_succ hn

theorem copies_top : Filter.Tendsto copies Filter.atTop Filter.atTop :=
  tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)

variable {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C}
    {κ : Bool → Type} [∀ b, Fintype (κ b)] (S : Setting W κ)
    (s : S.Lot) (b : Bool) (n : ℕ)

/-- Lane room, on extended widths evaluated at the hatch. -/
def Room (A B : DWidth (DPlus s.ax b)) (i : S.Lane) : Prop :=
  copies n * ((S.bead i).obj ((s.hatch b).w A)).vol ≤
    ((S.bead i).obj ((s.hatch b).w B)).vol

structure Press where
  row (A B : DWidth (DPlus s.ax b)) :
    C.pi (fun _ : Fin (n+1) => S.carrier.obj ((s.hatch b).w A)) ⟶ₒ
      S.carrier.obj ((s.hatch b).w B)
  injective {A B} (ab : B = A + DWidth.tick s.ax b (copies n)⁻¹)
      (h : ∀ i, S.Room s b n A B i) :
    Function.Injective (row A B)
  respect {A B} (ab : B = A + DWidth.tick s.ax b (copies n)⁻¹)
      {U : S.Cut} (hu : U.Here s) :
    Stamp.push (row A B) (U.val ((s.hatch b).w A)) ≤ U.val ((s.hatch b).w B)
  lane {A B} (ab : B = A + DWidth.tick s.ax b (copies n)⁻¹)
      {U : S.Cut} (hu : U.Here s) {i} (k : U ≤ S.piece {i})
      (h : S.Room s b n A B i) :
    copies n * (s.hatch b).length U.val A ≤ (s.hatch b).length U.val B
  split {A B} (ab : B = A + DWidth.tick s.ax b (copies n)⁻¹)
      (inj : Function.Injective (row A B))
      (flat : ∃ T R, A = DWidth.block T R)
      {U : S.Cut} (hu : U.Here s) :
    Stamp.pull (row A B) (U.val ((s.hatch b).w B)) = U.val ((s.hatch b).w A)
  push (e : s.Annex b) {U : S.Cut} (hu : U.Here s) :
    ∃ V : S.Cut, V.Here e.t ∧
      ∀ {A B}, B = A + DWidth.tick s.ax b (copies n)⁻¹ →
        V.val ((s.hatch b).w B) = Stamp.push (row A B) (U.val ((s.hatch b).w A))
  pull (e : s.Annex b) {U : S.Cut} (hu : U.Here s) :
    ∃ V : S.Cut, V.Here e.t ∧
      ∀ {A B}, B = A + DWidth.tick s.ax b (copies n)⁻¹ →
        V.val ((s.hatch b).w A) = Stamp.pull (row A B) (U.val ((s.hatch b).w B))

def Presses : Prop := ∀ (t : S.Lot) (i : Bool) (k : ℕ), 0 < k → Nonempty (S.Press t i k)

end OAI.NumberTheory.BSD.C05.Setting
