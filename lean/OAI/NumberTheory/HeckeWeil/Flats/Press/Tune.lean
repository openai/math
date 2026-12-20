module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Protocol

/-! Parameter ordering: fix stamp inflation rates before geometric strategy, strategy bounds
before M, and stamp precision and tax before dS. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Tune

/-- Low cut parameter for stamps. -/
@[oom_hint] def low (r : ℕ) := r ^ ⌜10000⌝

/-- High cut parameter for stamps. -/
@[oom_hint] def high (r : ℕ) := r ^ ⌜30000⌝

variable {rates : Market → ℕ} {k : ℕ} {D D' : Alphabet} {a b : Weight} {r : ℝ}
  {m : Move k D D'}

/-- Structural complexity of one move. -/
def size (s : Sound rates a b r m) : ℕ :=
  let g := m.shape
  max (max (max (Nat.card g.S.ty) (Nat.card g.A.ty)) (max (Nat.card g.R.ty) (Nat.card g.L.ty)))
    (max (max (Nat.card g.C.ty) (Nat.card g.T.ty)) (max (rates g.market)
      (max s.bound.choose (max (Nat.card D'.ty)
        (max (Nat.card m.stencil.H.ty) (peak fun i => (m.stencil.path i).length))))))

variable (s : Strategy rates)

/-- Extract a uniform bound. -/
def complexity : ℕ :=
  max (peak fun i => size (s.sound i))
    (max (max (Nat.card (s.D 0).ty) (s.last + 1))
      (max (max ⌈(s.weight 0).a⌉₊ ⌈(s.weight 0).b⌉₊) (max ⌜1000000⌝ (2 ^ s.k))))

/-- Stamps with tax in allowed bound. -/
def Fits (D D' : Alphabet) (rates : Market → ℕ) (r p : ℕ) (m : Move k D D') : Prop :=
  ∃ tax ≤ p, Stamp.Offers m.shape.market.listing (Demand k D) (rates m.shape.market)
    (low r) (high r) tax

/-- Parameters for an entire run. -/
structure Tuned (c : Scale) (τ : ℕ) : Prop where
  bounded : complexity s ≤ τ
  huge : τ ^ 8 ≤ c.M
  fits i : Fits _ _ rates c.r c.p (s.move i)

/-- Tuned strategy available at this scale. -/
def Armed (c : Scale) : Prop :=
  ∃ rates, ∃ s : Strategy rates, ∃ τ, Tuned s c τ

open Filter in
/-- Setting parameters in order under flat failure. -/
theorem armed [Technique] [Stamp.API] (k : ℕ) (fail : ¬ Euc.Flat (k + 1)) :
    Scale.Large k Armed := by
  let r := fun m : Market => (Stamp.API.stamps m.listing).choose
  obtain ⟨s⟩ := Technique.exists_strategy (by omega) fail r
  unfold Scale.Large
  filter_upwards [eventually_ge_atTop (complexity s ^ 8)] with M hM
  refine Eventually.of_forall fun _ => Eventually.of_forall fun R => ?_
  have h (i) : ∃ tax, Stamp.Offers (s.move i).shape.market.listing (Demand s.k (s.D i))
      (r (s.move i).shape.market) (low (2 ^ R)) (high (2 ^ R)) tax := by
    obtain ⟨B, _, q⟩ := (Stamp.API.stamps (s.move i).shape.market.listing).choose_spec.2
      (Demand s.k (s.D i)) (low (2 ^ R)) (high (2 ^ R)) (by oom) (by oom)
    exact ⟨B, q⟩
  choose B q using h
  filter_upwards [eventually_ge_atTop (peak B)] with d hd c _ e _ f g
  refine ⟨r, s, complexity s, le_rfl, e.symm ▸ hM, fun i => ⟨B i, ?_, ?_⟩⟩
  · exact (le_peak B i).trans (hd.trans (by rw [← g]; oom))
  · rw [c.r_eq, f]; exact q i

end OAI.NumberTheory.HeckeWeil.Flats.Press.Tune
