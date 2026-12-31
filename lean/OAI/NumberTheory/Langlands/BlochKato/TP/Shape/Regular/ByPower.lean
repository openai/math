module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Sound
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.PowerPair

/-!
# Constructing soundness by power reflection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Shape.Regular

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable {X : Shape B S}

theorem power_in_level (h : X.Regular) {I : Band} (hi : I.Pos) {p : U} {t : S}
    {x : R} (hx : x ∈ X.level I p t) (n : ℕ) (hn : 0 < n) :
    x ^ n ∈ X.level (I.stretch n hn) (n • p) (n • t) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rwa [pow_one, Band.stretch_one, Nat.succ_eq_add_one, zero_add, one_smul, one_smul]
  | succ n hn ih =>
    rw [pow_succ, Band.stretch_add I _ _ hn one_pos, Band.stretch_one, succ_nsmul, succ_nsmul]
    exact h.mul (.inl (hi.stretch _ _)) (.inl hi) ih hx

variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [IsReduced R]

theorem calibrated_of_power (h : X.Regular) (hr : B.Radial E)
    (hk : ∀ {I : Band}, I.Pos → ∀ p t, E.Compact (X.level I p t : Set R))
    (hp : ∀ {I : Band}, I.Pos → ∀ p t n hn, ∀ x ∈ B.wire I p,
      x ^ n ∈ X.level (I.stretch n hn) (n • p) (n • t) → x ∈ X.level I p t)
    {I : Band} (hi : I.Pos) (p : U) (t : S) (n : ℕ) (hn : 0 < n) :
    E.size (X.level (I.stretch n hn) (n • p) (n • t)) = E.size (X.level I p t) :=
  hr.size_of_power hi hn (hk hi _ _) (hk (hi.stretch ..) _ _)
    (h.le_wire ..) (h.le_wire ..)
    (fun hx => ⟨hp hi p t n hn _ hx, fun hy => h.power_in_level hi hy n hn⟩)

theorem sound_of_power (h : X.Regular) (hr : B.Radial E)
    (hk : ∀ I p t, E.Compact (X.level I p t : Set R))
    (hp : ∀ {I : Band}, I.Pos → ∀ p t n hn, ∀ x ∈ B.wire I p,
      x ^ n ∈ X.level (I.stretch n hn) (n • p) (n • t) → x ∈ X.level I p t) :
    X.Sound E :=
  ⟨h,hk,h.calibrated_of_power hr (fun _ => hk _) hp⟩

end Shape.Regular
end OAI.NumberTheory.Langlands.BlochKato.TP
