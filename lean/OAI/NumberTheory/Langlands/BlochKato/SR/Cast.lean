module

public import OAI.NumberTheory.Langlands.BlochKato.Movie
public import OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum
public import OAI.NumberTheory.Langlands.BlochKato.BlowUp

/-!
# Fixed spectrum in SR

Paper 9 SR uses one marker coordinate system and one small label space
across the games giving the upper bound. We always use the *same*
spectrum in both orientations (primary and mirror). The pigment in
`Spectrum` is the hue from the reel, not the mask (which is trivial).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} (B : Movie K n m)

/-- Block indices. -/
abbrev Entries (n : ℕ) := Fin n × Fin n

/-- Movie requirements for working in SR. -/
structure Cast : Prop extends Movie.Sound B where
  weight : B.τ.w = 1
  mask : B.C.mask.d = 1
  pivot : B.Y.Pivot B.τ

namespace Cast

open scoped Matrix

variable {B} (s : Cast B)
include s

theorem tiny : Subsingleton B.C.mask.G :=
  (Nat.card_eq_one_iff_unique.mp (B.C.mask.card_G.trans s.mask)).1

theorem paint (l) : B.C.paint l = 1 := s.tiny.allEq _ _
theorem dye (k g) : B.C.dye k g = 1 := s.tiny.allEq _ _
theorem T_mul (a b) : B.τ.T (a * b) = B.τ.T a * B.τ.T b :=
  s.tint.T_mul (s.paint a) b
theorem V_mul (k a b) : B.τ.V k (a * b) = B.τ.V k a * B.τ.V k b :=
  s.tint.V_mul k (s.dye k a) b

theorem n_pos : 0 < n := s.tint.pos

theorem d_pos : 0 < B.d := lt_of_le_of_lt (Nat.zero_le _) s.tint.budget

omit s in
def widen (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Entries n) (Entries n) ℂ where
  toFun x := blowUp n xᴴ
  map_add' x y := by rw [Matrix.conjTranspose_add, blowUp_add]
  map_smul' r x := by simp only [Matrix.conjTranspose_smul, star_trivial, blowUp_smul]; rfl

/-- Fixed spectrum for SR. -/
@[instance_reducible] def music (s : Cast B) (S : Roll K) : Spectrum (Entries n) where
  G := B.C.base.G
  M := B.C.baseScore S
  valid := B.C.baseScore_valid S
  U l := blowUp n (B.τ.T l⁻¹)
  unitary l := by
    rw [← blowUp_conjTranspose, ← s.tint.T_inv, inv_inv, ← blowUp_mul, ← s.T_mul,
        mul_inv_cancel, s.tint.T_one, blowUp_one]
  reverse a b := by rw [mul_inv_rev, s.T_mul, blowUp_mul]
  continuous_U := by
    simp_rw [s.tint.T_inv]
    exact (widen n).continuous_of_finiteDimensional.comp s.tint.continuous
  Pigment := B.C.hue.G
  paint := B.C.shade.toMonoidHom
  color l := IsOpen.preimage B.C.shade.continuous (isOpen_discrete {B.C.shade l})

theorem atom {S : Roll K} {b : ℝ} (h : (B.C.baseScore S).AtomLaw B.τ.T b) :
    (s.music S).M.AtomLaw (s.music S).U b := by
  change (B.C.baseScore S).AtomLaw (fun l => blowUp n (B.τ.T l⁻¹)) b
  simp_rw [s.tint.T_inv]
  exact fun l => h (l.comp (widen n))

end Cast
end OAI.NumberTheory.Langlands.BlochKato.SR
