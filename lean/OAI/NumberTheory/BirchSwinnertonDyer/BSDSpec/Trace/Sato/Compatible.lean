module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Retracts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.CabinDefs

/-!
# Adding an extra action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Abelian
open scoped Kronecker Topology

variable {G : Type} [Group G] [TopologicalSpace G]
  {n : Type} [Fintype n] [DecidableEq n]
  {m : Type} [Fintype m] [DecidableEq m]

/-- Discrete extra action (finite-image for compact topological groups) on a
word-space retract, inert on `idle`. -/
structure Shell (j : G →* Galois ℚ) (idle : Set G) (V : Stack G n) where
  B : Stack G n
  bare : Bare j B
  J : G →* GL n ℤ
  near : ∀ᶠ g in 𝓝 1, J g = 1
  still (g : G) : g ∈ idle → J g = 1
  factor (c g) : (V c g).val = (J g).val.castInt ℂ * (B c g).val

variable {j : G →* Galois ℚ} {idle : Set G} {V : Stack G n}

namespace Shell

def ofBare (h : Bare j V) : Shell j idle V where
  B := V
  bare := h
  J := 1
  near := Eventually.of_forall fun _ => rfl
  still _ _ := rfl
  factor _ _ := by simp

variable (s : Shell j idle V)

def product {U : Stack G m} (t : Shell j idle U) :
    Shell j idle (fun c => kron (V c) (U c)) where
  B c := kron (s.B c) (t.B c)
  bare := s.bare.product t.bare
  J := kron s.J t.J
  near := by
    filter_upwards [s.near, t.near] with g hs ht
    exact Units.ext (by simp [val_kron, hs, ht])
  still g hg := Units.ext (by simp [val_kron, s.still g hg, t.still g hg])
  factor c g := by
    rw [val_kron, s.factor, t.factor, mul_kronecker_mul, val_kron, val_kron, castInt_kronecker]

def reindex (e : n ≃ m) : Shell j idle (fun c => relabel e (V c)) where
  B c := relabel e (s.B c)
  bare := s.bare.reindex _
  J := relabel e s.J
  near := s.near.mono fun _ hg => Units.ext (by simp [val_relabel, hg])
  still g hg := Units.ext (by simp [val_relabel, s.still g hg])
  factor c g := by
    rw [val_relabel, s.factor, val_relabel, val_relabel, reindex_apply,
      ← submatrix_mul_equiv _ _ _ e.symm]
    rfl

def power (d : ℕ) : Shell j idle (fun c => tpow d (V c)) := by
  induction d with
  | zero => simpa only [tpow_zero] using ofBare (idle := idle) (j := j) Bare.one
  | succ d ih =>
    simp only [tpow_succ]
    exact (s.product ih).reindex _

theorem core {g} (hg : s.J g = 1) (c) : V c g = s.B c g :=
  Units.ext (by simp [s.factor, hg])

theorem abroad (s : Shell j idle V) (hc : Continuous j) (ho : IsOpenMap j) : Abroad V := by
  intro t ht g
  have hb : SoftCentre s.B (t.castInt ℂ) := by
    filter_upwards [s.near, ht] with x hx hx'
    rwa [← s.core hx]
  obtain ⟨u, hu⟩ := s.bare.abroad hc ho hb g
  refine ⟨(s.J g).val * u * (s.J g)⁻¹.val, fun c => ?_⟩
  rw [s.factor, mul_assoc, hu]
  simp only [castInt_mul, ← mul_assoc]
  simp only [← castInt_mul, Units.inv_mul_cancel_right]

theorem commute (c g h) :
    Commute ((s.J g).val.castInt ℂ) (s.B c h).val := by
  let D := (GeneralLinearGroup.map (n := n) (Int.castRingHom ℂ)).comp s.J
  have fact (x) : V c x = D x * s.B c x := Units.ext (s.factor c x)
  have hh : D g * s.B c h = s.B c h * D g := by
    apply mul_right_cancel (b := s.B c g)
    simpa only [map_mul, fact g, fact h, mul_assoc, mul_right_inj] using (fact (h * g)).symm
  exact congrArg Units.val hh

end Shell

end BSDSpec.Trace.Sato

/-! ## Finiteness -/

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Abelian Common
open scoped Kronecker Topology

namespace Shell

section
variable {G : Type} [Group G] [TopologicalSpace G]
  {n : Type} [Fintype n] [DecidableEq n]

variable [IsTopologicalGroup G] [CompactSpace G]
  {j : G →* Galois ℚ} {idle : Set G} {V : Stack G n}
  (s : Shell j idle V)

theorem fin : Finite s.J.range := by
  change (Set.range s.J).Finite
  apply IsLocallyConstant.range_finite
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have tend : Tendsto (fun k => x⁻¹ * k) (𝓝 x) (𝓝 1) := by
    simpa [ContinuousAt] using (continuous_const_mul x⁻¹).continuousAt (x := x)
  filter_upwards [tend.eventually s.near] with y hy
  rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at hy

end
end Shell
end BSDSpec.Trace.Sato

end OAI.NumberTheory.BirchSwinnertonDyer
