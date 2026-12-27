module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Dyadic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Compatible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Spectra

/-!
# Stack data from the Betti retract, stable under joint amplification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Common Abelian Module P6.Higher
open scoped Kronecker Topology

variable {K : Type} [Field K] [NumberField K] [Places K]
  {n : Type} [Fintype n] [DecidableEq n]

local notation "F" => standard K

def idle (ok : (F).V → Prop) : Set (Galois K) :=
  {g | ∃ v, ok v ∧ g ∈ (F).inertia v}

structure Stow (V : Stack (Galois K) n) (ok : (F).V → Prop) (P : Matrix n n ℤ)
    (r : Rotor n) where
  j : Galois K →* Galois ℚ
  cont : Continuous j
  openMap : IsOpenMap j
  route : Mark.Route j
  cyc (g) : cyclo ℚ little.ℓ (j g) = cyclo K little.ℓ g
  skew : Pᵀ = -P
  fan : Fan F V ok (P.castInt ℂ)
  shell : Shell j (idle ok) V
  cloak : Cloak j 1 (V little) r

end BSDSpec.Trace.Sato

/-! ## Taking on board a finite regular representation -/

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Common Abelian Module Function
open scoped Kronecker Topology

variable {G D : Type} [Group G] [Group D] [Fintype D] [DecidableEq D]

section

variable (π : G →* D) (R : Type) [CommSemiring R]

theorem val_yaws (g) :
    (yaws R π g).val = ((MulAction.toPermHom D D (π g))⁻¹).permMatrix R := rfl

theorem yaws_ortho (g) : (yaws R π g).valᵀ * (yaws R π g).val = 1 := by
  rw [val_yaws, transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem le_ker_yaws : π.ker ≤ (yaws R π).ker := by
  intro g hg
  apply Units.ext
  rw [val_yaws, MonoidHom.mem_ker.mp hg, map_one, inv_one, permMatrix_one, Units.val_one]

variable [TopologicalSpace G] (ho : IsOpen (π.ker : Set G))

include ho in
theorem near_yaws : ∀ᶠ g in 𝓝 1, yaws R π g = 1 :=
  mem_of_superset (ho.mem_nhds π.ker.one_mem) (le_ker_yaws π R)

def shell_yaws (ho : IsOpen (π.ker : Set G)) {j : G →* Galois ℚ}
    {s : Set G} (hs : s ⊆ (π.ker : Set G)) : Shell j s (fun _ => yaws ℂ π) where
  B _ := 1
  bare := Bare.one
  J := yaws ℤ π
  near := near_yaws π ℤ ho
  still _ h := le_ker_yaws π ℤ (hs h)
  factor c g := by
    rw [MonoidHom.one_apply, Units.val_one, mul_one, val_yaws, val_yaws]
    ext
    simp [apply_ite (Int.cast (R := ℂ))]

end

variable {K : Type} [Field K] [NumberField K] [Places K]
  {n : Type} [Fintype n] [DecidableEq n]
  {V : Stack (Galois K) n} {ok : (standard K).V → Prop}
  (π : Galois K →* D)

local notation "F" => standard K

def away (ok : (F).V → Prop) : (F).V → Prop :=
  fun v => ok v ∧ (F).inertia v ≤ π.ker

theorem Fan.joint {P : Matrix n n ℂ} (h : Fan F V ok P)
    (ho : IsOpen (π.ker : Set (Galois K))) :
    Fan F (fun c => yoke (V c) π) (away π ok) (P ⊗ₖ 1) where
  toGlows := by
    have co : ∀ᶠ v in Filter.cofinite, away π ok v :=
      h.cofinite.and (FPlace.eventually_inertia_le ho)
    have hy : Glows F (fun _ => yaws ℂ π) (away π ok) 0 :=
      .finite _ (Subgroup.isOpen_of_mem_nhds _ (near_yaws π ℂ ho))
        (fun _ => by rw [val_yaws, trace_permutation]; simp) co
        (fun _ hv => hv.2.trans (le_ker_yaws π ℂ))
    exact (h.toGlows.narrow co (fun _ hv => hv.1)).product hy
  det_ne := by
    rw [det_kronecker, det_one, one_pow, mul_one]
    exact pow_ne_zero _ h.det_ne
  scale c g := by
    let x := (V c g).val
    let y := (yaws ℂ π g).val
    change (xᵀ ⊗ₖ yᵀ) * _ * (x ⊗ₖ y) = _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, yaws_ortho, h.scale, smul_kronecker]

def Stow.joint {P : Matrix n n ℤ} {r : Rotor n} (s : Stow V ok P r)
    (ho : IsOpen (π.ker : Set (Galois K))) :
    Stow (fun c => yoke (V c) π) (away π ok) (P ⊗ₖ 1) (fun z => r z ⊗ₖ 1) where
  j := s.j
  cont := s.cont
  openMap := s.openMap
  route := s.route
  cyc := s.cyc
  skew := by
    change Pᵀ ⊗ₖ (1 : Matrix D D ℤ)ᵀ = _
    rw [s.skew, transpose_one]
    exact Matrix.ext fun _ _ => neg_mul _ _
  fan := by rw [castInt_kronecker, castInt_one]; exact s.fan.joint π ho
  shell :=
    let a : Shell s.j (idle (away π ok)) V :=
      {s.shell with still := fun g ⟨v, hv, h⟩ => s.shell.still g ⟨v, hv.1, h⟩}
    a.product (shell_yaws π ho (fun _ ⟨_, hv, h⟩ => hv.2 h))
  cloak := s.cloak.tensor (.flat (near_yaws π ℂ ho))

end BSDSpec.Trace.Sato

end OAI.NumberTheory.BirchSwinnertonDyer
