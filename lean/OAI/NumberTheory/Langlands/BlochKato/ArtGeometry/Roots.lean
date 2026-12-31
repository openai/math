module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Setting
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Chern
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Real
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Realization
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.MuSteps
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Scalar

/-!
# Roots normalization

Fix compatible systems ζ of primitive roots of unity at each prime to give
the identifications for Tate twist. We let a class-operating term of codimension
a act via the corresponding geometric kernel in twist a (transported to the
untwisted cohomology by ζ-coordinates). Under ζ change, the operation
transforms by the expected diagonal conjugation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false


/-- Choices of basis for Tate twists. -/
structure Roots (K : Type) [Field K] (ℓ : ℕ) where
  root : ℕ → K
  primitive (n : ℕ) : IsPrimitiveRoot (root n) (ℓ^(n+1))
  compat (n : ℕ) : root (n+1) ^ ℓ = root n

def Roots.wheel {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] (r : Roots K ℓ) :
    Mu.Wheel (spec K) ℓ :=
  Mu.Wheel.ofRoots r.root r.primitive r.compat

/-- Arbitrary choices for all ℓ. -/
abbrev Normalization (F : Type) [Field F] :=
  ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], Roots (AlgClosure F) ℓ

variable {F : Type} [Field F]

theorem normalization [CharZero F] : Nonempty (Normalization F) := by
  have h (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (Roots (AlgClosure F) ℓ) := by
    obtain ⟨r,p,c⟩ := Mu.compatible_primitive (K := AlgClosure F)
      (show (ℓ : AlgClosure F) ≠ 0 by exact_mod_cast NeZero.ne ℓ)
    exact ⟨⟨r,p,c⟩⟩
  exact ⟨fun ℓ _ => (h ℓ).some⟩


attribute [local instance] etaleCohomology

variable [Concrete]

abbrev theory {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] (w : Mu.Wheel (spec K) ℓ) :=
  RAdic.theory (RAdic.chern w)

variable [FiniteDimensionality] [NumberField F]

def Roots.setting {ℓ : ℕ} [Fact ℓ.Prime] (r : Roots (AlgClosure F) ℓ) :
    Setting F ℓ where
  T := theory r.wheel
  iso x i := x.var.actual ℓ i (AlgClosure F)
  gal x g := RAdic.pull etale ℓ (x.var.galMap g)
  intertwine x g i := x.var.actual_gal ℓ i _ g

def Normalization.setup (ζ : Normalization F) : Setup F :=
  fun ℓ => (ζ ℓ).setting

abbrev Normalization.rule (ζ : Normalization F) : Rule F :=
  ζ.setup.rule

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Roots

open ArithmeticGeometry.Langlands

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]
variable (r s : Roots K ℓ)

def Ratio (a : ℤ_[ℓ]) : Prop :=
  ∀ n : ℕ, s.root n = r.root n ^ (a.toZModPow (n+1)).val

def map {L : Type} [Field L] (φ : K →+* L) : Roots L ℓ where
  root n := φ (r.root n)
  primitive n := (r.primitive n).map_of_injective φ.injective
  compat n := by rw [← map_pow,r.compat]

lemma pull {L : Type} [Field L] (φ : K →+* L) :
    r.wheel.pull (sp φ) = (r.map φ).wheel := by
  apply Mu.Wheel.ext
  funext n
  exact Mu.Basis.pull_ofRoot _ (r.primitive n) _

lemma coord_iff (p : etale.Pt (spec K)) (n : ℕ) (a : ZMod (ℓ^(n+1))) :
    (r.wheel.b n).coord p ((s.wheel.b n).pt p) = a ↔ s.root n = r.root n ^ a.val := by
  rw [← (r.wheel.b n).scale_bijective p |>.1.eq_iff, Mu.Basis.scale_coord,
    Mu.Basis.scale_val, ← (Mu.read_injective _ _).eq_iff, map_nsmul,
    ← Additive.toMul.injective.eq_iff, ← Units.val_inj]
  change ringOfSpec p.x _ = ringOfSpec p.x _ ^ _ ↔ _
  rw [← map_pow]
  exact (ringOfSpec p.x).injective.eq_iff

variable {r s} in
lemma Ratio.change {a : ℤ_[ℓ]} (h : r.Ratio s a) : r.wheel.Change s.wheel a :=
  fun n _ => (coord_iff ..).mpr (h n)

lemma exists_ratio [IsAlgClosed K] : ∃ a, r.Ratio s a := by
  let p : etale.Pt (spec K) := ⟨GeoFld.of K,𝟙 _⟩
  let c : (Tower.scalar ℓ).lim :=
    { val := fun n => .up ((r.wheel.b n).coord p ((s.wheel.b n).pt p))
      compat := fun n => ULift.ext _ _ (by
        change ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n+1))) (ZMod (ℓ^(n+1))) ((r.wheel.b _).coord p _) =
          (r.wheel.b _).coord p ((s.wheel.b _).pt p)
        rw [← Mu.Basis.coord_down,← r.wheel.compat n,← s.wheel.compat n]
        rfl) }
  obtain ⟨a,ea⟩ := (Tower.scalar_bijective ℓ).2 c
  refine ⟨a, fun n => (coord_iff r s p n _).mp ?_⟩
  have h := congrArg (·.val n) ea
  rw [Tower.scalar_val] at h
  exact (congrArg ULift.down h).symm

variable {r s} in
lemma Ratio.unit [IsAlgClosed K] {a} (h : r.Ratio s a) : IsUnit a := by
  obtain ⟨b,t⟩ := s.exists_ratio r
  refine isUnit_iff_exists_inv.mpr ⟨b,?_⟩
  let p : etale.Pt (spec K) := ⟨GeoFld.of K,𝟙 _⟩
  refine (Tower.scalar_bijective ℓ).1 (Tower.lim.ext' fun n => ?_)
  rw [Tower.scalar_val,Tower.scalar_val,map_mul,← h.change n p,← t.change n p,
    ← Mu.Basis.change,Mu.Basis.coord_pt,map_one]

lemma gal_change [CharZero K] (v : Roots (AlgClosure K) ℓ) (g : AbsGal K) :
    v.wheel.Change (v.wheel.pull (sp g.toAlgHom.toRingHom)) (cyclo K ℓ g).val := by
  rw [pull]
  exact Ratio.change fun n => cyclo_spec ℓ g _ (v.primitive n).pow_eq_one

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Roots
