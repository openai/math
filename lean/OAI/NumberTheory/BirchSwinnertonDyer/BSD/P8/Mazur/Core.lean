module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Mazur.Mazur
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Launch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.CohomPlaces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Warp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QModZ.Fraction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Flat
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia

/-!
# A challenge for log lattices

The challenge takes a Coleman local condition and functional as arithmetic input and asks for the corresponding main conjecture.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur

open BSDSpec.Mazur BSDSpec.Kato
open Nat (Primes)
open Common P6 Comparator.Kato
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

/-! ### Choices -/

opaque warp (p : Primes) : Warp p := Classical.choice inferInstance
abbrev j (p : Primes) := (warp p).iso

def up (n : ℕ) (d : Deck p n) : A p := (Brand.surj_ρ p n d).choose

@[simp] lemma reduce_up (n : ℕ) (d : Deck p n) :
    reduce p n (up n d) = d := (Brand.surj_ρ p n d).choose_spec

def down {m n : ℕ} (h : m ≤ n) : Deck p n →* Deck p m :=
  ZMod.unitsMap (pow_dvd_pow p.val h)

abbrev drop (n : ℕ) : Deck p (n+1) →* Deck p n := down (Nat.le_succ n)

lemma down_reduce {m n : ℕ} (h : m ≤ n) (a : A p) :
    down h (reduce p n a) = reduce p m a :=
  Brand.cast_ρ p h a

def eta (p : Primes) : Branches p :=
  fun k => (Units.coeHom _).comp (Brand.char (k : Brand.Branch p))

opaque split (p : Primes) : Split p := Classical.choice (Split.nonempty p)
abbrev Ω (p : Primes) := (split p).Ω

scoped instance : Algebra (Λ p) (Ω p) :=
  (split p).stem.toAlgebra

def lab : A p →* Ω p :=
  (Units.coeHom _).comp (split p).ψ

def cut (k : ℕ) : Ω p →ₐ[Λ p] Λ p :=
  { ((split p).cut k).toRingHom with commutes' := (split p).cut_stem k }

def fold (k : ℕ) : Λ p →ₗ[Λ p] Ω p :=
  { ((split p).fold k).toAddMonoidHom with
    map_smul' := fun x y => by
      change (split p).fold k (x * y) = x • (split p).fold k y
      rw [Algebra.smul_def x, ← (split p).fold_mul]
      change (split p).fold k (x * y) =
        (split p).fold k ((split p).cut k ((split p).stem x) * y)
      rw [(split p).cut_stem] }

abbrev stem := (split p).stem

def mass (n : ℕ) (d : Deck p n) : Ω p →ₗ[Z p] Z p :=
  Finsupp.lapply d ∘ₗ (MonoidAlgebra.coeffLinearEquiv _).toLinearMap ∘ₗ
    ((split p).evalLabel n).toLinearMap

lemma mass_def (n : ℕ) (d : Deck p n) (x : Ω p) :
    mass n d x = ((split p).evalLabel n x).coeff d := rfl

/-! ### Local fields -/

scoped instance : IsGalois (K p) (Sky p) := by
  unfold Sky sky cyclKer
  infer_instance

lemma surj_cyc (p : Primes) : Function.Surjective (cyc (K p) p) :=
  fun a => (cyc_surjective_localInertia p a).imp fun _ => And.right

def spin (p : Primes) : A p →* Gal(Sky p/K p) :=
  (cyc (K p) p).liftOfSurjective (surj_cyc p)
    ⟨AlgEquiv.restrictNormalHom (Sky p), by
      intro g hg
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      exact (g.restrictNormal_commutes (Sky p) x).trans (x.property ⟨g, hg⟩)⟩

lemma spin_cyc (g : Galois (K p)) (x : Sky p) :
    (spin p (cyc (K p) p g) x : Closure p) = g x := by
  rw [spin, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]
  exact g.restrictNormal_commutes (Sky p) x

def zeta (p : Primes) (n : ℕ) : Sky p :=
  ⟨Hodge.zeta p n, by
    rw [← Hodge.zetaPow_one]
    rintro ⟨g, hg : cyc ℚ_[p] p _ = 1⟩
    change g _ = _
    rw [Hodge.apply_zetaPow, hg, Units.val_one, one_mul]⟩

lemma act_zeta (n : ℕ) (a : A p) :
    spin p a (zeta p n) = zeta p n ^ (reduce p n a).val.val := by
  obtain ⟨g, rfl⟩ := surj_cyc p a
  apply Subtype.ext
  rw [spin_cyc]
  have h := Hodge.apply_zetaPow p g n 1
  rw [Hodge.zetaPow_one, mul_one] at h
  exact h

def dial (p : Primes) : Dial p where
  ζ := zeta p
  seat n d := spin p (up n d)
  acts n d := by rw [act_zeta, reduce_up]

lemma dial_coe_ζ (p : Primes) (n : ℕ) :
    ((dial p).ζ n : Closure p) = Hodge.zeta p n := rfl

lemma dial_seat (n : ℕ) (d : Deck p n) :
    (dial p).seat n d = spin p (up n d) := rfl

open IntermediateField in
def level (p : Primes) (n : ℕ) : IntermediateField (K p) (Sky p) :=
  (K p)⟮(dial p).ζ n⟯

/-! ### Labels on Λ-modules -/

variable {X : Type} [AddCommGroup X] [Module (Λ p) X]

/-- Coefficient in the (twice-)projector. -/
def mint (k : ℕ) (d : Brand.Δ p) : Λ p :=
  PowerSeries.C
    ((if p.val = 2 then 1 else 2 * Ring.inverse (Brand.period p : Z p)) *
      ((Brand.teich p d)⁻¹).val ^ k)

def coin {R : Type} [AddCommMonoid R] [Module (Λ p) R] [Monoid R]
    (k : ℕ) (s : A p →* R) : R :=
  ∑ d, mint k d • s (Brand.teich p d)

def dualWinds (s : Winds p X) : Winds p (CharacterModule X) where
  toFun a := CharacterModule.dual (s a)
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [mul_comm a, map_mul]; rfl

def onΩ (p : Primes) : Winds p (Ω p) :=
  (Algebra.lsmul (Λ p) (Λ p) (Ω p)).toMonoidHom.comp lab

def onΛ (p : Primes) (k : ℕ) : Winds p (Λ p) :=
  (Algebra.lsmul (Λ p) (Λ p) (Λ p)).toMonoidHom.comp (eta p k)

/-! ### Challenge -/

/-- Sky modulo a log lattice. -/
structure Basin (p : Primes) where
  floor : Submodule (Z p) (Sky p)
  full (x : Sky p) : ∃ r : ℕ, p.val ^ r • x ∈ floor
  Xi : Type
  [add : AddCommGroup Xi]
  [modu : Module (Λ p) Xi]
  ask : Sky p →+ Xi
  surj : Function.Surjective ask
  ask_zero (x) : ask x = 0 ↔ x ∈ floor
  path : Winds p Xi
  fine : Fine path
  ask_spin (a x) : ask (spin p a x) = path a (ask x)
  read : CharacterModule Xi →+ Forms p
  read_val (ℓ x) : QModZ.ofPadic (read ℓ x) = ℓ (ask x)
  read_onto (f : Forms p) : (∀ x ∈ floor, Whole (f x)) → ∃ ℓ, read ℓ = f
  read_dual (a ℓ x) : read (dualWinds path a ℓ) x = read ℓ (spin p a x)

attribute [instance] Basin.add Basin.modu

abbrev Basin.Ch (t : Basin p) := CharacterModule t.Xi

/-- J divides through by t with finite remaining cokernel. -/
def Reaches (J : Ideal (Λ p)) (t : Λ p) : Prop :=
  ∃ i : J →ₗ[Λ p] Λ p, (∀ x : J, (x : Λ p) = t * i x) ∧ Finite (Λ p ⧸ i.range)

lemma reaches_one {J : Ideal (Λ p)} (fin : Finite (Λ p ⧸ J)) : Reaches J 1 :=
  ⟨J.subtype,fun _ => (one_mul _).symm,by rwa [Submodule.range_subtype]⟩

/-- Local condition and a functional on its dual; axiomatics for
combining a PT length calculation with a Coleman-type map. -/
structure Measure (t : Basin p) (k : ℕ) where
  U : Submodule (Λ p) t.Xi
  stable (a x) : x ∈ U → t.path a x ∈ U
  mark : t.Ch →ₗ[Λ p] Λ p
  winds (a ℓ) : mark (dualWinds t.path a ℓ) = eta p k a * mark ℓ
  seen (ℓ) : (∀ x ∈ U, ℓ x = 0) → mark ℓ = 0
  detects (ℓ) : mark ℓ = 0 → ∀ x ∈ U, ℓ (coin k t.path x) = 0
  factor : Λ p
  reaches : Reaches mark.range factor

variable {W : WeierstrassCurve ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]

def Identity (F : Frame W p placesQ ι) (t : Basin p) (k : ℕ) (b : Z p) (chip : t.Ch) : Prop :=
  ∀ n (χ : Chars p n) ev, Tests (j p) (eta p k) χ ev →
    ∀ y ∈ level p n,
      mom (dial p) (j p) (t.read chip) n χ y =
        scalar (j p) b * goal F (dial p) (j p) k n χ y

def Answers {E : WeierstrassCurve ℚ} (log : Log E p) (t : Basin p) (k : ℕ)
    (b : Z p) (chip : t.Ch) : Prop :=
  ∀ m : Measure t k, ∃ (d : Z p) (L : Λ p),
    d ≠ 0 ∧ (p.val ≠ 2 → d = 1) ∧
    PowerSeries.C b * (m.factor * L) = PowerSeries.C d * m.mark chip ∧
    Predict placesQ log (fun y => t.ask y ∈ m.U) k L

def Strong (W : WeierstrassCurve ℤ) (p : Primes) : Prop :=
  (p.val : ℤ) ∣ ap W p ∧ p.val ≠ 2

def CanPlay (F : Frame W p placesQ ι) (log : Log (W.baseChange ℚ) p)
    (t : Basin p) (k : ℕ) : Prop :=
  ∃ b chip, b ≠ 0 ∧ (Strong W p → b = 1) ∧ Identity F t k b chip ∧ Answers log t k b chip

open Filter in
def High (F : Frame W p placesQ ι) : Prop :=
  ∀ k, ∀ᶠ n in atTop, ∀ (y : Sky p) (c : K p), c ≠ 0 →
    y - c • (dial p).ζ (n+1) ∈ level p n →
    ∃ (χ : Chars p (n+1)) (ev : Λ p →+* ℂ),
      Tests (j p) (eta p k) χ ev ∧
      goal F (dial p) (j p) k (n+1) χ y ≠ 0

structure Challenge (F : Frame W p placesQ ι) (log : Log (W.baseChange ℚ) p)
    (t : Basin p) : Prop where
  floor_eq (y) : y ∈ t.floor ↔ ∃ x, log x = y
  high : High F
  play (k) : CanPlay F log t k

def pile (r s : K p) : Submodule (Z p) (Sky p) :=
  Submodule.span _ {y | ∃ n a, y = spin p a (raw (dial p) r s n)}

def Earns (r s : K p) (t : Basin p) : Prop :=
  pile r s ≤ t.floor ∧
    AddSubgroup.relIndex (pile r s).toAddSubgroup t.floor.toAddSubgroup ≠ 0

/-! ### Convenience -/

lemma ap_pos (W : WeierstrassCurve ℤ) (p : Primes) :
    0 < (p.val : ℤ) + 1 - ap W p := by
  let V := (W.baseChange (ZMod p)).toAffine
  have : Finite V.Point := Finite.of_equiv
    (Option {xy : ZMod p × ZMod p // V.Nonsingular xy.1 xy.2}) V.nonsingularPointEquiv.symm
  rw [ap, sub_sub_cancel]
  exact Int.natCast_pos.mpr (Nat.card_pos (α := V.Point))

lemma raw_base (t : Dial p) (r s : K p) :
    raw t r s 0 = algebraMap _ _ (p.val / (p.val - r - s)) := by
  rw [raw, rawPair]

lemma raw_step (t : Dial p) (r s : K p) (n : ℕ) :
    raw t r s (n+1) =
      t.ζ (n+1) + (r • raw t r s n + s • raw t r s (n-1)) / p.val := by
  unfold raw
  rw [rawPair]
  cases n <;> rw [rawPair]
  rw [Nat.add_sub_cancel]

lemma pile_le_iff (r s : K p) (U : Submodule (Z p) (Sky p)) :
    pile r s ≤ U ↔ ∀ n a, spin p a (raw (dial p) r s n) ∈ U := by
  rw [pile, Submodule.span_le]
  constructor
  · exact fun h n a => h ⟨n, a, rfl⟩
  · rintro h _ ⟨n, a, rfl⟩
    exact h n a

lemma whole_iff_norm (x : K p) : Whole x ↔ ‖x‖ ≤ 1 := by
  constructor
  · rintro ⟨z,rfl⟩
    exact z.property
  · exact fun h => ⟨⟨x, h⟩, rfl⟩

lemma ofPadic_zero (x : K p) : QModZ.ofPadic x = 0 ↔ Whole x := by
  rw [QModZ.ofPadic_eq_zero, whole_iff_norm]

lemma Basin.read_whole_iff (t : Basin p) (ℓ : t.Ch) (x) :
    Whole (t.read ℓ x) ↔ ℓ (t.ask x) = 0 := by
  rw [← ofPadic_zero, t.read_val]

lemma Basin.read_whole (t : Basin p) (ℓ : t.Ch) {x} (hx : x ∈ t.floor) :
    Whole (t.read ℓ x) := by
  rw [t.read_whole_iff, (t.ask_zero _).mpr hx, map_zero]

lemma dualWinds_apply (s : Winds p X) (a : A p) (ℓ : CharacterModule X) (x : X) :
    dualWinds s a ℓ x = ℓ (s a x) := rfl

lemma onΛ_apply (k : ℕ) (a : A p) (x : Λ p) :
    onΛ p k a x = eta p k a * x := rfl

lemma onΩ_apply (a : A p) (x : Ω p) :
    onΩ p a x = lab a * x := rfl

lemma cut_lab (k : ℕ) (a : A p) : cut k (lab a) = eta p k a :=
  (split p).cut_ψ k a

lemma cut_stem (k : ℕ) (x : Λ p) : cut k (stem x) = x :=
  (split p).cut_stem k x

scoped instance : IsScalarTower (Z p) (Λ p) (Ω p) :=
  .of_algebraMap_eq (fun x => (stem.commutes x).symm)

lemma smul_omega (x : Λ p) (y : Ω p) : x • y = stem x * y :=
  Algebra.smul_def x y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
