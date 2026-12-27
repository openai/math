module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Enamel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Caliber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Chart

/-!
The cyclotomic parameter, Weil group and inertia tower.
Here we package them as an `Enamel` as in the specification.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece

open BSDSpec.Timepiece
open Common Common.Hodge WeilGroup

variable {p : Nat.Primes}

open scoped LocalNorm
open IsLocalRing

private lemma degree_at (g : Gp p) (k : ℤ) (x : LocalInt (PadicAlgCl p)) :
    ‖g x ^ ((p : ℕ)^(-k).toNat) - x.val ^ ((p : ℕ)^k.toNat)‖ < 1 ↔
      g • residue _ x = (frobeniusEquiv (k0 p) p ^ k) (residue _ x) := by
  change ‖((g • x)^((p : ℕ)^(-k).toNat)) - (x^((p : ℕ)^k.toNat))‖ < 1 ↔ _
  rw [← LocalInt.residue_eq, map_pow, map_pow]
  change (g • residue _ x) ^ _ = _ ↔ _
  have hh (a : k0 p) (n : ℕ) : a ^ ((p : ℕ)^n) = (frobeniusEquiv _ p ^ (n:ℤ)) a := by
    rw [zpow_natCast, ← iterateFrobeniusEquiv_eq_pow]; rfl
  rw [hh, hh, show (k.toNat : ℤ) = (-k).toNat + k by omega, zpow_add, RingAut.mul_apply]
  exact (frobeniusEquiv (k0 p) p ^ ((-k).toNat : ℤ)).injective.eq_iff

private lemma degree_iff (g : Gp p) (k : ℤ) :
    Degree g k ↔ g / localFrob ℚ_[p] ^ k ∈ localInertia ℚ_[p] := by
  have he (x : k0 p) : localFrob ℚ_[p] ^ k • x = (frobeniusEquiv _ p ^ k) x :=
    k0.smul_eq _ k (by rw [map_zpow, localDegreeMap_frob]) x
  rw [← ker_residueGal, MonoidHom.mem_ker, map_div, div_eq_one]
  constructor
  · intro h
    ext x
    obtain ⟨x, rfl⟩ := residue_surjective x
    exact ((degree_at g k x).mp (h _ x.2)).trans (he _).symm
  · intro h x hx
    let y : LocalInt (PadicAlgCl p) := ⟨x, hx⟩
    exact (degree_at g k y).mpr ((DFunLike.congr_fun h _).trans (he _))

instance instCompactSpaceJ : CompactSpace (Cyc.J p) :=
  isCompact_iff_compactSpace.mp (Cyc.compact_fix _)

namespace Hub

abbrev Level (p : Nat.Primes) := OpenSubgroup (Cyc.J p)

abbrev L (p : Nat.Primes) := Cyc.sep (Cyc.F p)

/-- Fraction-field layer. -/
def stage (H : Level p) : Subfield (Tilt p) where
  carrier := {x | x ∈ L p ∧ ∀ σ : Cyc.J p, σ ∈ H → gal σ.val • x = x}
  zero_mem' := ⟨zero_mem _, fun _ _ => smul_zero _⟩
  one_mem' := ⟨one_mem _, fun _ _ => smul_one _⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, fun _ h => by rw [smul_add, hx.2 _ h, hy.2 _ h]⟩
  neg_mem' hx := ⟨neg_mem hx.1, fun _ h => by rw [smul_neg, hx.2 _ h]⟩
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, fun _ h => by rw [smul_mul', hx.2 _ h, hy.2 _ h]⟩
  inv_mem' _ hx := ⟨(L p).inv_mem hx.1, fun _ h => by rw [smul_inv₀', hx.2 _ h]⟩

end Hub

/-- The arithmetic tower, realized for the model of the Tilt used e.g. in `P3.Cyc`. -/
abbrev enamel (p : Nat.Primes) : Enamel p where
  toCaliber := caliber p
  W := WeilGroup p
  gal := gal
  degree := degree
  embedding := Topology.IsEmbedding.subtypeVal (p := (· ∈ weilSubgroup p))
  range g k := by
    rw [degree_iff]
    constructor
    · exact fun h => ⟨WeilGroup.mk g k h, rfl, rfl⟩
    · rintro ⟨w, rfl, rfl⟩; exact w.congruent
  epsilon := (epsilon p).val
  primitive n := by
    change IsPrimitiveRoot (Tilt.coord _ _) _
    rw [epsilon_coord]
    exact (zeta_primitive p n).map_of_injective (algebraMap (PadicAlgCl p) (Cp p)).injective
  F := Cyc.F p
  base := Cyc.F_eq p
  L := Hub.L p
  sep _ := Iff.rfl
  J := Cyc.J p
  inertia g := by
    change g.deg = 0 ∧ gal g • Cyc.param p = Cyc.param p ↔ g.deg = 0 ∧ _
    rw [Cyc.param, smul_sub, smul_one, sub_left_inj, ← Subtype.coe_inj]
    rfl
  layer := Hub.stage
  mem _ _ := Iff.rfl

namespace Hub

abbrev pitch (H : Level p) : ℝ := (enamel p).h H

abbrev Order (H : Level p) (n : ℤ) (x : Tilt p) : Prop :=
  (enamel p).Order H n x

abbrev Lower (H : Level p) (σ : Cyc.J p) (b : ℕ) : Prop :=
  (enamel p).Lower H σ b

abbrev Step (H K : Level p) : Prop :=
  (enamel p).Step H K

end Hub

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece
