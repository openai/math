module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Branch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Axle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic

/-!
# Galois characters for brands

We compose cyclotomic characters, always using the arithmetic
convention here; change sign/dual when passing to geometric
formulations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand

open Common
open scoped PowerSeries.WithPiTopology

variable (p q : Nat.Primes) (m : Finset Nat.Primes)

def tip : GalAbs ℚ →* Disc p q :=
  (discLog p q).comp (cycMod ℚ q.val)

lemma tip_apply (g) : tip p q g = discLog p q (cycMod ℚ q.val g) := rfl

def tips : GalAbs ℚ →* Blades p m :=
  MonoidHom.pi (fun r => tip p r.val)

lemma tips_apply (g) (r) : tips p m g r = tip p r.val g := rfl

@[simp] lemma proj_tips {n} (h : n ⊆ m) (g) :
    proj p h (tips p m g) = tips p n g := rfl

lemma continuous_tip : Continuous (tip p q) := by
  have : Continuous (cycMod ℚ q.val) := by
    apply continuous_of_continuousAt_one
    rw [ContinuousAt,map_one]
    exact tendsto_nhds_of_eventually_eq
      ((cycMod_open_ker ℚ q.val).mem_nhds (Subgroup.one_mem _))
  exact (continuous_of_discreteTopology (f:=discLog p q)).comp this

lemma continuous_tips : Continuous (tips p m) :=
  continuous_pi (fun r => continuous_tip p r.val)

variable {p}

def gal (τ : Branch p) : GalAbs ℚ →* (Λ p)ˣ :=
  (char τ).comp (cyc ℚ p)

lemma gal_apply (τ : Branch p) (g) : gal τ g = char τ (cyc ℚ p g) := rfl

lemma continuous_gal (τ : Branch p) : Continuous (gal τ) :=
  (continuous_char τ).comp (cyc_continuous ℚ p)

lemma weight_gal (p : Nat.Primes) (k : ℤ) (g) :
    weight p k (gal (k : Branch p) g).val = (cyc ℚ p g ^ k).val :=
  weight_char p k _

section
variable (τ : Branch p) (s : Finset Nat.Primes)

def galAux : GalAbs ℚ →* (A p s)ˣ :=
  ((Units.map (scalar p s).toMonoidHom).comp (gal τ)) *
    ((blade p s).comp (tips p s))

lemma val_galAux (g) :
    (galAux τ s g).val = scalar p s (gal τ g).val * (blade p s (tips p s g)).val := rfl

@[simp] lemma trim_galAux (g) :
    trim p s (galAux τ s g).val = (gal τ g).val := by
  simp [val_galAux]

@[simp] lemma aug_galAux {n} (h : n ⊆ s) (g) :
    aug p h (galAux τ s g).val = (galAux τ n g).val := by
  simp [val_galAux]

lemma galAux_empty (g) : (galAux τ ∅ g).val = scalar p ∅ (gal τ g).val :=
  trim_empty_injective p (by simp)

end

variable (p)

instance : TopologicalSpace (A p m) := moduleTopology (Λ p) _

instance : IsModuleTopology (Λ p) (A p m) := ⟨rfl⟩

instance : IsTopologicalRing (A p m) :=
  IsModuleTopology.isTopologicalRing (Λ p) _

lemma continuous_scalar : Continuous (scalar p m) :=
  continuous_algebraMap _ _

variable {p}

lemma continuous_galAux (τ : Branch p) (s : Finset Nat.Primes) :
    Continuous (galAux τ s) := by
  have f : Continuous (Units.map (scalar p s).toMonoidHom) :=
    Units.continuous_map (continuous_scalar p s)
  have g : Continuous (blade p s) := continuous_of_discreteTopology
  exact (f.comp (continuous_gal τ)).mul (g.comp (continuous_tips p s))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand
