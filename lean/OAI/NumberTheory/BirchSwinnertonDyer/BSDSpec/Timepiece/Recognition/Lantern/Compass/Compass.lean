module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat.ZHatLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDegree

/-!
# Split compass

Split the (profinite) cyclotomic kernel at a geometric Frobenius.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern

open Filter Function

open BSD BSD.P3 BSD.P3.Timepiece BSD.Common.Hodge
open WeilGroup Cyc Hub

namespace Compass

variable {p : Nat.Primes}

/-- Cyclotomic kernel. -/
def G (p : Nat.Primes) : Subgroup (Gp p) := (Common.cyc ℚ_[p] p).ker

instance : CompactSpace (G p) :=
  isCompact_iff_compactSpace.mp (isClosed_eq
    (Common.cyc_continuous _ _) continuous_const |>.isCompact)

def ι : J p →ₜ* G p := ⟨
  galJ.toMonoidHom.codRestrict _ (fun σ => (mem_J.mp σ.property).2),
  galJ.continuous.subtype_mk _⟩

def d : G p →ₜ* Multiplicative ZHat :=
  (localDegreeMap ℚ_[p])⁻¹ |>.comp ⟨(G p).subtype, continuous_subtype_val⟩

def s (p : Nat.Primes) : G p := ⟨gal (anchor p), χ_anchor p⟩

lemma ι_injective : Injective (ι (p := p)) :=
  fun _ _ h => Subtype.ext (gal_injective (congrArg Subtype.val h))

lemma d_ι (σ : J p) : d (ι σ) = 1 := by
  change (localDegreeMap ℚ_[p] (gal σ.val))⁻¹ = _
  rw [degree_gal,(mem_J.mp σ.property).1, zpow_zero, inv_one]

lemma ker_d (g : G p) (h : d g = 1) : ∃ σ, ι σ = g := by
  change (localDegreeMap ℚ_[p] _)⁻¹ = _ at h
  let w : WeilGroup p := ofInertia ⟨g, localDegreeMap_eq_one_iff.mp (inv_eq_one.mp h)⟩
  exact ⟨⟨w, mem_J.mpr ⟨rfl,g.property⟩⟩, Subtype.ext rfl⟩

lemma d_lift (r) : d (ZHat.lift (s p) r) = r := by
  suffices d.comp (ZHat.lift (s p)) = .id _ from DFunLike.congr_fun this r
  apply ZHat.hom_ext
  change d (ZHat.lift (s p) _) = _
  rw [ZHat.lift_gen]
  change (localDegreeMap ℚ_[p] (gal (anchor p)))⁻¹ = ZHat.gen
  rw [degree_gal,deg_anchor,zpow_neg,zpow_one,inv_inv]

lemma bijective : Bijective fun x : J p × Multiplicative ZHat =>
    ι x.1 * ZHat.lift (s p) x.2 := by
  constructor
  · rintro ⟨σ,r⟩ ⟨τ,r'⟩ (h : ι σ * _ = ι τ * _)
    have e : r = r' := by simpa [d_ι,d_lift] using congrArg d h
    subst r'
    exact Prod.ext (ι_injective (mul_right_cancel h)) rfl
  · intro g
    obtain ⟨σ,h⟩ := ker_d (g / ZHat.lift (s p) (d g)) (by simp [d_lift])
    exact ⟨(σ,d g),show ι σ * _ = _ by rw [h,div_mul_cancel]⟩

def split : J p × Multiplicative ZHat ≃ₜ G p :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective)
    ((ι.continuous.comp continuous_fst).mul ((ZHat.lift _).continuous.comp continuous_snd))

def raw (x : J p × ℕ) : G p := split (x.1, ZHat.gen ^ x.2)

lemma dense_raw : DenseRange (raw (p := p)) :=
  split.surjective.denseRange.comp (denseRange_id.prodMap ZHat.denseRange_pow_gen)
    split.continuous

lemma val_raw (σ : J p) (n : ℕ) :
    (raw (σ,n)).val = gal (σ.val * anchor p ^ n) := by
  change (ι σ * ZHat.lift (s p) (ZHat.gen^n)).val = _
  rw [map_pow,ZHat.lift_gen,Subgroup.coe_mul,Subgroup.coe_pow,map_mul,map_pow]
  rfl

lemma raw_one : raw (1,0) = (1 : G p) := by
  apply Subtype.ext
  simp [val_raw]

lemma raw_mul (σ τ : J p) (m n : ℕ) :
    raw (σ,m) * raw (τ,n) = raw (σ * adj (anchor p ^ m) τ,m+n) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, val_raw,val_raw,val_raw, ← map_mul,
    Subgroup.coe_mul, adj_val,pow_add]
  congr 1
  group

end Compass

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern
