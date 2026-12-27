module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Vectors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Corner.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Manin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Semisimple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Place
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Spanning by eigenpackets

Pass to the characteristic-zero spectral space, at fixed level; it
has finite coordinates. The traces act centrally and commute. Take
joint generalized eigenspaces. On any cofinal supply of Frobenius
elements for which Hecke semisimplicity applies, the nilpotent part
vanishes, by comparison with analytic symbols and ES. Density upgrades
this to true eigenvectors. Morita transfer then gives continuous
Galois lifts realizing the eigenvalues.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace Start.PacketsImpl

open Auto Common B Filter Topology

variable {p q : Nat.Primes} (X : Start p)

theorem finite_v (W : Submodule (Cp p) X.V) (K : Level)
    (hK : ∀ x ∈ W, Fixed K x) :
    Module.Finite (Cp p) W := by
  let tests : Raw (Cp p) →ₗ[Cp p] (Fin K.count → Cp p) :=
    { Raw.tests K with map_smul' := fun _ _ => rfl }
  have fix (x : W) : Fixed K (Spectral.realize x.val) :=
    fun g hg => by rw [← Spectral.realize_translate, hK _ x.property g hg]
  exact Module.Finite.of_injective (tests ∘ₗ Spectral.realize ∘ₗ W.subtype)
    (fun x y h => Subtype.ext (Spectral.realize_injective (Raw.tests_ext (fix x) (fix y) h)))

/-! ## True eigenvectors -/

variable {X} {x : X.V}

/-- Reduction at a single operator, by integral topological nilpotence. -/
private theorem red (hx : x ≠ 0) {g : Gℚ} {c : Cp p}
    (h : X.vt g x = c • x) :
    Reduces c (X.r.tr g) := by
  let n := (X.r.tr g).val
  have scale : x.Scale (X.t g - n) (c - n) := by
    intro u
    rw [sub_smul, Nat.cast_smul_eq_nsmul, ← h, Spectral.sub_apply, vt_apply,
        Spectral.nat_smul_apply, ← nsmul_one]
    rfl
  exact scale.nil hx (X.t_nil g)

/-- Scalarity at a dense set gives the packet. -/
private theorem of_scalar (hx : x ≠ 0)
    (hs : ∀ᶠ q in cofinite, ∃ c : Cp p, X.vt (Frob q) x = c • x) :
    ∃ ρ, X.Lift ρ ∧ X.Eigen ρ x := by
  obtain ⟨f, hf⟩ := Spectral.exists_coeff_ne hx
  have cont (f) : Continuous (fun g => Spectral.coeff f (X.vt g x)) :=
    Spectral.continuous_coeff x _ X.t
      (fun _ a => (X.t_lc a).eventually_eq _) (fun _ _ => rfl) f
  let tr (g : Gℚ) := Spectral.coeff f (X.vt g x) / Spectral.coeff f x
  have ct : Continuous tr := (cont f).div_const _
  have eigen (g : Gℚ) : X.vt g x = tr g • x := by
    apply Spectral.coeff_ext
    intro a
    rw [map_smul, smul_eq_mul]
    refine of_frob (isClosed_eq (cont a) (ct.mul continuous_const)) ?_ g
    filter_upwards [hs] with q h u
    obtain ⟨c, h⟩ := h
    simp only [Pi.mul_apply, tr]
    rw [vt_conj, h, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_div_cancel_right₀ _ hf]
  obtain ⟨ρ, hr, e⟩ := Corner.lift_orbit ct (fun g => red hx (eigen g)) hx (fun g i => by
    rw [algebraMap_smul, ← vt_eq, X.vt_gal, eigen, smul_comm])
  exact ⟨ρ, hr, fun g => by rw [e, eigen]⟩

/-! ## Nilpotents and the analytic realization -/

variable {W : Submodule (Cp p) X.V} {K : Level}
    (hK : ∀ x ∈ W, Fixed K x) (ht : ∀ g, ∀ x ∈ W, X.vt g x ∈ W)

/-- Restricted trace operator. -/
private def act (ht : ∀ g, ∀ x ∈ W, X.vt g x ∈ W) (g : Gℚ) : Module.End (Cp p) W where
  toFun x := ⟨_, ht g _ x.property⟩
  map_add' _ _ := Subtype.ext (map_add (X.vt g) ..)
  map_smul' _ _ := Subtype.ext (X.vt_smul ..)

/-- Bounded level agrees with analytic Hecke action away from that level. -/
private theorem agree (hK : ∀ x ∈ W, Fixed K x)
    (σ : Cp p →+* ℂ) (hq : q ≠ p) (hq' : K q = ⊤) (c : Cp p) (x : W) :
    Spectral.over σ (((act ht (Frob q) - c • 1) x).val) =
      hecke q (Spectral.over σ x.val) - σ c • Spectral.over σ x.val := by
  change Spectral.over σ (X.vt (Frob q) x.val - c • x.val) = _
  rw [X.vt_frob hq (hq' ▸ (hK _ x.property).here q), map_sub, Spectral.over_smul,
    Spectral.over_hecke]

include hK ht

private theorem split_apart (σ : Cp p →+* ℂ) (x : W) (N : ℕ) (hN : N ≠ 0) :
    ∃ᶠ r : Nat.Primes in cofinite, (r : ℕ) ≡ 1 [MOD N] ∧
      ∃ y : Raw ℂ, Central y ∧ Fixed K y ∧
        hecke r y - (r.val + 1) • y = Spectral.over σ x.val := by
  have := finite_v X W K hK
  refine ((X.packet.nonEis N hN).and_eventually
    (K.full.and (eventually_cofinite_ne p))).mono ?_
  rintro r ⟨⟨mod, ne⟩, hr, hp⟩
  rw [packet_apply, cast_eigen] at ne
  let c := ((r.val+1 : ℕ) : Cp p)
  have inj : Function.Injective (act ht (Frob r) - c • 1 : Module.End (Cp p) W) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    apply Subtype.ext
    by_contra bad
    have e : X.vt (Frob r) z.val = c • z.val :=
      sub_eq_zero.mp (congrArg Subtype.val hz)
    exact ne (by simpa using (red bad e).unique (Reduces.natCast _))
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective inj x
  refine ⟨mod, _, Spectral.over_central σ z.val,
    Spectral.over_fixed σ (hK _ z.property), ?_⟩
  rw [← hz, agree ht hK σ hp hr]
  rw [show σ c = _ from map_natCast _ _, Nat.cast_smul_eq_nsmul]

/-- A family of Frobenius trace operators with no nilpotent part. -/
private theorem simple :
    ∀ᶠ q in cofinite,
      ∀ c, ∀ x ∈ (act ht (Frob q)).maxGenEigenspace c,
      X.vt (Frob q) x.val = c • x.val := by
  let σ := (Geo.atPlace p).symm.toRingHom
  filter_upwards [Quasi.semisimple K, K.full, eventually_cofinite_ne p]
    with q semi hq hp c x hx
  let D : Module.End (Cp p) W := act ht (Frob q) - c • 1
  have step (z : W) (hz : D (D z) = 0) : D z = 0 := by
    apply Subtype.ext
    apply Spectral.over_injective σ
    have agree (z : W) : Spectral.over σ (D z).val =
        hecke q (Spectral.over σ z.val) - σ c • Spectral.over σ z.val :=
      agree ht hK σ hp hq c z
    rw [agree, Submodule.coe_zero, map_zero, sub_eq_zero]
    refine semi _ (Spectral.over_central σ z.val)
      (Spectral.over_fixed _ (hK _ z.property))
      (split_apart hK ht σ z) _ ?_
    rw [← sub_eq_zero, ← agree, ← agree, hz, Submodule.coe_zero, map_zero]
  suffices D x = 0 from sub_eq_zero.mp (congrArg Subtype.val this)
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace ..).mp hx
  change (D^n) x = 0 at hn
  clear hx
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hn
    rw [hn, map_zero]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply] at hn
    exact step x (ih (D x) hn)

/-- Simultaneous generalized eigenspaces account for all of W;
each nonzero vector in one of them comes from a true packet. -/
theorem span_packets :
    W ≤ Submodule.span (Cp p) {x ∈ W | x ≠ 0 ∧ ∃ ρ, X.Lift ρ ∧ X.Eigen ρ x} := by
  have := finite_v X W K hK
  have comm (g h) : Commute (act ht g) (act ht h) :=
    LinearMap.ext fun x =>
      Subtype.ext (DFunLike.congr_fun (X.vt_comm g h).eq x.val)
  let R := Submodule.span (Cp p) {x ∈ W | x ≠ 0 ∧ ∃ ρ, X.Lift ρ ∧ X.Eigen ρ x}
  suffices ⊤ ≤ R.comap W.subtype from fun _ h => @this ⟨_, h⟩ trivial
  rw [← Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (act ht) (fun _ _ _ => comm _ _) (fun _ => Module.End.iSup_maxGenEigenspace_eq_top _)]
  refine iSup_le (fun μ x hx => ?_)
  change x.val ∈ R
  by_cases h : x.val = 0
  · rw [h]; exact R.zero_mem
  exact Submodule.subset_span ⟨x.property, h, of_scalar h
    ((simple hK ht).mono fun q hs =>
      ⟨_, hs _ x ((Submodule.mem_iInf _).mp hx (Frob q))⟩)⟩

end Start.PacketsImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
