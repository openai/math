module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Cell
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Cauchy
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Realize
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Absorb
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.BC
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutPush
import Mathlib.RingTheory.AdicCompletion.Completeness
import ValuedFieldTheory.Valuation.DiscreteValuationField.AdicPower

/-!
# Deep levels from rational grids
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

variable {S : Scheme.{0}} {G : AGp S}

section

variable {R D : Type} [CommRing R] [CommRing D] {s : S.pt R} {t : S.pt D}

lemma tan_injective (f : R →+* D) (hf : Function.Injective f) (h : s.map f = t) :
    Function.Injective (G.tanMap f h) := by
  intro x y e
  replace e := congrArg AGp.Tan.pt e
  simp only [AGp.pt_tanMap] at e
  exact AGp.Tan.ext (agp_injective (by
    intro a b h
    rw [TrivSqZeroExt.ext_iff] at h
    exact TrivSqZeroExt.ext (hf h.1) (hf h.2)) _ _ e)

variable [Smooth G.alg.π]

lemma tan_cut_surj (w : R) : Function.Surjective (G.tanMap (s := s) (cut w) rfl) :=
  (G.isBC_tanMap _ _).surjective (cut_surj w)

lemma tan_cut_eq_zero (w : R) (v : G.Tan s) :
    G.tanMap (cut w) rfl v = 0 ↔ ∃ v', v = w • v' := by
  rw [(G.isBC_tanMap _ _).eq_zero_iff_of_surjective (cut_surj w),
      cut, Ideal.mk_ker]
  rw [ideal,Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]
  exact exists_congr fun _ => eq_comm

end

variable {k : Type} [Field k]

lemma u_adic : IsAdicComplete (ideal (u k)) (O k) := by infer_instance

lemma u_pow_adic {n : ℕ} (hn : 0 < n) :
    IsAdicComplete (ideal (u k ^ n)) (O k) := by
  rw [ideal, ← Ideal.span_singleton_pow]
  exact ValuationTheory.DiscreteValuationField.isAdicComplete_pow_of_isAdicComplete _ hn

lemma u_reg (k : Type) [Field k] : u k ≠ 0 := PowerSeries.X_ne_zero

lemma u_small (k : Type) [Field k] : ¬ IsUnit (u k) := by
  simp [u, PowerSeries.isUnit_iff_constantCoeff]

lemma pow_small (k : Type) [Field k] {n : ℕ} (hn : 0 < n) :
    ¬ IsUnit (u k ^ n) :=
  fun h => u_small k (isUnit_of_dvd_unit (dvd_pow_self _ hn.ne') h)

lemma invU_inj : Function.Injective (invU k) := by
  exact IsFractionRing.injective _ _

namespace Grid

variable {I : Type} (g : Grid G I k)

lemma coord_inj : Function.Injective g.coord :=
  g.e.injective.comp (tan_injective (invU k) invU_inj rfl)

lemma at_iff (j : ℕ) (t : G.Tan g.s) (v : I → O k) :
    g.At j t v ↔ g.coord t = extend I (invU k) (u k ^ j • v) :=
  funext_iff.symm

lemma eventually_gap [Smooth G.alg.π] [Finite I] : ∀ᶠ c in atTop, g.Gap c := by
  let r := extend I (invU k)
  have bc : IsBC (invU k) g.coord :=
    (IsBC.of_linearEquiv _).comp (G.isBC_tanMap (invU k) (s := g.s) rfl)
  have : Module.FinitePresentation (O k) (G.Tan g.s) := Module.finitePresentation_of_projective ..
  filter_upwards [absorb (u k) g.coord r bc, absorb (u k) r g.coord (bc_extend ..)]
    with c h h'
  refine ⟨fun v => ?_,fun t => ?_⟩
  · simpa only [at_iff] using h v
  · obtain ⟨v,hv⟩ := h' t
    exact ⟨v, by rw [at_iff, pow_zero,one_smul]; exact hv.symm⟩

variable {g} {c j : ℕ} {v : I → O k} {t : G.Tan g.s}

lemma At.smul (h : g.At j t v) (a : O k) : g.At j (a • t) (a • v) := by
  rw [at_iff] at *
  rw [map_smulₛₗ, h, smul_comm _ a]
  simp only [map_smulₛₗ]

lemma At.unique (h : g.At j t v) {t'} (h' : g.At j t' v) : t = t' := by
  apply g.coord_inj
  rw [at_iff] at h h'; rw [h,h']

lemma At.raise (h : g.At j t v) (n : ℕ) :
    g.At (n+j) (u k ^ n • t) v := by
  rw [at_iff, pow_add, mul_smul]
  rw [map_smulₛₗ, (g.at_iff ..).mp h]
  simp only [map_smulₛₗ]

lemma at_add_iff (n : ℕ) :
    g.At (j+n) t v ↔ g.At j t (u k ^ n • v) := by
  rw [at_iff, at_iff, pow_add, mul_smul]

lemma At.lower (h : g.At j t v) {m : ℕ} (hm : m ≤ j) :
    ∃ v, g.At m t v := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨_, (at_add_iff n).mp h⟩

lemma At.unique_vec (h : g.At j t v) {v'} (h' : g.At j t v') : v = v' :=
  funext fun i => mul_left_cancel₀ (pow_ne_zero _ (u_reg k)) (invU_inj ((h i).symm.trans (h' i)))

def lattice (g : Grid G I k) (j : ℕ) : Submodule (O k) (G.Tan g.s) where
  carrier := {t | ∃ v, g.At j t v}
  zero_mem' := ⟨_, .zero⟩
  smul_mem' := by rintro a _ ⟨_,h⟩; exact ⟨_, h.smul a⟩
  add_mem' := by
    rintro _ _ ⟨v,h⟩ ⟨v',h'⟩
    exact ⟨v+v', by simpa using h.sub (At.zero.sub h')⟩

lemma mem_lattice : t ∈ g.lattice j ↔ ∃ v, g.At j t v := Iff.rfl

lemma lattice_dec (g : Grid G I k) : Antitone g.lattice :=
  fun _ _ h _ ⟨_,h'⟩ => h'.lower h

lemma Gap.lattice_mem (gap : g.Gap c) {n : ℕ} (h : j+c ≤ n) (t : G.Tan g.s) :
    u k ^ n • t ∈ g.lattice j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_add,mul_smul,mul_smul]
  obtain ⟨_,h⟩ := gap.down (u k ^ m • t)
  exact ⟨_,h.raise j⟩

lemma Gap.lattice_cancel (gap : g.Gap c) {n : ℕ} (h : c ≤ j) :
    t ∈ g.lattice (n+j) ↔ ∃ t' ∈ g.lattice j, t = u k ^ n • t' := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨_,h⟩ := gap.up (u k ^ m • v)
    replace h := (at_add_iff m).mpr h
    exact ⟨_,⟨_,h⟩,hv.unique (h.raise n)⟩
  · rintro ⟨_,⟨_,h⟩,rfl⟩
    exact ⟨_, h.raise n⟩

lemma At.cancel {n : ℕ} (h : g.At (n+j) (u k ^ n • t) v) : g.At j t v := by
  rw [at_iff, pow_add, mul_smul,map_smulₛₗ,map_smulₛₗ] at h
  rw [at_iff]
  exact smul_right_injective _ (by
    exact (map_ne_zero_iff _ invU_inj).mpr (pow_ne_zero _ (u_reg k))) h

lemma smul_mem_lattice {n : ℕ} :
    u k ^ n • t ∈ g.lattice (n+j) ↔ t ∈ g.lattice j :=
  ⟨fun ⟨_,h⟩ => ⟨_, h.cancel⟩, fun ⟨_,h⟩ => ⟨_,h.raise n⟩⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth.Grid
