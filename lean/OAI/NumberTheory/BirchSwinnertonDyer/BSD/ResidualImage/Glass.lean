module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Spectrum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Billow.Keys
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

/-!
# Sounding the torus inside the geometric hull
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage

open Module Function Polynomial
open scoped TensorProduct

open Common.Faltings.Billow

variable {n : ℕ}

structure Note (K : Type) [Field K] (l : Scale n) where
  t : Key n → K
  plays : l ⊆ scale t
  nz (i) : t i ≠ 0

namespace Note

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]
  {l : Scale n} (b : Basis (Fin n) K W) (q : Note K l)

def power (m : ℕ) : Note K l :=
  ⟨(· ^ m) ∘ q.t, (q.plays.trans (scale_map (powMonoidHom m) _)),
    fun i => pow_ne_zero _ (q.nz i)⟩

def diag : GLV K W :=
  b.equiv (b.unitsSMul fun i => Units.mk0 _ (q.nz (some i))) (.refl _)

lemma diag_apply (i) : q.diag b (b i) = q.t (some i) • b i := by
  rw [diag, b.equiv_apply, Basis.unitsSMul_apply]
  rfl

lemma diag_power (m : ℕ) : (q.power m).diag b = q.diag b ^ m := by
  apply LinearEquiv.toLinearMap_injective
  refine b.ext fun i => ?_
  rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, diag_apply]
  change q.t (some i) ^ m • _ = _
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, pow_succ, LinearEquiv.mul_apply, diag_apply, map_smul, ih]

def band (K : Type) [Field K] (l : Scale n) (d : ℕ) : Submodule K (Note K l → K) :=
  Submodule.span K {f | ∃ x : Bar n, x.card ≤ d ∧ f = fun r => play r.t x}

lemma in_band {d : ℕ} (hd : 1 ≤ d) (i) :
    (fun r => r.t i) ∈ band K l d :=
  Submodule.subset_span ⟨{i}, by simpa, by simp⟩

lemma diag_band {d : ℕ} {f : GLV K W → K} (hf : Low d f) :
    (fun r => f (r.diag b)) ∈ band K l d := by
  induction hf with
  | const c =>
    have h := (band K l 0).smul_mem c (show (1 : Note K l → K) ∈ band K l 0 from
      Submodule.subset_span ⟨0, by simp, by ext; simp⟩)
    convert h using 1
    ext
    simp
  | add _ _ ih jh => exact Submodule.add_mem _ ih jh
  | mul _ _ ih jh =>
    have h := Submodule.mul_mem_mul ih jh
    rw [band, band, Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, by simpa using add_le_add hx hy, by ext;simp⟩
  | mono _ h ih =>
    refine Submodule.span_mono ?_ ih
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx.trans h, rfl⟩
  | entry u v =>
    let h (i) (r : Note K l) := r.t (some i)
    let c (i) := b.repr v i * u (b i)
    suffices (fun r : Note K l => u (r.diag b v)) = ∑ i, c i • h i by
      rw [this]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (in_band le_rfl _)
    ext r
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum, map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul, diag_apply, Pi.smul_apply, smul_eq_mul, c, h]
    ring

lemma crest {d} (hs : Sharp l d q.t)
    {f : Note K l → K} (hf : f ∈ band K l d)
    (h : ∀ m, f (q.power m) = 0) (r : Note K l) : f r = 0 := by
  classical
  have wt (a : K) : ∃ b, ∀ x : Bar n, x.card ≤ d → play q.t x = a → b = play r.t x := by
    by_cases h : ∃ x : Bar n, x.card ≤ d ∧ play q.t x = a
    · obtain ⟨x, hx, rfl⟩ := h
      exact ⟨play r.t x, fun y hy he => r.plays (hs.2 x y hx hy he.symm)⟩
    exact ⟨0, fun x hx he => (h ⟨x, hx, he⟩).elim⟩
  choose w hw using wt
  obtain ⟨L, hL⟩ := interpolate_geo w
  suffices L (fun m => f (q.power m)) = f r by
    rw [←this, show (fun m => f (q.power m)) = 0 from funext h, map_zero]
  clear h
  induction hf using Submodule.span_induction with
  | zero => exact L.map_zero
  | add _ _ _ _ ih jh =>
    rw [Pi.add_apply, ←ih, ←jh, ←map_add]
    rfl
  | smul _ _ _ ih =>
    rw [Pi.smul_apply, ←ih, ←map_smul]
    rfl
  | mem f h =>
    obtain ⟨x, hx, rfl⟩ := h
    rw [show (fun m => play (q.power m).t x) = (fun m => play q.t x ^ m)
          from funext fun m => play_map (powMonoidHom m) _ _, hL, hw _ x hx rfl]

variable [FiniteDimensional K W]

private lemma diag_shape (y : GLV K W) (t : Key n → K)
    (hy : ∀ i, y (b i) = t (some i) • b i) :
    y.toLinearMap.charpoly = form t := by
  rw [←LinearMap.charpoly_toMatrix _ b]
  suffices LinearMap.toMatrix b b y.toLinearMap = Matrix.diagonal (t ∘ some) by
    rw [this, Matrix.charpoly_diagonal]
    rfl
  ext i j
  by_cases h : i = j
  · subst j; simp [LinearMap.toMatrix_apply, hy]
  · simp [LinearMap.toMatrix_apply, hy, Finsupp.single_eq_of_ne h, h]

lemma diag_charpoly : (q.diag b).toLinearMap.charpoly = form q.t :=
  diag_shape b _ _ (q.diag_apply b)

lemma diagonalize (hn : finrank K W = n) (y : GLV K W)
    (hy : y.toLinearMap.charpoly = form q.t)
    (hs : ⊤ ≤ Submodule.span K {x | ∃ z : K, y x = z • x}) :
    ∃ b : Basis (Fin n) K W, q.diag b = y := by
  let b₀ := Basis.ofSpan hs
  let b := b₀.reindex (b₀.indexEquiv (finBasisOfFinrankEq K W hn))
  have mem (i) : ∃ z : K, y (b i) = z • b i := by
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset hs (Set.mem_range_self _)
  choose t ht using mem
  let t' : Key n → K := Option.rec (q.t none) t
  obtain ⟨e, he⟩ := form_eq t' q.t (hy.symm.trans (diag_shape b _ _ ht)) rfl
  refine ⟨b.reindex e.symm, LinearEquiv.toLinearMap_injective ?_⟩
  apply (b.reindex e.symm).ext
  intro i
  rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, diag_apply, ←he, Basis.reindex_apply, ht]
  rfl

lemma pow_span [IsAlgClosed K] (g : End K W)
    {p m : ℕ} [Fact p.Prime] [CharP K p] (hd : finrank K W ≤ p^m) :
    ⊤ ≤ Submodule.span K {x | ∃ z : K, (g ^ p^m) x = z • x} := by
  rw [←g.iSup_maxGenEigenspace_eq_top]
  refine iSup_le fun u x hx => Submodule.subset_span ⟨u^(p^m), ?_⟩
  rw [g.maxGenEigenspace_eq_genEigenspace_finrank] at hx
  replace hx : x ∈ g.genEigenspace u (↑(p^m : ℕ)) :=
    (g.genEigenspace u).monotone (by exact_mod_cast hd) hx
  cases subsingleton_or_nontrivial W
  · exact Subsingleton.elim _ _
  have : CharP (End K W) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  rw [End.mem_genEigenspace_nat, LinearMap.mem_ker, sub_pow_char_pow_of_commute,
    smul_pow, one_pow, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply] at hx
  · exact sub_eq_zero.mp hx
  · exact (Commute.one_right g).smul_right _

end Note

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable {K : Type} [Field K] [Algebra F K]

variable (K) in
def taller (g : GLV F V) : GLV K (K ⊗[F] V) :=
  LinearEquiv.baseChange F K V V g

lemma taller_charpoly [FiniteDimensional F V] (g : GLV F V) :
    (taller K g).toLinearMap.charpoly = g.toLinearMap.charpoly.map (algebraMap F K) :=
  LinearMap.charpoly_baseChange ..

private lemma incl_pow (g : GLV F V) (m : ℕ) :
    (g^m).toLinearMap = g.toLinearMap ^ m := by
  ext; simp only [LinearEquiv.coe_coe, LinearEquiv.coe_pow, End.coe_pow]

lemma taller_pow (g : GLV F V) (m : ℕ) : taller K (g^m) = taller K g ^ m := by
  apply LinearEquiv.toLinearMap_injective
  change (g^m).toLinearMap.baseChange K = _
  rw [incl_pow, LinearMap.baseChange_pow, incl_pow]
  rfl

namespace Note

variable [FiniteDimensional F V] [Finite F] [IsAlgClosed K]
    {l : Scale n} (q : Note K l)

lemma freeze (g : GLV F V) (hn : finrank F V = n) (hd : n ≤ Nat.card F)
    (hg : g.toLinearMap.charpoly.map (algebraMap F K) = form q.t) :
    ∃ b, q.diag b = taller K (g ^ Nat.card F) := by
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at *
  apply q.diagonalize (by rw [finrank_baseChange, hn])
  · rw [taller_charpoly, incl_pow,
      ← LinearMap.charpoly_toMatrix _ (finBasis F V), ←LinearMap.toMatrix_pow,
      FiniteField.Matrix.charpoly_pow_card, LinearMap.charpoly_toMatrix, hg]
  obtain ⟨p, _, m, hp, h⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  rw [taller_pow, h]
  have hs := pow_span (taller K g).toLinearMap (by rw [finrank_baseChange, hn, ←h]; exact hd)
  rw [←incl_pow] at hs
  exact hs

end Note

variable (K) in
lemma Low.ascends {d : ℕ} {f : GLV F V → F} (hf : Low d f) :
    ∃ h : GLV K (K ⊗[F] V) → K, Low d h ∧ ∀ g, h (taller K g) = algebraMap F K (f g) := by
  induction hf with
  | const c => exact ⟨_, Low.const _, fun _ => rfl⟩
  | add _ _ ih jh =>
    obtain ⟨_, h, e⟩ := ih; obtain ⟨_, h', e'⟩ := jh
    exact ⟨_, h.add h', fun _ => by rw [e, e', map_add]⟩
  | mul _ _ ih jh =>
    obtain ⟨_, h, e⟩ := ih; obtain ⟨_, h', e'⟩ := jh
    exact ⟨_, h.mul h', fun _ => by rw [e, e', map_mul]⟩
  | mono _ le ih =>
    obtain ⟨_, h, e⟩ := ih
    exact ⟨_, h.mono le, e⟩
  | entry u v =>
    refine ⟨_, .entry (LinearMap.liftBaseChange K ((Algebra.linearMap F K).comp u)) (1 ⊗ₜ[F] v), ?_⟩
    intro g
    change LinearMap.liftBaseChange K _ (LinearMap.baseChange K _ _) = _
    rw [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul]
    rfl

variable (F V K) in
private def band (d : ℕ) : Submodule K (GLV F V → K) :=
  Submodule.span K {z | ∃ f, Low d f ∧ z = (algebraMap F K ∘ f)}

private lemma enters [FiniteDimensional F V] (u : K ⊗[F] V →ₗ[K] K) (v) :
    (fun g => u (taller K g v)) ∈ band F V K 1 := by
  induction v using _root_.TensorProduct.inductionOn with
  | add _ _ ih jh =>
    simp only [map_add]
    exact Submodule.add_mem _ ih jh
  | tmul a v =>
    let b := finBasis F V
    let c i := u (a ⊗ₜ[F] b i)
    let f i (g : GLV F V) := algebraMap F K (b.coord i (g v))
    suffices (fun g => u (taller K g (a ⊗ₜ[F] v))) = ∑ i, c i • f i by
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, .entry (b.coord i) v, rfl⟩)
    ext g
    change u (LinearMap.baseChange K _ _) = _
    rw [LinearMap.baseChange_tmul, Finset.sum_apply]
    change u (a ⊗ₜ[F] g v) = _
    conv_lhs => rw [←b.sum_repr (g v)]
    rw [TensorProduct.tmul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [TensorProduct.tmul_smul, ←IsScalarTower.algebraMap_smul K,
      map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl

private lemma Low.descends [FiniteDimensional F V] {d : ℕ} {f : GLV K (K ⊗[F] V) → K}
    (hf : Low d f) : f ∘ taller K ∈ band F V K d := by
  induction hf with
  | const c =>
    have h : (1 : GLV F V → K) ∈ band F V K 0 :=
      Submodule.subset_span ⟨_, .const 1, by ext;simp⟩
    convert Submodule.smul_mem _ c h using 1
    ext; simp
  | add _ _ ih jh => exact Submodule.add_mem _ ih jh
  | mul _ _ ih jh =>
    have h := Submodule.mul_mem_mul ih jh
    rw [band, band, Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨_, h, rfl⟩, _, ⟨_, h', rfl⟩, rfl⟩
    exact ⟨_, h.mul h', by ext;simp⟩
  | mono _ h ih =>
    refine Submodule.span_mono ?_ ih
    rintro _ ⟨_, hf, rfl⟩
    exact ⟨_, hf.mono h, rfl⟩
  | entry u v => exact enters u v

private lemma band_pull {d : ℕ} {z} (hz : z ∈ band F V K d) (u : Dual F K) :
    Low d (u ∘ z) := by
  induction hz using Submodule.span_induction generalizing u with
  | zero => simpa using! (Low.konst 0 (d := d) (F := F) (V := V))
  | add _ _ _ _ ih jh =>
    simpa [Function.comp_def] using (ih u).add (jh u)
  | smul a z _ ih => exact ih (u.comp (Algebra.lmul F K a))
  | mem z h =>
    obtain ⟨f, hf, rfl⟩ := h
    convert! hf.mul (.const (u 1)) using 1
    ext x
    simp only [comp_apply]
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    rfl

variable (K) in
def roof (Γ : Subgroup (GLV F V)) (d : ℕ) :=
  hull d (taller K '' (Γ : Set (GLV F V)))

variable (K) in
lemma in_roof [FiniteDimensional F V] (Γ : Subgroup (GLV F V)) (d : ℕ) (g) :
    taller K g ∈ roof K Γ d ↔ g ∈ hull d (Γ : Set (GLV F V)) := by
  constructor
  · intro h f hf hz
    obtain ⟨_, hh, e⟩ := hf.ascends K
    apply (map_eq_zero (algebraMap F K)).mp
    rw [←e]
    apply h _ hh
    rintro _ ⟨x, hx, rfl⟩
    rw [e, hz _ hx, map_zero]
  · intro h f hf hz
    rw [←forall_dual_apply_eq_zero_iff F]
    intro u
    apply h _ (band_pull hf.descends u)
    intro x hx
    rw [comp_apply, comp_apply, hz _ ⟨x, hx, rfl⟩, map_zero]

lemma taller_scalar (z : Fˣ) :
    taller K (V := V) (scalar F V z) =
      scalar K _ (Units.map (algebraMap F K) z) := by
  apply LinearEquiv.toLinearMap_injective
  ext a
  change (LinearMap.baseChange K (scalar F V z).toLinearMap (1 ⊗ₜ[F] a)) =
    (algebraMap F K z.val) • (1 ⊗ₜ[F] a)
  rw [LinearMap.baseChange_tmul, IsScalarTower.algebraMap_smul, ←TensorProduct.tmul_smul]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage
