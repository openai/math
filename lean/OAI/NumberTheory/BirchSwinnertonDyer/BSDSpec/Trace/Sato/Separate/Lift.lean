module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Separate.Descent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Separate.Peter
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Separate.Algebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.LawAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Spectra
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Soft
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrameQ
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Separating Frobenius classes via the irreducibles

* Coefficient density for tensor powers; Peter–Weyl package.
* Projector over a number field; lift of each irreducible as homogeneous summand.
* Purity and trace compatibility for the lift.
* Separating classes, distribution law, rates and Euler logarithm.
* Conclusion: rational commutant criterion gives the Sato–Tate law (`hasLaw`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
namespace Separate

open Matrix

open Abelian BSD BSD.Common Filter

variable {K : Type} [Field K] [NumberField K] [Places K]
  {n : Type} [Fintype n] [DecidableEq n]
  {V : Stack (Galois K) n} {ok : FPlace K → Prop} {P : Matrix n n ℂ}

namespace Setup

variable {M U : Subgroup (GL n ℂ)} {χ : M →* ℂ} {j : View → Galois K →* M}
  (h : Setup V ok P M χ j U)

include h

/-! ## Coefficient density for tensor powers -/

private lemma pos_inv (i j : n) :
    (fun u : U => u.val⁻¹.val i j) ∈ pos (fun u => u.val.val) := by
  have inv (u : U) : P⁻¹ * (u.val.valᵀ * P) = u.val⁻¹.val := by
    let x := Subgroup.inclusion h.incl u
    have e : χ x = 1 := val_mem_charKer.mp (h.maxcp.le u.property)
    have ha := h.env.simil x
    rw [e, one_smul] at ha
    change P⁻¹ * (x.val.valᵀ * P) = x.val⁻¹.val
    rw [← mul_one (P⁻¹ * _), ← x.val.mul_inv, ← mul_assoc, mul_assoc P⁻¹, ha,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.fan.det_ne), one_mul]
  simp_rw [← inv]
  exact RegFn.matrix_mul (fun i j => RegFn.const (P⁻¹ i j)) (RegFn.matrix_mul
    (fun i j => pos_entry _ j i) (fun i j => RegFn.const (P i j))) i j

private lemma dense_pos [CompactSpace U] :
    Dense {f : C(U,ℂ) | ⇑f ∈ pos (fun u => u.val.val)} := by
  let A := reg U
  have hle : A ≤ pos (fun u => u.val.val) :=
    regAlong_le (pos_entry _) h.pos_inv
  let S : StarSubalgebra ℂ C(U,ℂ) := {
    carrier := {f | ⇑f ∈ A ∧ ⇑(star f) ∈ A}
    add_mem' hf hg := ⟨A.add_mem hf.1 hg.1, by rw [star_add]; exact A.add_mem hf.2 hg.2⟩
    mul_mem' hf hg := ⟨A.mul_mem hf.1 hg.1, by rw [star_mul]; exact A.mul_mem hg.2 hf.2⟩
    algebraMap_mem' z := ⟨RegFn.const _, RegFn.const (star z)⟩
    star_mem' hf := ⟨hf.2, by rw [star_star]; exact hf.1⟩
  }
  suffices S.SeparatesPoints by
    have hd : Dense (S : Set C(U,ℂ)) := by
      intro f; change f ∈ S.topologicalClosure
      rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S this]
      trivial
    exact hd.mono (fun _ hf => hle hf.1)
  obtain ⟨g, hg⟩ := exists_unitary_conjugate h.maxcp.isCompact
  let x (u : U) := g * u.val * g⁻¹
  have hx : regAlong x ≤ A := regAlong_mul_le
    (regAlong_mul_le (regAlong_const_le g _) le_rfl) (regAlong_const_le _ _)
  intro u v ne
  obtain ⟨i, j, hij⟩ : ∃ i j, (x u).val i j ≠ (x v).val i j := by
    by_contra! e
    exact ne (Subtype.ext (mul_left_cancel (mul_right_cancel
      (show x u = x v from Units.ext (Matrix.ext e)))))
  have he := hx (regAlong_entry x i j)
  refine ⟨_, ⟨⟨_, continuous_of_mem_reg he⟩, ⟨he, ?_⟩, rfl⟩, hij⟩
  refine RegFn.congr (hx (regAlong_invEntry x j i)) fun y => ?_
  have e : (x y)⁻¹.val = star (x y).val :=
    left_inv_eq_right_inv (x y).inv_mul (hg y.val y.property).2
  rw [e]; rfl

lemma peter [CompactSpace U] : Peter (fun d => Rho.ofGL (tpow d U.subtype)) := by
  have hc (d) : ContinuousCoeff (Rho.ofGL (tpow d U.subtype)) := (regular_tpow U d).continuous
  refine ⟨hc, fun d => (regular_tpow U d).semisimple_of_compact h.maxcp.isCompact,
    h.dense_pos.mono ?_⟩
  intro f hf
  let L := Submodule.span ℂ {g : C(U, ℂ) | ∃ d x e, g = coefficient (hc d) x e}
  have hm : ⇑f ∈ L.map (ContinuousMap.coeFnLinearMap ℂ) := by
    refine (Submodule.span_le.mpr ?_) (span_mpow hf)
    rintro _ ⟨d, i, j, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨d, Pi.single j 1, LinearMap.proj i, rfl⟩, ?_⟩
    ext u
    change (mpow d u.val.val *ᵥ Pi.single j 1) i = _
    simp
  obtain ⟨g, hg, he⟩ := hm
  exact (show g = f from DFunLike.coe_injective he) ▸ hg

/-! ## Lifting through tensor powers -/

/-- Certificate used to test one irreducible character: a homogeneous
lift to monodromy which pulls back to compatible pure representations. -/
structure Lift (W : Rho U) (T : Rho M) (d : ℕ) (E : IntermediateField ℚ ℂ) : Prop where
  restrict : T.pull (Subgroup.inclusion h.incl) = W
  scale (z : ℂ) (x y : M) : x.val.val = z • y.val.val → T.ρ x = z ^ d • T.ρ y
  regular : T.Regular
  trace (v : FPlace K) (hv : ok v) (r : ℕ) :
    ∃ e ∈ E, ∀ c : View, c.ℓ ≠ v.p → T.char (j c (v.arithFrob ^ r)) = e
  pureAt (v : FPlace K) (hv : ok v) (c : View) (ne : c.ℓ ≠ v.p) :
    PureAt E v.q d (T.roots (j c v.arithFrob))
  pure (c : View) : IsPure (standard K) c.ℓ E d (T.pull (j c))

variable {W : Rho U}

private lemma cut [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (hi : W.Irred) (hc : ContinuousCoeff W) :
    ∃ (d : ℕ) (E : IntermediateField ℚ ℂ), FiniteDimensional ℚ E ∧
      ∃ (T : Rho M) (b : Cut T (Rho.ofGL (tpow d M.subtype))),
        T.pull (Subgroup.inclusion h.incl) = W ∧
        ∃ t ∈ Submodule.span E (jewels V ok d), toLin' t = b.proj := by
  obtain ⟨d, i, hi'⟩ := h.peter.occurs hi hc
  obtain ⟨E, hE, a, t, ht, he⟩ := projector hi _ (h.peter.ss d) i hi'
    (jewels V ok d) (fun _ => Jewel.int) h.comm_U
  let r := Subgroup.inclusion h.incl
  let R := Rho.ofGL (tpow d M.subtype)
  obtain ⟨T, b, res, hb⟩ := Cut.extend (V := R) r a (fun g => by
    change R.ρ g * a.proj = a.proj * R.ρ g
    rw [← he]
    exact (h.comm_M (Submodule.span_le_restrictScalars E ℂ _ ht) g).map toLinAlgEquiv')
  exact ⟨d, E, hE, T, b, res, t, ht, he.trans hb.symm⟩

variable {d : ℕ} {E : IntermediateField ℚ ℂ} {T : Rho M}

private lemma trace (b : Cut T (Rho.ofGL (tpow d M.subtype)))
    {t} (ht : t ∈ Submodule.span E (jewels V ok d)) (he : toLin' t = b.proj)
    (v : FPlace K) (hv : ok v) (r : ℕ) :
    ∃ e ∈ E, ∀ c : View, c.ℓ ≠ v.p → T.char (j c (v.arithFrob ^ r)) = e := by
  have eqs (x : M) : T.char x = (t * mpow d x.val.val).trace := by
    rw [b.char, ← he, ← trace_toLin'_eq, toLin'_mul]; rfl
  simp_rw [eqs, h.val_j]
  clear eqs he b
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨q, hq⟩ := Jewel.trace ht v hv r
    exact ⟨q, E.algebraMap_mem q, hq⟩
  | zero => exact ⟨0, E.zero_mem, by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨a, ha, e⟩ := h₁
    obtain ⟨b, hb, f⟩ := h₂
    exact ⟨a+b, E.add_mem ha hb, fun c hc => by rw [add_mul, trace_add, e c hc, f c hc]⟩
  | smul z _ _ h' =>
    obtain ⟨a, ha, e⟩ := h'
    exact ⟨z*a, E.mul_mem z.property ha, fun c hc => by
      rw [smul_mul_assoc, trace_smul, e c hc]; rfl⟩

omit h in
private lemma scale (b : Cut T (Rho.ofGL (tpow d M.subtype))) (z : ℂ) (x y : M)
    (e : x.val.val = z • y.val.val) :
    T.ρ x = z ^ d • T.ρ y := by
  refine LinearMap.ext (fun v => b.left.injective ?_)
  rw [LinearMap.smul_apply, map_smul, b.act, b.act]
  change toLin' (mpow d x.val.val) _ = _
  rw [e, mpow_smul, map_smul]; rfl

omit h in
open Module in
private lemma root_cut {G : Type} [Group G] {A B : Rho G} (b : Cut A B)
    (x : G) (z : ℂ) (hz : z ∈ A.roots x) : z ∈ B.roots x := by
  have eig : End.HasEigenvalue (A.ρ x) z :=
    (End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr (Polynomial.isRoot_of_mem_roots hz)
  obtain ⟨v, hv⟩ := eig.exists_hasEigenvector
  have ev : End.HasEigenvector (B.ρ x) z (b.i v) :=
    ⟨End.mem_eigenspace_iff.mpr (by rw [← b.act, End.mem_eigenspace_iff.mp hv.1, map_smul]),
      (map_ne_zero_iff _ b.left.injective).mpr hv.2⟩
  exact (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mpr
    ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mp (End.hasEigenvalue_of_hasEigenvector ev))

lemma away (c : View) : ∀ᶠ v : FPlace K in cofinite, ok v ∧ c.ℓ ≠ v.p :=
  h.fan.cofinite.and ((FPlace.tendsto_p.eventually (eventually_cofinite_ne c.ℓ)).mono
    (fun _ => Ne.symm))

lemma unram (v : FPlace K) (hv : ok v) (c : View) (ne : c.ℓ ≠ v.p) :
    v.inertia ≤ (j c).ker :=
  fun g hg => MonoidHom.mem_ker.mpr (Subtype.ext (by
    rw [h.val_j, MonoidHom.mem_ker.mp (h.fan.unram v hv c ne hg)]
    rfl))

lemma exists_lift [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (hi : W.Irred) (hc : ContinuousCoeff W) :
    ∃ T d E, h.Lift W T d E := by
  obtain ⟨d, E, hE, T, b, res, t, ht, he⟩ := h.cut hi hc
  have tr := h.trace b ht he
  have cut' (c) : Nonempty (Cut (T.pull (j c)) (Rho.ofGL (tpow d (V c)))) := by
    rw [← h.env.extends_rep c]
    exact ⟨b.pull (j c)⟩
  have glow := powers_glow h.fan d
  have pure (v : FPlace K) (hv : ok v) (c : View) (ne : c.ℓ ≠ v.p) :
      PureAt E v.q d (T.roots (j c v.arithFrob)) := by
    obtain ⟨a⟩ := cut' c
    have p := glow.pureAt v hv c ne
    have r := root_cut a v.arithFrob
    refine ⟨fun m => ?_, fun z hz => p.integral z (r z hz), fun z hz => p.norm z (r z hz)⟩
    obtain ⟨e, he', h⟩ := tr v hv m
    rw [T.sum_roots_pow, ← map_pow, h c ne]
    exact he'
  refine ⟨T, d, E, res, scale b, b.regular (regular_tpow M d), tr, pure, fun c => ?_⟩
  obtain ⟨a⟩ := cut' c
  have w := (glow.ss c).soft (glow.weak c)
  refine ⟨hE, (w.of_injective a.map a.injective).char, ?_,
    (h.away c).mono (fun v hv => pure v hv.1 c hv.2)⟩
  filter_upwards [h.away c] with v hv
  intro g hg
  change T.ρ (j c g) = 1
  rw [MonoidHom.mem_ker.mp (h.unram v hv.1 c hv.2 hg), map_one]

/-! ## Comparing normalized classes -/

private lemma compact_conj (y : charKer χ) (k : charKer χ) (u : U)
    (hu : (k * y * k⁻¹).val = u.val) (u' : U) :
    IsConj u u' ↔ ∃ l : charKer χ, (l * y * l⁻¹).val = u'.val := by
  constructor
  · intro hc
    obtain ⟨g, rfl⟩ := isConj_iff.mp hc
    let g' := Subgroup.inclusion h.maxcp.le g
    refine ⟨g' * k, ?_⟩
    rw [show g' * k * y * (g' * k)⁻¹ = g' * (k * y * k⁻¹) * g'⁻¹ by simp [mul_assoc],
      Subgroup.coe_mul, Subgroup.coe_mul, hu]
    rfl
  · rintro ⟨l, hl⟩
    let t := l * k⁻¹
    have e : t.val * u.val * t.val⁻¹ = u'.val := by
      rw [← hu, ← hl]
      exact congrArg Subtype.val (show t * (k*y*k⁻¹) * t⁻¹ = _ by simp [t, mul_assoc])
    obtain ⟨g, hg, he⟩ := h.reductiveKer.conj_eq h.maxcp u.property u'.property
      ⟨_, t.property, e⟩
    exact isConj_iff.mpr ⟨⟨g, hg⟩, Subtype.ext he⟩

omit h in
open Module in
private lemma smul_eigen {a : Matrix n n ℂ} (z : ℂ) {w : ℂ}
    (hw : w ∈ a.charpoly.roots) : z * w ∈ (z • a).charpoly.roots := by
  rw [← charpoly_toLin'] at hw ⊢
  obtain ⟨x, hx⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    (Polynomial.isRoot_of_mem_roots hw)).exists_hasEigenvector
  rw [Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← End.hasEigenvalue_iff_isRoot_charpoly]
  refine End.hasEigenvalue_of_hasEigenvector (x := x)
    ⟨End.mem_eigenspace_iff.mpr ?_, hx.2⟩
  rw [map_smul, LinearMap.smul_apply, End.mem_eigenspace_iff.mp hx.1, mul_smul]

lemma exists_class (v : FPlace K) (hv : ok v) (c : View) (ne : c.ℓ ≠ v.p) :
    ∃ u : U, ClassAt (charKer χ) v.q (j c v.arithFrob).val u := by
  let q := (Real.sqrt v.q : ℂ)
  have e : χ (j c v.arithFrob) = q^2 := by
    rw [← MonoidHom.comp_apply, h.env.cyclotomic, cyclo_frob v ne.symm]
    unfold q; rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  obtain ⟨x, hx⟩ := h.normalize _ _ e
  obtain ⟨y, hy, hj⟩ := h.reductiveKer.zclosed.exists_jordan x.property
  have hs (w : ℂ) (hw : w ∈ y.val.charpoly.roots) : ‖w‖ = 1 := by
    rw [hj.roots_eq] at hw
    have ht := smul_eigen q hw
    rw [hx, h.val_j, ← Rho.roots_ofGL] at ht
    have hp := (h.fan.pureAt v hv c ne).norm _ ht (.id ℂ)
    change ‖q * w‖ = (v.q : ℝ) ^ _ at hp
    have := v.q_pos
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Nat.cast_one,
      ← Real.sqrt_eq_rpow] at hp
    exact mul_left_cancel₀ (by positivity) (hp.trans (mul_one _).symm)
  obtain ⟨k, hk, hmem⟩ := h.reductiveKer.conj_mem h.maxcp hy hj.eigen hs
  exact ⟨⟨_, hmem⟩, x, ⟨_, hy⟩, hx, hj, h.compact_conj _ ⟨k, hk⟩ _ rfl⟩

variable {h} in
lemma Lift.eval (b : h.Lift W T d E) {v : FPlace K} {u : U} {g : M}
    (hu : ClassAt (charKer χ) v.q g.val u) :
    T.char g = (((v.q : ℝ)^((d : ℝ)/2) : ℝ) : ℂ) * W.char u := by
  obtain ⟨x, y, hx, hj, hc⟩ := hu
  obtain ⟨k, he⟩ := (hc u).mp (IsConj.refl _)
  let i := Subgroup.inclusion (charKer_le χ)
  have tr : T.char (i x) = W.char u := by
    have r := Jordan.rep_roots (x := i x) (y := i y) hj h.env.reductive.zclosed b.regular
    rw [← T.sum_roots, ← r, T.sum_roots, ← b.restrict]
    change _ = T.char (Subgroup.inclusion h.incl u)
    rw [← show i (k * y * k⁻¹) = Subgroup.inclusion h.incl u from Subtype.ext he,
      map_mul, map_mul, map_inv, T.char_conj]
  rw [show (d : ℝ)/2 = 1/2 * (d : ℝ) by ring, Real.rpow_mul_natCast (by positivity),
    ← Real.sqrt_eq_rpow, Complex.ofReal_pow, ← tr]
  change LinearMap.trace ℂ T (T.ρ g) = _
  rw [b.scale _ g (i x) hx.symm, map_smul]
  rfl

def Common (_ : Setup V ok P M χ j U) (u : FPlace K → U) : Prop :=
  ∀ (c : View) (v : FPlace K), ok v → c.ℓ ≠ v.p →
    ClassAt (charKer χ) v.q (j c v.arithFrob).val (u v)

lemma exists_common [CompactSpace U] [MeasurableSpace U] [BorelSpace U] :
    ∃ u, h.Common u := by
  suffices ∀ v : FPlace K, ∃ u : U, ∀ c : View, ok v → c.ℓ ≠ v.p →
      ClassAt (charKer χ) v.q (j c v.arithFrob).val u by
    choose u hu using this
    exact ⟨u, fun c v => hu v c⟩
  intro v
  by_cases hv : ok v
  case neg => exact ⟨1, fun _ h => (hv h).elim⟩
  obtain ⟨c₀, ne₀⟩ := view_away v.p
  obtain ⟨u₀, h₀⟩ := h.exists_class v hv c₀ ne₀
  refine ⟨u₀, fun c _ ne => ?_⟩
  obtain ⟨u, hu⟩ := h.exists_class v hv c ne
  suffices IsConj u₀ u by
    obtain ⟨x, y, hx, hj, hc⟩ := hu
    exact ⟨x, y, hx, hj, fun a => Iff.trans ⟨this.symm.trans, this.trans⟩ (hc a)⟩
  apply h.peter.conj
  intro W hi hc
  obtain ⟨T, d, E, b⟩ := h.exists_lift hi hc
  obtain ⟨z, -, e⟩ := b.trace v hv 1
  have he := (e c₀ ne₀).trans (e c ne).symm
  rw [pow_one, b.eval h₀, b.eval hu] at he
  have := v.q_pos
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)) he

/-! ## Rate and Euler logarithm -/

open MeasureTheory

variable {h} {u : FPlace K → U} [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

def mean (W : Rho U) : ℂ := ∫ x, W.char x ∂(haarProb U)

def loss (K : Type) [Field K] [NumberField K] (W : Rho U)
    (d : ℕ) (E : IntermediateField ℚ ℂ) : ℝ :=
  (Module.finrank ℚ K : ℝ)^2 * ((W.dim : ℝ) - (mean W).re)^2 *
    Module.finrank ℚ E * ((d : ℝ)/2)

lemma Lift.rate (b : h.Lift W T d E) (hu : h.Common u) (a : FPlace K → ℂ)
    (ha : ∀ᶠ v in cofinite, a v = W.char (u v)) :
    Sums.Rate (Sums.aggregate FPlace.q a) 0 0 (mean W) (loss K W d E) := by
  obtain ⟨c⟩ := viewExists
  rw [← b.restrict]
  refine fundamental (h.env.dense c) h.env.reductive h.env.regular
    (h.env.cyclotomic c) h.maxcp h.incl b.regular (b.pure c) ?_ ?_
  · intro z hz
    obtain ⟨x, hx⟩ := h.env.scalar z hz
    exact ⟨x, h.square z x hx, by rw [b.scale z x 1 hx, map_one]⟩
  · filter_upwards [h.away c, ha] with v hv he
    rw [he]
    exact b.eval (hu c v hv.1 hv.2)

lemma Lift.test (b : h.Lift W T d E) (hu : h.Common u) (hc : ContinuousCoeff W) (c : View) :
    RegularTest (standard K) c.ℓ (j c) (ConjClasses.mk ∘ u)
      ((haarProb U).map ConjClasses.mk) (character hc) := by
  have ss := (b.regular.semisimple_pull_iff (h.env.dense c)).mpr
    (b.regular.semisimple h.env.reductive)
  refine ⟨T, d, E, b.regular, b.pure c, ss,
    (h.away c).mono (fun v hv => b.eval (hu c v hv.1 hv.2)), loss K W d E, ?_⟩
  rw [integral_map class_quot.continuous.measurable.aemeasurable
    (character hc).continuous.aestronglyMeasurable]
  exact b.rate hu _ (.of_forall fun _ => rfl)

open TopologicalSpace in
lemma regular_law (hu : h.Common u) (c : View) :
    RegularLaw (standard K) c.ℓ (j c) (ConjClasses.mk ∘ u)
      ((haarProb U).map ConjClasses.mk) where
  compact := inferInstance
  metrizable := by
    have : SecondCountableTopology (Matrix n n ℂ) :=
      inferInstanceAs (SecondCountableTopology (n → n → ℂ))
    have : SecondCountableTopology U :=
      ((Units.continuous_val.comp continuous_subtype_val).isClosedEmbedding
        (Units.val_injective.comp Subtype.val_injective)).isEmbedding.secondCountableTopology
    exact metrizableSpace_of_t3_secondCountable _
  borel := inferInstance
  prob := (Measure.isProbabilityMeasure_map_iff class_quot.continuous.measurable.aemeasurable).mpr inferInstance
  closed := h.env.reductive.zclosed
  dense := h.env.dense c
  unram := (h.away c).mono (fun v hv => h.unram v hv.1 c hv.2)
  cyclo := ⟨χ, h.env.regular, h.env.cyclotomic c⟩
  total := h.peter.dense_of_chars _ (fun W hc hi => by
    obtain ⟨T, d, E, b⟩ := h.exists_lift hi hc
    exact Submodule.subset_span (b.test hu hc c))

omit h in
lemma mean_zero (hi : W.Irred) (hc : ContinuousCoeff W)
    (hne : ¬ W.Iso (.triv U)) : mean W = 0 := by
  have triv : (Rho.triv U).Irred := by
    have : Nontrivial (Subrepresentation (Rho.triv U).ρ) :=
      ⟨⊤, ⊥, fun e => (top_ne_bot (α := Submodule ℂ ℂ))
        (congrArg Subrepresentation.toSubmodule e)⟩
    exact ⟨fun x => (eq_bot_or_eq_top (show Submodule ℂ ℂ from x.toSubmodule)).imp
      (fun e => Subrepresentation.toSubmodule_injective e)
      (fun e => Subrepresentation.toSubmodule_injective e)⟩
  rw [mean, W.integral_char _ hc, ← Rho.homDim_triv, triv.homDim hi,
    _root_.ite_eq_right (fun e => hne e.symm), Nat.cast_zero]

lemma Lift.sharpLog (b : h.Lift W T d E) (hu : h.Common u)
    (hc : ContinuousCoeff W) (hz : mean W = 0) :
    ∃ f, Log.SharpLog FPlace.q
      (Log.factors FPlace.q ({v | ok v}.indicator fun v => W.roots (u v)))
      0 (loss K W d E) (Sums.maxBeta (loss K W d E)) f := by
  let Λ := {v | ok v}.indicator fun v => W.roots (u v)
  have valid : Log.Valid FPlace.q Λ 0 := by
    constructor
    · refine ⟨W.dim, fun v => ?_⟩
      by_cases hv : ok v <;> simp [Λ, hv]
    · intro v z hmem
      rw [Real.rpow_zero]
      by_cases hv : ok v
      · exact le_of_eq (Rho.norm_root_of_compact hc (x := u v) (by simpa [Λ, hv] using hmem))
      · simp [Λ, hv] at hmem
  have r := b.rate hu (fun v => (Λ v).sum) (h.fan.cofinite.mono
    (fun v hv => by simp [Λ, hv, W.sum_roots]))
  rw [hz] at r
  exact Log.single_rate (standard_goodQ K) valid r

lemma forCharacter (hu : h.Common u) (hi : W.Irred) (hc : ContinuousCoeff W) :
    ForCharacter (standard K) ok u W := by
  obtain ⟨T, d, E, b⟩ := h.exists_lift hi hc
  refine ⟨loss K W d E, b.rate hu, fun ne => ?_⟩
  have hz := mean_zero hi hc ne
  exact ⟨hz, b.sharpLog hu hc hz⟩

variable (h) in
lemma exists_classes : ∃ u : FPlace K → U, Classes (standard K) ok χ j u := by
  obtain ⟨u, hu⟩ := h.exists_common
  exact ⟨u, hu, regular_law hu, fun _ => forCharacter hu⟩

end Setup

theorem hasLaw [Nonempty n] (hf : Fan (standard K) V ok P)
    (hb : Box (standard K) V ok) :
    HasLaw (standard K) V ok P := by
  obtain ⟨M, χ, j, env⟩ := exists_envelope hf hb
  exact ⟨hf.cofinite, fun c v hv => hf.unram v hv c,
    M, χ, j, env, (env.reductive.charKer env.regular).exists_maxCompact,
    fun U hu _ _ _ => (show Setup V ok P M χ j U from
      ⟨inferInstance, hf, hb, env, hu⟩).exists_classes⟩

end Separate
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
