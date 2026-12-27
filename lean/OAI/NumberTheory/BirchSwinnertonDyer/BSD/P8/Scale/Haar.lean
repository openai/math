module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Scale.Ratio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.LocalVolume.LocalVolume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Formal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.FormalImpl


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Scale

open Common Module Function IsLocalRing

variable {d : ℕ}

section localField

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
local notation "R" => LocalInt F
local notation "k" => LocalRes F
local notation "q" => Nat.card (LocalRes F)
local notation "m" => maximalIdeal (LocalInt F)

open Neron.Congruence

lemma layers (X : GS R) [X.IsSmooth] (b : Basis (Fin d) R X.Lie) (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (X.pts (R ⧸ m ^ n)) = Nat.card (X.pts k) * (q ^ d) ^ (n-1) := by
  obtain ⟨t, h⟩ := LocalFld.exists_uniformizer F
  have ht := (LocalFld.span_eq_maximalIdeal F).mpr h
  have hr : IsRegular t := by
    apply IsRegular.of_ne_zero
    rintro rfl; simp at h; exact WithZero.exp_ne_zero h.symm
  have eq : m = modulus t 1 := by rw [modulus, pow_one, ht]
  rw [← ht, Ideal.span_singleton_pow]
  change Nat.card (X.pts (O t n)) = _
  induction n, hn using Nat.le_induction with
  | base =>
    change Nat.card (X.pts (R ⧸ modulus t 1)) = _
    rw [← eq, Nat.sub_self, pow_zero, mul_one]; rfl
  | succ n hn ih =>
    have hn' : n+1 ≤ 2*n := by omega
    let f := proj X t n.le_succ
    have ker : Nat.card f.ker = q ^ d := by
      have hO : Nat.card (O t (n+1-n)) = q := by rw [Nat.add_sub_cancel_left, O, ← eq]; rfl
      rw [Nat.card_congr (layer X t n.le_succ hn').toEquiv,
        Nat.card_congr ((Neron.Impl.genEquiv t hr n.le_succ).symm.rTensor X.Lie).toEquiv,
        Nat.card_congr (b.baseChange (O t (n+1-n))).equivFun.toEquiv, Nat.card_fun,
        hO, Nat.card_fin]
    have idx : f.ker.index = _ := Nat.card_congr
      (QuotientAddGroup.quotientKerEquivOfSurjective f (proj_surjective _ _ _ hn')).toEquiv
    rw [← f.ker.index_mul_card, idx, ker, ih, mul_assoc, ← pow_succ]
    congr 2; omega

lemma mod_p (p : Nat.Primes) [NormedAlgebra ℚ_[p] F] :
    Ideal.span {(p.val : R)} = m ^ localRam ℚ_[p] F := by
  rw [← LocalFld.map_maximalIdeal, show maximalIdeal (LocalInt ℚ_[p]) =
    Ideal.span {(p.val : LocalInt ℚ_[p])} from PadicInt.maximalIdeal_eq_span_p,
    Ideal.map_span, Set.image_singleton, map_natCast]

lemma layers_p (X : GS R) [X.IsSmooth] (b : Basis (Fin d) R X.Lie)
    (p : Nat.Primes) [NormedAlgebra ℚ_[p] F] (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (X.pts (GS.TruncRing p n R)) =
      Nat.card (X.pts k) * (q ^ d) ^ (localRam ℚ_[p] F * n - 1) := by
  change Nat.card (X.pts (R ⧸ Ideal.span {(p.val : R)^n})) = _
  rw [ ← Ideal.span_singleton_pow, mod_p p, ← pow_mul]
  exact layers X b _ (Nat.mul_pos (NeZero.pos _) hn)

variable (A : AV F)

def includeBounded : A.pts F ≃+ A.bounded where
  toFun x := ⟨x, by rw [GS.bounded_eq_top_of_isAV]; trivial⟩
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def log := A.padicLog.comp (includeBounded A).toAddMonoidHom

open scoped Analytic
lemma co_log_range : CO (log A).range := by
  have e : (log A).range = A.padicLog.range :=
    by
      apply SetLike.coe_injective
      change Set.range (A.padicLog ∘ includeBounded A) = Set.range _
      rw [Set.range_comp, (includeBounded A).surjective.range_eq, Set.image_univ]
  rw [e]
  exact ⟨isCompact_range A.continuous_padicLog, A.isOpenMap_padicLog.isOpen_range⟩

lemma continuous_log : Continuous (log A) :=
  A.continuous_padicLog.comp (continuous_id.subtype_mk _)

lemma finite_kernel : Finite (log A).ker :=
  Finite.of_injective
    (fun x => (⟨includeBounded A x.val, x.2⟩ : A.padicLog.ker))
    (fun _ _ h => Subtype.ext ((includeBounded A).injective (congrArg Subtype.val h)))

-- Thus finite-index subgroups (as in the computations below) are clopen.
open AddSubgroup in
lemma open_of_index (X : AddSubgroup (A.pts F)) (h : X.index ≠ 0) :
    IsOpen (X : Set (A.pts F)) := by
  have := finite_kernel A
  let Y := (nsmulAddMonoidHom (α := A.pts F) X.index).range
  have hy : IsOpen (Y.map (log A) : Set A.Lie) := by
    have id : (Y.map (log A) : Set A.Lie) =
        (fun x => (X.index : F) • x) '' (log A).range := by
      change (log A) '' Set.range _ = _ '' Set.range _
      rw [← Set.range_comp, ← Set.range_comp]
      exact congrArg Set.range (funext fun x => by simp [Nat.cast_smul_eq_nsmul])
    rw [id]
    exact isOpenMap_smul₀ (Nat.cast_ne_zero.mpr h) _ (co_log_range A).2
  have : Y.FiniteIndex := by
    constructor
    rw [← relIndex_mul_index (show Y ≤ Y ⊔ (log A).ker from le_sup_left),
      relIndex_sup_left, ← comap_map_eq, index_comap]
    exact mul_ne_zero Nat.card_pos.ne' (rel_ne hy (co_log_range A))
  refine isOpen_mono (show Y ≤ X from ?_) (Y.isOpen_of_isClosed_of_finiteIndex ?_)
  · rintro _ ⟨x, rfl⟩; exact X.nsmul_index_mem _
  · exact (isCompact_range (continuous_id.nsmul _)).isClosed

lemma index_residue : A.reducePts.ker.index = Nat.card (A.special.pts k) := by
  obtain ⟨t, h⟩ := LocalFld.exists_uniformizer F
  have ht := (LocalFld.span_eq_maximalIdeal F).mpr h
  have : IsAdicComplete (Ideal.span {t}) R := by
    apply isAdicComplete_principal_localInt
    · intro h0
      rw [h0, map_zero] at h
      exact WithZero.exp_ne_zero h.symm
    · rw [← LocalFld.val_lt_one, h, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      norm_num
  have surj : Surjective A.reducePts := by
    intro y
    obtain ⟨x, hx⟩ := residue_surjective A.localNeron.scheme t ht y
    exact ⟨_, (A.reducePts_points x).trans hx⟩
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ surj).toEquiv

/-- Coordinates from formal log on the deep subgroup. -/
lemma deep (hd : finrank F A.Lie = d) (p : Nat.Primes) [NormedAlgebra ℚ_[p] F]
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ X : AddSubgroup (A.pts F),
      X.index = A.reducePts.ker.index * (q ^ d) ^ (localRam ℚ_[p] F * n - 1) ∧
      X.map (log A) = A.localLie.toAddSubgroup.map
        (DistribSMul.toAddMonoidHom A.Lie ((p.val : F) ^ n)) ∧
      X ⊓ (log A).ker = ⊥ := by
  let M := A.localNeron
  let G := M.scheme
  let e := AddEquiv.ofBijective _ A.localNeron_spec.bijective_points
  let f := (G.reducePow p n).comp e.symm.toAddMonoidHom
  have hp : ‖(p.val : F)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have := FormalBase.localInt p hp
  have : IsAdicComplete (Ideal.span {(p.val : R)}) R := FormalBase.complete
  let E := G.formalExp p hn
  have id (z) : log A (e (E z)) = (p.val : F)^n • M.lie z := by
    obtain ⟨_, h⟩ := A.isPadicLog M inferInstance inferInstance p hp n hn _
      (G.reducePow_formalExp p hn z) _ (G.isFormalLog_formalExp p hn z)
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; exact h
  have mem (x) : x ∈ f.ker ↔ ∃ z, e (E z) = x := by
    change e.symm x ∈ (G.reducePow p n).ker ↔ _
    rw [← G.formalExp_range p hn]
    exact exists_congr fun z => e.eq_symm_apply
  refine ⟨f.ker, ?_, ?_, ?_⟩
  · have surj : Surjective f := (red_surjective G (p.val : R) (by omega : 0 < n)).comp
      e.symm.surjective
    rw [index_residue]
    refine (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ surj).toEquiv).trans ?_
    have rank : finrank R G.Lie = d := M.isBaseChange_lie.finrank_eq.symm.trans hd
    exact layers_p G (Module.finBasisOfFinrankEq _ _ rank) p n (by omega)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := (mem x).mp hx
      exact ⟨_, ⟨z, rfl⟩, (id z).symm⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨_, (mem _).mpr ⟨_, rfl⟩, id z⟩
  · refine bot_unique ?_
    rintro x ⟨hx, hx'⟩
    obtain ⟨z, rfl⟩ := (mem x).mp hx
    change log A _ = 0 at hx'
    rw [id, smul_eq_zero] at hx'
    have hz := hx'.resolve_left (by simp [p.prop.ne_zero])
    obtain rfl : z = 0 := M.lie_injective (hz.trans (map_zero _).symm)
    simp

end localField

open BSDSpec.Abelian

variable {K : Type} [Field K] [NumberField K] [Places K]
  (A : AV K) (b : A.spec.LieBasis d) (D : LocalVolume.Family A b) (v : FPlace K)

local notation "F" => v.Completion
local notation "p" => v.p
local notation "V" => GS.Lie (AV.toGS (A.locAV v))

abbrev coords : V ≃ₗ[F] (Fin d → F) := Lie.chart A.toGS b

def box : AddSubgroup V :=
  (cube _ _).map (coords A b v).symm.toLinearMap.toAddMonoidHom

def mass := content (log (A.locAV v)) (box A b v)

lemma mem_box (x) : x ∈ box A b v ↔ ‖coords A b v x‖ ≤ 1 := by
  rw [← mem_cube]
  constructor
  · rintro ⟨y, h, rfl⟩
    change coords A b v ((coords A b v).symm y) ∈ _
    rwa [LinearEquiv.apply_symm_apply]
  · exact fun h => ⟨_, h, (coords A b v).symm_apply_apply x⟩

lemma co_box : CO (box A b v) :=
  let e := (coords A b v).symm.toContinuousLinearEquiv
  (co_cube ..).map _ e.continuous e.isOpenMap

abbrev lattice := (A.locAV v).localLie.toAddSubgroup

lemma scaled_volume (z : F) (hz : z ≠ 0) :
    let S := (lattice A v).map (DistribSMul.toAddMonoidHom V z)
    CO S ∧ ratio S (box A b v) =
      (‖z‖ ^ v.localDegree)^d * LocalVolume.term A b D v := by
  intro S
  let c := (coords A b v).symm
  let c' := c.toContinuousLinearEquiv
  let e := LocalVolume.change A b F (D v)
  let f := e.trans (LinearEquiv.smulOfNeZero _ _ z hz)
  let f' := f.toContinuousLinearEquiv
  have id (x) : x ∈ lattice A v ↔ e.symm (c.symm x) ∈ cube _ _ := by
    rw [mem_cube]
    exact LocalVolume.mem A b F (D v) _
  have eq : S = ((cube _ _).map f.toLinearMap.toAddMonoidHom).map c.toLinearMap.toAddMonoidHom := by
    ext y
    constructor
    · rintro ⟨x, h, rfl⟩
      refine ⟨_, ⟨_, (id x).mp h, rfl⟩, ?_⟩
      change c (z • e (e.symm (c.symm x))) = z • x
      rw [map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    · rintro ⟨_, ⟨x, h, rfl⟩, rfl⟩
      refine ⟨c (e x), (id _).mpr ?_, (map_smul c z (e x)).symm⟩
      simpa using h
  rw [eq]
  refine ⟨((co_cube ..).map _ f'.continuous f'.isOpenMap).map _ c'.continuous c'.isOpenMap, ?_⟩
  rw [box, ratio_map (f := c.toLinearMap.toAddMonoidHom) _ _ c.injective, jacobian p,
    show f.toLinearMap = z • e.toLinearMap from rfl, LinearMap.det_smul,
    finrank_fin_fun, norm_mul, norm_pow, mul_pow, LocalVolume.term, ← LocalVolume.det A b,
    ← pow_mul, Nat.mul_comm, pow_mul]
  rfl

lemma ratio_lattice : ratio (lattice A v) (box A b v) = LocalVolume.term A b D v := by
  have id : DistribSMul.toAddMonoidHom V (1:F) = AddMonoidHom.id _ :=
    AddMonoidHom.ext fun x => one_smul F x
  simpa [id] using (scaled_volume A b D v 1 one_ne_zero).2

lemma correction_pos : 0 < LocalVolume.term A b D v := by
  rw [LocalVolume.term, ← LocalVolume.det A b]
  exact pow_pos (norm_pos_iff.mpr (LinearEquiv.isUnit_det' _).ne_zero) _

lemma norm_p :
    ‖(v.p.val : F)‖ ^ v.localDegree = ((v.q : ℝ)^localRam ℚ_[p] F)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p, inv_pow,
    ← v.card_localRes, card_localRes_eq_pow ℚ_[p] F, card_localRes_padic, Nat.cast_pow,
    ← pow_mul, Nat.mul_comm, localRam_mul_localDeg]
  rfl

/-- Volume of a residue class (overall mass divided by the index). -/
lemma residue_mass :
    mass A b v / (A.locAV v).reducePts.ker.index =
      LocalVolume.term A b D v / (v.q : ℝ)^d := by
  have idx : ((A.locAV v).reducePts.ker.index : ℝ) ≠ 0 := by
    rw [index_residue]; exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let e := localRam ℚ_[p] F
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 ≤ n := ⟨_, le_rfl⟩
  have z : (v.p.val : F)^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr v.p.prop.ne_zero)
  obtain ⟨co, vol⟩ := scaled_volume A b D v _ z
  have dim : finrank F V = d :=
    A.toGS.finrank_lieOver_eq.trans ((lieBasis_iff A d).mp ⟨b⟩)
  obtain ⟨X, idxX, basis, ker⟩ := deep (A.locAV v) dim p n hn
  rw [mass, content_log _ _ X (co_box ..) (co_log_range _) (basis.symm ▸ co) ker,
    basis, vol, idxX, v.card_localRes, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, mul_assoc,
    mul_div_cancel_left₀ _ idx, norm_pow, ← pow_mul _ n, Nat.mul_comm n, pow_mul,
    norm_p, inv_pow, inv_pow, ← pow_mul _ _ n, ← pow_mul _ (e*n), Nat.mul_comm _ d, pow_mul]
  have h : 0 < e*n := Nat.mul_pos (NeZero.pos _) (by omega)
  conv_lhs =>
    arg 2; rw [show e*n = (e*n-1)+1 by omega, pow_succ, mul_inv]
  have := v.q_pos
  field_simp
  rfl

lemma mass_pos : 0 < mass A b v := by
  have := finite_kernel (A.locAV v)
  exact mul_pos (Nat.cast_pos.mpr Nat.card_pos) (ratio_pos (co_log_range _) (co_box ..))

lemma factor_ne : (A.euler v).eval 1 ≠ 0 := by
  rw [A.euler_eval_one]
  exact div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr v.q_pos.ne'))

lemma haar :
    (mass A b v : ℂ) / (A.euler v).eval 1 =
      ((LocalVolume.term A b D v * A.tamagawa v : ℝ) : ℂ) := by
  have tot := residue_mass A b D v
  rw [index_residue, div_eq_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), AV.card_special] at tot
  rw [div_eq_iff (factor_ne A v), tot, A.euler_eval_one, (lieBasis_iff A d).mp ⟨b⟩]
  push_cast
  unfold AV.tamagawa
  ring

/-! ## Tate normalization -/

lemma at_zero : A.euler.D v 0 = (A.euler v).eval 1 := by
  let := invertibleOfNonzero (one_ne_zero (α := ℂ))
  simpa [Euler.D] using Polynomial.eval₂_reverse_mul_pow (.id ℂ) 1 (A.euler v)

variable (U : ArchVolume.Family A b) (S : Finset (FPlace K))

def adjustment (z : ℂ) := A.euler.DS S z / A.euler.DS S 0

lemma analytic_adjustment : AnalyticAt ℂ (adjustment A S) 0 := by
  unfold adjustment
  simp only [div_eq_mul_inv]
  exact (A.euler.analyticAt_DS S 0).mul analyticAt_const

lemma adjustment_zero : adjustment A S 0 = 1 := by
  refine div_self ?_
  unfold Euler.DS
  refine Finset.prod_ne_zero_iff.mpr fun w _ => ?_
  rw [at_zero]
  exact factor_ne A w

theorem tate (hS : ∀ w ∉ S, LocalVolume.term A b D w = 1 ∧ A.tamagawa w = 1)
    {s : ℂ} (hs : 3/2 < s.re) :
    (↑(Real.sqrt |(NumberField.discr K : ℝ)| ^ d) * (A.euler.without S).L (s-1)) /
        (↑(∏ᶠ v, ArchVolume.term A b U v) * ∏ v ∈ S, ↑(mass A b v)) =
      A.L s / (A.period * ↑(∏ᶠ v, A.tamagawa v)) * adjustment A S (s-1) := by
  have δ : mulSupport (LocalVolume.term A b D) ⊆ S :=
    fun w hw => by_contra fun h => hw (hS w h).1
  have c : mulSupport A.tamagawa ⊆ S := fun w hw => by_contra fun h => hw (hS w h).2
  have mv (w) : (mass A b w : ℂ) =
      ↑(LocalVolume.term A b D w) * A.tamagawa w * A.euler.D w 0 := by
    rw [at_zero]
    simpa using (div_eq_iff (factor_ne A w)).mp (haar A b D w)
  rw [AV.L, A.eulerCompatible.good.L_without _ S, adjustment,
    ← LocalVolume.period A b D U, finprod_eq_prod_of_mulSupport_subset _ δ,
    finprod_eq_prod_of_mulSupport_subset _ c]
  · simp_rw [mv, Finset.prod_mul_distrib]
    push_cast
    simp only [Euler.DS, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · simp; linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Scale
