module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Observer.Statement
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Operator symbols for endpoint expansions

Paper IV §CA.5. The moments making up an **ordinary operator**
come simply from Taylor expanding velocity tests through degree three.
They describe an endpoint probe at the anchor, and will account for
the ordinary part of the fit in CO.

Also get a **pair** `Duo` of homogeneous symbols (degrees zero, one)
from a receiver's two-test measurement. This truncation suffices to
calculate its heat correction by `TwoCost.error`. We show the heat
operator for such a pair has the required triangular form:

* top arrays against the inverse metric: `quadratic`;
* these arrays control the original symbols (`quadratic_lower`) and
  thus also the lower order terms;
* assembled operator `Duo.operator`, identity of action (`Duo.decompose`)
  and triangularity (`lower_le`).

Single-probe moments and heat arrays are canonical modulo divergence for
application on solenoidal tests (see `MaterialKernel.Op.Canon` for our choice of
projection).
-/

open OAI.Analysis NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Observer

open AsymptoticField MaterialKernel Filter Set Metric
open Real (exp)
open scoped Matrix Matrix.Norms.Elementwise Topology
open scoped FastNormed FastCol FastMatrix MaterialKernel.Fast

variable [Scale]

variable {j : ℕ}

section

/-! ## Acting on tests -/

/-- Action of homogeneous operator at x, as a linear map in coefficients. -/
def homogeneous (x : AsymptoticVector3) (v : Velocity) : COp j →ₗ[𝓡] AsymptoticVector3 where
  toFun a := a.act v x
  map_add' a b := by
    simp only [Op.act, Pi.add_apply, Matrix.add_mulVec, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Op.act, Pi.smul_apply, Matrix.smul_mulVec, RingHom.id_apply, Finset.smul_sum]

/-- Action through all levels. -/
def action (x : AsymptoticVector3) (v : Velocity) : Ops →ₗ[𝓡] AsymptoticVector3 where
  toFun a := ∑ j, homogeneous x v (a j)
  map_add' a b := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c a := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

variable {x : AsymptoticVector3} {v : Velocity}

lemma hom_zero (b : COp 0) :
    homogeneous x v b = b Sym.nil *ᵥ v x := by
  change b.act v x = _
  rw [Op.act, Fintype.sum_subsingleton _ Sym.nil, md_nil]

lemma action_eq (b : Ops) : action x v b = ∑ j, homogeneous x v (b j) := rfl

lemma action_mult (c : 𝓡) : action x v (Ops.mult c) = c • v x := by
  rw [action_eq, Fintype.sum_eq_single 0]
  · exact (hom_zero _).trans
      (by rw [Ops.mult, ite_eq_left rfl, Matrix.smul_mulVec, Matrix.one_mulVec])
  · intro i hi
    rw [show Ops.mult c i = 0 from funext fun _ => ite_eq_right hi, map_zero]

lemma action_col {A : AsymptoticVector3 → AsymptoticMatrix3} (hr : RegularAt A x) (b : Ops) (i) :
    (b.actMat A x).col i = action x (fun z => (A z).col i) b := by
  change _ = ∑ j, (b j).act _ _
  simp_rw [← Op.col_actMat _ hr]
  ext
  simp only [Ops.actMat, Matrix.col_apply, Matrix.sum_apply, Finset.sum_apply]

lemma hom_le {M r : ℝ} (b : COp j) (hv : BallJet x r v M) :
    ‖homogeneous x v b‖ ≤ ‖b‖ * (M / r ^ j) := by
  have hn := hv.nonneg
  have hr := hv.pos
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m _ =>
    (norm_mulVec_le ..).trans (mul_le_mul (norm_le_pi_norm b m)
      (hv.md_le m) (norm_nonneg _) (norm_nonneg _))

variable {a : Aperture} {N : ℝ}

lemma action_wide (b : Ops) (hv : BallJet x (wide a) v N) :
    ‖action x v b‖ ≤ vpow a 0.001 * ‖b‖ * N := by
  have hn := hv.nonneg
  rw [action_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by trop [hn]) fun i _ =>
    (hom_le (b i) hv).trans ?_
  have hp : wide a ^ 3 ≤ wide a ^ i.val :=
    pow_le_pow_of_le_one vpos.le (by trop [lin% a.p_pos]) (Nat.le_of_lt_succ i.isLt)
  trop [hp, norm_le_pi_norm b i, hn, lin% a.p_pos, pow_pos (show 0 < wide a from vpos) i.val]

/-! ## Ordinary operators -/

/-- Read a probe on divided monomials. -/
def raw (x : AsymptoticVector3) (L : Probe) (j) : COp j :=
  fun m => LinearMap.toMatrix' (L.comp (divided x m))

lemma raw_mulVec (L) (m : Multi j) (u) : raw x L j m *ᵥ u = L (divided x m u) := by
  rw [raw, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl

lemma raw_apply (x L) (m : Multi j) (i k) :
    raw x L j m i k = L (divided x m (asymptoticUnitVec k)) i := by
  rw [raw, LinearMap.toMatrix'_apply]; rfl

/-- Ordinary differential operator of a measurement. -/
def ordinary (x : AsymptoticVector3) : Probe →ₗ[𝓡] Ops where
  toFun L j := (raw x L j.val).proj
  map_add' L K := by
    funext j
    rw [Pi.add_apply, ← Op.proj_add]
    apply congrArg
    ext m i k
    simp only [Pi.add_apply, Matrix.add_apply, raw_apply, LinearMap.add_apply]
  map_smul' c L := by
    funext j
    rw [Pi.smul_apply, ← Op.proj_smul]
    apply congrArg
    ext m i k
    simp only [Pi.smul_apply, Matrix.smul_apply, raw_apply, LinearMap.smul_apply, RingHom.id_apply]

lemma ordinary_canon (x L) : (ordinary x L).Canon :=
  fun _ => Op.canon_proj _

/-- Constant term. -/
def mass (b : Ops) : AsymptoticMatrix3 := b 0 Sym.nil

lemma mass_le (b) : ‖mass b‖ ≤ ‖b‖ :=
  (norm_le_pi_norm (b 0) Sym.nil).trans (norm_le_pi_norm b _)

lemma mass_mulVec (x L u) : mass (ordinary x L) *ᵥ u = L (fun _ => u) := by
  change raw x L 0 Sym.nil *ᵥ u = _
  rw [raw_mulVec, divided_nil]

lemma series_read (L : Probe) (k) :
    L (series k x v) = ∑ i : Fin k, homogeneous x v (raw x L i.val) := by
  change _ = ∑ i : Fin k, (raw x L i.val).act v x
  simp only [series, map_sum, Op.act, raw_mulVec]

variable {L : Probe}

lemma Exact.raw_eq (h : Exact x L) (i : Fin 4) :
    raw x L i.val = Ops.mult 1 i := by
  suffices ∀ (n) (hn : n < 4) (m : Multi n),
      raw x L n m = if n = 0 then 1 else 0 by
    funext m
    rw [this _ i.isLt, Ops.mult, one_smul]
    exact if_congr Fin.val_eq_zero_iff rfl rfl
  intro n hn m
  ext j k
  rw [raw_apply, divided_apply, map_smul, h ⟨n, hn⟩]
  cases n with
  | zero =>
    rw [m.eq_nil_of_card_zero, Multi.mono_nil, one_smul, ite_eq_left rfl]
    simp [multinomial, asymptoticUnitVec, Matrix.one_apply, Pi.single_apply]
  | succ n =>
    obtain ⟨i, m, rfl⟩ := m.exists_eq_cons_of_succ
    rw [Multi.mono_cons, sub_self, Pi.zero_apply, zero_mul, zero_smul, smul_zero,
      ite_eq_right (Nat.succ_ne_zero _)]
    rfl

lemma Exact.ordinary (h : Exact x L) : ordinary x L = Ops.mult 1 := by
  funext i
  change Op.proj (raw _ _ _) = _
  rw [h.raw_eq i]
  by_cases hi : i = 0
  · subst i; rfl
  · rw [show Ops.mult 1 i = 0 from funext fun _ => ite_eq_right hi, Op.proj_zero]

lemma Exact.series (h : Exact x L) : L (series 4 x v) = v x := by
  rw [series_read]
  simp_rw [fun i => h.raw_eq i]
  rw [← action_eq, action_mult, one_smul]

lemma Sol.eventually (hv : Sol a x v) : ∀ᶠ z in 𝓝 x, cdiv univ v z = 0 :=
  eventually_of_mem ((test_open vpos).mem_nhds (center vpos)) hv

lemma hom_ordinary (hv : BallJet x (wide a) v N) (hs : Sol a x v) (L) (i : Fin 4) :
    homogeneous x v (ordinary x L i) = homogeneous x v (raw x L i.val) :=
  Op.act_proj _ hv.centerJet.reg hs.eventually

/-- Bound on local tests. -/
structure Cost (a : Aperture) (x : AsymptoticVector3) (L : Probe) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  apply {v : Velocity} {N : ℝ} : BallJet x (fine a) v N → ‖L v‖ ≤ M * N

variable {M : ℝ}

lemma Cost.bound (h : Cost a x L M) : ‖ordinary x L‖ ≤ M := by
  refine (pi_norm_le_iff_of_nonneg h.nonneg).mpr fun i =>
    (Op.norm_proj_le _).trans ((pi_norm_le_iff_of_nonneg h.nonneg).mpr fun m =>
      (Matrix.norm_le_iff h.nonneg).mpr fun j k => ?_)
  rw [raw_apply]
  refine (norm_le_pi_norm _ j).trans ((h.apply (BallJet.divided vpos m _)).trans ?_)
  rw [AsymptoticField.norm_asymptoticUnitVec, mul_one]
  exact mul_le_of_le_one_right h.nonneg (pow_le_one₀ vpos.le (by trop [lin% a.p_pos]))

lemma Cost.error (h : Cost a x L M) (hv : BallJet x (wide a) v N) (k) :
    ‖L v - L (series k x v)‖ ≤ M * (N * (fine a / wide a) ^ k) := by
  rw [← map_sub]
  exact h.apply (hv.remainder vpos fine_le_wide k)

lemma Cost.cubic (h : Cost a x L M) (hv : BallJet x (wide a) v N) (hs : Sol a x v) :
    ‖L v - action x v (ordinary x L)‖ ≤ M * (N * (fine a / wide a) ^ 4) := by
  rw [action_eq]
  simp_rw [hom_ordinary hv hs]
  rw [← series_read]
  exact h.error hv 4

/-- Constant approximation. -/
lemma BallJet.frozen (hv : BallJet x (wide a) v N) :
    BallJet x (fine a) (fun _ : AsymptoticVector3 => v x) N :=
  (BallJet.const vpos _).mono hv.centerJet.norm

lemma series_two (L : Probe) (hv : BallJet x (wide a) v N) (hs : Sol a x v) :
    L (series 2 x v) = homogeneous (j := 0) x v (ordinary x L 0) +
      homogeneous (j := 1) x v (ordinary x L 1) := by
  rw [series_read, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (hom_ordinary hv hs L 0).symm (hom_ordinary hv hs L 1).symm

/-! ## Symmetric two-test expansion -/

/-- Pair of homogeneous symbols for the heat correction on a readout. -/
structure Duo where
  g : AsymptoticVector3 →ₗ[𝓡] COp 0
  h : AsymptoticVector3 →ₗ[𝓡] COp 1
  gc : ∀ z, (g z).Canon
  hc : ∀ z, (h z).Canon

/-- Two-test approximation, keeping at most one derivative. -/
def Duo.form (d : Duo) (x : AsymptoticVector3) (u v : Velocity) :=
  homogeneous x v (d.g (u x)) +
    (homogeneous x v (d.h (u x)) + homogeneous x u (d.h (v x)))

structure Duo.Cheap (d : Duo) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  g z : ‖d.g z‖ ≤ C * ‖z‖
  h z : ‖d.h z‖ ≤ C * ‖z‖

def symbol (x : AsymptoticVector3) (L : Two) : AsymptoticVector3 →ₗ[𝓡] Ops :=
  let c : AsymptoticVector3 →ₗ[𝓡] Velocity :=
    { toFun z _ := z, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  (ordinary x).comp (L.comp c)

/-- The specific pair used to approximate a two-test measurement. -/
def duo (x : AsymptoticVector3) (B : Two) : Duo where
  g := (LinearMap.proj (0 : Fin 4)).comp (symbol x B)
  h := (LinearMap.proj (1 : Fin 4)).comp (symbol x B)
  gc z := ordinary_canon x (B (fun _ => z)) 0
  hc z := ordinary_canon x (B (fun _ => z)) 1

structure TwoCost (a : Aperture) (x : AsymptoticVector3) (B : Two) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  symm : ∀ u v, B u v = B v u
  apply {u : Velocity} {v : Velocity} {M N : ℝ} :
    BallJet x (fine a) u M → BallJet x (fine a) v N → ‖B u v‖ ≤ C * M * N

namespace TwoCost

variable {B : Two} {C : ℝ} (h : TwoCost a x B C)
include h

lemma with_left {u} (hu : BallJet x (fine a) u M) : Cost a x (B u) (C * M) :=
  ⟨mul_nonneg h.nonneg hu.nonneg, h.apply hu⟩

lemma cheap : (duo x B).Cheap C where
  nonneg := h.nonneg
  g z := (norm_le_pi_norm (symbol x B z) 0).trans (h.with_left (.const vpos z)).bound
  h z := (norm_le_pi_norm (symbol x B z) 1).trans (h.with_left (.const vpos z)).bound

/-- Taylor approximation through first order in the two slots together. -/
lemma error {u : Velocity} (hu : BallJet x (wide a) u M) (su : Sol a x u)
    (hv : BallJet x (wide a) v N) (sv : Sol a x v) :
    ‖B u v - (duo x B).form x u v‖ ≤ C * M * N * (fine a / wide a) ^ 2 := by
  let p := fun _ : AsymptoticVector3 => u x
  let q := fun _ : AsymptoticVector3 => v x
  have expand : (duo x B).form x u v =
      B p (series 2 x v) + (B q (series 2 x u) - B q p) := by
    rw [series_two _ hv sv, series_two _ hu su]
    have eq : homogeneous (j := 0) x u (ordinary x (B q) 0) = B q p := by
      rw [hom_zero]
      exact mass_mulVec x (B q) (u x)
    rw [eq, add_sub_cancel_left, add_assoc]
    rfl
  have h₁ := (h.with_left hu.frozen).error hv 2
  have h₂ := (h.with_left hv.frozen).error hu 2
  have h₃ := h.apply (hu.vary vpos fine_le_wide) (hv.vary vpos fine_le_wide)
  -- Expand in both variables around constant terms; the
  -- product of linear remainders can be dropped.
  have both : B u v - (B p v + (B q u - B q p)) = B (u - p) (v - q) := by
    rw [← sub_sub, h.symm u v, h.symm p v, ← map_sub, ← map_sub,
      h.symm v, h.symm q, ← map_sub]
  refine um_via (B p v + (B q u - B q p)) ?_ ?_
  · rw [both]
    exact h₃.trans_eq (by ring)
  · rw [expand, add_sub_add_comm, sub_sub_sub_cancel_right]
    exact um_add (h₁.trans_eq (mul_assoc ..).symm) (h₂.trans_eq (by ring))

end TwoCost

end

/-! ## Heat arrays -/

/-!
Each level-`j` symbol of the pair gives a quadratic form at
level `j+1`, anticipating the two occurrences of a diffusion direction.
The key fact is `quadratic_lower`: the array of coefficients of
this form controls the original symbol with no cost.
-/

abbrev Symbol (j) := AsymptoticVector3 →ₗ[𝓡] COp j

def shifted (i : Fin 3) : COp j →ₗ[𝓡] COp (j + 1) :=
  Op.projLinear.comp
    ({ toFun := pshift i
       map_add' := pshift_add i
       map_smul' := pshift_smul i } : COp j →ₗ[𝓡] COp (j + 1))

def cross (s : Symbol j) (i k : Fin 3) :=
  - shifted i (s (asymptoticUnitVec k))

/-- The top heat array. Upper triangle stores each quadratic monomial once. -/
def quadratic (s : Symbol j) : Heat (j + 1) := fun i k =>
  (if i ≤ k then cross s i k else 0) + (if i < k then cross s k i else 0)

variable (s : Symbol j)

lemma quadratic_canon : (quadratic s).Canon := by
  intro i k
  have h (i k) : (cross s i k).Canon := (Op.canon_proj (pshift i (s (asymptoticUnitVec k)))).neg
  constructor
  · unfold quadratic
    apply Op.Canon.add
    · split; exact h _ _; exact Op.canon_zero
    · split; exact h _ _; exact Op.canon_zero
  · intro h
    rw [quadratic, ite_eq_right h.not_ge, ite_eq_right h.asymm, add_zero]

lemma cross_le (i k) : ‖cross s i k‖ ≤ ‖s (asymptoticUnitVec k)‖ := by
  rw [cross, norm_neg]
  exact (Op.norm_proj_le (pshift i (s (asymptoticUnitVec k)))).trans_eq (norm_pshift ..)

lemma quadratic_upper {C} (hc : 0 ≤ C) (hb : ∀ z, ‖s z‖ ≤ C * ‖z‖) :
    ‖quadratic s‖ ≤ C := by
  have h (i k) : ‖cross s i k‖ ≤ C :=
    (cross_le ..).trans
      (by simpa only [AsymptoticField.norm_asymptoticUnitVec, mul_one] using hb (asymptoticUnitVec k))
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hc).mpr fun k =>
    um_add ?_ ?_
  · split; exact h _ _; rw [norm_zero]; exact hc
  · split; exact h _ _; rw [norm_zero]; exact hc

-- Multiplying by the first derivative variable preserves norm:
-- it doesn't create any terms that need to be projected out.
lemma cross_first {k} (h : (s (asymptoticUnitVec k)).Canon) :
    ‖cross s 0 k‖ = ‖s (asymptoticUnitVec k)‖ := by
  have canon : Op.Canon (pshift 0 (s (asymptoticUnitVec k))) := by
    intro m hm i
    by_cases h0 : (0 : Fin 3) ∈ m
    · obtain ⟨n, rfl⟩ := Sym.exists_cons_of_mem h0
      rw [pshift_cons]
      exact h n ((Sym.mem_cons.mp hm).resolve_left (by decide)) i
    · rw [pshift_of_notMem h0]; rfl
  rw [cross, norm_neg]
  exact (congrArg norm canon.proj_eq).trans (norm_pshift ..)

-- Read first axis from pure first-axis term; then others from mixed terms.
lemma quadratic_axis (h : ∀ z, (s z).Canon) (k : Fin 3) :
    ‖s (asymptoticUnitVec k)‖ ≤ ‖quadratic s‖ := by
  have hb (k) : ‖quadratic s 0 k‖ ≤ ‖quadratic s‖ :=
    (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)
  have hx := hb 0
  rw [quadratic, ite_eq_left le_rfl, ite_eq_right (lt_irrefl _), add_zero, cross_first s (h _)] at hx
  rcases (Fin.zero_le k).eq_or_lt with he | he
  · subst k; exact hx
  · have hb := hb k
    rw [quadratic, ite_eq_left he.le, ite_eq_left he] at hb
    rw [← cross_first s (h _)]
    trop [hx, hb, cross_le s k 0]

lemma quadratic_lower (h : ∀ z, (s z).Canon) (z) :
    ‖s z‖ ≤ ‖quadratic s‖ * ‖z‖ := by
  rw [show s z = s (∑ i, z i • asymptoticUnitVec i) by rw [sum_smul_asymptoticUnitVec], map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [map_smul]
  trop [quadratic_axis s h i, norm_le_pi_norm z i]

abbrev square (z : AsymptoticVector3) := Matrix.vecMulVec z z

lemma quadratic_top (z : AsymptoticVector3) :
    (quadratic s).top (square z) = - ∑ i, z i • shifted i (s z) := by
  have tri :
      (quadratic s).top (square z) = ∑ i, ∑ k, (z i * z k) • cross s i k := by
    simp only [quadratic, Heat.top, square, Matrix.vecMulVec_apply, smul_add,
      Finset.sum_add_distrib]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases le_or_gt i k with h|h
    · rw [ite_eq_left h, ite_eq_right h.not_gt, smul_zero, add_zero]
    · rw [ite_eq_right h.not_ge, ite_eq_left h, smul_zero, zero_add, mul_comm]
  rw [tri, show s z = s (∑ i, z i • asymptoticUnitVec i) by rw [sum_smul_asymptoticUnitVec]]
  simp only [cross, map_sum, map_smul, Finset.smul_sum, smul_neg, Finset.sum_neg_distrib,
    mul_smul]

/-- The quadratic form evaluated in direction z accounts for minus
transport in that direction. -/
lemma quadratic_act {x : AsymptoticVector3} {v : Velocity} (hv : RegularAt v x)
    (hd : ∀ᶠ y in 𝓝 x, cdiv univ v y = 0) (z) :
    homogeneous x v ((quadratic s).top (square z)) =
      -homogeneous x (dirDerivWithin univ z v) (s z) := by
  have shift (i) :
      homogeneous x v (shifted i (s z)) =
        ∑ m, s z m *ᵥ dirDerivWithin univ (asymptoticUnitVec i) (md m v) x := by
    refine (Op.act_proj (pshift i (s z)) hv hd).trans ?_
    exact (pshift_sum _ _ (fun m A => A *ᵥ md m v x) (by simp)).trans
      (Finset.sum_congr rfl fun m _ => by rw [md_cons hv])
  simp only [quadratic_top, map_neg, map_sum, map_smul, shift, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun m _ => ?_)
  simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum, ← dirDerivWithin_eq_sum_asymptoticUnitVec,
    md_comm hv]

/-! ## Collected levels -/

def pack {F : ℕ → Type} (a : F 0) (b : F 1) (c : F 2) (d : F 3) :
    (i : Fin 4) → F i.val
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

def Duo.heats (d : Duo) : Heats := pack 0 (quadratic d.g) (quadratic d.h) 0

lemma Duo.canon (d : Duo) (i) : (d.heats i).Canon := by
  have hz (j : ℕ) : (0 : Heat j).Canon :=
    fun _ _ => ⟨Op.canon_zero, fun _ => rfl⟩
  fin_cases i
  · exact hz 0
  · exact quadratic_canon d.g
  · exact quadratic_canon d.h
  · exact hz 3

lemma Duo.support (d : Duo) (i) (h : i ≠ 1) (g : i ≠ 2) : d.heats i = 0 := by
  fin_cases i
  · rfl
  · exact absurd rfl h
  · exact absurd rfl g
  · rfl

lemma Duo.Cheap.bound {d : Duo} {C} (hc : d.Cheap C) : ‖d.heats‖ ≤ C := by
  refine (pi_norm_le_iff_of_nonneg hc.nonneg).mpr fun i => ?_
  by_cases h : i = 1
  · subst i; exact quadratic_upper d.g hc.nonneg hc.g
  by_cases g : i = 2
  · subst i; exact quadratic_upper d.h hc.nonneg hc.h
  rw [d.support i h g, norm_zero]
  exact hc.nonneg

def topMap (T : Heats) : AsymptoticMatrix3 →ₗ[𝓡] Ops where
  toFun A i := (T i).top A
  map_add' A B := by
    funext i
    simp only [Heat.top, Matrix.add_apply, add_smul, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' c A := by
    funext i
    simp only [Heat.top, Matrix.smul_apply, smul_assoc, RingHom.id_apply, Pi.smul_apply,
      Finset.smul_sum]

lemma topMap_le (T A) : ‖topMap T A‖ ≤ ‖A‖ * ‖T‖ := by
  have hn := mul_nonneg (norm_nonneg A) (norm_nonneg T)
  refine (pi_norm_le_iff_of_nonneg hn).mpr fun i => ?_
  exact ((T i).top_le A).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm T i) (norm_nonneg _))

lemma act_pack (x : AsymptoticVector3) (v : Velocity) (a b c d) :
    action x v (pack a b c d) = homogeneous x v a + homogeneous x v b +
      homogeneous x v c + homogeneous x v d := by
  rw [action_eq, Fin.sum_univ_four]
  rfl

lemma Duo.topMap_eq (d : Duo) (A) :
    topMap d.heats A = pack 0 ((quadratic d.g).top A) ((quadratic d.h).top A) 0 := by
  have hz (j : ℕ) : (0 : Heat j).top A = 0 := by simp [Heat.top]
  funext i
  fin_cases i
  · exact hz 0
  · rfl
  · rfl
  · exact hz 3

lemma Duo.top_action (d : Duo) {x : AsymptoticVector3} {v : Velocity} (hv : RegularAt v x)
    (hd : ∀ᶠ y in 𝓝 x, cdiv univ v y = 0) (z) :
    action x v (topMap d.heats (square z)) =
      -homogeneous x (dirDerivWithin univ z v) (d.g z) +
      -homogeneous x (dirDerivWithin univ z v) (d.h z) := by
  rw [d.topMap_eq, act_pack, map_zero, map_zero, zero_add, add_zero,
    quadratic_act _ hv hd, quadratic_act _ hv hd]

/-! ## Lower terms -/

namespace Duo

/-!
With diffusion jet at the site
* z = value,
* K = Jacobian,
* D i = i-th derivative of Jacobian,

and velocity 1-jet (u,J), bracket:

* value K u - J z,
* derivative D i u + K (J.col i) - (derivative J) z - J (K.col i).

The subtractions of J z and (derivative J) z account for the
top quadratic symbols. The formulas below are the remainders.
-/

abbrev First := AsymptoticVector3 × AsymptoticMatrix3
abbrev axis : Fin 3 ≃ Multi 1 := Sym.oneEquiv

variable (d : Duo) (z : AsymptoticVector3) (K : AsymptoticMatrix3) (D : Fin 3 → AsymptoticMatrix3)

/-- Remainder from level 0 symbol. -/
def foot : AsymptoticMatrix3 := d.g z Sym.nil * K

/-- Remainder from level 1, as a linear map on first-order data (value and Jacobian). -/
def tail : First →ₗ[𝓡] AsymptoticVector3 where
  toFun p :=
    (∑ i, d.h z (axis i) *ᵥ (D i *ᵥ p.1 + K *ᵥ p.2.col i - p.2 *ᵥ K.col i)) +
    ∑ i, d.h (K *ᵥ p.1 - p.2 *ᵥ z) (axis i) *ᵥ K.col i
  map_add' p q := by
    conv_rhs => rw [add_add_add_comm]
    simp only [Prod.fst_add, Prod.snd_add, col_add, Matrix.add_mulVec, Matrix.mulVec_add]
    apply congrArg₂ (· + ·)
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_add_add_comm, add_sub_add_comm, Matrix.mulVec_add]
    · simp only [add_sub_add_comm, map_add, Pi.add_apply, Matrix.add_mulVec, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, col_smul, Matrix.mulVec_smul, Matrix.smul_mulVec,
      ← smul_sub, ← smul_add, map_smul, Pi.smul_apply, ← Finset.smul_sum, RingHom.id_apply]

/-- Constant insertion into first jet. -/
def value : AsymptoticVector3 →ₗ[𝓡] First := LinearMap.inl _ _ _

/-- Column insertion. -/
def slope (i : Fin 3) : AsymptoticVector3 →ₗ[𝓡] First :=
  (LinearMap.inr ..).comp ((vecMulVecBilin 𝓡 𝓡).flip (asymptoticUnitVec i))

lemma slope_apply (i u) : slope i u = (0, Matrix.vecMulVec u (asymptoticUnitVec i)) := rfl

lemma first_split (u : AsymptoticVector3) (J : AsymptoticMatrix3) :
    (u, J) = value u + ∑ i, slope i (J.col i) := by
  simp only [value, LinearMap.inl_apply, slope_apply]
  refine Prod.ext (by simp [Prod.fst_sum]) ?_
  ext k j
  simp [Prod.snd_sum, Matrix.sum_apply, Matrix.vecMulVec_apply, asymptoticUnitVec, Pi.single_apply]

def coeff (a : AsymptoticVector3 →ₗ[𝓡] First) : AsymptoticMatrix3 :=
  LinearMap.toMatrix' ((d.tail z K D).comp a)

/-- Lower-order operator (get matrix coefficients by testing with arbitrary
value and each Jacobian column in turn). -/
def lower : Ops :=
  pack (fun _ => d.foot z K + d.coeff z K D value)
    (fun m => d.coeff z K D (slope (axis.symm m))) 0 0

/-- Full instantaneous heat operator from a single diffusion field. -/
def operator : Ops := topMap d.heats (square z) + d.lower z K D

/-! ## Action -/

variable {x : AsymptoticVector3} {v b : Velocity}

lemma md_axis (i) : md (axis i) v x = (jacobianWithin univ v x).col i := by
  change cds univ (({i} : Multiset (Fin 3)).toList.map asymptoticUnitVec) v x = _
  rw [Multiset.toList_singleton]
  rfl

lemma hom_one (a : COp 1) :
    homogeneous x v a = ∑ i, a (axis i) *ᵥ (jacobianWithin univ v x).col i := by
  simp_rw [← md_axis]
  exact (axis.sum_comp (fun m => a m *ᵥ md m v x)).symm

lemma coeff_mulVec (a : AsymptoticVector3 →ₗ[𝓡] First) (u) :
    d.coeff z K D a *ᵥ u = d.tail z K D (a u) := by
  rw [coeff, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl

lemma lower_act :
    action x v (d.lower z K D) =
      d.foot z K *ᵥ v x + d.tail z K D (v x, jacobianWithin univ v x) := by
  rw [lower, act_pack, map_zero, map_zero, add_zero, add_zero, hom_zero, Matrix.add_mulVec,
    hom_one, first_split, map_add, map_sum, ← add_assoc]
  simp only [coeff_mulVec, Equiv.symm_apply_apply]

abbrev jac (b : Velocity) := jacobianWithin univ b

abbrev Hess (b : Velocity) (x : AsymptoticVector3)
    (i : Fin 3) := dirDerivWithin univ (asymptoticUnitVec i) (jac b) x

-- Level 0 cancellation.
private lemma zero_part :
    homogeneous x (br v b) (d.g (b x)) +
      homogeneous x (dirDerivWithin univ (b x) v) (d.g (b x)) =
        d.foot (b x) (jac b x) *ᵥ v x := by
  rw [hom_zero, hom_zero, ← Matrix.mulVec_add, br, ← jacobianWithin_mulVec, sub_add_cancel,
    Matrix.mulVec_mulVec]
  rfl

-- Level 1 cancellation.
lemma jac_br_col (hv : RegularAt v x) (hb : RegularAt b x) (i) :
    (jac (br v b) x).col i =
      (Hess b x i *ᵥ v x + jac b x *ᵥ (jac v x).col i) -
      (Hess v x i *ᵥ b x + jac v x *ᵥ (jac b x).col i) := by
  rw [jac, jacobianWithin_col]
  unfold br
  rw [(hb.cjac.mulVec hv).cdr.dirDerivWithin_sub (hv.cjac.mulVec hb).cdr,
    hb.cjac.cdr.dirDerivWithin_mulVec hv.cdr, hv.cjac.cdr.dirDerivWithin_mulVec hb.cdr]
  rfl

lemma jac_transport_col (hv : RegularAt v x) (i) :
    (jac (dirDerivWithin univ z v) x).col i = Hess v x i *ᵥ z :=
  (jacobianWithin_col ..).trans (hv.dirDerivWithin_of_jacobianWithin _ _).symm

private lemma one_part (hv : RegularAt v x) (hb : RegularAt b x) :
    homogeneous x (br v b) (d.h (b x)) +
      homogeneous x (dirDerivWithin univ (b x) v) (d.h (b x)) +
      homogeneous x b (d.h (br v b x)) =
      d.tail (b x) (jac b x) (Hess b x) (v x, jac v x) := by
  rw [hom_one, hom_one, hom_one, ← Finset.sum_add_distrib]
  simp only [tail, LinearMap.coe_mk, AddHom.coe_mk]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [← Matrix.mulVec_add, jac_br_col hv hb, jac_transport_col _ hv]
  congr 1
  abel

lemma decompose (hv : RegularAt v x) (hb : RegularAt b x)
    (hd : ∀ᶠ y in 𝓝 x, cdiv univ v y = 0) :
    action x v (d.operator (b x) (jac b x) (Hess b x)) = d.form x b (br v b) := by
  rw [operator, map_add, d.top_action hv hd, lower_act, form, ← zero_part, ← one_part d hv hb]
  abel

/-! ## Size and triangularity of the heat coefficients -/

private lemma slope_le (i) (u) : ‖slope i u‖ ≤ ‖u‖ := by
  rw [slope_apply]
  exact max_le (norm_zero.trans_le (norm_nonneg _))
    ((norm_vecMulVec_le _ _).trans_eq (by rw [norm_asymptoticUnitVec, mul_one]))

attribute [local trop_rule] col_le norm_mulVec_le

variable {z K D} {M : ℝ}

lemma tail_le (hz : ‖z‖ ≤ M) (hK : ‖K‖ ≤ M) (hD : ∀ i, ‖D i‖ ≤ M)
    {p : First} (hp : ‖p‖ ≤ 1) :
    ‖d.tail z K D p‖ ≤ M ^ 2 * ‖quadratic d.h‖ := by
  have bound {v w} (i) (hv : ‖v‖ ≤ M) (hw : ‖w‖ ≤ M) :
      ‖d.h v (axis i) *ᵥ w‖ ≤ M ^ 2 * ‖quadratic d.h‖ :=
    (norm_mulVec_le ..).trans (by trop [
      (norm_le_pi_norm _ (axis i)).trans (quadratic_lower d.h d.hc v), hv, hw])
  simp only [tail, LinearMap.coe_mk, AddHom.coe_mk]
  apply um_add
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun i _ =>
      bound i hz (by trop [hK, hD i, hp])
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun i _ =>
      bound i (by trop [hz, hK, hp]) ((col_le K i).trans hK)

lemma lower_le (hz : ‖z‖ ≤ M) (hK : ‖K‖ ≤ M) (hD : ∀ i, ‖D i‖ ≤ M)
    (j : Fin 4) {C} (hc : 0 ≤ C) (hh : ∀ i, j < i → ‖d.heats i‖ ≤ C) :
    ‖d.lower z K D j‖ ≤ M ^ 2 * C := by
  have hn : 0 ≤ M ^ 2 * C := by positivity
  have co {a : AsymptoticVector3 →ₗ[𝓡] First} (he : ‖d.heats 2‖ ≤ C)
      (ha : ∀ v, ‖a v‖ ≤ ‖v‖) : ‖d.coeff z K D a‖ ≤ M ^ 2 * C := by
    refine (Matrix.norm_le_iff hn).mpr fun i k => ?_
    rw [coeff, LinearMap.toMatrix'_apply]
    change ‖d.tail z K D (a (asymptoticUnitVec k)) i‖ ≤ _
    exact (norm_le_pi_norm _ _).trans
      ((d.tail_le hz hK hD ((ha _).trans_eq (AsymptoticField.norm_asymptoticUnitVec k))).trans
        (mul_le_mul_of_nonneg_left he (sq_nonneg _)))
  fin_cases j
  · change ‖(fun _ : Multi 0 => d.foot z K + d.coeff z K D value)‖ ≤ _
    refine (pi_norm_le_iff_of_nonneg hn).mpr fun _ =>
      um_add ?_ (co (hh 2 (by decide))
        (by intro v; simp [value]))
    have hf := (norm_le_pi_norm _ Sym.nil).trans (quadratic_lower d.g d.gc z)
    have hg : ‖quadratic d.g‖ ≤ C := hh 1 (by decide)
    exact (norm_matMul_le ..).trans (by trop [hf, hg, hz, hK])
  · refine (pi_norm_le_iff_of_nonneg hn).mpr fun m => ?_
    exact co (hh 2 (by decide)) (slope_le _)
  · exact (norm_zero.trans_le hn)
  · exact (norm_zero.trans_le hn)

lemma reg_lower {S : Set 𝓡} {z : 𝓡 → AsymptoticVector3}
    {K : 𝓡 → AsymptoticMatrix3} {D : 𝓡 → Fin 3 → AsymptoticMatrix3}
    (hz : RegularOn z S) (hK : RegularOn K S) (hD : ∀ i, RegularOn (fun t => D t i) S) :
    RegularOn (fun t => d.lower (z t) (K t) (D t)) S := by
  have tail_reg (p) : RegularOn (fun t => d.tail (z t) (K t) (D t) p) S := by
    have hw := (hK.mulVec (.const p.1)).sub ((RegularOn.const p.2).mulVec hz)
    simp only [tail, LinearMap.coe_mk, AddHom.coe_mk]
    exact (RegularOn.sum fun i _ =>
        ((hz.linear d.h).apply _).mulVec
          ((((hD i).mulVec (.const _)).add (hK.mulVec (.const _))).sub
            ((RegularOn.const _).mulVec (hK.col i)))).add
      (.sum fun _ _ => ((hw.linear d.h).apply _).mulVec (hK.col _))
  have co (a) : RegularOn (fun t => d.coeff (z t) (K t) (D t) a) S :=
    RegularOn.of_entry fun i k => by
      simp only [coeff, LinearMap.toMatrix'_apply]
      exact (tail_reg _).apply _
  refine RegularOn.pi fun j => ?_
  fin_cases j
  · exact RegularOn.pi fun _ => (((hz.linear d.g).apply Sym.nil).matMul hK).add (co value)
  · exact RegularOn.pi fun _ => co _
  · exact .const _
  · exact .const _

end Duo

end StableCascade.Observer

end

end OAI.MathematicalPhysics.NavierStokes
