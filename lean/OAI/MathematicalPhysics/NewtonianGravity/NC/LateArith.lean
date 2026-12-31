module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisCore
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Tactic.Auto.Automation
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Discrete
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lands
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bits
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonRate
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsR.LongSum

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology FastNormed

variable {κ α : Type} {S : Late κ α}

variable {E F G H : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G] [Coord G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H] [Coord H]
variable {K : Type} [RCLike K] [Coord K] [NCRCLike K]

variable {x : α → E} {y : α → F} {r : α → ℝ} {A : α → E →L[ℝ] F}

attribute [nc_forward] Cheap.lift Late.Moderate.lift Late.Safe.lift Late.Short.lift
attribute [nc_via] Cheap.moderate

/-! ### Linear maps -/

omit [Coord E] [Coord F] in
@[nc] theorem Late.Moderate.clm_apply (hA : S.Moderate A) (hx : S.Moderate x) :
    S.Moderate (fun a => A a (x a)) :=
  (hA.norm.mul hx.norm).of_le (Eventually.of_forall fun _ => ContinuousLinearMap.le_opNorm ..)

omit [Coord E] [Coord F] in
theorem Late.Near.clm_apply {A' : α → E →L[ℝ] F} {x' : α → E}
    (hA : S.Near A A') (hx : S.Near x x')
    (hm : S.Moderate A) (hmx : S.Moderate x) :
    S.Near (fun a => A a (x a)) (fun a => A' a (x' a)) := by
  have h₁ : S.Near (fun a => A a (x a)) (fun a => A a (x' a)) :=
    hx.of_le_mul hm.norm (Eventually.of_forall fun _ => ContinuousLinearMap.dist_le_opNorm ..)
  refine h₁.trans (hA.of_le_mul (hmx.near hx).norm (Eventually.of_forall fun a => ?_))
  rw [dist_eq_norm, dist_eq_norm, mul_comm]
  exact (A a - A' a).le_opNorm (x' a)

namespace Cheap

@[nc] theorem clm_apply (hA : Cheap S A) (hx : Cheap S x) :
    Cheap S (fun a => A a (x a)) := by
  obtain ⟨_, hA', heA⟩ := hA.shadow
  obtain ⟨_, hx', hex⟩ := hx.shadow
  refine of_shadow (hA.moderate.clm_apply hx.moderate) ?_
    (heA.clm_apply hex hA.moderate hx.moderate)
  exact fun s hs => ((hA' s hs).and (hx' s hs)).mono fun _ z => z.1.clm_apply z.2

@[nc 900] theorem cle_apply {B : α → E ≃L[ℝ] F}
    (hB : Cheap S (fun a => (B a).toContinuousLinearMap)) (hx : Cheap S x) :
    Cheap S (fun a => B a (x a)) :=
  hB.clm_apply hx

/-- Apply a fixed computable linear map. -/
theorem linear (hx : Cheap S x) (f : E →L[ℝ] F)
    (h : ∀ ⦃β : Type⦄ ⦃C : Ctx β⦄ ⦃z⦄, RunsR .nc C z → RunsR .nc C (fun b => f (z b))) :
    Cheap S (fun a => f (x a)) :=
  (const (v := f) (by intro _ _; exact RunsR.clm fun _ hz => h hz)).clm_apply hx

/-- Apply a fixed computable bilinear map. -/
theorem bilinear (hx : Cheap S x) (hy : Cheap S y) (f : E →L[ℝ] F →L[ℝ] G)
    (h : ∀ ⦃β : Type⦄ ⦃C : Ctx β⦄ ⦃z w⦄, RunsR .nc C z → RunsR .nc C w →
      RunsR .nc C (fun b => f (z b) (w b))) :
    Cheap S (fun a => f (x a) (y a)) :=
  (hx.linear f (fun _ _ _ hz => RunsR.clm fun _ hw => h hz hw)).clm_apply hy

/-! ### Additive -/

@[nc] theorem zero : Cheap S (fun _ => (0 : E)) :=
  const (by intro _ _; exact RunsR.zero)

@[nc] theorem add {z : α → E} (hx : Cheap S x) (hz : Cheap S z) :
    Cheap S (fun a => x a + z a) := by
  obtain ⟨_, hx', hex⟩ := hx.shadow
  obtain ⟨_, hz', hez⟩ := hz.shadow
  refine of_shadow (hx.moderate.add hz.moderate) ?_ (hex.add hez)
  exact fun s hs => ((hx' s hs).and (hz' s hs)).mono fun _ t => t.1.add t.2

@[nc] theorem neg (hx : Cheap S x) : Cheap S (fun a => - x a) :=
  hx.linear (-ContinuousLinearMap.id ℝ E) (fun _ _ _ hz => hz.neg)

@[nc] theorem sub {z : α → E} (hx : Cheap S x) (hz : Cheap S z) :
    Cheap S (fun a => x a - z a) :=
  (hx.add hz.neg).congr (Eventually.of_forall fun _ => (sub_eq_add_neg ..).symm)

@[nc] theorem smul (hr : Cheap S r) (hx : Cheap S x) : Cheap S (fun a => r a • x a) :=
  hr.bilinear hx (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ _ _ _ hz hw => hz.smul hw)

@[nc] theorem csmul [NormedSpace ℂ E] [NCComplex E] {c : α → ℂ}
    (hc : Cheap S c) (hx : Cheap S x) : Cheap S (fun a => c a • x a) :=
  hc.bilinear hx (ContinuousLinearMap.lsmul ℝ ℂ) (fun _ _ _ _ hz hw => hz.csmul hw)

@[nc 1100] theorem sum {ι : Type*} {s : Finset ι} {z : α → ι → E}
    (h : ∀ i ∈ s, Cheap S (fun a => z a i)) :
    Cheap S (fun a => ∑ i ∈ s, z a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero.congr (Eventually.of_forall fun _ => Finset.sum_empty.symm)
  | @insert i s hi ih =>
    have ht := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ((h i (Finset.mem_insert_self ..)).add ht).congr
      (Eventually.of_forall fun _ => (Finset.sum_insert hi).symm)

/-! ### Products -/

@[nc] theorem pair (hx : Cheap S x) (hy : Cheap S y) : Cheap S (fun a => (x a, y a)) := by
  obtain ⟨_, hx', hex⟩ := hx.shadow
  obtain ⟨_, hy', hey⟩ := hy.shadow
  refine of_shadow (hx.moderate.pair hy.moderate) ?_ (hex.pair hey)
  exact fun s hs => ((hx' s hs).and (hy' s hs)).mono fun _ t => t.1.pair t.2

@[nc] theorem fst {z : α → E × F} (hz : Cheap S z) : Cheap S (fun a => (z a).1) :=
  hz.linear (ContinuousLinearMap.fst ℝ E F) (fun _ _ _ h => h.fst)

@[nc] theorem snd {z : α → E × F} (hz : Cheap S z) : Cheap S (fun a => (z a).2) :=
  hz.linear (ContinuousLinearMap.snd ℝ E F) (fun _ _ _ h => h.snd)

variable {ι : Type} [Fintype ι]

@[nc] theorem pi {z : α → ι → E} (h : ∀ i, Cheap S (fun a => z a i)) :
    Cheap S (fun a i => z a i) := by
  choose w hw he using fun i => (h i).shadow
  refine of_shadow (.pi (fun i => (h i).moderate)) ?_
    (.pi (v := fun a i => w i a) he)
  exact fun s hs => (eventually_all.mpr fun i => hw i s hs).mono fun _ hh => RunsR.pi hh

@[nc 40] theorem apply {z : α → ι → E} (hz : Cheap S z) (i : ι) :
    Cheap S (fun a => z a i) :=
  hz.linear (ContinuousLinearMap.proj i) (fun _ _ _ h => h.apply i)

@[nc 35] theorem apply' [Encode ι] {z : α → ι → E} (hz : Cheap S z)
    {i : α → ι} (hi : Free S i) : Cheap S (fun a => z a (i a)) := by
  obtain ⟨w, hw, he⟩ := hz.shadow
  refine of_shadow (hz.moderate.mono (Eventually.of_forall fun _ => norm_le_pi_norm ..))
    (y := fun a => w a (i a)) ?_
    (.mono he.tiny (Eventually.of_forall fun _ => dist_le_pi_dist ..))
  exact fun s hs => ((hw s hs).and (hi s hs)).mono fun _ h => h.1.apply' h.2

theorem finite_bind [Encode ι] {z : α → ι → E} {i : α → ι} (hi : Free S i)
    (h : ∀ j, Cheap S (fun a => z a j)) : Cheap S (fun a => z a (i a)) :=
  (pi h).apply' hi

@[nc 1100] theorem single [DecidableEq ι] (hx : Cheap S x) (i : ι) :
    Cheap S (fun a => (Pi.single i (x a) : ι → E)) :=
  hx.linear (ContinuousLinearMap.single ℝ (fun _ => E) i) (fun _ _ _ h => h.single i)

@[nc] theorem single' [DecidableEq ι] [Encode ι] (hx : Cheap S x)
    {i : α → ι} (hi : Free S i) : Cheap S (fun a => (Pi.single (i a) (x a) : ι → E)) :=
  finite_bind (z := fun a j => Pi.single j (x a)) hi hx.single

theorem ofEquiv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : W ≃L[ℝ] E) {z : α → W} :
    letI := Coord.ofEquiv f
    Cheap S z ↔ Cheap S (fun a => f (z a)) := by
  let := Coord.ofEquiv f
  exact ⟨fun h => (const (NCConst.clm_ofEquiv f)).cle_apply h,
    fun h => ((const (NCConst.clm_ofEquiv_symm f)).cle_apply h).congr
      (Eventually.of_forall fun _ => f.symm_apply_apply _)⟩

variable {p : ENNReal} [Fact (1 ≤ p)]

@[nc] theorem toLp_prod {z : α → E × F} (hz : Cheap S z) :
    Cheap S (fun a => WithLp.toLp p (z a)) :=
  (ofEquiv (WithLp.prodContinuousLinearEquiv p ℝ E F)).mpr hz

@[nc] theorem ofLp_prod {z : α → WithLp p (E × F)} (hz : Cheap S z) :
    Cheap S (fun a => (z a).ofLp) :=
  (ofEquiv (WithLp.prodContinuousLinearEquiv p ℝ E F)).mp hz

@[nc] theorem toLp_pi {z : α → ι → E} (hz : Cheap S z) :
    Cheap S (fun a => WithLp.toLp p (z a)) :=
  (ofEquiv (PiLp.continuousLinearEquiv p ℝ (fun _ : ι => E))).mpr hz

@[nc] theorem ofLp_pi {z : α → PiLp p (fun _ : ι => E)} (hz : Cheap S z) :
    Cheap S (fun a => (z a).ofLp) :=
  (ofEquiv (PiLp.continuousLinearEquiv p ℝ (fun _ : ι => E))).mp hz

@[nc] theorem lp_fst {z : α → WithLp p (E × F)} (hz : Cheap S z) :
    Cheap S (fun a => (z a).fst) :=
  hz.ofLp_prod.fst

@[nc] theorem lp_snd {z : α → WithLp p (E × F)} (hz : Cheap S z) :
    Cheap S (fun a => (z a).snd) :=
  hz.ofLp_prod.snd

/-! ### Assembling maps -/

@[nc] theorem basis (i : Fin (Coord.d E)) :
    Cheap S (fun _ => Coord.basis E i) :=
  const (by intro _ _; exact RunsV.basis (.const _) (fun _ => i) (Runs.const _))

theorem clm_basis (h : ∀ i, Cheap S (fun a => A a (Coord.basis E i))) : Cheap S A :=
  (ofEquiv (Coord.columns E F)).mpr (pi fun i => (h i).congr
    (Eventually.of_forall fun a => by
      rw [Coord.basis, Module.Basis.map_apply, Pi.basisFun_apply]
      rfl))

/-- Assemble a linear map by testing its action. -/
theorem clm (h : ∀ z, Cheap S z → Cheap S (fun a => A a (z a))) : Cheap S A :=
  clm_basis fun i => h _ (basis i)

@[nc] theorem clm_id : Cheap S (fun _ => ContinuousLinearMap.id ℝ E) :=
  clm fun _ h => h

@[nc] theorem clm_one : Cheap S (fun _ => (1 : E →L[ℝ] E)) :=
  clm_id

@[nc] theorem clm_comp {B : α → F →L[ℝ] G} (hB : Cheap S B) (hA : Cheap S A) :
    Cheap S (fun a => (B a).comp (A a)) :=
  clm fun _ h => hB.clm_apply (hA.clm_apply h)

@[nc] theorem clm_mul {B C : α → E →L[ℝ] E} (hB : Cheap S B) (hC : Cheap S C) :
    Cheap S (fun a => B a * C a) :=
  hB.clm_comp hC

@[nc] theorem clm_smulRight {u : α → E →L[ℝ] ℝ} (hu : Cheap S u) (hy : Cheap S y) :
    Cheap S (fun a => (u a).smulRight (y a)) :=
  clm fun _ h => (hu.clm_apply h).smul hy

@[nc] theorem clm_flip {B : α → E →L[ℝ] F →L[ℝ] G} (hB : Cheap S B) :
    Cheap S (fun a => (B a).flip) :=
  clm fun _ h => clm fun _ h' => (hB.clm_apply h').clm_apply h

@[nc] theorem clm_fst : Cheap S (fun _ => ContinuousLinearMap.fst ℝ E F) :=
  clm fun _ h => h.fst

@[nc] theorem clm_snd : Cheap S (fun _ => ContinuousLinearMap.snd ℝ E F) :=
  clm fun _ h => h.snd

@[nc] theorem clm_inl : Cheap S (fun _ => ContinuousLinearMap.inl ℝ E F) :=
  clm fun _ h => h.pair zero

@[nc] theorem clm_inr : Cheap S (fun _ => ContinuousLinearMap.inr ℝ E F) :=
  clm fun _ h => zero.pair h

@[nc] theorem clm_prod {B : α → E →L[ℝ] G} (hA : Cheap S A) (hB : Cheap S B) :
    Cheap S (fun a => (A a).prod (B a)) :=
  clm fun _ h => (hA.clm_apply h).pair (hB.clm_apply h)

@[nc] theorem clm_prodMap {B : α → G →L[ℝ] H} (hA : Cheap S A) (hB : Cheap S B) :
    Cheap S (fun a => (A a).prodMap (B a)) :=
  clm fun _ h => (hA.clm_apply h.fst).pair (hB.clm_apply h.snd)

@[nc] theorem clm_coprod {B : α → G →L[ℝ] F} (hA : Cheap S A) (hB : Cheap S B) :
    Cheap S (fun a => (A a).coprod (B a)) :=
  clm fun _ h => (hA.clm_apply h.fst).add (hB.clm_apply h.snd)

@[nc] theorem clm_proj (i : ι) :
    Cheap S (fun _ => (ContinuousLinearMap.proj i : (ι → E) →L[ℝ] E)) :=
  clm fun _ h => h.apply i

@[nc] theorem clm_single [DecidableEq ι] (i : ι) :
    Cheap S (fun _ => ContinuousLinearMap.single ℝ (fun _ => E) i) :=
  clm fun _ h => h.single i

@[nc] theorem clm_pi {B : α → ι → E →L[ℝ] F}
    (hB : ∀ i, Cheap S (fun a => B a i)) :
    Cheap S (fun a => ContinuousLinearMap.pi (B a)) :=
  clm fun _ h => pi fun i => (hB i).clm_apply h

@[nc] theorem align (h : Coord.d E = Coord.d F) :
    Cheap S (fun _ => (Coord.align E F h).toContinuousLinearMap) :=
  const (.align h)

@[nc] theorem align_symm (h : Coord.d E = Coord.d F) :
    Cheap S (fun _ => (Coord.align E F h).symm.toContinuousLinearMap) :=
  align h.symm

@[nc] theorem clm_coord : Cheap S (fun _ => (Coord.e E).toContinuousLinearMap) :=
  const (by intro _ _; exact RunsV.clm_coord (.const _))

@[nc] theorem clm_coord_symm : Cheap S (fun _ => (Coord.e E).symm.toContinuousLinearMap) :=
  const (by intro _ _; exact RunsV.clm_coord_symm (.const _))

theorem coord_e (hx : Cheap S x) : Cheap S (fun a => Coord.e E (x a)) :=
  clm_coord.cle_apply hx

theorem coord (hx : Cheap S x) (i : Fin (Coord.d E)) :
    Cheap S (fun a => Coord.e E (x a) i) :=
  hx.coord_e.apply i

theorem of_coord (h : ∀ i : Fin (Coord.d E), Cheap S (fun a => Coord.e E (x a) i)) :
    Cheap S x :=
  (clm_coord_symm.cle_apply (pi h)).congr (Eventually.of_forall fun _ =>
    (Coord.e E).symm_apply_apply _)

/-! ### Scalars -/

variable {u v : α → K}

@[nc] theorem one : Cheap S (fun _ => (1 : K)) := const NCRCLike.one

@[nc] theorem mul (hu : Cheap S u) (hv : Cheap S v) : Cheap S (fun a => u a * v a) :=
  hu.bilinear hv (ContinuousLinearMap.mul ℝ K) (fun _ _ _ _ hz hw => hz.mul hw)

@[nc] theorem pow (hu : Cheap S u) (n : ℕ) : Cheap S (fun a => u a ^ n) := by
  induction n with
  | zero => exact one.congr (Eventually.of_forall fun _ => (pow_zero _).symm)
  | succ n ih => exact (ih.mul hu).congr (Eventually.of_forall fun _ => (pow_succ ..).symm)

end Cheap

omit [Coord K] [NCRCLike K] in
theorem Late.Near.inv {u v : α → K} (h : S.Near u v)
    (hs : S.Safe (fun a => ‖u a‖)) :
    S.Near (fun a => (u a)⁻¹) (fun a => (v a)⁻¹) := by
  have hs' := hs.near h.norm
  refine h.of_le_mul (hs.mul hs').moderate_inv ((hs.pos.and hs'.pos).mono ?_)
  intro a ha
  rw [dist_inv_inv₀ (norm_pos_iff.mp ha.1) (norm_pos_iff.mp ha.2), div_eq_inv_mul]

namespace Cheap

variable {u v : α → K}

@[nc] theorem inv (hu : Cheap S u) (hs : S.Safe (fun a => ‖u a‖)) :
    Cheap S (fun a => (u a)⁻¹) := by
  obtain ⟨w, hw, he⟩ := hu.shadow
  refine of_shadow (hs.moderate_inv.of_le (Eventually.of_forall fun _ => (norm_inv _).le))
    ?_ (he.inv hs)
  exact fun s hs0 => ((hw s hs0).and (hs.near he.norm).fiber).mono fun _ h => h.1.inv h.2

@[nc] theorem div (hu : Cheap S u) (hv : Cheap S v)
    (hs : S.Safe (fun a => ‖v a‖)) : Cheap S (fun a => u a / v a) :=
  (hu.mul (hv.inv hs)).congr (Eventually.of_forall fun _ => (div_eq_mul_inv ..).symm)

@[nc 1100] theorem inv_const {t : K} (h : Cheap S (fun _ => t)) :
    Cheap S (fun _ => t⁻¹) := by
  by_cases ht : t = 0
  · rw [ht, inv_zero]
    exact zero
  exact h.inv (.const (norm_pos_iff.mpr ht))

@[nc 1100] theorem div_const (hu : Cheap S u) {t : K} (ht : Cheap S (fun _ => t)) :
    Cheap S (fun a => u a / t) :=
  (hu.mul ht.inv_const).congr (Eventually.of_forall fun _ => (div_eq_mul_inv ..).symm)

@[nc] theorem conj (hu : Cheap S u) : Cheap S (fun a => starRingEnd K (u a)) :=
  hu.linear RCLike.conjCLE.toContinuousLinearMap (fun _ _ _ h => h.conj)

@[nc] theorem star (hu : Cheap S u) : Cheap S (fun a => star (u a)) :=
  hu.conj

@[nc] theorem rclike_I : Cheap S (fun _ => (RCLike.I : K)) := const NCRCLike.i

@[nc] theorem rclike_ofReal (hr : Cheap S r) :
    Cheap S (fun a => (RCLike.ofReal (r a) : K)) :=
  hr.linear (RCLike.ofRealCLM (K := K)) (fun _ _ _ h => h.rclike_ofReal)

@[nc] theorem rclike_re (hu : Cheap S u) :
    Cheap S (fun a => RCLike.re (u a)) :=
  (const NCRCLike.re).clm_apply hu

@[nc] theorem rclike_im (hu : Cheap S u) :
    Cheap S (fun a => RCLike.im (u a)) :=
  (const NCRCLike.im).clm_apply hu

theorem of_re_im (hr : Cheap S (fun a => RCLike.re (u a)))
    (hi : Cheap S (fun a => RCLike.im (u a))) : Cheap S u :=
  (hr.rclike_ofReal.add (hi.rclike_ofReal.mul rclike_I)).congr
    (Eventually.of_forall fun _ => RCLike.re_add_im _)

variable {z : α → ℂ}

@[nc] theorem I : Cheap S (fun _ => Complex.I) :=
  rclike_I (K := ℂ)

@[nc] theorem ofReal (hr : Cheap S r) : Cheap S (fun a => (r a : ℂ)) :=
  hr.rclike_ofReal (K := ℂ)

@[nc] theorem re (hz : Cheap S z) : Cheap S (fun a => (z a).re) :=
  hz.rclike_re

@[nc] theorem im (hz : Cheap S z) : Cheap S (fun a => (z a).im) :=
  hz.rclike_im

@[nc] theorem complex_mk {s : α → ℝ} (hr : Cheap S r) (hs : Cheap S s) :
    Cheap S (fun a => Complex.mk (r a) (s a)) :=
  of_re_im hr hs

@[nc] theorem normSq (hz : Cheap S z) : Cheap S (fun a => Complex.normSq (z a)) :=
  (hz.re.mul hz.re).add (hz.im.mul hz.im)

/-! ### Numerals and casts -/

@[nc] theorem ratCast (q : ℚ) : Cheap S (fun _ => (q : K)) :=
  const (by intro _ _; exact RunsR.ratCast q)

@[nc] theorem ofNat (n : ℕ) [n.AtLeastTwo] :
    Cheap S (fun _ => (OfNat.ofNat n : K)) :=
  const (by intro _ _; exact RunsR.ofNat n)

@[nc] theorem ofScientific (n : ℕ) (b : Bool) (e : ℕ) :
    Cheap S (fun _ => (OfScientific.ofScientific n b e : K)) :=
  const (by intro _ _; exact RunsR.ofScientific n b e)

@[nc] theorem natCast {n : α → ℕ} (hn : Free S n)
    (hm : S.Moderate (fun a => (n a : ℝ))) :
    Cheap S (fun a => (n a : K)) :=
  FreeR.cheap (fun s hs => (hn s hs).mono fun _ h => RunsR.natCast h)
    (hm.of_le (Eventually.of_forall fun _ => (RCLike.norm_natCast _).le))

@[nc] theorem intCast {n : α → ℤ} (hn : Free S n)
    (hm : S.Moderate (fun a => (n a : ℝ))) :
    Cheap S (fun a => (n a : K)) :=
  FreeR.cheap (fun s hs => (hn s hs).mono fun _ h => RunsR.intCast h)
    (hm.mono (Eventually.of_forall fun _ =>
      (congrArg norm (RCLike.ofReal_intCast (K := K) _).symm).trans_le (RCLike.norm_ofReal _).le))

@[nc] theorem nsmul {n : α → ℕ} (hn : Free S n) (hm : S.Moderate (fun a => (n a : ℝ)))
    (hx : Cheap S x) : Cheap S (fun a => n a • x a) :=
  ((natCast hn hm).smul hx).congr (Eventually.of_forall fun _ => Nat.cast_smul_eq_nsmul ..)

@[nc] theorem zsmul {n : α → ℤ} (hn : Free S n) (hm : S.Moderate (fun a => (n a : ℝ)))
    (hx : Cheap S x) : Cheap S (fun a => n a • x a) :=
  ((intCast hn hm).smul hx).congr (Eventually.of_forall fun _ => Int.cast_smul_eq_zsmul ..)

end Cheap

attribute [nc high] Late.Moderate.const
attribute [nc] Late.Moderate.add Late.Moderate.mul Late.Moderate.sub Late.Moderate.neg
attribute [nc] Late.Moderate.pair Late.Moderate.norm Late.Moderate.L Late.Moderate.rpow
attribute [nc] Late.Short.const Late.Short.mul Late.Short.add Late.Short.max

attribute [nc] Late.Safe.rpow

@[nc] theorem Late.Moderate.n : S.Moderate (fun a => (S.n a : ℝ)) := by
  refine L.of_le (Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Late.L]
  exact_mod_cast (Nat.lt_two_pow_self (n := S.n a)).le

namespace Cheap

@[nc] theorem L : Cheap S S.L := by
  refine of_nc .L (Eventually.of_forall fun k => ?_)
  have hn := Runs.n (m := .nc) (C := S.ctx k)
  exact (RunsR.natCast (K := ℝ) (hn.two_pow IsPoly.self)).congr
    (Eventually.of_forall fun a => by dsimp only; rw [Nat.cast_pow, Nat.cast_ofNat]; rfl)

@[nc] theorem abs (h : Cheap S r) : Cheap S (fun a => |r a|) := by
  obtain ⟨_, hw, he⟩ := h.shadow
  refine of_shadow h.moderate.norm ?_ he.norm
  exact fun s hs => (hw s hs).mono fun _ hk => hk.abs

@[nc] theorem real_norm (h : Cheap S r) : Cheap S (fun a => ‖r a‖) := h.abs

variable {s : α → ℝ}

private theorem max_formula (a b : ℝ) : (a + b + |a - b|) / 2 = max a b := by
  linear_combination -1 / 2 * max_add_min a b - 1 / 2 * max_sub_min_eq_abs' a b

@[nc] theorem max (hr : Cheap S r) (hs : Cheap S s) :
    Cheap S (fun a => max (r a) (s a)) :=
  (((hr.add hs).add (hr.sub hs).abs).div_const (ofNat 2)).congr
    (Eventually.of_forall fun _ => max_formula ..)

@[nc] theorem min (hr : Cheap S r) (hs : Cheap S s) :
    Cheap S (fun a => min (r a) (s a)) :=
  ((hr.add hs).sub (hr.max hs)).congr (Eventually.of_forall fun _ =>
    sub_eq_iff_eq_add'.mpr (max_add_min ..).symm)

omit [NormedSpace ℝ E] [Coord E] [NormedSpace ℝ F] [Coord F] in
@[nc] theorem norm_prod {z : α → E × F} (hx : Cheap S (fun a => ‖(z a).1‖))
    (hy : Cheap S (fun a => ‖(z a).2‖)) : Cheap S (fun a => ‖z a‖) :=
  hx.max hy

/-- When the norm is computational. -/
theorem norm_of_nc (hx : Cheap S x) (hn : NCOn (fun z : E => ‖z‖) Set.univ) :
    Cheap S (fun a => ‖x a‖) :=
  transfer (Free.const 0) hx hx.moderate.norm (fun _ he =>
    ⟨_, he.norm, Eventually.of_forall fun _ _ _ _ hx' =>
      hn hx' (Eventually.of_forall fun _ => Set.mem_univ _)⟩)

omit [NormedSpace ℝ E] [Coord E] in
@[nc] theorem norm_pi {ι : Type} [Fintype ι] {z : α → ι → E}
    (h : ∀ i, Cheap S (fun a => ‖z a i‖)) : Cheap S (fun a => ‖z a‖) := by
  have hn : NCOn (fun t : ι → ℝ => ‖t‖) Set.univ :=
    fun _ _ _ ht _ => RunsR.norm_pi (fun i => (ht.apply i).abs)
  refine ((pi h).norm_of_nc hn).congr (Eventually.of_forall fun _ => ?_)
  simp only [Pi.norm_def, nnnorm_norm]

end Cheap

end OAI.MathematicalPhysics.NewtonianGravity.NC

/-!
## Local cheap computation

* Apply NC analytic germs near compact sets.
* Tests and rounding. For discontinuous operations, hard decisions have
  to allow a power-sized gap (as usual a deterministic algorithm gives a
  **single** answer word).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

open scoped FastNormed

variable {κ α β A B E F : Type} {S : Late κ α} {T : Late κ β}
variable [Encode A] [Encode B]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]

/-! ### NC germs -/

section

open Three

variable {x x' : α → E} {l : Filter α}

private theorem compact_estimate {f : E → F} {L : α → ℝ}
    (hL : Tendsto L l atTop)
    (he : Tendsto (fun a => dist (x a) (x' a)) l (𝓝 0))
    (ht : Lands x l {z | NCAt f z}) :
    ∃ s, NCOn f s ∧ ∀ᶠ a in l, x' a ∈ s ∧ ‖f (x a)‖ ≤ L a ∧
      dist (f (x a)) (f (x' a)) ≤ L a * dist (x a) (x' a) := by
  obtain ⟨K, hK, hf, ht⟩ := ht.compact
  obtain ⟨s, hs, hn⟩ := NCAt.nc_compact hK fun _ hz => hf hz
  refine ⟨s, hn, mem_iff_ultrafilter.mpr fun v hle => ?_⟩
  let l' := (v : Filter α)
  obtain ⟨z, hz, hx⟩ := ht v hle
  have hx' := hx.congr_dist (he.mono_left hle)
  have hmem : ∀ᶠ a in l', x' a ∈ s := hx' (nhds_le_nhdsSet hz hs)
  have ha := (show NCAt f z from hf hz).analyticAt
  have hfx : Tendsto (fun a => ‖f (x a)‖) l' (𝓝 ‖f z‖) :=
    ha.continuousAt.norm.tendsto.comp hx
  have hL' := hL.mono_left hle
  obtain ⟨c, t, ht', hlip⟩ := ha.hasStrictFDerivAt.exists_lipschitzOnWith
  have hm : ∀ᶠ a in l', ‖f (x a)‖ ≤ L a := by
    obtain ⟨b, hb⟩ := exists_gt ‖f z‖
    exact ((hfx.eventually (eventually_lt_nhds hb)).and
      (hL'.eventually (eventually_ge_atTop b))).mono fun _ h => h.1.le.trans h.2
  refine hmem.and (hm.and ?_)
  have hx₁ : ∀ᶠ a in l', x a ∈ t := hx ht'
  have hx₂ : ∀ᶠ a in l', x' a ∈ t := hx' ht'
  exact ((hx₁.and hx₂).and (hL'.eventually (eventually_ge_atTop (c : ℝ)))).mono fun _ h =>
    (hlip.dist_le_mul _ h.1.1 _ h.1.2).trans (mul_le_mul_of_nonneg_right h.2 dist_nonneg)

private theorem post_of_estimate {f : κ → E → F}
    (hx : Cheap S x) (h : ∀ y, S.Near x y → ∀ᶠ k in S.outer, ∃ s, NCOn (f k) s ∧
      ∀ᶠ a in S.fiber k, y a ∈ s ∧ ‖f k (x a)‖ ≤ S.L a ∧
        dist (f k (x a)) (f k (y a)) ≤ S.L a * dist (x a) (y a)) :
    Cheap S (fun a => f (S.proj a) (x a)) := by
  have hm : S.Moderate (fun a => f (S.proj a) (x a)) :=
    Late.Moderate.L.of_le (S.eventually_l.mpr ((h x (.refl x)).mono fun k hk => by
      obtain ⟨_, _, hb⟩ := hk
      exact (hb.and (S.proj_ok k)).mono fun _ z => z.2.symm ▸ z.1.2.1))
  apply Cheap.transfer (Free.const 0) hx hm
  intro y he
  refine ⟨fun a => f (S.proj a) (y a), he.of_le_mul .L ?_, (h y he).mono ?_⟩
  · refine S.eventually_l.mpr ((h y he).mono ?_)
    rintro k ⟨_, _, hb⟩
    exact (hb.and (S.proj_ok k)).mono fun _ z => z.2.symm ▸ z.1.2.2
  · rintro k ⟨_, hn, hb⟩ _ _ _ _ hy
    exact (hn hy (hb.mono fun _ z => z.1)).congr
      ((S.proj_ok k).mono fun a ha => congrArg (fun i => f i (y a)) ha.symm)

theorem Cheap.post_fiber_compact {f : κ → E → F} (hx : Cheap S x)
    (h : ∀ᶠ k in S.outer, Lands x (S.fiber k) {z | NCAt (f k) z}) :
    Cheap S (fun a => f (S.proj a) (x a)) := by
  refine post_of_estimate hx fun y he => ?_
  have hb : ∀ᶠ a in S.l, dist (x a) (y a) ≤ (S.L a)⁻¹ := by
    simpa only [Real.rpow_neg_one] using he 1
  refine (h.and (S.eventually_l.mp hb)).mono ?_
  rintro k ⟨ht, hb⟩
  have hL := S.tendsto_L_fiber k
  exact compact_estimate hL (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    hb hL.inv_tendsto_atTop) ht

theorem Cheap.post_compact {f : E → F} (hx : Cheap S x)
    (ht : Lands x S.l {z | NCAt f z}) :
    Cheap S (fun a => f (x a)) := by
  refine post_of_estimate (f := fun _ => f) hx fun y he => ?_
  obtain ⟨s, hn, hb⟩ := compact_estimate S.tendsto_L he.tiny.tendsto ht
  exact (S.eventually_l.mp hb).mono fun _ hk => ⟨s, hn, hk⟩

theorem NCAt.cheap {f : E → F} {z : E} (hf : NCAt f z)
    (hx : Cheap S x) (ht : Tendsto x S.l (𝓝 z)) :
    Cheap S (fun a => f (x a)) :=
  hx.post_compact (Lands.of_tendsto ht hf)

end

/-! ### Extracting free discrete answers -/

variable {x : α → E}

/-- Existential free answer from an NC routine supplied with a cheap
numerical input. As always the answer may depend on available approximations,
so use only when near inputs still give valid answers. -/
theorem Cheap.exists_free [Nonempty A] {P : α → A → Prop}
    (hx : Cheap S x)
    (h : ∀ y, S.Near x y → ∀ᶠ k in S.outer, ∀ (w : α → RWord) (h),
      let C := (S.ctx k).more w h
      RunsR .nc C y → ∃ z, Runs .nc C z ∧ ∀ᶠ a in S.fiber k, P a (z a)) :
    ∃ z, Free S z ∧ ∀ᶠ a in S.l, P a (z a) := by
  obtain ⟨w, hw, he⟩ := hx.word
  let Q k z := (∀ h, Runs .nc ((S.ctx k).more w h) z) ∧ ∀ᶠ a in S.fiber k, P a (z a)
  let y k := Classical.epsilon (Q k)
  have hy : ∀ᶠ k in S.outer, Q k (y k) := by
    refine ((h _ he).and hw.small).mono fun k t => Classical.epsilon_spec ?_
    obtain ⟨z, hz, hb⟩ := t.1 w t.2 (RunsR.unword Runs.extra)
    exact ⟨z, fun _ => hz, hb⟩
  exact ⟨fun a => y (S.proj a) a, hw.supply (hy.mono fun k t h =>
    (t.1 h).congr ((S.proj_ok k).mono fun a ha => congrArg (fun i => y i a) ha.symm)),
    S.eventually_l.mpr (hy.mono fun k t =>
      (t.2.and (S.proj_ok k)).mono fun b a => show P b (y (S.proj b) b) from a.2.symm ▸ a.1)⟩

theorem Late.Safe.half {r : α → ℝ} (hr : S.Safe r) : S.Safe (fun a => r a / 2) :=
  (hr.mul (.const (inv_pos.mpr zero_lt_two))).mono
    (Eventually.of_forall fun _ => (div_eq_mul_inv ..).symm.le)

namespace Cheap

variable {r s d : α → ℝ}

private theorem test_step {a b y d : ℝ} {p : Prop}
    (h : (p → y < 0 + d / 2) ∧ (¬p → 0 < y + d / 2))
    (he : dist (a - b) y ≤ d / 2) :
    (p → a < b + d) ∧ (¬p → b < a + d) := by
  rw [Real.dist_eq, abs_le] at he
  constructor
  · intro hp
    linear_combination h.1 hp + he.2
  · intro hp
    linear_combination h.2 hp + he.1

theorem test (hr : Cheap S r) (hs : Cheap S s) (hd : S.Safe d) :
    ∃ p : α → Prop, Free S p ∧ ∀ᶠ a in S.l,
      (p a → r a < s a + d a) ∧ (¬p a → s a < r a + d a) := by
  refine (hr.sub hs).exists_free (P := fun a p =>
    (p → r a < s a + d a) ∧ (¬p → s a < r a + d a)) fun _ he => ?_
  refine (hd.half.fiber.and (S.eventually_l.mp (he.le_safe hd.half))).mono ?_
  rintro k ⟨hg, hb⟩ w hw C hy
  change Guarded C _ at hg
  obtain ⟨p, hp, hp'⟩ := hy.test RunsR.zero hg
  exact ⟨p, hp, (hp'.and hb).mono fun _ t => test_step t.1 t.2⟩

private theorem test_exact {a b : ℝ} {p : Prop}
    (h : (p → a < b + |a - b|) ∧ (¬p → b < a + |a - b|)) : p ↔ a < b := by
  constructor
  · intro hp
    refine lt_of_not_ge fun hge => ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hge), add_sub_cancel] at h
    exact lt_irrefl _ (h.1 hp)
  · intro hlt
    by_contra hp
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt.le), add_sub_cancel a b] at h
    exact lt_irrefl _ (h.2 hp)

theorem lt (hr : Cheap S r) (hs : Cheap S s) (hg : S.Safe (fun a => |r a - s a|)) :
    Free S (fun a => r a < s a) := by
  obtain ⟨_, hp, hp'⟩ := hr.test hs hg
  exact hp.congr (hp'.mono fun _ h => propext (test_exact h))

/-- An integer at distance at most 0.52. -/
theorem intNear (hr : Cheap S r) :
    ∃ i : α → ℤ, Free S i ∧ ∀ᶠ a in S.l, |(i a : ℝ) - r a| ≤ 0.52 := by
  refine hr.exists_free (P := fun a i => |((i : ℤ) : ℝ) - r a| ≤ 0.52) fun _ he => ?_
  have hpos : (0 : ℝ) < 0.01 := by norm_num
  refine (S.eventually_l.mp (he.symm.le_safe (.const hpos))).mono ?_
  intro k hb w hw C hy
  obtain ⟨i, hi, hi'⟩ := hy.intNear
  exact ⟨i, hi, (hi'.and hb).mono fun _ z => (abs_sub_le ..).trans
    ((add_le_add z.1 z.2).trans (by norm_num))⟩

private theorem gap_near {t : α → ℝ} (he : S.Near r s) :
    S.Near (fun a => 1 / 2 - |t a - r a|) (fun a => 1 / 2 - |t a - s a|) := by
  refine .mono he.tiny (Eventually.of_forall fun a => ?_)
  rw [dist_sub_left]
  exact (abs_abs_sub_abs_le_abs_sub ..).trans_eq (dist_sub_left (t a) (r a) (s a))

theorem int_of_near (hr : Cheap S r) {i : α → ℤ}
    (hg : S.Safe (fun a => 1 / 2 - |(i a : ℝ) - r a|)) : Free S i := by
  obtain ⟨_, hy, he⟩ := hr.shadow
  exact fun s hs => ((hy s hs).and (hg.near (gap_near he)).fiber).mono
    fun _ z => z.1.int_of_near z.2

theorem nat_of_near (hr : Cheap S r) {i : α → ℕ}
    (hg : S.Safe (fun a => 1 / 2 - |(i a : ℝ) - r a|)) : Free S i := by
  obtain ⟨_, hy, he⟩ := hr.shadow
  exact fun s hs => ((hy s hs).and (hg.near (gap_near he)).fiber).mono
    fun _ z => z.1.nat_of_near z.2

end Cheap

end OAI.MathematicalPhysics.NewtonianGravity.NC

end
end

/-!
## Cheap long sums

One may sum cheap values over `Short` lengths: the length is subpower relative
to the rate unit as late parameters vary. Charging the cost of the summand and
space for an index suffices. We apply the fixed-rate long sum results on fibers.

* `Cheap.sum_range` needs `Free S m`, `S.Short m`, and uniform cheapness of the
  summand: `Cheap (S.index m) (fun z => x z.1 z.2)`.
* `Free.sum_nat`, `Free.sum_int` are the discrete analogues.
* The primed versions (used by `nc`) explicitly supply facts for computing the
  summand. In particular, the index itself (second projection) is free by
  `Free.idx hs.moderate`, and previous facts can be lifted by the extension
  `Late.Ext.index S m`.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped FastNormed

variable {κ α β : Type} {S : Late κ α} {m : α → ℕ}

namespace Late

/-! ### Length budget -/

private theorem size_le {m : ℕ} {x : ℝ} (hx : 0 ≤ x) (hm : m ≤ (2 : ℝ) ^ x) :
    m.size ≤ x + 1 := by
  cases h : m.size with
  | zero =>
    rw [Nat.cast_zero]
    exact add_nonneg hx zero_le_one
  | succ i =>
    rw [Nat.cast_succ]
    refine add_le_add ?_ le_rfl
    refine (Real.rpow_le_rpow_left_iff one_lt_two).mp (le_trans ?_ hm)
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_size.mp (show i < m.size from h.symm ▸ Nat.lt_succ_self i))

theorem Short.size_rate (hs : S.Short m) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in S.outer, RateBound (S.fiber k) S.n (r * S.rate k) (fun a => (m a).size) := by
  filter_upwards [short_iff.mp hs _ hr] with k hk
  intro ε hε
  refine ⟨1, hk.mono fun a h => ?_⟩
  rw [L, ← Real.rpow_natCast_mul zero_le_two, mul_comm] at h
  exact (size_le (mul_nonneg (mul_pos hr (S.rate_pos k)).le (Nat.cast_nonneg _)) h).trans
    (add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le)
      (Nat.cast_nonneg _)) le_rfl)

/-- Computations over the index context give answers at any supplied index. -/
theorem ext_index_fiber {k : κ} {D : Ctx β} {p : β → α} (e : NC.Ext (S.ctx k) D p)
    {i : β → ℕ} (hi : Runs .nc D i) (hb : ∀ᶠ b in D.l, i b < m (p b)) :
    NC.Ext ((S.index m).ctx k) D (fun b => (p b, i b)) := by
  refine ⟨e.n, ?_, ?_⟩
  · change Tendsto _ _ (wide (S.fiber k) (fun a => Set.Iio (m a)))
    exact tendsto_wide.mpr ⟨e.tendsto, hb⟩
  · change Runs _ _ (fun b => weave (S.inp (p b)) (min (i b) (2 ^ (S.n (p b)) ^ 2)))
    have hen : ∀ b, S.n (p b) = D.n b := e.n
    simp only [hen]
    exact e.inp.weave (by nc)

theorem Short.idx (hs : S.Short m) : (S.index m).Short Prod.snd :=
  (hs.lift (.index S m)).mono (mem_index.mono fun _ h => h.le)

/-- Budget for a loop costing the summand rate plus 16 times the index rate.
We take the two rates equal to one seventeenth the budget. -/
private theorem budget (hm : Free S m) (hs : S.Short m) {r : ℝ} (hr : 0 < r)
    {P : κ → ℝ → Prop} (h : ∀ r : ℝ, 0 < r → ∀ᶠ k in S.outer, P k (r * S.rate k)) :
    ∀ᶠ k in S.outer, ∃ v, 0 ≤ v ∧ Runs (.rate v) (S.ctx k) m ∧
      RateBound (S.fiber k) S.n v (fun a => (m a).size) ∧ P k v ∧
      r * S.rate k = v + 16 * v := by
  have hp := div_pos hr (by norm_num : (0 : ℝ) < 17)
  filter_upwards [hm _ hp, hs.size_rate hp, h _ hp] with k h₁ h₂ h₃
  exact ⟨_, (mul_pos hp (S.rate_pos k)).le, h₁, h₂, h₃, by ring⟩

end Late

theorem Free.sum_nat (hm : Free S m) (hs : S.Short m)
    {x : α → ℕ → ℕ} (hx : Free (S.index m) (fun z => x z.1 z.2)) :
    Free S (fun a => ∑ i ∈ Finset.range (m a), x a i) := by
  intro r hr
  refine (Late.budget hm hs hr
    (P := fun k v => Runs (.rate v) ((S.index m).ctx k) _) hx).mono ?_
  rintro k ⟨_, hv, hmk, hbk, hxk, he⟩
  rw [he]
  exact hmk.rate_sum_nat hbk (fun e _ hi hb => hxk.lift (Late.ext_index_fiber e hi hb)) hv

theorem Free.sum_int (hm : Free S m) (hs : S.Short m)
    {x : α → ℕ → ℤ} (hx : Free (S.index m) (fun z => x z.1 z.2)) :
    Free S (fun a => ∑ i ∈ Finset.range (m a), x a i) := by
  intro r hr
  refine (Late.budget hm hs hr
    (P := fun k v => Runs (.rate v) ((S.index m).ctx k) _) hx).mono ?_
  rintro k ⟨_, hv, hmk, hbk, hxk, he⟩
  rw [he]
  exact hmk.rate_sum_int hbk (fun e _ hi hb => hxk.lift (Late.ext_index_fiber e hi hb)) hv

variable {E : Type} [NormedAddCommGroup E] {x y : α → ℕ → E}

theorem FreeR.sum_range [NormedSpace ℝ E] [Coord E] (hm : Free S m) (hs : S.Short m)
    (hx : FreeR (S.index m) (fun z => x z.1 z.2)) :
    FreeR S (fun a => ∑ i ∈ Finset.range (m a), x a i) := by
  intro r hr
  refine (Late.budget hm hs hr
    (P := fun k v => RunsR (.rate v) ((S.index m).ctx k) _) hx).mono ?_
  rintro k ⟨_, hv, hmk, hbk, hxk, he⟩
  rw [he]
  exact RunsR.rate_sum_range hmk hbk (fun _ _ _ e _ hi hb =>
    hxk.lift (Late.ext_index_fiber e hi hb)) hv

namespace Late

private theorem sum_bound {d e : ℝ}
    (hm : ∀ᶠ a in S.l, ‖(m a : ℝ)‖ ≤ S.L a ^ d)
    (hx : ∀ᶠ z in (S.index m).l, ‖x z.1 z.2‖ ≤ (S.index m).L z ^ e) :
    ∀ᶠ a in S.l, ‖∑ i ∈ Finset.range (m a), x a i‖ ≤ S.L a ^ (d + e) := by
  filter_upwards [hm, S.eventually_index.mp hx] with a hma hxa
  rw [Real.rpow_add (S.L_pos a)]
  refine (norm_sum_le_of_le _ (n := fun _ => S.L a ^ e)
    (fun i hi => hxa i (Finset.mem_range.mp hi))).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hma) (S.pow_pos a e).le

theorem Moderate.sum_range (hm : S.Moderate (fun a => (m a : ℝ)))
    (hx : (S.index m).Moderate (fun z => x z.1 z.2)) :
    S.Moderate (fun a => ∑ i ∈ Finset.range (m a), x a i) := by
  obtain ⟨_, hd⟩ := hm
  obtain ⟨_, he⟩ := hx
  exact ⟨_, sum_bound hd he⟩

theorem Tiny.sum_range (hm : S.Moderate (fun a => (m a : ℝ)))
    (hx : (S.index m).Tiny (fun z => x z.1 z.2)) :
    S.Tiny (fun a => ∑ i ∈ Finset.range (m a), x a i) := by
  intro c
  obtain ⟨d, hd⟩ := hm
  rw [← add_sub_cancel d c]
  exact sum_bound hd (hx _)

theorem Near.sum_range (hm : S.Moderate (fun a => (m a : ℝ)))
    (h : (S.index m).Near (fun z => x z.1 z.2) (fun z => y z.1 z.2)) :
    S.Near (fun a => ∑ i ∈ Finset.range (m a), x a i)
      (fun a => ∑ i ∈ Finset.range (m a), y a i) := by
  have ht := h.tiny.of_le (Eventually.of_forall fun _ => (dist_eq_norm ..).ge)
  intro d
  refine (Tiny.sum_range (x := fun a i => x a i - y a i) hm ht (-d)).mono fun a ha => ?_
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  exact ha

end Late

variable [NormedSpace ℝ E] [Coord E]

/-- Cheap values may be summed over short ranges. -/
theorem Cheap.sum_range (hm : Free S m) (hs : S.Short m)
    (hx : Cheap (S.index m) (fun z => x z.1 z.2)) :
    Cheap S (fun a => ∑ i ∈ Finset.range (m a), x a i) := by
  obtain ⟨w, hw, he⟩ := hx.shadow
  exact of_shadow (hs.moderate.sum_range hx.moderate)
    (FreeR.sum_range (x := fun a i => w (a, i)) hm hs hw)
    (Late.Near.sum_range hs.moderate he)

/-! ### Automation -/

@[nc] theorem Free.sum_nat' {x : α → ℕ → ℕ} (hm : Free S m) (hs : S.Short m)
    (hx : S.Ext (S.index m) Prod.fst →
      Free (S.index m) Prod.snd → (S.index m).Short Prod.snd →
      (S.index m).Moderate (fun z => (z.2 : ℝ)) →
      Free (S.index m) (fun z => x z.1 z.2)) :
    Free S (fun a => ∑ i ∈ Finset.range (m a), x a i) :=
  Free.sum_nat hm hs (hx (.index S m) (.idx hs.moderate) hs.idx hs.idx.moderate)

@[nc] theorem Free.sum_int' {x : α → ℕ → ℤ} (hm : Free S m) (hs : S.Short m)
    (hx : S.Ext (S.index m) Prod.fst →
      Free (S.index m) Prod.snd → (S.index m).Short Prod.snd →
      (S.index m).Moderate (fun z => (z.2 : ℝ)) →
      Free (S.index m) (fun z => x z.1 z.2)) :
    Free S (fun a => ∑ i ∈ Finset.range (m a), x a i) :=
  Free.sum_int hm hs (hx (.index S m) (.idx hs.moderate) hs.idx hs.idx.moderate)

@[nc] theorem Cheap.sum_range' {x : α → ℕ → E} (hm : Free S m) (hs : S.Short m)
    (hx : S.Ext (S.index m) Prod.fst →
      Free (S.index m) Prod.snd → (S.index m).Short Prod.snd →
      (S.index m).Moderate (fun z => (z.2 : ℝ)) →
      Cheap (S.index m) (fun z => x z.1 z.2)) :
    Cheap S (fun a => ∑ i ∈ Finset.range (m a), x a i) :=
  Cheap.sum_range hm hs (hx (.index S m) (.idx hs.moderate) hs.idx hs.idx.moderate)

/-! ### Variants -/

/-- It suffices to compute after reindexing along an eventually surjective map. -/
theorem Cheap.of_pull {x : α → E} (p : β → α)
    (hp : ∀ᶠ a in S.l, a ∈ Set.range p)
    (h : Cheap (S.pull p) (fun b => x (p b))) :
    Cheap S x where
  moderate := by
    obtain ⟨d, hd⟩ := h.moderate
    rw [S.l_pull, eventually_comap] at hd
    refine ⟨d, (hd.and hp).mono ?_⟩
    rintro _ ⟨ha, b, rfl⟩
    exact ha b rfl
  approx r hr d := by
    filter_upwards [h.approx r hr d, S.eventually_l.mp hp] with k hx hp
    rcases ((S.ctx k).l).eq_or_neBot with hb | hne
    · exact ⟨fun _ => [], Runs.const _, by rw [hb]; exact eventually_bot⟩
    obtain ⟨w, hw, he⟩ := hx
    change (S.fiber k).NeBot at hne
    obtain ⟨_, b, _⟩ := hp.exists
    have : Nonempty β := ⟨b⟩
    obtain ⟨q, hq⟩ := Filter.skolem.mp hp
    have ht : Tendsto q (S.ctx k).l ((S.pull p).ctx k).l :=
      tendsto_comap_iff.mpr (tendsto_id.congr' (hq.mono fun _ => Eq.symm))
    refine ⟨_, hw.reindex ht (hq.mono fun _ => congrArg S.n)
      (hq.mono fun _ => congrArg S.inp) EventuallyEq.rfl, ?_⟩
    filter_upwards [ht.eventually he, hq] with a ha he
    change dist (x (p (q a))) _ ≤ (2 ^ S.n (p (q a)) : ℝ) ^ (-d) at ha
    rw [he] at ha
    exact ha

/-- Sum over a varying finite type, addressed by enumeration index. -/
theorem Cheap.sum_enum {J : α → Type} [∀ a, Fintype (J a)] {x : ∀ a, J a → E}
    (e : ∀ a, J a ≃ Fin (m a))
    (hm : Free S m) (hs : S.Short m)
    (hx : ∀ (T : Late κ (Σ a, J a)), S.Ext T Sigma.fst →
      Free T (fun z => (e z.1 z.2).val) →
      Cheap T (fun z => x z.1 z.2)) :
    Cheap S (fun a => ∑ i, x a i) := by
  let y (a : α) (i : ℕ) := if h : i < m a then x a ((e a).symm ⟨i, h⟩) else 0
  have hy a i : y a (e a i) = x a i := by
    dsimp only [y]
    rw [dite_eq_left (e a i).isLt, Fin.eta, Equiv.symm_apply_apply]
  refine (sum_range' (x := y) hm hs ?_).congr ?_
  · intro h hi _ _
    let p (z : Σ a, J a) := (z.1, (e z.1 z.2).val)
    have h' := Late.Ext.pull (S.index m) p
    refine of_pull p ?_ ((hx _ (h.trans h') (hi.lift h')).congr
      (Eventually.of_forall fun z => (hy z.1 z.2).symm))
    exact S.eventually_index.mpr (Eventually.of_forall fun a i hi =>
      ⟨⟨a, (e a).symm ⟨i, hi⟩⟩, Prod.ext rfl (congrArg Fin.val ((e a).apply_symm_apply _))⟩)
  · exact Eventually.of_forall fun a => by
      dsimp only
      rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp (e a)]
      simp only [hy]

/-- All prefix sums are available over the index context (including the full sum). -/
theorem Cheap.prefix_sums (hs : S.Short m)
    (hx : Cheap (S.index m) (fun z => x z.1 z.2)) :
    Cheap (S.index (fun a => m a + 1)) (fun z => ∑ i ∈ Finset.range z.2, x z.1 i) := by
  have h := hs.add (.const 1)
  refine sum_range' (.idx h.moderate) h.idx (fun e hi _ mi => ?_)
  refine hx.lift (((Late.Ext.index S _).trans e).of_index hi mi ?_)
  filter_upwards [e.tendsto.eventually Late.mem_index, Late.mem_index] with z hz hz'
  exact hz'.trans_le (Nat.le_of_lt_succ hz)

end OAI.MathematicalPhysics.NewtonianGravity.NC
