module

public import OAI.MathematicalPhysics.NewtonianGravity.Cocycle
public import OAI.MathematicalPhysics.NewtonianGravity.Poincare
import OAI.MathematicalPhysics.NewtonianGravity.Two.Power

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

open Symp Filter
open scoped ContDiff Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

set_option maxSynthPendingDepth 3

/-! ## Abstract argument to reserve controls -/

namespace Reserve

variable {C Slot E F : Type*}
variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable (center : Slot → C) (f : Slot → E)

def Gives (s : Finset C) (x : E) : Prop :=
  ∃ a : C → Slot, (∀ c ∈ s, center (a c) = c) ∧ ∑ c ∈ s, f (a c) = x

omit [Module ℝ E] in
lemma combine [DecidableEq C] {s t : Finset C} (hst : Disjoint s t) {x y : E}
    (hx : Gives center f s x) (hy : Gives center f t y) : Gives center f (s ∪ t) (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  let w c := if c ∈ s then a c else b c
  have hs c (hc : c ∈ s) : w c = a c := ite_eq_left hc
  have ht c (hc : c ∈ t) : w c = b c := ite_eq_right (fun h => Finset.disjoint_left.mp hst h hc)
  refine ⟨w, fun c hc => ?_, ?_⟩
  · rcases Finset.mem_union.mp hc with h|h
    · rw [hs c h, ha c h]
    · rw [ht c h, hb c h]
  · rw [Finset.sum_union hst, Finset.sum_congr rfl (fun c hc => congrArg f (hs c hc)),
      Finset.sum_congr rfl (fun c hc => congrArg f (ht c hc))]

variable (L : E →ₗ[ℝ] F)

/-- `L` represents observing through the new order. -/
def Covers : Prop :=
  ∀ avoid : Finset C, ∃ s, Disjoint s avoid ∧
    ∀ x, ∃ y, Gives center f s y ∧ L y = L x

def Line (c : C) (v : F) : Prop :=
  ∃ b, ∀ t : ℝ, ∃ a, center a = c ∧ L (f a) = L b + t • v

variable [Nonempty Slot]

omit [Module ℝ E] in
lemma gives_empty : Gives center f ∅ 0 :=
  ⟨fun _ => Classical.ofNonempty, fun _ h => (Finset.notMem_empty _ h).elim,
   Finset.sum_empty⟩

lemma base : Covers center f (0 : E →ₗ[ℝ] F) :=
  fun _ => ⟨∅, Finset.disjoint_empty_left _, fun _ => ⟨0, gives_empty .., rfl⟩⟩

open Module in
lemma extend (hfin : FiniteDimensional ℝ L.range)
    {L₀ : E →ₗ[ℝ] F} (prev : Covers center f L₀)
    (h : ∀ (avoid : Finset C) (D : Submodule ℝ F),
      (∀ c ∉ avoid, ∀ v, Line center f L c v → v ∈ D) →
      ∀ x, L₀ x = 0 → L x ∈ D) :
    Covers center f L := by
  classical
  intro avoid
  -- Maximal dimension of planes we can sweep out without hitting `avoid`.
  let good (D : Submodule ℝ F) :=
    ∃ s b, Disjoint s avoid ∧ ∀ v ∈ D, ∃ y, Gives center f s y ∧ L y = L b + v
  have bot : good ⊥ := by
    refine ⟨∅, 0, Finset.disjoint_empty_left _, fun v hv => ⟨0, gives_empty .., ?_⟩⟩
    rw [Submodule.mem_bot ℝ |>.mp hv, add_zero]
  have le_range (D) (hd : good D) : D ≤ L.range := by
    obtain ⟨s, b, -, hh⟩ := hd
    intro v hv
    obtain ⟨y, -, hy⟩ := hh v hv
    exact ⟨y - b, by rw [map_sub, hy, add_sub_cancel_left]⟩
  let dims := (fun D : Submodule ℝ F => finrank ℝ D) '' {D | good D}
  have hb : BddAbove dims :=
    ⟨_, by rintro _ ⟨D, hd, rfl⟩; exact Submodule.finrank_mono (le_range D hd)⟩
  obtain ⟨D, hd, he⟩ := Nat.sSup_mem (s := dims) ⟨_, ⊥, bot, rfl⟩ hb
  have hmax (D') (hd' : good D') (hle : D ≤ D') : D = D' :=
    have := Submodule.finiteDimensional_of_le (le_range D' hd')
    Submodule.eq_of_le_of_finrank_le hle ((le_csSup hb ⟨D', hd', rfl⟩).trans he.ge)
  obtain ⟨s, b, hs, ht⟩ := show good D from hd

  -- Any line away from both finite sets could be added; hence its direction
  -- is already in D. So D spans everything lost by the old observation.
  have span : ∀ x, L₀ x = 0 → L x ∈ D := by
    apply h (s ∪ avoid)
    intro c hc v hv
    have hcs : Disjoint s {c} := Finset.disjoint_singleton_right.mpr
      (fun hc' => hc (Finset.mem_union_left _ hc'))
    have hca : Disjoint {c} avoid := Finset.disjoint_singleton_left.mpr
      (fun hc' => hc (Finset.mem_union_right _ hc'))
    suffices hg : good (D ⊔ ℝ ∙ v) by
      rw [hmax _ hg le_sup_left]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    obtain ⟨z, hz⟩ := hv
    refine ⟨s ∪ {c}, b + z, Finset.disjoint_union_left.mpr ⟨hs, hca⟩, fun u hu => ?_⟩
    obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw'
    obtain ⟨y, hy, hy'⟩ := ht w hw
    obtain ⟨a, ha, ha'⟩ := hz r
    have one : Gives center f {c} (f a) :=
      ⟨fun _ => a, fun _ h => ha.trans (Finset.mem_singleton.mp h).symm, Finset.sum_singleton ..⟩
    refine ⟨_, combine center f hcs hy one, ?_⟩
    rw [map_add, map_add, hy', ha', add_add_add_comm]

  -- With s reserved, set old observation. Then tune s.
  obtain ⟨t, hdj, he⟩ := prev (s ∪ avoid)
  obtain ⟨hst, hta⟩ := Finset.disjoint_union_right.mp hdj
  refine ⟨t ∪ s, Finset.disjoint_union_left.mpr ⟨hta, hs⟩, fun x => ?_⟩
  obtain ⟨y, hy, hy'⟩ := he (x - b)
  have e : L₀ (x - b - y) = 0 := by rw [map_sub, hy', sub_self]
  obtain ⟨z, hz, hz'⟩ := ht _ (span _ e)
  refine ⟨_, combine center f hst hy hz, ?_⟩
  rw [map_add, hz', map_sub, map_sub]
  abel

omit [Nonempty Slot] in
lemma realize [Infinite C] (hc : Function.Surjective center) (h : Covers center f L) :
    ∀ᶠ n in atTop, ∀ x, ∃ a : Fin n → Slot, Function.Injective (center ∘ a) ∧
      L (∑ i, f (a i)) = L x := by
  classical
  choose g hg using hc
  obtain ⟨s, -, hs⟩ := h ∅
  refine (eventually_ge_atTop s.card).mono fun n hn x => ?_
  obtain ⟨t, hst, ht⟩ := Infinite.exists_superset_card_eq s n hn
  let w := ∑ c ∈ t \ s, f (g c)
  have hw : Gives center f (t \ s) w := ⟨g, fun c _ => hg c, rfl⟩
  obtain ⟨y, hy, hy'⟩ := hs (x - w)
  have hsum := combine center f Finset.disjoint_sdiff hy hw
  rw [Finset.union_sdiff_of_subset hst] at hsum
  obtain ⟨a, ha, he⟩ := hsum
  let e := (Finset.equivFinOfCardEq ht).symm
  refine ⟨fun i => a (e i), fun i j hij => e.injective (Subtype.ext
    (((ha _ (e i).property).symm.trans hij).trans (ha _ (e j).property))), ?_⟩
  have hz := e.sum_comp (fun c => f (a c))
  rw [Finset.univ_eq_attach, Finset.sum_attach t (fun c => f (a c)), he] at hz
  rw [hz, map_add, hy', map_sub, sub_add_cancel]

end Reserve

variable {d k : ℕ}

local notation "VF" => PC d → PC d

/-! ## Effect of a power shear -/

namespace Control

open Asymptotics

def ray (k : ℕ) (v : PC d) : VF :=
  fun x => (std d v x)^k • v

lemma poly_ray (k : ℕ) (v : PC d) : IsPoly k (ray k v) :=
  (((IsPoly.linear (std d v)).pow k).mono (one_mul k).le).smul_const _

lemma top_term (v : PC d) {a : PC d → ℝ} (ha : ContDiff ℝ k a) :
    taylor k (fun x => a x • ray k v x) 0 = a 0 • ray k v := by
  have hO : ray k v =O[𝓝 0] fun x => ‖x‖ ^ k := by
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
    exact (L.isBigO_comp _ _).trans (((std d v).isBigO_comp id _).norm_right.pow k)
  let p : Jet k (PC d) (PC d) := ⟨_, (poly_ray k v).const_smul (a 0)⟩
  have h := jet_eq_iff (x := 0) (ha.smul (poly_ray k v).contDiff).contDiffAt p
  apply congrArg DFunLike.coe ∘ h.mpr
  change (fun x => a (0+x) • ray k v (0+x) - a 0 • ray k v x) =o[𝓝 0] _
  simp only [zero_add, ← sub_smul]
  have ha0 : Tendsto (fun x => a x - a 0) (𝓝 0) (𝓝 0) :=
    (sub_self (a 0)) ▸ ((ha.continuous.tendsto 0).sub_const _)
  simpa only [one_smul] using ((isLittleO_one_iff ℝ).mpr ha0).smul_isBigO hO

lemma advance (v : PC d) {X Y : VF} (hX : ContDiff ℝ k X)
    {a : PC d → ℝ} (ha : ContDiff ℝ k a)
    (h : ∀ x, Y x = X x + a x • ray k v x) :
    taylor k Y 0 = taylor k X 0 + a 0 • ray k v := by
  rw [funext h, ← top_term v ha]
  exact funext (taylor_add hX.contDiffAt (ha.smul (poly_ray k v).contDiff).contDiffAt)

open ContinuousLinearMap in
lemma shear_deriv (v : PC d) {t b : ℝ} (hb : b * (k+1 : ℕ) = -t)
    {g : VF} (hg : ∀ x, g x = x + (b * std d v x ^ (k+1)) • v)
    (x y : PC d) :
    fderiv ℝ g x y = y - (t * std d v y) • ray k v x := by
  have hD := (hasFDerivAt_id x).add ((((hasDerivAt_pow (k+1) _).const_mul b).comp_hasFDerivAt x
    (std d v).hasFDerivAt).smul_const v)
  change HasFDerivAt (fun x => x + (b * std d v x ^ (k+1)) • v) _ x at hD
  rw [← show g = _ from funext hg] at hD
  rw [hD.fderiv, add_apply, id_apply, smulRight_apply, smul_apply, smul_eq_mul,
    Nat.add_sub_cancel, ← mul_assoc, hb, mul_right_comm, neg_mul, neg_mul, neg_smul, ray,
    smul_smul, sub_eq_add_neg]

lemma shear (hd : 2 ≤ d) (k : ℕ) (v : PC d) (t : ℝ) :
    ∃ w : Word d, w.equiv 0 = 0 ∧ ∀ X : VF, ContDiff ℝ k X →
      taylor k (readField w.equiv X) 0 =
        taylor k X 0 + (t * std d v (X 0)) • ray k v := by
  let b := -t / (k+1 : ℕ)
  have hb : b * (k+1 : ℕ) = -t := div_mul_cancel₀ _ (by positivity)
  obtain ⟨w, hw⟩ := Word.exists_power hd v (k+1) b
  let g := w.equiv
  change ∀ x, g x = _ at hw
  have h0 : g 0 = 0 := by
    rw [hw, map_zero, pow_succ, mul_zero, mul_zero, zero_smul, add_zero]
  refine ⟨w, h0, fun X hX => ?_⟩
  have hr : Ratio g 1 := w.isChart
  have hjet : jet k g 0 = jet k id 0 := by
    have h := advance v (X := id) (Y := g) (a := fun x => b * std d v x)
      (k := k) contDiff_id (contDiff_const.mul (std d v).contDiff)
      (fun x => by rw [hw, ray, smul_smul, pow_succ', ← mul_assoc]; rfl)
    simp only [map_zero, mul_zero, zero_smul, add_zero] at h
    exact DFunLike.coe_injective h
  have ht : taylor k (X ∘ g) 0 = taylor k X 0 := by
    have h : jet k (fun x => X (g x)) 0 = jet k X 0 := by
      rw [jet_comp hr.contDiff.contDiffAt hX.contDiffAt, hjet, h0]
      exact (jet_comp contDiffAt_id hX.contDiffAt).symm
    exact congrArg DFunLike.coe h
  let Y := readField g X
  have he (x) : Y x = X (g x) + (t * std d v (Y x)) • ray k v x := by
    have hy : fderiv ℝ g x (Y x) = X (g x) := fderiv_rightInverse hr x _
    rwa [shear_deriv v hb hw, sub_eq_iff_eq_add] at hy
  have hz : std d v (Y 0) = std d v (X 0) := by
    rw [he, h0, ray, map_add, map_smul, map_smul, (isSymp_std _).skew.self, smul_zero,
      smul_zero, add_zero]
  rw [← hz, ← ht]
  exact advance v (a := fun x => t * std d v (Y x)) (hX.comp hr.contDiff)
    (contDiff_const.mul ((std d v).contDiff.comp (ContDiff.readField hX hr))) he

/-! ## Values → directions -/

lemma align (c : PC d) {v u : PC d} (hv : v ≠ 0) (hu : u ≠ 0) :
    ∃ w : Word d, w.equiv 0 = c ∧ ∀ X : VF,
      std d v (readField w.equiv X 0) = std d u (X c) := by
  obtain ⟨p, hp, L, hL⟩ := Word.exists_linear_word hv hu
  let w : Word d := p ++ Word.translate c
  have hw : w.act = fun x => L x + c := funext fun _ =>
    (Word.act_append ..).trans (by rw [Word.act_translate, hL])
  have h0 : w.equiv 0 = c := by
    change w.act 0 = c
    simp only [hw, map_zero, zero_add]
  have he : fderiv ℝ w.act 0 v = u := by
    rw [hw, fderiv_add_const, L.hasFDerivAt.fderiv, ← hL, hp]
  refine ⟨w, h0, fun X => ?_⟩
  have hX : fderiv ℝ w.act 0 (readField w.equiv X 0) = X (w.equiv 0) :=
    fderiv_rightInverse w.isChart 0 _
  rw [← w.preserves 0, hX, he, h0]

variable {σ ι : Type} [Fintype ι]

/-- Inputs for additive control. No common linear dependence. -/
public structure Free (F : σ → ι → VF) (χ : σ → ι → ℝ) : Prop where
  rate : ∀ s i, HasRate (F s i) (χ s i)
  sep (a : ι → ℝ) : (∀ s, ∑ i, a i • F s i = 0) → a = 0

variable {F : σ → ι → PC d → PC d} {χ : σ → ι → ℝ}

/-- Scalar test vectors from field values span. -/
lemma values [Nontrivial (PC d)] (h : Free F χ) (avoid : Finset (PC d))
    (a : ι → ℝ)
    (ha : ∀ s, ∀ c ∉ avoid, ∀ u : PC d, u ≠ 0 →
      ∑ i, a i * std d u (F s i c) = 0) : a = 0 := by
  refine h.sep a (fun s => ?_)
  let X := ∑ i, a i • F s i
  have hc : Continuous X := by
    simp only [X, Finset.sum_fn]
    exact continuous_finsetSum _ (fun i _ => (h.rate s i).smooth.continuous.const_smul _)
  have hz (c) (hc : c ∉ avoid) : X c = 0 := by
    refine (isSymp_std _).ext_left fun u => ?_
    rw [map_zero]
    by_cases hu : u = 0
    · rw [hu, map_zero]; rfl
    simp only [X, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
    exact ha s c hc u hu
  funext x
  have he : ∀ᶠ c in (𝓝[≠] x), c ∉ avoid := nhdsNE_le_cofinite x
    (show (avoid : Set (PC d))ᶜᶜ |>.Finite from by rw [compl_compl]; exact avoid.finite_toSet)
  exact tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto _).mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds (he.mono hz)

end Control

public abbrev HamSpace (d : ℕ) := ↥(hamSubmodule (std d))

public lemma hamiltonian (X : HamSpace d) : IsHam (std d) X.val :=
  mem_hamSubmodule.mp X.property

public lemma to_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞)))

public lemma ham_contDiff (k : ℕ) (X : HamSpace d) : ContDiff ℝ k X.val :=
  (hamiltonian X).smooth.of_le (to_infty _)

/-- Observation through a given order at zero. -/
@[expose] public def through (k : ℕ) : HamSpace d →ₗ[ℝ] hamJets d k where
  toFun X := ⟨jet k X.val 0, (hamiltonian X).taylor k 0⟩
  map_add' X Y :=
    Subtype.ext (jet_add (ham_contDiff k X).contDiffAt (ham_contDiff k Y).contDiffAt)
  map_smul' c X := Subtype.ext (jet_const_smul c (ham_contDiff k X).contDiffAt)

public lemma through_surjective (k : ℕ) : Function.Surjective (through (d := d) k) :=
  fun p => ⟨⟨p.val, mem_hamSubmodule.mpr p.property⟩, Subtype.ext p.val.jet_zero⟩

namespace Control

variable {σ ι : Type}

def grade (k : ℕ) : (ι → HamSpace d) →ₗ[ℝ] ι → VF :=
  fields ∘ₗ LinearMap.pi (fun i => through k ∘ₗ LinearMap.proj i)

lemma finite_grade [Fintype ι] (k : ℕ) :
    FiniteDimensional ℝ (grade (ι := ι) (d := d) k).range :=
  Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)

def center (a : σ × Word d) : PC d := a.2.equiv 0

variable [Fintype ι] {F : σ → ι → PC d → PC d} {χ : σ → ι → ℝ}
variable (h : Free F χ)

include h in
@[expose] public def effect (a : σ × Word d) (i : ι) : HamSpace d :=
  ⟨readField a.2.equiv (F a.1 i) - χ a.1 i • euler,
    mem_hamSubmodule.mpr ((h.rate a.1 i).readField a.2.isChart).ham⟩

lemma effect_grade (a) (i : ι) (k : ℕ) :
    grade k (effect h a) i =
      taylor k (readField a.2.equiv (F a.1 i)) 0 - taylor k (χ a.1 i • euler) 0 :=
  congrArg DFunLike.coe (jet_sub
    (((h.rate a.1 i).readField a.2.isChart).smooth.of_le (to_infty k)).contDiffAt
    (contDiff_euler.const_smul (χ a.1 i)).contDiffAt)

/-- One slot provides a whole line through order k. -/
lemma line (hd : 2 ≤ d) (s : σ) (c : PC d) (v u : PC d) (hv : v ≠ 0) (hu : u ≠ 0) :
    Reserve.Line center (effect h) (grade k) c
      (fun i => std d u (F s i c) • ray k v) := by
  obtain ⟨w, hc, hw⟩ := align c hv hu
  refine ⟨effect h (s, w), fun t => ?_⟩
  obtain ⟨p, hp, hp'⟩ := shear hd k v t
  refine ⟨(s, p ++ w), ?_, funext fun i => ?_⟩
  · rw [center, Word.equiv_append, Equiv.trans_apply, hp, hc]
  have hr := ((h.rate s i).readField w.isChart).smooth.of_le (to_infty k)
  simp only [Pi.add_apply, Pi.smul_apply, effect_grade, Word.equiv_append,
    readField_trans p.isChart w.isChart, hp' _ hr, hw, smul_smul]
  exact add_sub_right_comm ..

lemma span_family {V : Type} [AddCommGroup V] [Module ℝ V]
    (D : Submodule ℝ (ι → V)) (S : Set V)
    (h : ∀ v ∈ S, v ≠ 0 → ∀ a : ι → ℝ,
      (∀ b : ι → ℝ, (fun i => b i • v) ∈ D → ∑ i, a i * b i = 0) → a = 0)
    (X : ι → V) (hx : ∀ i, X i ∈ Submodule.span ℝ S) : X ∈ D := by
  classical
  by_contra hn
  obtain ⟨L, hX, hL⟩ := Submodule.exists_le_ker_of_notMem hn
  let P i := L ∘ₗ LinearMap.single ℝ (fun _ => V) i
  have val (b) : L b = ∑ i, P i (b i) :=
    (congrArg L (Finset.univ_sum_single b).symm).trans (map_sum ..)
  have rays (v) (hv : v ∈ S) : (fun i => P i v) = 0 := by
    by_cases hz : v = 0
    · exact funext fun i => hz.symm ▸ map_zero (P i)
    refine h v hv hz _ fun b hb => ?_
    have he := LinearMap.mem_ker.mp (hL hb)
    rw [val] at he
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
    rw [map_smul, smul_eq_mul, mul_comm]
  apply hX
  rw [val]
  refine Finset.sum_eq_zero fun i _ => LinearMap.mem_ker.mp ?_
  have hr : Submodule.span ℝ S ≤ (P i).ker :=
    Submodule.span_le.mpr (fun v hv => LinearMap.mem_ker.mpr (congrFun (rays v hv) i))
  exact hr (hx i)

lemma directions (hd : 2 ≤ d) (avoid : Finset (PC d)) (D : Submodule ℝ (ι → VF))
    (hD : ∀ c ∉ avoid, ∀ v, Reserve.Line center (effect h) (grade k) c v → v ∈ D)
    (X : ι → HamSpace d) : (fun i => hom k (X i).val 0) ∈ D := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  refine span_family D _ ?_ _ (fun i =>
    ((hamiltonian (X i)).hom k 0).mem_span (isSymp_std _) (hom_isHom ..))
  rintro _ ⟨v, rfl⟩ hz a ha
  have hv : v ≠ 0 := by
    rintro rfl
    exact hz (funext fun _ => smul_zero _)
  exact values h avoid a fun s c hc u hu => ha _ (hD _ hc _ (line h hd s c v u hv hu))

variable [Nonempty σ]

lemma covers (hd : 2 ≤ d) (k : ℕ) :
    Reserve.Covers center (effect h) (grade k) := by
  induction k with
  | zero =>
    refine Reserve.extend _ _ _ (finite_grade _) (Reserve.base _ _) ?_
    intro avoid D hD X _
    have e : grade 0 X = (fun i => hom 0 (X i).val 0) :=
      funext fun i => funext fun v =>
        (taylor_zero (X i).val 0 v).trans (hom_zero ..).symm
    rw [e]
    exact directions h hd avoid D hD X
  | succ k ih =>
    refine Reserve.extend _ _ _ (finite_grade _) ih ?_
    intro avoid D hD X hX
    have e : grade (k+1) X = grade k X + (fun i => hom (k+1) (X i).val 0) :=
      funext fun i => funext (taylor_succ k (X i).val 0)
    rw [e, hX, zero_add]
    exact directions h hd avoid D hD X

/-- Prescribe arbitrary Hamiltonian jets by the sum of readings (less the
contributions of the rates on Euler). -/
public theorem Free.control (hd : 2 ≤ d) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ Z : ι → hamJets d k,
      ∃ a : Fin n → σ × Word d, Function.Injective (fun j => (a j).2.act 0) ∧
        ∀ i, ∑ j, through k (effect h (a j) i) = Z i := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hc : Function.Surjective (center (σ := σ) (d := d)) :=
    fun c => ⟨(Classical.ofNonempty, Word.translate c),
      (Word.act_translate c 0).trans (zero_add _)⟩
  refine (Reserve.realize _ _ _ hc (covers h hd k)).mono fun n hn Z => ?_
  choose X hX using fun i => through_surjective k (Z i)
  obtain ⟨a, ha, he⟩ := hn X
  refine ⟨a, ha, fun i => ?_⟩
  rw [← hX i, ← map_sum, ← Finset.sum_apply]
  exact Subtype.ext (DFunLike.coe_injective (congrFun he i))

end Control

/-! ## Packet layouts -/

/-- Summed reading on one packet; remove the conformal contribution. -/
@[expose] public def Layout.total (l : Layout d) (Y : VF) (χ : ℝ) : VF :=
  ∑ j, (readField (l.h j).equiv Y - χ • euler)

/-- Exact cancellation in the packet geometry, through order k for conformal
polynomial fields of degree m or less. -/
@[expose] public def Layout.Cancels (l : Layout d) (k m : ℕ) : Prop :=
  ∀ {Y χ}, IsPoly m Y → HasRate Y χ → jet k (l.total Y χ) 0 = 0

namespace Control

variable {m : ℕ}

def scalarPart : rateJets d m →ₗ[ℝ] ℝ where
  toFun p := p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma field_ker (i : Fin d) (p : rateJets d m) (h : fieldPart p = 0) : p = 0 := by
  have hu (t : Tick d) : readField t.equiv (fieldPart p) - fieldPart p = fun _ => 0 := by
    rw [h, map_zero, sub_zero]
    rfl
  refine Subtype.ext (Prod.ext (DFunLike.coe_injective h) ?_)
  rw [calibrate i p.val.1.poly p.property (hu _) (hu _)]
  change 4 * (0 + 0) = (0 : ℝ)
  rw [add_zero, mul_zero]

def pull (w : Word d) : rateJets d m →ₗ[ℝ] HamSpace d :=
  (readField w.equiv ∘ₗ fieldPart - LinearMap.smulRight scalarPart euler).codRestrict _
    (fun p => mem_hamSubmodule.mpr ((show HasRate (fieldPart p) (scalarPart p)
      from p.property).readField w.isChart).ham)

open Module in
lemma layouts (hd : 2 ≤ d) (k m : ℕ) :
    ∀ᶠ n in atTop, ∃ l : Layout d, l.n = n ∧ l.Cancels k m := by
  let b := finBasis ℝ (rateJets d m)
  have hf : Free (fun _ : Unit => fun i => fieldPart (b i))
      (fun _ => fun i => scalarPart (b i)) := by
    refine ⟨fun _ i => (b i).property, fun a ha => ?_⟩
    have hz : ∑ i, a i • b i = 0 := by
      apply field_ker ⟨0, lt_of_lt_of_le (by decide) hd⟩
      simpa only [map_sum, map_smul] using ha ()
    rw [← b.repr_sum_self a, hz, map_zero]
    rfl
  refine (hf.control hd k).mono fun n hn => ?_
  obtain ⟨a, ha, h⟩ := hn 0
  let l : Layout d := ⟨n, fun j => (a j).2, ha⟩
  let T : rateJets d m →ₗ[ℝ] HamSpace d := ∑ j, pull (l.h j)
  have ht : through k ∘ₗ T = 0 := by
    refine b.ext fun i => ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.sum_apply, map_sum]
    exact h i
  refine ⟨l, rfl, fun {Y χ} hy hr => ?_⟩
  let p : rateJets d m := ⟨(⟨Y, hy⟩, χ), hr⟩
  have e : l.total Y χ = (T p).val := by
    rw [LinearMap.sum_apply, Submodule.coe_sum]
    rfl
  rw [e]
  exact congrArg Subtype.val (LinearMap.congr_fun ht p)

end Control

public theorem cancelling_pair (hd : 2 ≤ d) (k m : ℕ) :
    ∃ L : Bool → Layout d, 2 ≤ (L false).n ∧ (L true).n = (L false).n + 1 ∧
      ∀ p, (L p).Cancels k m := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (Control.layouts hd k m)
  obtain ⟨l, hl, cl⟩ := hn (n + 2) (Nat.le_add_right ..)
  obtain ⟨u, hu, cu⟩ := hn (n + 3) (Nat.le_add_right ..)
  exact ⟨fun p => cond p u l,
    show 2 ≤ l.n by rw [hl]; exact Nat.le_add_left ..,
    show u.n = l.n + 1 by rw [hl, hu],
    fun | false => cl | true => cu⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
