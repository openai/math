module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Local
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import Mathlib.Analysis.Normed.Field.Approximation

/-! # Weak approximation for local patterns of roots -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Construction

open BSD Abelian Polynomial
open scoped Classical

variable {K : Base} [NumberField K] {n : ℕ}
local notation "E" => AlgebraicClosure K

variable (n) in
structure Pattern (v : FPlace K) where
  roots : Finset E
  size : roots.card = n
  perm (g : GalAbs K) : g ∈ v.decomp → ∀ x ∈ roots, g x ∈ roots

abbrev Poly (K : Base) (n : ℕ) := MonicDegreeEq K n

def extend (f : Poly K n) : MonicDegreeEq E n := f.map (algebraMap K E)

def roots (f : Poly K n) : Finset E := (extend f).val.roots.toFinset

omit [NumberField K] in
lemma mem {f : Poly K n} (x) : x ∈ roots f ↔ aeval x f.val = 0 := by
  rw [roots, Multiset.mem_toFinset, mem_roots (extend f).monic.ne_zero, IsRoot]
  rw [← eval_map_algebraMap]; rfl

omit [NumberField K] in
lemma perm (f : Poly K n) (g : GalAbs K) {x} (hx : x ∈ roots f) : g x ∈ roots f := by
  rw [mem, aeval_algHom_apply, (mem x).mp hx, map_zero]

variable {v : FPlace K} (P : Pattern n v)

def target : MonicDegreeEq E n :=
  .mk (∏ x ∈ P.roots, (X - C x)) (monic_prod_of_monic _ _ fun x _ => monic_X_sub_C x) (by
    rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)]
    simp [P.size])

lemma zero {x} (hx : x ∈ P.roots) : (target P).val.eval x = 0 := by
  change eval x (∏ y ∈ P.roots, (X - C y)) = 0
  rw [eval_prod]
  exact Finset.prod_eq_zero hx (by simp)

lemma fixed (g : GalAbs K) (hg : g ∈ v.decomp) (i) :
    g ((target P).val.coeff i) = (target P).val.coeff i := by
  have eq : (target P).val.map g.toRingHom = (target P).val := by
    change (Polynomial.mapRingHom _ (∏ x ∈ P.roots, (X - C x))) = ∏ x ∈ P.roots, (X - C x)
    rw [map_prod]
    exact Finset.prod_bij (fun x _ => g x) (P.perm g hg) (fun _ _ _ _ h => g.injective h)
      (fun x hx => ⟨_, P.perm g⁻¹ (v.decomp.inv_mem hg) _ hx, g.apply_symm_apply x⟩)
      (by simp)
  exact (coeff_map _ i).symm.trans (congrArg (·.coeff i) eq)

def Matches (f : Poly K n) : Prop :=
  ∃ e : P.roots ≃ roots f, ∀ g ∈ v.decomp, ∀ x, ∀ y, (g : GalAbs K) x.val = y.val →
    g (e x).val = (e y).val

open scoped Topology
open Filter

lemma corresponds (hn : 0 < n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Poly K n,
      (∀ i, v.absClosure ((extend f).val.coeff i - (target P).val.coeff i) < ε) →
      Matches P f := by
  let := v.absClosure.toNormedField
  let b (x : E) (r : ℝ) := (((n : ℝ) + 1) * r) ^ ((n : ℝ)⁻¹) * max ‖x‖ 1
  have lim (x) : Tendsto (b x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (b x) := by
      unfold b
      exact ((Real.continuous_rpow_const (by positivity)).comp (continuous_const.mul continuous_id')).mul continuous_const
    have h0 : b x 0 = 0 := by
      dsimp [b]
      rw [mul_zero, Real.zero_rpow (by positivity), zero_mul]
    have t := h.tendsto 0; rw [h0] at t; exact t.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x y : P.roots, x ≠ y →
      b x r + b y r < dist x.val y.val := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => eventually_all.mpr fun h => ?_
    exact ((lim x).add (lim y)).eventually (gt_mem_nhds (by simpa using dist_pos.mpr h))
  obtain ⟨ε, hε, he⟩ := (Eventually.and (f := 𝓝[>] (0:ℝ)) (p := fun r => 0 < r) self_mem_nhdsWithin ev).exists

  refine ⟨ε, hε, fun f hf => ?_⟩
  have near (x : P.roots) : ∃ y : roots f, dist x.val y.val < b x ε := by
    obtain ⟨y, hy, hd⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt hε (zero P x.property)
      (target P).monic (extend f).monic ((extend f).natDegree.trans (target P).natDegree.symm)
      hf (IsAlgClosed.splits _)
    rw [(target P).natDegree] at hd
    exact ⟨⟨_, Multiset.mem_toFinset.mpr hy⟩, by rw [dist_eq_norm_sub]; exact hd⟩
  choose g hg using near
  have unique (x y : P.roots) (hy : dist y.val (g x).val < b y ε) : x = y := by
    by_contra h
    rw [dist_comm] at hy
    exact (he x y h).not_ge ((dist_triangle _ _ _).trans (add_lt_add (hg x) hy).le)

  have inj : Function.Injective g := fun x y h => unique x y (by rw [h]; exact hg y)
  have card : (roots f).card ≤ n :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (extend f).natDegree.le)
  have bij := (Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,
    le_antisymm (Fintype.card_le_of_injective g inj) (by simpa [P.size])⟩
  refine ⟨Equiv.ofBijective g bij, fun σ hσ x y hxy => ?_⟩
  obtain ⟨z, hz⟩ := bij.2 ⟨_, perm f σ (g x).property⟩
  have eq : σ (g x) = (g z).val := (congrArg Subtype.val hz).symm
  have hnorm (w) : ‖σ w‖ = ‖w‖ := v.mem_decomp_iff.mp hσ w
  rw [← unique z y (by
    unfold b
    rw [← hxy, ← eq, dist_eq_norm_sub, ← map_sub, hnorm, hnorm, ← dist_eq_norm_sub]
    exact hg x)]
  exact eq

variable {I : Type} [Finite I] (w : I → FPlace K) (hw : Function.Injective w)
include hw

open scoped LocalNorm in
lemma approximate (x : I → E)
    (h : ∀ i, ∀ σ ∈ (w i).decomp, σ (x i) = x i)
    (ε : I → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ a : K, ∀ i, (w i).absClosure (algebraMap K E a - x i) < ε i := by
  have localize (i) : ∃ y : (w i).Completion,
      algebraMap _ _ y = (w i).prolong (x i) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (fun σ => by
      rw [← FPlace.loc_apply, h i ((w i).loc σ) ⟨σ, rfl⟩])
  choose y hy using localize
  obtain ⟨a, ha⟩ := (FPlace.denseRange_pi w hw).exists_mem_open
    (isOpen_iInter_of_finite fun i =>
      (Metric.isOpen_ball (x := y i) (ε := ε i)).preimage (continuous_apply i))
    ⟨y, Set.mem_iInter.mpr fun i => Metric.mem_ball_self (hε i)⟩
  refine ⟨a, fun i => ?_⟩
  rw [FPlace.absClosure_apply, map_sub, AlgHom.commutes, ← hy,
    IsScalarTower.algebraMap_apply _ (w i).Completion, ← map_sub,
    norm_algebraMap', ← dist_eq_norm_sub]
  exact Set.mem_iInter.mp ha i

lemma simultaneous (ps : ∀ i, Pattern n (w i)) (hn : 0 < n) :
    ∃ f, ∀ i, Matches (ps i) f := by
  choose ε he hf using fun i => corresponds (ps i) hn
  choose a ha using fun j => approximate w hw (fun i => (target (ps i)).val.coeff j)
    (fun i σ h => fixed _ σ h j) ε he
  let p : K[X] := (∑ j ∈ Finset.range n, monomial j (a j)) + X ^ n
  have coeff (j) : p.coeff j = (if j < n then a j else 0) + (if j = n then 1 else 0) := by
    simp [p, finsetSum_coeff, coeff_monomial, coeff_X_pow]
  let f : Poly K n := ⟨p, by simp [coeff], fun i h => by simp [coeff, h.ne', h.not_gt]⟩
  refine ⟨f, fun i => hf i f fun j => ?_⟩
  by_cases h : j < n
  · change (w i).absClosure ((p.map _).coeff j - _) < _
    rw [coeff_map, coeff, _root_.ite_eq_left h, _root_.ite_eq_right h.ne, add_zero]
    exact ha j i
  · rw [(extend f).coeff_of_ge _ (le_of_not_gt h), MonicDegreeEq.coeff_of_ge _ _ (le_of_not_gt h),
      sub_self, map_zero]
    exact he i

omit hw

open BSD.Common

lemma decomp_perm (S : Finset E)
    (hi : ∀ g ∈ v.inertia, ∀ x ∈ S, g x ∈ S)
    (hf : ∀ x ∈ S, v.arithFrob x ∈ S) :
    ∀ g ∈ v.decomp, ∀ x ∈ S, g x ∈ S := by
  rintro _ ⟨g, rfl⟩
  change ∀ x ∈ S, v.loc g x ∈ S
  refine GalAbs.local_induction g (fun τ h => hi (v.loc τ) ⟨τ, h, rfl⟩) hf ?_ ?_
  · intro τ σ hτ hσ x hx
    rw [map_mul]
    exact hτ _ (hσ _ hx)
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  simp only [_root_.Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    S.finite_toSet.isClosed.preimage ((gal_continuous_eval x).comp v.loc.continuous)

variable (v)

lemma cyclic (hn : 2 ≤ n) :
    ∃ P : Pattern n v, 0 ∉ P.roots ∧
      (∀ g ∈ v.inertia, ∀ a ∈ P.roots, g a = a) ∧
      ∀ x ∈ P.roots, ∀ y ∈ P.roots, ∃ g ∈ v.decomp, g x = y := by
  have hq := v.one_lt_q
  let m := v.q ^ n - 1
  have hm : m + 1 = v.q ^ n := Nat.sub_add_cancel (Nat.one_le_pow n _ (by omega))
  have nd : ¬ v.p.val ∣ m := by
    have d : v.p.val ∣ v.q := by rw [← Prolong.q_eq, Prolong.dvd_q_iff]
    exact fun h => v.p.prop.not_dvd_one ((Nat.dvd_add_right h).mp
      (hm.symm ▸ d.trans (dvd_pow_self _ (by omega))))
  have : NeZero m := ⟨fun h => nd (h.symm ▸ dvd_zero _)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot E m
  let x (i : ℕ) := ζ ^ (v.q ^ i)
  let S := (Finset.range n).image x
  have step (i) : v.arithFrob (x i) = x (i+1) := by
    dsimp [x]
    rw [map_pow, (cycMod_unique_nat _ hζ _).mp (cycMod_arithFrob v nd), ← pow_mul, pow_succ']
  have cycle : x n = x 0 := by
    dsimp [x]
    rw [← hm, pow_succ, hζ.pow_eq_one, one_mul, pow_one]

  have card : S.card = n := by
    have p : 1 < v.q ^ (n-1) := one_lt_pow₀ hq (by omega)
    have bd : v.q ^ (n-1) < m := by
      have : (v.q ^ (n-1)) * v.q = m + 1 := by rw [hm, ← pow_succ, Nat.sub_add_cancel (by omega)]
      nlinarith
    have lt (i) (hi : i ∈ Finset.range n) : v.q ^ i < m :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by rw [Finset.mem_range] at hi; omega)) bd
    exact (Finset.card_image_iff.mpr (fun i hi j hj h =>
      pow_right_strictMono₀ hq |>.injective (hζ.pow_inj (lt i hi) (lt j hj) h))).trans
        (Finset.card_range n)
  have inv (g) (hg : g ∈ v.inertia) (a) (ha : a ∈ S) : g a = a := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    dsimp [x]
    rw [map_pow, (cycMod_unique_nat _ hζ 1).mp (by rw [cycMod_inertia v nd hg]; simp), pow_one]
  have advance (a) (ha : a ∈ S) : v.arithFrob a ∈ S := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    rw [step]
    rw [Finset.mem_range] at hi
    rcases (show i+1 ≤ n from hi).eq_or_lt with h|h
    · rw [h, cycle]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr h)

  have orbit (i) : ∃ g ∈ v.decomp, g (x 0) = x i := by
    induction i with
    | zero => exact ⟨1, v.decomp.one_mem, rfl⟩
    | succ i ih =>
      obtain ⟨g, hg, e⟩ := ih
      exact ⟨v.arithFrob * g, v.decomp.mul_mem ⟨_, rfl⟩ hg, by rw [AlgEquiv.mul_apply, e, step]⟩
  refine ⟨⟨S, card, decomp_perm S (fun g hg a ha => by rw [inv g hg a ha]; exact ha) advance⟩,
    fun h => ?_, inv, fun a ha b hb => ?_⟩
  · obtain ⟨i, _, e⟩ := Finset.mem_image.mp h
    exact pow_ne_zero _ (hζ.ne_zero (NeZero.ne m)) e
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨g, hg, eg⟩ := orbit i
    obtain ⟨h, hh, eh⟩ := orbit j
    exact ⟨h * g⁻¹, v.decomp.mul_mem hh (v.decomp.inv_mem hg), by rw [← eg]; simp [eh]⟩

variable (n)

def Transitive (f : Poly K n) : Prop :=
  ∀ x y : roots f, ∃ g : GalAbs K, g x = y

def Almost (f : Poly K n) : Prop :=
  ∃ z : roots f, ∀ x y : roots f, x ≠ z → y ≠ z → ∃ g : GalAbs K, g z = z ∧ g x = y

variable {n}

def Regular (v : FPlace K) (f : Poly K n) : Prop :=
  Transitive n f ∧ ∀ g ∈ v.inertia, ∀ x ∈ roots f, g x = x

lemma regular (hn : 2 ≤ n) :
    ∃ P : Pattern n v, ∀ f, Matches P f → Regular v f := by
  obtain ⟨P, _, fix, h⟩ := cyclic v hn
  refine ⟨P, ?_⟩
  rintro f ⟨e, he⟩
  constructor
  · intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨g, hg, h⟩ := h _ x.property _ y.property
    exact ⟨g, he g hg x y h⟩
  · intro g hg y hy
    obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    rw [← show (e x).val = y from congrArg Subtype.val hx]
    exact he g (v.inertia_le_decomp hg) x x (fix g hg _ x.property)

lemma almost (hn : 3 ≤ n) :
    ∃ P : Pattern n v, ∀ f, Matches P f → Almost n f := by
  obtain ⟨P, hp, _, h⟩ := cyclic v (show 2 ≤ n-1 by omega)
  let Q : Pattern n v :=
    ⟨insert 0 P.roots, by rw [Finset.card_insert_of_notMem hp, P.size]; omega, fun g hg x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp
      · exact Finset.mem_insert_of_mem (P.perm g hg x hx)⟩
  refine ⟨Q, ?_⟩
  rintro f ⟨e, he⟩
  let z : Q.roots := ⟨0, Finset.mem_insert_self _ _⟩
  have mem (x : Q.roots) (hx : e x ≠ e z) : x.val ∈ P.roots :=
    (Finset.mem_insert.mp x.property).resolve_left (fun h => hx (congrArg e (Subtype.ext h)))
  refine ⟨e z, fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  intro hx hy
  obtain ⟨g, hg, h⟩ := h _ (mem x hx) _ (mem y hy)
  exact ⟨g, he g hg z z (map_zero g), he g hg x y h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Construction
