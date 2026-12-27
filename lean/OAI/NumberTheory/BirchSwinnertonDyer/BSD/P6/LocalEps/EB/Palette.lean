module
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Seed

/-!
# Grains of a normed coefficient space

A `Palette` records coordinates for reduction at one fixed radius r modulo a
slightly smaller radius θr.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB

open Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]


section
variable {G : Type} [NormedAddCommGroup G] [IsUltrametricDist G] {r : ℝ}

lemma add_le {x y : G} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

lemma sub_le {x y : G} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact add_le hx (by rw [norm_neg]; exact hy)

lemma sum_le {J : Type} {s : Finset J} {f : J → G} (hr : 0 ≤ r)
    (hf : ∀ j ∈ s, ‖f j‖ ≤ r) : ‖∑ j ∈ s, f j‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr hf

variable (G) in
def ball (hr : 0 < r) : AddSubgroup G where
  carrier := {x | ‖x‖ ≤ r}
  add_mem' := add_le
  neg_mem' {x} hx := show ‖-x‖ ≤ r from (norm_neg _).trans_le hx
  zero_mem' := (norm_zero (E := G)).trans_le hr.le

end

structure Palette (p : Nat.Primes) (R : Type) [NormedAddCommGroup R]
    [IsUltrametricDist R] (θ r : ℝ) where
  hr : 0 < r
  pos : 0 < θ
  lt : θ < 1
  I : Type
  scan : ball R hr →+ (I →₀ ZMod p)
  surj : Function.Surjective scan
  ker (x) : scan x = 0 ↔ ‖x.val‖ ≤ θ * r


namespace Palette
variable {θ r : ℝ}
variable {R : Type} [NormedAddCommGroup R] [IsUltrametricDist R]

variable (p R) in
lemma exists_palette [NormedSpace ℚ_[p] R]
    (hlo : (p.1 : ℝ)⁻¹ ≤ θ) (hθ : θ < 1) (hr : 0 < r) :
    Nonempty (Palette p R θ r) := by
  have hp : 0 < p.1 := p.2.pos
  have hpθ : 0 < θ := lt_of_lt_of_le (by positivity) hlo
  let H := ball R hr
  let K := (ball R (mul_pos hpθ hr)).comap H.subtype
  have killed (z : H ⧸ K) : p.1 • z = 0 := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective K z
    rw [← map_nsmul]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    change ‖p.1 • x.val‖ ≤ θ * r
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], norm_smul, Padic.norm_p]
    exact mul_le_mul hlo x.2 (norm_nonneg _) hpθ.le
  let := AddCommGroup.zmodModule killed
  let b := Module.Basis.ofVectorSpace (ZMod p) (H ⧸ K)
  refine ⟨⟨hr,hpθ,hθ,_, b.repr.toLinearMap.toAddMonoidHom.comp (QuotientAddGroup.mk' K),
    b.repr.surjective.comp (QuotientAddGroup.mk'_surjective K), fun x => ?_⟩⟩
  exact (b.repr.map_eq_zero_iff).trans (QuotientAddGroup.eq_zero_iff x)

variable (P : Palette p R θ r)

def raw (x : R) : P.I →₀ ZMod p :=
  if h : ‖x‖ ≤ r then P.scan ⟨x,h⟩ else 0

def see (i : P.I) (x : R) := P.raw x i

lemma see_eq (i) {x} (hx : ‖x‖ ≤ r) : P.see i x = P.scan ⟨x,hx⟩ i := by rw [see, raw, _root_.dite_eq_left hx]

lemma detect {x} (hx : ‖x‖ ≤ r) : (∀ i, P.see i x = 0) ↔ ‖x‖ ≤ θ * r := by
  simp only [P.see_eq _ hx]
  exact Finsupp.ext_iff.symm.trans (P.ker _)

include P in
lemma θr : θ * r ≤ r := mul_le_of_le_one_left P.hr.le P.lt.le

lemma see_small (i) {x} (hx : ‖x‖ ≤ θ * r) : P.see i x = 0 :=
  (P.detect (hx.trans P.θr)).mpr hx i

lemma see_zero (i) : P.see i 0 = 0 :=
  P.see_small i (by rw [norm_zero]; exact (mul_pos P.pos P.hr).le)

lemma see_add (i) {x y} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    P.see i (x+y) = P.see i x + P.see i y := by
  rw [P.see_eq _ (add_le hx hy), P.see_eq _ hx, P.see_eq _ hy]
  exact DFunLike.congr_fun (P.scan.map_add ⟨x,hx⟩ ⟨y,hy⟩) i


lemma see_sub (i) {x y} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    P.see i (x-y) = P.see i x - P.see i y := by
  rw [eq_sub_iff_add_eq, ← P.see_add _ (sub_le hx hy) hy, sub_add_cancel]

lemma see_near (i) {x y} (h : ‖x-y‖ ≤ θ*r) : P.see i x = P.see i y := by
  have h₀ := h.trans P.θr
  have e : ‖x‖ ≤ r ↔ ‖y‖ ≤ r :=
    ⟨fun hx => by simpa using sub_le hx h₀, fun hy => by simpa using add_le h₀ hy⟩
  by_cases hx : ‖x‖ ≤ r
  · rw [← sub_eq_zero, ← P.see_sub _ hx (e.mp hx), P.see_small _ h]
  · simp [see, raw, hx, mt e.mpr hx]

lemma see_sum {J : Type} (i) {s : Finset J} {f : J → R} (hf : ∀ j ∈ s, ‖f j‖ ≤ r) :
    P.see i (∑ j ∈ s, f j) = ∑ j ∈ s, P.see i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [see_zero]
  | @insert j s hj ih =>
    have hs (k) (hk : k ∈ s) := hf k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, P.see_add _ (hf j (by simp)) (sum_le P.hr.le hs),
      ih hs]


lemma raw_loc : IsLocallyConstant P.raw := by
  intro s
  refine Metric.isOpen_iff.mpr (fun x hx => ⟨_, mul_pos P.pos P.hr, ?_⟩)
  intro y hy
  change dist y x < θ*r at hy
  have e : P.raw y = P.raw x :=
    Finsupp.ext fun i => P.see_near i (by rw [← dist_eq_norm]; exact hy.le)
  exact show P.raw y ∈ s by rw [e]; exact hx

lemma continuous_see (i) : Continuous (P.see i) :=
  (P.raw_loc.comp fun z => z i).continuous

open Filter

lemma ev_see (x) : ∀ᶠ i in cofinite, P.see i x = 0 :=
  eventually_cofinite.mpr (P.raw x).hasFiniteSupport

lemma ev_see_comp {X : Type} [TopologicalSpace X] [CompactSpace X]
    {f : X → R} (hf : Continuous f) : ∀ᶠ i in cofinite, ∀ x, P.see i (f x) = 0 := by
  have := (P.raw_loc.comp_continuous hf).range_finite.to_subtype
  have : ∀ᶠ i in cofinite, ∀ z : Set.range (P.raw ∘ f), z.val i = 0 :=
    eventually_all.mpr fun z => eventually_cofinite.mpr z.val.hasFiniteSupport
  filter_upwards [this] with i hi x using hi ⟨_, x, rfl⟩

lemma see_zsmul (i) (n : ℤ) {x} (hx : ‖x‖ ≤ r) :
    P.see i (n • x) = n • P.see i x := by
  rw [P.see_eq _ ((IsUltrametricDist.norm_zsmul_le ..).trans hx), P.see_eq _ hx]
  exact DFunLike.congr_fun (map_zsmul P.scan n ⟨x,hx⟩) i

lemma see_nsmul (i) (n : ℕ) {x} (hx : ‖x‖ ≤ r) :
    P.see i (n • x) = n • P.see i x := by simpa using P.see_zsmul i (n : ℤ) hx

lemma see_smul [NormedSpace ℚ_[p] R] (i) (a : ℤ_[p]) {x} (hx : ‖x‖ ≤ r) :
    P.see i ((a : ℚ_[p]) • x) = PadicInt.toZMod a * P.see i x := by
  refine PadicInt.denseRange_natCast.induction_on a (isClosed_eq
    ((P.continuous_see _).comp (continuous_subtype_val.smul continuous_const))
    (continuous_rz.mul continuous_const)) (fun n => ?_)
  rw [PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul, P.see_nsmul i n hx, map_natCast, nsmul_eq_mul]

/-- Section, no regularity required. -/
def fill (u : P.I →₀ ZMod p) : R := (P.surj u).choose.val

lemma fill_le (u) : ‖P.fill u‖ ≤ r := (P.surj u).choose.2

lemma see_fill (i u) : P.see i (P.fill u) = u i := by
  rw [P.see_eq _ (P.fill_le _)]
  exact DFunLike.congr_fun (P.surj u).choose_spec i


lemma lift_fun {X : Type} [TopologicalSpace X] (u : P.I → X → ZMod p)
    (hu : ∀ᶠ i in cofinite, ∀ x, u i x = 0) (hc : ∀ i, Continuous (u i)) :
    ∃ f : X → R, Continuous f ∧ (∀ x, ‖f x‖ ≤ r) ∧ ∀ i x, P.see i (f x) = u i x := by
  have hf (x) : (Function.support (fun i => u i x)).Finite :=
    eventually_cofinite.mp (hu.mono fun _ h => h x)
  let v (x) := Finsupp.ofSupportFinite _ (hf x)
  have hl : IsLocallyConstant v := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr (fun x => ?_)
    have : ∀ᶠ y in nhds x, ∀ i ∈ {i | ¬∀ z, u i z = 0}, u i y = u i x :=
      (eventually_all_finite (eventually_cofinite.mp hu)).mpr (fun i _ =>
        tendsto_pure.mp (by rw [← nhds_discrete]; exact (hc i).continuousAt))
    filter_upwards [this] with y hy
    refine Finsupp.ext (fun i => ?_)
    by_cases h : ∀ z, u i z = 0
    · exact (h y).trans (h x).symm
    · exact hy i h
  exact ⟨_, (hl.comp P.fill).continuous, fun _ => P.fill_le _, fun i x => P.see_fill i (v x)⟩


/-! ## Vectors -/

variable {J : Type}

def seeV (i : P.I) (x : J → R) (j : J) := P.see i (x j)

lemma continuous_seeV (i) : Continuous (P.seeV (J := J) i) :=
  continuous_pi fun j => (P.continuous_see _).comp (continuous_apply j)

variable [Fintype J]

lemma ev_seeV (x : J → R) : ∀ᶠ i in cofinite, P.seeV i x = 0 :=
  (eventually_all.mpr (fun j => P.ev_see (x j))).mono fun _ h => funext h

lemma detectV {x : J → R} (hx : ‖x‖ ≤ r) : (∀ i, P.seeV i x = 0) ↔ ‖x‖ ≤ θ*r := by
  rw [pi_norm_le_iff_of_nonneg (mul_pos P.pos P.hr).le]
  exact ⟨fun h j => (P.detect ((norm_le_pi_norm x j).trans hx)).mp (fun i => congrFun (h i) j),
    fun h i => funext fun j => P.see_small i (h j)⟩

lemma nearV {x y : J → R} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (h : ∀ i, P.seeV i x = P.seeV i y) :
    ‖x-y‖ ≤ θ*r := by
  refine (P.detectV (sub_le hx hy)).mp (fun i => funext fun j => ?_)
  exact (P.see_sub i ((norm_le_pi_norm x j).trans hx) ((norm_le_pi_norm y j).trans hy)).trans
    (sub_eq_zero.mpr (congrFun (h i) j))

lemma liftV (u : P.I → J → ZMod p) (hu : ∀ᶠ i in cofinite, u i = 0) :
    ∃ x, ‖x‖ ≤ r ∧ ∀ i, P.seeV i x = u i := by
  let : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  obtain ⟨x,_,hx,e⟩ := P.lift_fun u (hu.mono fun _ h j => congrFun h j)
    (fun _ => continuous_of_discreteTopology)
  exact ⟨x, (pi_norm_le_iff_of_nonneg P.hr.le).mpr hx, fun i => funext (e i)⟩

lemma sumV {K : Type} (i) {s : Finset K} {f : K → J → R} (hf : ∀ k ∈ s, ‖f k‖ ≤ r) :
    P.seeV i (∑ k ∈ s, f k) = ∑ k ∈ s, P.seeV i (f k) := by
  ext j
  rw [seeV, Finset.sum_apply, Finset.sum_apply]
  exact P.see_sum i (fun k hk => (norm_le_pi_norm _ j).trans (hf k hk))

lemma zsmulV (i) (n : ℤ) {x : J → R} (hx : ‖x‖ ≤ r) :
    P.seeV i (n • x) = n • P.seeV i x :=
  funext fun _ => P.see_zsmul _ _ ((norm_le_pi_norm ..).trans hx)

end Palette
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB
