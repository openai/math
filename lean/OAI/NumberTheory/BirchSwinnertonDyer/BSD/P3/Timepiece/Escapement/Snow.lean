module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Music
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Layers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute

/-!
# Profiles supported on cyclic inertia

The `n`th thickening of J is simultaneously J·Iⁿ and the degree-φ(pⁿ) kernel.
This gives collar neighborhoods with both a fixed-volume ratio and an exact
compatibility with the averaging operators.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSD.P3.Timepiece.Escapement
open Cyc Filter Topology MeasureTheory
open P2.TimeType (haarProb)
open scoped Classical
variable {p : Nat.Primes}

@[expose] public section

abbrev Wool (p : Nat.Primes) := LocallyConstant (J p) ℝ

instance : SecondCountableTopology (J p) :=
  IsEmbedding.subtypeVal.secondCountableTopology

def ww (f : Wool p) : ℝ := ∫ j, f j ∂haarProb _

def lap : J p →ₜ* inert p :=
  ⟨Subgroup.inclusion (fun _ he => he.1), continuous_subtype_val.subtype_mk _⟩

lemma lap_injective : Function.Injective (lap (p := p)) :=
  fun _ _ he => Subtype.ext (congrArg (fun x : inert p => x.val) he)

/-- The support thickening (also 'kernel of χ modulo pⁿ'). -/
def onK (n : ℕ) (x : inert p) := x ∈ mute p n

lemma onK_lap (n : ℕ) (j : J p) : onK n (lap j) :=
  (mute_all _).mp j.2 n

lemma onK_mul (j : J p) {n : ℕ} {g : inert p} (hg : g ∈ inert.upper p n) :
    onK n (lap j * g) :=
  (mute p n).mul_mem (onK_lap n j) (upper_mute p n hg)

lemma onK_split {n : ℕ} {x : inert p} (hx : onK n x) :
    ∃ j : J p, ∃ g ∈ inert.upper p n, x = lap j * g := by
  obtain ⟨g, hg, E⟩ := mute_decomp hx
  exact ⟨⟨_, E⟩, g, hg, (inv_mul_cancel_right x g).symm⟩

/-- The incidence prescription for smoothing a thickness on J. -/
structure Wrap (f : Wool p) (n : ℕ) (F : Prof p) : Prop where
  off : ∀ x, ¬ onK n x → F x = 0
  at_mul : ∀ j : J p, ∀ g ∈ inert.upper p n, F (lap j * g) = phiP p n * f j

end

lemma ok {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

public lemma parcel {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (H : OpenSubgroup G) (F : G → ℝ) (c : ℝ)
    (cont : Continuous F)
    (eq : ∀ x, F x = if x ∈ H then c else 0) :
    ∫ x, F x ∂haarProb _ = c / H.toSubgroup.index := by
  let Q := G ⧸ H.toSubgroup
  let := Fintype.ofFinite Q
  have sum (x : G) : ∑ i : Q, F (i.out⁻¹ * x) = c := by
    have e (i : Q) : i.out⁻¹ * x ∈ H ↔ i = (x : Q) :=
      QuotientGroup.eq.symm.trans (by rw [QuotientGroup.out_eq'])
    rw [Finset.sum_eq_single_of_mem (x : Q) (Finset.mem_univ _) (fun i _ hi =>
      (eq _).trans (_root_.ite_eq_right (mt (e i).mp hi))), eq, _root_.ite_eq_left ((e _).mpr rfl)]
  change _ = c / (Nat.card Q : ℝ)
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.card_pos (α := Q)).ne'), mul_comm, Nat.card_eq_fintype_card, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  conv_lhs =>
    enter [2, i]
    rw [← integral_mul_left_eq_self F i.out⁻¹]
  rw [← integral_finsetSum]
  · simp [sum]
  · exact fun i _ => ok (cont.comp (continuous_const.mul continuous_id))

public lemma ww_coset (f : Wool p) (H : Hub.Level p) (τ : J p) (c : ℝ)
    (h : ∀ σ, f (τ * σ) = if σ ∈ H then c else 0) :
    ww f = c / H.toSubgroup.index := by
  rw [ww, ← integral_mul_left_eq_self f τ]
  exact parcel H _ _ (f.continuous.comp (continuous_const.mul continuous_id)) h

namespace Wrap
variable {f : Wool p} {n : ℕ} {F : Prof p} (h : Wrap f n F)
include h

public lemma nonneg (hf : ∀ σ, 0 ≤ f σ) : 0 ≤ F := by
  intro x
  change 0 ≤ F x
  by_cases hx : onK n x
  · obtain ⟨j, g, hg, rfl⟩ := onK_split hx
    rw [h.at_mul j g hg]
    exact mul_nonneg (phiP_pos p n).le (hf j)
  · exact (h.off x hx).ge

public lemma wd_eq : wd F = ww f := by
  let G := fun x => ∫ j, F (lap j * x) ∂haarProb _
  have eq (x) : G x = if x ∈ mute p n then phiP p n * ww f else 0 := by
    split
    · rename_i hx
      obtain ⟨j, g, hg, rfl⟩ := onK_split hx
      simp only [G, ← mul_assoc, ← map_mul, h.at_mul _ _ hg]
      rw [integral_const_mul, integral_mul_right_eq_self, ww]
    · rename_i hx
      have e (j) : F (lap j * x) = 0 := h.off _ fun he =>
        hx (((mute p n).mul_mem_cancel_left (onK_lap n j)).mp he)
      simp [G, e]
  have cont : Continuous G := by
    rw [funext eq]
    refine Continuous.if ?_ continuous_const continuous_const
    have : IsClopen {x | x ∈ mute p n} := ⟨(mute p n).isClosed, (mute p n).isOpen⟩
    rw [this.frontier_eq]
    simp
  have t := parcel (mute p n) G _ cont eq
  unfold G at t
  rw [mute_index, mul_div_cancel_left₀ _ (phiP_pos p n).ne',
    integral_integral_swap] at t
  · simpa [wd_apply, integral_mul_left_eq_self] using t
  · exact ok (F.continuous.comp ((lap.continuous.comp continuous_snd).mul continuous_fst))

lemma avg_self : avg n F = F := by
  apply avg_eq_self
  intro x y hy
  by_cases hx : onK n x
  · obtain ⟨j, g, hg, rfl⟩ := onK_split hx
    rw [mul_assoc, h.at_mul _ _ ((inert.upper p n).mul_mem hg hy), h.at_mul _ _ hg]
  · rw [h.off x hx]
    exact h.off _ fun he => hx (((mute p n).mul_mem_cancel_right (upper_mute p n hy)).mp he)

lemma wd_test (G : Prof p) :
    wd (F * G) = ∫ j, f j * (avg n G) (lap j) ∂haarProb _ := by
  rw [← h.avg_self, wd_avg_mul]
  let g : Wool p := ⟨_, (avg n G).isLocallyConstant.comp_continuous lap.continuous⟩
  suffices Wrap (f*g) n (F * avg n G) from this.wd_eq
  constructor
  · intro x hx; simp [h.off x hx]
  · intro j a ha
    simp [g, h.at_mul j a ha, avg_mul_of_mem _ _ _ ha, mul_assoc]

public lemma coherent {m : ℕ} (le : n ≤ m) {G : Prof p} (k : Wrap f m G) :
    avg n G = F := by
  apply wd_pair_ext
  intro t
  rw [wd_avg_mul, h.wd_test, k.wd_test, avg_avg, min_eq_right (by exact_mod_cast le)]

end Wrap


lemma woolExt (f : Wool p) : ∃ F : Prof p, ∀ j, F (lap j) = f j := by
  let S (L : P2.Level) := {x : J p × J p | color p L (lap x.1) = color p L (lap x.2) ∧ f x.1 ≠ f x.2}
  have anti : Antitone S := fun _ _ h _ x => ⟨color_eq_of_le h x.1, x.2⟩
  have cl (L : P2.Level) : IsClosed (S L) :=
    (isClosed_eq (((color p L).continuous.comp lap.continuous).comp continuous_fst)
      (((color p L).continuous.comp lap.continuous).comp continuous_snd)).inter
      (((f.isLocallyConstant.comp_continuous continuous_fst).prodMk
        (f.isLocallyConstant.comp_continuous continuous_snd)) {y | y.1 = y.2}).isClosed_compl
  obtain ⟨L, hL⟩ : ∃ L, ¬ (S L).Nonempty := by
    by_contra! h
    obtain ⟨⟨j, k⟩, hx⟩ := compact_exists S cl anti h
    exact (hx Classical.ofNonempty).2 (congrArg f (lap_injective (color_ext fun L => (hx L).1)))
  let g := Function.invFun (fun j => color p L (lap j))
  let F := fun x => f (g (color p L x))
  have r : resolved L F := fun _ _ e => congrArg (f <| g ·) e
  refine ⟨⟨_, r.isLocallyConstant⟩, fun j => by_contra fun hj => ?_⟩
  exact hL ⟨(g (color p L (lap j)), j), Function.invFun_eq (f := fun k => color p L (lap k)) ⟨j, rfl⟩, hj⟩

public def snow (f : Wool p) (n : ℕ) : Prof p :=
  (phiP p n • (woolExt f).choose).indicator ⟨(mute p n).isClosed, (mute p n).isOpen⟩

public lemma snow_spec (f : Wool p) :
    ∀ᶠ n in atTop, Wrap f n (snow f n) := by
  let F := (woolExt f).choose
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (avg_eventually F)] with n hn
  constructor
  · intro x hx
    exact LocallyConstant.indicator_of_notMem _ _ hx
  · intro j g hg
    rw [snow, LocallyConstant.indicator_of_mem _ _ (onK_mul j hg)]
    change phiP p n * F _ = _
    rw [← hn, avg_mul_of_mem _ _ _ hg, hn, (woolExt f).choose_spec]

public lemma vane_small (s : Set (inert p)) (hs : s ∈ 𝓝 1) :
    ∀ᶠ n : ℕ in atTop, ↑(inert.upper p n) ⊆ s := by
  obtain ⟨o, ho, op, mem⟩ := mem_nhds_iff.mp hs
  let S (n : ℕ) := {x ∈ inert.upper p n | x ∉ o}
  have anti : Antitone S :=
    fun _ _ h x e => ⟨inert.upper_anti p (Nat.cast_le.mpr h) e.1, e.2⟩
  have cl (n) : IsClosed (S n) :=
    (isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace (inert.upper p n)))).isClosed.inter
      op.isClosed_compl
  by_contra! he

  have ne (n) : (S n).Nonempty := by
    obtain ⟨m, hm, h⟩ := he.forall_exists_of_atTop n
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp h
    exact ⟨x, anti hm ⟨hx, fun e => hx' (ho e)⟩⟩
  obtain ⟨x, hx⟩ := compact_exists S cl anti ne
  have e : x = 1 := by
    refine color_ext fun L => ?_
    rw [map_one]
    obtain ⟨n, h⟩ := (tendsto_natCast_atTop_atTop.eventually (color_isUpper p L).eventually_bot).exists
    exact h.le ⟨x, (hx n).1, rfl⟩
  exact (hx 0).2 (e ▸ mem)

end BSD.P3.Timepiece.Escapement

end

/-!
# Collars on cosets

With J·Iⁿ the support group for a thickening, associate to a level H of J the
smaller open collar H·Iⁿ: for sufficiently large n, it intersects J in H.
Every weight constant on a coset of H has a wrapping constant on the
corresponding collar. Gives the precise index by mass.
-/

noncomputable section

namespace BSD.P3.Timepiece.Escapement
open Cyc Filter Topology MeasureTheory
open scoped Classical
variable {p : Nat.Primes}

@[expose] public section

/-- Eventually available presentation of the nth collar. -/
structure Shawl (H : Hub.Level p) (n : ℕ) where
  K : OpenSubgroup (inert p)
  mem_iff : ∀ x, x ∈ K ↔ ∃ j ∈ H, ∃ g ∈ inert.upper p n, x = lap j * g
  mem_lap : ∀ j, lap j ∈ K ↔ j ∈ H
  index : (K.toSubgroup.index : ℝ) = phiP p n * Hub.idx H

def tassel (H : Hub.Level p) (c : ℝ) : Wool p :=
  (LocallyConstant.const _ c).indicator ⟨H.isClosed, H.isOpen⟩

lemma tassel_apply (H : Hub.Level p) (c : ℝ) (j : J p) :
    tassel H c j = if j ∈ H then c else 0 := by
  simp [tassel, Set.indicator]

lemma ww_tassel (H : Hub.Level p) (c : ℝ) :
    ww (tassel H c) = c / Hub.idx H :=
  ww_coset _ H 1 c (by simp [tassel_apply])


lemma shawls (H : Hub.Level p) : ∀ᶠ n in atTop, Nonempty (Shawl H n) := by
  filter_upwards [snow_spec (tassel H 1)] with n hw
  let F := snow (tassel H 1) n
  let S := H.toSubgroup.map lap.toMonoidHom ⊔ inert.upper p n
  have mem (x) : x ∈ S ↔ ∃ j ∈ H, ∃ g ∈ inert.upper p n, x = lap j * g := by
    unfold S
    rw [Subgroup.mem_sup_of_normal_right]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, g, hg, rfl⟩; exact ⟨j, hj, g, hg, rfl⟩
    · rintro ⟨j, hj, g, hg, rfl⟩; exact ⟨_, ⟨j, hj, rfl⟩, g, hg, rfl⟩
  have eq (x) : F x = if x ∈ S then phiP p n else 0 := by
    change snow _ _ _ = _
    split
    · rename_i hx
      obtain ⟨j, hj, g, hg, rfl⟩ := (mem x).mp hx
      rw [hw.at_mul _ _ hg, tassel_apply, _root_.ite_eq_left hj, mul_one]
    · rename_i hx
      by_cases h : onK n x
      · obtain ⟨j, g, hg, rfl⟩ := onK_split h
        rw [hw.at_mul _ _ hg, tassel_apply, _root_.ite_eq_right (fun hj => hx ((mem _).mpr ⟨j, hj, g, hg, rfl⟩)), mul_zero]
      · exact hw.off _ h
  have nz := (phiP_pos p n).ne'
  have support (x) : F x ≠ 0 ↔ x ∈ S := by simp [eq, nz]
  let K : OpenSubgroup (inert p) := ⟨S, by
    rw [show S.carrier = {x | F x ≠ 0} by ext x; exact (support x).symm]
    exact isOpen_ne_fun F.continuous continuous_const⟩
  refine ⟨⟨K, mem, fun j => ?_, ?_⟩⟩
  · change _ ∈ S ↔ _
    rw [← support, ← mul_one (lap j)]
    unfold F
    rw [hw.at_mul j 1 (one_mem _)]
    simp [tassel_apply, nz]
  · have kk : (K.toSubgroup.index : ℝ) ≠ 0 := by
      generalize K = U
      exact Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
    have hh : (Hub.idx H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Hub.idx_pos H).ne'
    have e : wd F = phiP p n / K.toSubgroup.index :=
      parcel K F _ F.continuous eq
    rw [hw.wd_eq, ww_tassel, div_eq_div_iff hh kk, one_mul] at e
    exact e

namespace Shawl
variable {H : Hub.Level p} {n : ℕ} (S : Shawl H n)

lemma narrow (H : Hub.Level p) {O : Set (inert p)} (op : IsOpen O) (h : ∀ j ∈ H, lap j ∈ O) :
    ∀ᶠ n in atTop, ∀ T : Shawl H n, ↑T.K ⊆ O := by
  obtain ⟨u, v, _, ov, hu, hv, sub⟩ := generalized_tube_lemma H.isClosed.isCompact
    (isCompact_singleton (x := (1 : inert p)))
    (op.preimage ((lap.continuous.comp continuous_fst).mul continuous_snd))
    (by
      rintro ⟨j, x⟩ ⟨hj, hx⟩
      change x = 1 at hx
      change lap j * x ∈ O
      rw [hx, mul_one]
      exact h j hj)
  filter_upwards [vane_small v (ov.mem_nhds (hv rfl))] with n hn T x hx
  obtain ⟨j, hj, g, hg, rfl⟩ := (T.mem_iff x).mp hx
  exact sub (a := (j, g)) ⟨hu hj, hn hg⟩

lemma upper_sub {g : inert p} (hg : g ∈ inert.upper p n) : g ∈ S.K :=
  (S.mem_iff g).mpr ⟨1, one_mem _, g, hg, by simp⟩

lemma on {g : inert p} (hg : g ∈ S.K) : onK n g := by
  obtain ⟨j, _, x, hx, rfl⟩ := (S.mem_iff g).mp hg
  exact onK_mul _ hx

lemma collar {f : Wool p} {F : Prof p} (hw : Wrap f n F)
    (τ : J p) (c : ℝ) (h : ∀ j, f j = if τ⁻¹ * j ∈ H then c else 0)
    (x : inert p) :
    F x = if (lap τ)⁻¹ * x ∈ S.K then phiP p n * c else 0 := by
  by_cases hx : onK n x
  · obtain ⟨j, g, hg, rfl⟩ := onK_split hx
    rw [hw.at_mul _ _ hg, h, ← mul_assoc, ← map_inv, ← map_mul]
    have e : lap (τ⁻¹*j) * g ∈ S.K ↔ τ⁻¹ * j ∈ H :=
      (S.K.mul_mem_cancel_right (S.upper_sub hg)).trans (S.mem_lap _)
    simp only [e]
    split
    · rfl
    · rw [mul_zero]
  · rw [hw.off _ hx, _root_.ite_eq_right]
    intro he
    exact hx (((mute p n).mul_mem_cancel_left ((mute p n).inv_mem (onK_lap n τ))).mp (S.on he))

lemma tassel_collar (c : ℝ) {F : Prof p} (hw : Wrap (tassel H c) n F) (x : inert p) :
    F x = if x ∈ S.K then phiP p n * c else 0 := by
  simpa using S.collar hw 1 c (by simp [tassel_apply]) x

end Shawl
end

end BSD.P3.Timepiece.Escapement

end

/-!
# Smoothing on J and on atom cosets

`snow_tight` and `spin_tight` mean these smoothings are consistent systems for
the upper-numbering averaging operators.
-/

@[expose] public noncomputable section

namespace BSD.P3.Timepiece.Escapement
open Cyc Filter Topology MeasureTheory Hub
open scoped Classical
variable {p : Nat.Primes}

lemma snow_tight (f : Wool p) (hf : ∀ σ, 0 ≤ f σ) :
    Tight (snow f) (ww f) := by
  filter_upwards [snow_spec f, eventually_forall_ge_atTop.mpr (snow_spec f)] with n h tail
  exact ⟨h.nonneg hf, h.wd_eq, fun k le => h.coherent le (tail k le)⟩

def furl (σ : inert p) (F : Prof p) : Prof p :=
  ⟨_, F.isLocallyConstant.comp_continuous
    ((continuous_const (y := σ⁻¹)).mul continuous_id)⟩

lemma furl_tight (σ : inert p) {m : ℕ → Prof p} {w : ℝ} (h : Tight m w) :
    Tight (fun n => furl σ (m n)) w := by
  filter_upwards [h.tail] with n hn
  refine ⟨fun x => hn.1 (σ⁻¹ * x), ?_, fun k le => ?_⟩
  · exact (integral_mul_left_eq_self (m n) (σ⁻¹)).trans hn.2.1
  ext x
  rw [← hn.2.2 k le]
  change (∫ g : inert.upper p n, m k (σ⁻¹ * (x*g.val)) ∂P2.TimeType.haarProb _) = _
  simp_rw [← mul_assoc]
  rfl

def BSpot (A : Chart p) (a : ℤ) : Wool p :=
  tassel (chartLevel A) (depth p * (p : ℝ)^a)

lemma BSpot_apply (A : Chart p) (a : ℤ) (j : J p) :
    BSpot A a j = if j ∈ chartLevel A then depth p * (p : ℝ)^a else 0 :=
  tassel_apply ..

def spin (A : Chart p) (σ : inert p) (a : ℤ) (n : ℕ) : Prof p :=
  furl σ (snow (BSpot A a) n)

lemma spin_apply (A : Chart p) (σ : inert p) (a : ℤ) (n : ℕ) (x : inert p) :
    spin A σ a n x = snow (BSpot A a) n (σ⁻¹ * x) := rfl

lemma spin_one (A : Chart p) (a : ℤ) :
    spin A 1 a = snow (BSpot A a) := by
  funext n
  ext
  simp [spin_apply]

lemma spin_tight (A : Chart p) (σ : inert p) (a : ℤ) :
    Tight (spin A σ a) (A.wt * (p : ℝ)^a) := by
  have e : ww (BSpot A a) = A.wt * (p : ℝ)^a := by
    rw [BSpot, ww_tassel, ← pitch_chartLevel, pitch_eq]
    ring
  rw [← e]
  refine furl_tight σ (snow_tight _ fun j => ?_)
  rw [BSpot_apply]
  have := depth_pos p
  split
  · positivity
  · exact le_rfl


private lemma spread {D : Set (inert p)} (cl : IsClopen D) (ne : D.Nonempty)
    (F : Prof p) (c : ℝ) (eq : ∀ x, F x = if x ∈ D then c else 0) :
    c = wd F / volume.real (Subtype.val '' D) := by
  have m := cl.isOpen.measurableSet
  have cf : MeasurableEmbedding (Subtype.val : inert p → WeilGroup p) :=
    inert.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  let μ := P2.TimeType.haarProb (inert p)
  have nz : μ.real D ≠ 0 :=
    (ENNReal.toReal_pos (cl.isOpen.measure_pos μ ne).ne' (measure_ne_top _ _)).ne'
  rw [Measure.real, ← cf.comap_apply, inert.comap_volume]
  change c = wd F / μ.real D
  rw [eq_div_iff nz, wd_apply, show ⇑F = D.indicator (fun _ => c) by ext x; simpa [Set.indicator] using eq x,
    integral_indicator m, setIntegral_const, smul_eq_mul, mul_comm]

lemma spin_shape (A : Chart p) (σ : inert p) (a : ℤ)
    {O : Set (WeilGroup p)} (ho : IsOpen O) (incl : ∀ g ∈ A.H, σ.val * g ∈ O) :
    ∀ᶠ n in atTop, ∃ U ⊆ O, IsClopen U ∧ U.Nonempty ∧ U ⊆ inert p ∧ A.Stable (· ∈ U) ∧
      ∀ i : inert p, spin A σ a n i =
        U.indicator (fun _ => A.wt * (p : ℝ)^a / volume.real U) i.val := by
  have shrink := Shawl.narrow (chartLevel A)
    (ho.preimage ((continuous_const (y := σ.val)).mul continuous_subtype_val))
    (fun j hj => incl _ hj)
  filter_upwards [shawls (chartLevel A), shrink, snow_spec (BSpot A a), (spin_tight A σ a).tail]
    with n sn shr w t
  obtain ⟨S⟩ := sn
  let D := {i | σ⁻¹ * i ∈ S.K}
  let U := Subtype.val '' D
  have mem (i : inert p) : i.val ∈ U ↔ σ⁻¹ * i ∈ S.K :=
    Subtype.val_injective.mem_set_image
  have cl : IsClopen D :=
    IsClopen.preimage ⟨S.K.isClosed, S.K.isOpen⟩ (continuous_const.mul continuous_id)
  have ne : D.Nonempty := ⟨σ, by simp [D]⟩
  refine ⟨U, ?_, ⟨(cl.isClosed.isCompact.image continuous_subtype_val).isClosed,
    inert.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ cl.isOpen⟩, ne.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    have : σ.val * (σ⁻¹ * i).val ∈ O := shr S hi
    simpa using this
  · rintro _ ⟨i, _, rfl⟩
    exact i.2
  · have right {x g} (hg : g ∈ A.H) (hx : x ∈ U) : x*g ∈ U := by
      obtain ⟨i, hi, rfl⟩ := hx
      let j : J p := ⟨g, A.H_le_J hg⟩
      apply (mem (i * lap j)).mpr
      rw [← mul_assoc]
      exact S.K.mul_mem hi ((S.mem_lap _).mpr hg)
    intro g hg x
    exact propext ⟨fun h => by simpa using right (A.H.inv_mem hg) h, right hg⟩
  · let c := phiP p n * (depth p * (p : ℝ)^a)
    have eq (i) : spin A σ a n i = if i ∈ D then c else 0 :=
      S.tassel_collar _ w _
    have ce := spread cl ne (spin A σ a n) c eq
    rw [t.2.1] at ce
    intro i
    rw [← ce, eq]
    simp [Set.indicator, mem, D]

end BSD.P3.Timepiece.Escapement

end
end OAI.NumberTheory.BirchSwinnertonDyer
