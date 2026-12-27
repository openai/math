module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Mezz
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.DCore

/-!
# Raw-flow notation on Core and consequences

Application-layer API. For Core-valued hole data `x`,
`Core.fee H x` is the kernel cost,
and `Core.Flow H x u` says `u` interpolates `x` via the kernel.
A solution is guaranteed after a single slot of spectators is added.

These are **native** objects, not yet stabilized.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.Core
open RS H.Row CAT Set _root_.Filter Filter
open scoped Real Topology

variable {e : Env} {A B : Slot} [Live A] [Live B]
variable {X : Type} [MetricSpace X] [Surface X] {ι : Type}

def fee (H : Config X ι) (x : ι → Core e A) :=
  mezz.j H (fun i => (x i).val)

def Flow (H : Config X ι) (x : ι → Core e A) (u : X → Core e A) : Prop :=
  mezz.Flows H (fun i => (x i).val) (fun z => (u z).val)

noncomputable def seat (e : Env) : Slot := (mezz.fresh e).choose

instance : Live (seat e) := (mezz.fresh e).choose_spec.choose

variable [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
variable [Finite ι] [Nonempty ι] {H : Config X ι}

theorem exists_flow (H : Config X ι) (x : ι → Core e A) :
    ∃ u, Flow H (fun i => x i ⊗ₛ (0 : Core e (seat e))) u := by
  obtain ⟨u,h⟩ : ∃ u, mezz.Flows H (fun i => (x i).val.amp (seat e)) u :=
    (mezz.fresh e).choose_spec.choose_spec H (fun i => (x i).val)
  refine ⟨fun z => ⟨u z, ?_⟩, h⟩
  exact (mezz.works H).centered h (fun i => by simp [Cloud.amp]) z

variable {x y : ι → Core e A} {u v : X → Core e A}

theorem Flow.disk (h : Flow H x u) (i : ι) {z : X} (hz : z ∈ (H.hole i).disk) :
    u z = x i :=
  Core.ext ((mezz.works H).disk h i z hz)

theorem Flow.const (H : Config X ι) (x : Core e A) : Flow H (fun _ => x) (fun _ => x) :=
  (mezz.works H).const _

theorem Flow.bound (h : Flow H x u) (h' : Flow H y v) {d : ℝ}
    (hd : ∀ i, dist (x i) (y i) ≤ d) :
    ∀ z, dist (u z) (v z) ≤ d :=
  (mezz.works H).bound h h' d hd

theorem Flow.ten {y : ι → Core e B} {v} (h : Flow H x u) (h' : Flow H y v) :
    Flow H (fun i => x i ⊗ₛ y i) (fun z => u z ⊗ₛ v z) :=
  (mezz.works H).ten h h'

theorem fee_nonneg (H : Config X ι) (x : ι → Core e A) : 0 ≤ fee H x :=
  (mezz.works H).nonneg _

@[simp] theorem fee_const (H : Config X ι) (x : Core e A) : fee H (fun _ => x) = 0 :=
  (mezz.works H).j_const _

theorem fee_ten_const (H : Config X ι) (x : ι → Core e A) (y : Core e B) :
    fee H (fun i => x i ⊗ₛ y) = fee H x :=
  (mezz.works H).j_ten (fun i => (x i).val) y.val

private theorem act_implemented (g : Gate e A B) :
    ∃ c : BasisChange B A, e.Ready c ∧ ∀ x : Core e A,
      (act g x).val = Cloud.act c x.val := by
  refine ⟨(e.lift B (-e.drift g.change)).mul g.change, .mul (.lift _) g.ready, fun x => ?_⟩
  rw [val_act, Cloud.act_mul (.lift _) g.ready, Cloud.act_lift]

theorem Flow.act (h : Flow H x u) (g : Gate e A B) :
    Flow H (fun i => (x i).act g) (fun z => (u z).act g) := by
  obtain ⟨c,hc,w⟩ := act_implemented g
  simp only [Flow, w]
  exact (mezz.works H).act h hc

theorem fee_act (H : Config X ι) (g : Gate e A B) (x : ι → Core e A) :
    fee H (fun i => (x i).act g) = fee H x := by
  obtain ⟨c,hc,w⟩ := act_implemented g
  simp only [fee, w]
  exact (mezz.works H).j_act hc _

theorem Flow.perm (h : Flow H x u) (r : Reindex A B) :
    Flow H (fun i => r ◂ₛ x i) (fun z => r ◂ₛ u z) :=
  h.act (.perm r)

theorem fee_perm (H : Config X ι) (r : Reindex A B) (x : ι → Core e A) :
    fee H (fun i => r ◂ₛ x i) = fee H x :=
  fee_act H (.perm r) x

/-- Kernel cost along geodesics is convex. -/
theorem fee_mix (H : Config X ι) (x y : ι → Core e A) {t : ℝ} (ht : t ∈ Icc 0 1) :
    fee H (fun i => mix t (x i) (y i)) ≤ (1 - t) * fee H x + t * fee H y := by
  simp only [fee, val_mix]
  exact (mezz.works H).convex _ _ t ht

variable {C δ : ℝ} (hr : mezz.Regular H C δ)

include hr

omit [GoodMetric X] [CompactSpace X] [ConnectedSpace X] [Finite ι] [Nonempty ι] in
theorem fee_lip (x y : ι → Core e A) (o : Core e A) (D d : ℝ) :
    (∀ i, dist (x i) o ≤ D) → (∀ i, dist (y i) o ≤ D) →
    (∀ i, dist (x i) (y i) ≤ d) →
    |fee H y - fee H x| ≤ C * D * d :=
  hr.lip (fun i => (x i).val) (fun i => (y i).val) o.val D d

theorem fee_le (x : ι → Core e A) (o : Core e A) {D : ℝ} (hx : ∀ i, dist (x i) o ≤ D) :
    fee H x ≤ C * D * D := by

  simpa using (le_abs_self _).trans (fee_lip hr (fun _ => o) x o D D
    (fun i => by simpa using dist_nonneg.trans (hx i)) hx (fun i => by simpa [dist_comm] using hx i))

omit [GoodMetric X] [CompactSpace X] [ConnectedSpace X] [Finite ι] [Nonempty ι] in
theorem Flow.lip (h : Flow H x u) (o : Core e A) {D : ℝ} (hx : ∀ i, dist (x i) o ≤ D) :
    ∀ z w, dist (u z) (u w) ≤ C * D * dist z w :=
  hr.lip_flow h o.val D hx

omit [GoodMetric X] [CompactSpace X] [ConnectedSpace X] [Finite ι] [Nonempty ι] in
theorem Flow.cost (h : Flow H x u) (y : ι → Core e A) (o : Core e A) (D d : ℝ) :
    (∀ i, dist (x i) o ≤ D) → (∀ i, dist (y i) o ≤ D) → (∀ i, dist (x i) (y i) ≤ d) →
    ∀ t ∈ Ioo 0 δ, fee H y - fee H x ≤
      (∑ᶠ i, W.frozen H x y u t i) + C * (d * D * t + d^2 / t) := by
  simpa only [W.frozen, dist_val, fee] using
    hr.cost (fun i => (x i).val) (fun i => (y i).val) o.val D d h

omit hr

theorem continuous_fee (H : Config X ι) :
    Continuous (fee (e:=e) (A:=A) H) := by
  obtain ⟨C,δ,hr⟩ := (mezz.works H).regular
  let := Fintype.ofFinite ι
  rw [continuous_iff_continuousAt]
  intro x
  unfold ContinuousAt
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun y => C * (dist x 0 + dist y 0) * dist x y) (𝓝 x) (𝓝 0) := by
    have tend : ContinuousAt (fun y => C * (dist x 0 + dist y 0) * dist x y) x := by fun_prop
    simpa [ContinuousAt] using tend
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) h
  rw [Real.dist_eq]
  exact fee_lip hr x y 0 _ _
    (fun i => (dist_le_pi_dist x 0 i).trans (le_add_of_nonneg_right dist_nonneg))
    (fun i => (dist_le_pi_dist y 0 i).trans (le_add_of_nonneg_left dist_nonneg))
    (dist_le_pi_dist x y)

theorem fee_flow_le (H : Config X ι) (D : Direction (Core e A)) (x : ι → Core e A) (t : ℝ) :
    fee H (fun i => D.flow (x i) t) ≤ fee H x := by
  rcases le_total t 0 with ht | ht
  · simp_rw [fun i => D.start (x i) ht]
    exact le_rfl
  have tend : Tendsto (fun s i => mix (t/s) (x i) (D.flow 0 s)) atTop
      (𝓝 (fun i => D.flow (x i) t)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_iff_dist_tendsto_zero.mpr ?_
    have tend : Tendsto (fun s => (t/s) * dist 0 (x i)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id
        (a := t)).mul_const (dist 0 (x i))
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ tend
    filter_upwards [eventually_ge_atTop t] with s hs
    have h := in_div ht hs
    rw [(D.flow_radial_div _ ht hs).eq_mix h]
    exact (dist_mix_right_le h ..).trans
      (mul_le_mul_of_nonneg_left (D.short ..) h.1)
  apply le_of_tendsto (((continuous_fee H).tendsto _).comp tend)
  filter_upwards [eventually_ge_atTop t] with s hs
  have h := in_div ht hs
  refine (fee_mix H x (fun _ => D.flow 0 s) h).trans ?_
  rw [fee_const, mul_zero, add_zero]
  exact mul_le_of_le_one_left (fee_nonneg ..) (sub_le_self _ h.1)

theorem fee_insertion {κ : Type} [Finite κ] [Nonempty κ]
    (H : Config X ι) (i : κ ↪ ι) (x : ι → Core e A) :
    fee (H.reindex i) (x ∘ i) ≤ fee H x :=
  (mezz.works H).insertion i (fun j => (x j).val)

variable {Y : Type} [MetricSpace Y] [Surface Y] [GoodMetric Y] [CompactSpace Y] [ConnectedSpace Y]
    {κ : Type} [Finite κ] [Nonempty κ]

theorem Flow.comparison (h : Flow H x u) {G : Config Y κ} {y : κ → Core e A} {v}
    (hy : Flow G y v) (p : ℂ → X) (q : ℂ → Y) (z : ℂ) :
    HolAt p z → p z ∈ H.free → HolAt q z → q z ∈ G.free →
    SubAt (fun ζ => dist (u (p ζ)) (v (q ζ))) z := by
  simpa only [dist_val] using (mezz.works H).comparison G h hy p q z

theorem fee_sub (H : Config X ι) {G : Config Y κ}
    {y : ι → κ → Core e A} {v : ι → Y → Core e A} (hy : ∀ i, Flow G (y i) (v i)) :
    SubOn (fun z => fee H (fun i => v i z)) G.free :=
  (mezz.works H).jensen G (fun i j => (y i j).val) (fun i z => (v i z).val) hy

@[simp] theorem tx_val (o x y : Core e A) : tx o.val x.val y.val = tx o x y :=
  tx_preserve _ isometry_val.dist_eq o x y

end BSD.Ad.Core

namespace BSD.Ad.Core
open RS H.Row CAT Set _root_.Filter Filter
open scoped Real Topology

/-- Kernel tangent bound on centered data. -/
theorem twins : ∃ R : ℝ, 4 ≤ R ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {S : Type} [Finite S] [Nonempty S]
      (H : Config X (S ⊕ S)) (r : ℝ), Twins R r H →
    ∀ {e : Env} {A : Slot} [Live A] (x : S ⊕ S → Core e A) (o : Core e A),
      (∑ᶠ i, (tx o (x (.inl i)) (x (.inr i)))^2) ≤
        C * (1 - Real.log r) * fee H x := by
  obtain ⟨R,hR,C,hC,h⟩ := mezz.twins
  refine ⟨R,hR,C,hC,?_⟩
  intro X m s g c n S f ne H r tw e A l x o
  simpa only [tx_val,fee] using h H r tw (fun i => (x i).val) o.val

/-- Transport cost on centered data. -/
theorem transport {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {S : Type} [Finite S] [Nonempty S] (H : Config X (S ⊕ S))
    {e : Env} {A : Slot} [Live A]
    {L M : ℕ → ℕ} [Live (mode L)] [Live (mode M)] {l m : ℝ}
    (T : Op (mode M * A) (mode L * A)) (f : S ⊕ S → Reindex A A)
    (d : X → ℕ) (δ : ℕ → S ⊕ S → ℂ)
    (x y : Core e A) :
    (Function.support d).Finite → Tendsto δ (e.u : Filter ℕ) (𝓝 0) →
    (∀ᶠ n in e.u, Remits (L := L n) (M := M n) H d (δ n) (fun i => f i n) (T n)) →
    e.Tame T →
    0 < l → Tendsto (fun n => e.lam n * L n) (e.u : Filter ℕ) (𝓝 l) →
    0 < m → Tendsto (fun n => e.lam n * M n) (e.u : Filter ℕ) (𝓝 m) →
    2 * π * Nat.card S * m * Cloud.leak (Cloud.ten 0 x.val) T (Cloud.ten 0 y.val) ≤
      fee H (fun i => f i ◂ₛ (Sum.elim (fun _ => x) (fun _ => y) i)) := by
  have w (i : S ⊕ S) : (Sum.elim (fun _ => x) (fun _ => y) i).val =
      Sum.elim (fun _ => x.val) (fun _ => y.val) i := by cases i <;> rfl
  simp only [fee,val_perm,w]
  exact mezz.transport H T f d δ x.val y.val

end BSD.Ad.Core

/-!
# Internal gate maximum for raw flows

Projective comparison by doubling with the inverse. Also internal disk matrix
API.
-/

namespace BSD.Ad
open RS H.Row CAT Set _root_.Filter Filter
open scoped Real Topology

/-- Scalar internal entry analytic in a single coordinate. -/
def DiskEntry (i : ℕ) (f : (ℕ → W.disk) → ℂ) : Prop :=
  ∃ p : ℂ → ℂ, ContinuousOn p W.disk ∧ HolOn p W.inner ∧ ∀ z, f z = p (z i)

namespace DiskEntry
variable {i : ℕ} {f g : (ℕ → W.disk) → ℂ}

lemma const (c : ℂ) : DiskEntry i (fun _ => c) :=
  ⟨fun _ => c, continuousOn_const, fun _ _ => holAt_const, fun _ => rfl⟩

lemma add (hf : DiskEntry i f) (hg : DiskEntry i g) : DiskEntry i (fun z => f z + g z) := by
  obtain ⟨_,c,h,e⟩ := hf
  obtain ⟨_,c',h',e'⟩ := hg
  refine ⟨_, c.add c', fun z hz => ?_, fun z => by dsimp; rw [e,e']⟩
  exact holAt_complex.mpr ((holAt_complex.mp (h z hz)).add (holAt_complex.mp (h' z hz)))

lemma mul (hf : DiskEntry i f) (hg : DiskEntry i g) : DiskEntry i (fun z => f z * g z) := by
  obtain ⟨_,c,h,e⟩ := hf
  obtain ⟨_,c',h',e'⟩ := hg
  refine ⟨_, c.mul c', fun z hz => ?_, fun z => by dsimp; rw [e,e']⟩
  exact holAt_complex.mpr ((holAt_complex.mp (h z hz)).mul (holAt_complex.mp (h' z hz)))

lemma inv (hf : DiskEntry i f) (h0 : ∀ z, f z ≠ 0) : DiskEntry i (fun z => (f z)⁻¹) := by
  obtain ⟨p,c,h,e⟩ := hf
  have hn (z : ℂ) (hz : z ∈ W.disk) : p z ≠ 0 := by
    simpa only [e] using h0 (fun _ => ⟨z,hz⟩)
  exact ⟨_, c.inv₀ hn, fun z hz => holAt_complex.mpr
    ((holAt_complex.mp (h z hz)).inv (hn z (Metric.ball_subset_closedBall hz))),
    fun z => by dsimp; rw [e]⟩

lemma sum {ι} (s : Finset ι) {f : ι → (ℕ → W.disk) → ℂ} (h : ∀ a, DiskEntry i (f a)) :
    DiskEntry i (fun z => ∑ a ∈ s, f a z) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (h a).add ih

lemma prod {ι} (s : Finset ι) {f : ι → (ℕ → W.disk) → ℂ} (h : ∀ a, DiskEntry i (f a)) :
    DiskEntry i (fun z => ∏ a ∈ s, f a z) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact const _
  | @insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (h a).mul ih

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {M : (ℕ → W.disk) → Matrix ι ι ℂ}

lemma det (h : ∀ a b, DiskEntry i (fun z => M z a b)) :
    DiskEntry i (fun z => (M z).det) := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact sum _ fun σ => (const _).mul (prod _ fun a => h (σ a) a)

lemma adjugate (h : ∀ a b, DiskEntry i (fun z => M z a b)) (a b : ι) :
    DiskEntry i (fun z => (M z).adjugate a b) := by
  simp_rw [Matrix.adjugate_apply]
  apply det
  intro x y
  by_cases hx : x = b
  · subst x
    simp_rw [Matrix.updateRow_self]
    exact const _
  · simpa only [Matrix.updateRow_ne hx] using h x y

lemma inverse (h : ∀ a b, DiskEntry i (fun z => M z a b))
    {N : (ℕ → W.disk) → Matrix ι ι ℂ} (hN : ∀ z, N z * M z = 1) (a b : ι) :
    DiskEntry i (fun z => N z a b) := by
  simp_rw [← fun z => Matrix.inv_eq_left_inv (hN z), Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((det h).inv (fun z => Matrix.det_ne_zero_of_left_inverse (hN z))).mul (adjugate h a b)

end DiskEntry

variable {A B C D : Slot}

namespace OpDisk

variable {M : (ℕ → W.disk) → Op B A}

theorem entry (h : OpDisk M) (i b a) :
    DiskEntry i (fun z => M z i b a) := h i b a

theorem const (m : Op B A) : OpDisk (fun _ => m) :=
  fun _ _ _ => DiskEntry.const _

theorem kron (h : OpDisk M) {N : (ℕ → W.disk) → Op C D} (h' : OpDisk N) :
    OpDisk (fun z => M z ⍟ N z) :=
  fun i x y => (h.entry i x.1 y.1).mul (h'.entry i x.2 y.2)

theorem mm (h : OpDisk M) {N : (ℕ → W.disk) → Op A C} (h' : OpDisk N) :
    OpDisk (fun z => M z ◆ N z) :=
  fun i x y => DiskEntry.sum Finset.univ (fun k => (h.entry i x k).mul (h'.entry i k y))

open scoped Classical in
private theorem square_inv {m : (ℕ → W.disk) → BasisChange A A}
    (h : OpDisk (fun z => (m z).mat)) :
    OpDisk (fun z => (m z).inv) :=
  fun i => DiskEntry.inverse (h.entry i) (fun z => congrFun (m z).im i)

theorem inv {m : (ℕ → W.disk) → BasisChange B A}
    (h : OpDisk (fun z => (m z).mat)) :
    OpDisk (fun z => (m z).inv) := by
  let c := m (fun _ => ⟨0, by simp [W.disk]⟩)
  have h' : OpDisk (fun z => (c.symm.mul (m z)).mat) :=
    (const c.symm.mat).mm h
  simpa using (square_inv h').mm (const c.inv)

end OpDisk

variable {e : Env} [Live A] [Live B] [Live C] [Live D]

/-- Projectively holomorphic gate family. The matrix times its
inverse (tensor) is analytic; scalar normalizations cancel. -/
def SpinDisk (g : (ℕ → W.disk) → Gate e A B) : Prop :=
  OpDisk (fun z => (g z).mat ⍟ (g z).symm.mat)

namespace SpinDisk

variable {g : (ℕ → W.disk) → Gate e A B}

theorem of_mat (hg : OpDisk (fun z => (g z).mat)) : SpinDisk g :=
  hg.kron (OpDisk.inv (m := fun z => (g z).change) hg)

theorem const (g : Gate e A B) : SpinDisk (fun _ => g) :=
  of_mat (OpDisk.const _)

theorem entry (hg : SpinDisk g) (i b a a' b') :
    DiskEntry i (fun z => (g z).mat i b a * (g z).symm.mat i a' b') :=
  OpDisk.entry hg i (b,a') (a,b')

theorem symm (hg : SpinDisk g) : SpinDisk (fun z => (g z).symm) := by
  rintro i ⟨a,b⟩ ⟨b',a'⟩
  change DiskEntry i (fun z => (g z).symm.mat i a b' * (g z).mat i b a')
  simp_rw [mul_comm _ ((g _).mat ..)]
  exact hg.entry ..

theorem kron (hg : SpinDisk g) {h : (ℕ → W.disk) → Gate e C D} (hh : SpinDisk h) :
    SpinDisk (fun z => (g z).kron (h z)) := by
  rintro i ⟨⟨b,d⟩,a,c⟩ ⟨⟨a',c'⟩,b',d'⟩
  change DiskEntry i (fun z => ((g z).mat i b a' * (h z).mat i d c') *
    ((g z).symm.mat i a b' * (h z).symm.mat i c d'))
  simp_rw [mul_mul_mul_comm _ _ ((g _).symm.mat ..)]
  exact (hg.entry ..).mul (hh.entry ..)

theorem trans (hg : SpinDisk g) {h : (ℕ → W.disk) → Gate e B C} (hh : SpinDisk h) :
    SpinDisk (fun z => (g z).trans (h z)) := by
  rintro i ⟨c,a⟩ ⟨a',c'⟩
  change DiskEntry i (fun z => ((h z).mat i * (g z).mat i) c a' *
    ((g z).symm.mat i * (h z).symm.mat i) a c')
  simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine DiskEntry.sum _ fun b => DiskEntry.sum _ fun b' => ?_
  simp_rw [mul_comm ((g _).symm.mat ..) ((h _).symm.mat ..),
    mul_mul_mul_comm _ _ ((h _).symm.mat ..)]
  exact (hh.entry ..).mul (hg.entry ..)

end SpinDisk

namespace Core

variable [HasConv e]

omit [HasConv e] in
/-- Volume drift cancels in paired action. -/
theorem val_paired (g : Gate e A B) (x : Core e A) (y : Core e B) :
    Cloud.act (g.kron g.symm).change (x ⊗ₛ y).val =
      (x.act g ⊗ₛ y.act g.symm).val := by
  let a := Cloud.act (g.kron g.symm).change (x ⊗ₛ y).val
  have hd : H2.vol a = 0 := by
    have h0 : H2.vol (Cloud.act g.symm.change (Cloud.act g.change x.val)) = 0 := by
      rw [Gate.symm_change, Cloud.act_symm_act g.ready, vol_val]
    unfold a
    rw [Gate.kron_change, val_ten, Cloud.act_kron g.ready g.symm.ready, Cloud.vol_ten]
    rw [Cloud.vol_act g.symm.ready] at h0
    rw [Cloud.vol_act g.symm.ready, vol_val, zero_add]
    exact h0
  rw [← act_kron]
  change a = a.core.val
  rw [Cloud.val_core, hd]; simp

/-- The raw paired comparison measures projective distance exactly up to √2. -/
theorem dist_paired
    (g : Gate e A B) (x : Core e A) (y : Core e B) :
    dist (Cloud.act (g.kron g.symm).change (x ⊗ₛ y).val) (y ⊗ₛ x).val =
      √2 * dist (x.act g) y := by
  have h : dist (y.act g.symm) x = dist (x.act g) y := by
    rw [← dist_act g (y.act g.symm), act_act_symm, dist_comm]
  rw [val_paired,dist_val]
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt (by norm_num), dist_sq_ten,h]
  ring

/-- Projective internal-gate barrier principle on flows.

We state with a fixed factor √2 (a distance convention); absorb into the
arbitrary harmonic barrier. -/
theorem maximum
    {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {ι : Type} [Finite ι] [Nonempty ι] {H : Config X ι} {x : ι → Core e A} {y : ι → Core e B} {u v}
    (hu : Flow H x u) (hv : Flow H y v)
    (g : (ℕ → W.disk) → Gate e A B) (hg : SpinDisk g)
    {p : ℂ → X} (hp : HolOn p W.disk) (hm : MapsTo p W.disk H.free)
    {h : ℂ → ℝ} (hc : ContinuousOn h W.disk) (hh : HarmOn h W.inner) :
    let st (z : ℕ → W.disk) := limUnder (e.u : Filter ℕ) (fun i => (z i : ℂ))
    let bounded (z : ℕ → W.disk) :=
      √2 * dist ((u (p (st z))).act (g z)) (v (p (st z))) ≤ h (st z)
    (∀ z, (∀ i, (z i : ℂ) ∈ W.edge) → bounded z) → ∀ z, bounded z := by
  have t := (mezz.works H).maximum (fun z => ((g z).kron (g z).symm).change) p h
    (hu.ten hv) (hv.ten hu) hp hm hg
    (fun z => Gate.ready _) hc hh
  dsimp only at t ⊢
  specialize t (fun z => by rw [val_paired, vol_val]) (fun _ => vol_val _)
  simpa only [dist_paired] using t

end Core
end BSD.Ad

end OAI.NumberTheory.BirchSwinnertonDyer
