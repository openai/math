module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Film.Stripe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Step masks on a mesh

We store a mesh spacing and a table of nonnegative heights, only finitely
many positive, and derive a profile. We also prove a few operations for
building new steps (alternative to using `Finsupp`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology Set

namespace BSD.P2.Film

structure Mesh where
  d : ℝ
  pos : 0 < d
  le : d ≤ 0.54

abbrev Index (F : Level) := ℤ × F.G

namespace Mesh

variable (m : Mesh) {F : Level}

def stripe (i : Index F) : Stripe F where
  x := i.1 * m.d
  y := ((i.1:ℝ) + 1) * m.d
  g := i.2
  xy := mul_lt_mul_of_pos_right (lt_add_one _) m.pos
  len_le := by simpa [add_mul] using m.le

def index (F : Level) (z : TimeAxis) : Index F := (⌊z.t / m.d⌋, F.res z.g)

lemma stripe_x (i : Index F) : (m.stripe i).x = i.1 * m.d := rfl
lemma stripe_y (i : Index F) : (m.stripe i).y = ((i.1:ℝ) + 1) * m.d := rfl
@[simp] lemma stripe_g (i : Index F) : (m.stripe i).g = i.2 := rfl
@[simp] lemma stripe_len (i : Index F) : (m.stripe i).len = m.d := by
  simp [Stripe.len, stripe, add_mul]

lemma floor_eq (i : Index F) (x : ℝ) :
    ⌊x / m.d⌋ = i.1 ↔ x ∈ (m.stripe i).band := by
  rw [Int.floor_eq_iff, le_div_iff₀ m.pos, div_lt_iff₀ m.pos]
  rfl

lemma index_eq (z) (i : Index F) : m.index F z = i ↔ z ∈ (m.stripe i).set := by
  rw [Prod.ext_iff, Stripe.mem_set, ← m.floor_eq]
  rfl

lemma mem_stripe (F : Level) (z) : z ∈ (m.stripe (m.index F z)).set :=
  (m.index_eq ..).mp rfl

lemma disjoint {i j : Index F} (hne : i ≠ j) :
    Disjoint (m.stripe i).set (m.stripe j).set := by
  rw [disjoint_left]
  intro z
  rw [← m.index_eq, ← m.index_eq]
  exact fun h h' => hne (h.symm.trans h')

lemma finite_meet (F : Level) (C : ℝ) :
    {i : Index F | ∃ z ∈ (m.stripe i).set, |z.t| ≤ C}.Finite := by
  refine ((finite_Icc ⌊-C / m.d⌋ ⌊C / m.d⌋).prod (finite_univ (α := F.G))).subset ?_
  rintro i ⟨z, hz, h⟩
  rw [← (m.index_eq ..).mpr hz]
  have mono : Monotone fun x => ⌊x / m.d⌋ :=
    fun _ _ h => Int.floor_mono (div_le_div_of_nonneg_right h m.pos.le)
  exact ⟨⟨mono (abs_le.mp h).1, mono (abs_le.mp h).2⟩, trivial⟩

def test (n : ℕ) : Mesh where
  d := 1 / ((n:ℝ) + 2)
  pos := by positivity
  le := by
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ) + 2)]
    linarith only [Nat.cast_nonneg (α := ℝ) n]

lemma tendsto_test : Tendsto (fun n => (test n).d) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

end Mesh

/-- A step mask specified by a finite table of nonnegative heights on a mesh. -/
@[ext] structure Step (F : Level) (m : Mesh) where
  h : Index F → ℝ
  nn (i) : 0 ≤ h i
  finite : {i | 0 < h i}.Finite

namespace Step
variable {F : Level} {m : Mesh} (S : Step F m)

def supp := S.finite.toFinset

@[simp] lemma mem_supp (i) : i ∈ S.supp ↔ 0 < S.h i := S.finite.mem_toFinset

lemma h_zero {i} (hi : i ∉ S.supp) : S.h i = 0 :=
  (not_lt.mp (mt (S.mem_supp i).mpr hi)).antisymm (S.nn i)

def prof := ∑ i ∈ S.supp, (m.stripe i).packet (S.h i)

lemma prof_on {i z} (hz : z ∈ (m.stripe i).set) : S.prof z = S.h i := by
  rw [prof, Profile.sum_apply, Finset.sum_eq_single i]
  · exact Stripe.packet_of_mem _ hz _
  · intro j _ hji
    exact Stripe.packet_of_notMem _ (disjoint_right.mp (m.disjoint hji) hz) _
  · intro hi; simp [S.h_zero hi]

lemma prof_apply (z) : S.prof z = S.h (m.index F z) := S.prof_on (m.mem_stripe F z)

lemma prof_nonneg : 0 ≤ S.prof := by
  intro z; rw [prof_apply]; exact S.nn _

lemma packet_le (i) : (m.stripe i).packet (S.h i) ≤ S.prof :=
  Stripe.packet_le _ S.prof_nonneg fun _ hz => (S.prof_on hz).ge

lemma prof_level : S.prof.AtLevel F :=
  Profile.AtLevel.sum (fun _ _ => Stripe.packet_level ..)

lemma prof_basic : S.prof.Basic :=
  ⟨S.prof_nonneg, Profile.Compact.sum (fun i _ => (Stripe.packet_basic _ (S.nn i)).compact)⟩

lemma mu_prof : S.prof.mu = ∑ i ∈ S.supp, S.h i * (m.stripe i).κ := by
  rw [prof, Profile.mu_sum]
  simp_rw [Stripe.mu_packet]

lemma nu_prof : S.prof.nu = ∑ i ∈ S.supp, S.h i * (m.stripe i).ικ := by
  rw [prof, Profile.nu_sum]
  simp_rw [Stripe.nu_packet]

lemma prof_le {p : Profile} (hp : 0 ≤ p)
    (h : ∀ i ∈ S.supp, (m.stripe i).packet (S.h i) ≤ p) :
    S.prof ≤ p := by
  intro z
  let i := m.index F z
  rw [prof_apply]
  by_cases hi : i ∈ S.supp
  · exact le_trans (Stripe.packet_of_mem _ (m.mem_stripe F z) _).ge (h i hi z)
  · exact le_trans (S.h_zero hi).le (hp z)

lemma prof_eq_sup {t : Finset (Index F)} (ht : t.Nonempty) (hs : S.supp ⊆ t) :
    S.prof = t.sup' ht (fun i => (m.stripe i).packet (S.h i)) := by
  let f := fun i => (m.stripe i).packet (S.h i)
  apply le_antisymm
  · apply S.prof_le
    · obtain ⟨i, hi⟩ := ht
      exact (Stripe.packet_nonneg _ (S.nn i)).trans (Finset.le_sup' f hi)
    · exact fun i hi => Finset.le_sup' f (hs hi)
  · exact Finset.sup'_le _ _ (fun i _ => S.packet_le i)

lemma prof_eq_zero (he : S.supp = ∅) : S.prof = 0 := by simp [prof, he]

lemma prof_eq_sum {t : Finset (Index F)} (hs : S.supp ⊆ t) :
    S.prof = ∑ i ∈ t, (m.stripe i).packet (S.h i) :=
  Finset.sum_subset hs (by intro i _ hi; simp [S.h_zero hi])

lemma prof_injective : Function.Injective (prof (F := F) (m := m)) := by
  intro S T he
  ext i
  obtain ⟨z, hz⟩ := (m.stripe i).nonempty_set
  rw [← S.prof_on hz, ← T.prof_on hz, he]

/-- Adding steps. -/
instance : Add (Step F m) := ⟨fun S T =>
  ⟨fun i => S.h i + T.h i,
    fun i => add_nonneg (S.nn _) (T.nn _),
    (S.finite.union T.finite).subset (by
      intro i (hi : 0 < S.h i + T.h i)
      change 0 < S.h i ∨ 0 < T.h i
      by_contra! hf
      exact hi.not_ge (add_nonpos hf.1 hf.2))⟩⟩

@[simp] lemma add_h (T : Step F m) (i) :
    (S + T).h i = S.h i + T.h i := rfl

@[simp] lemma add_prof (T : Step F m) :
    (S + T).prof = S.prof + T.prof := by
  ext; simp [prof_apply]

instance : Min (Step F m) := ⟨fun S T =>
  ⟨fun i => min (S.h i) (T.h i),
    fun _ => le_min (S.nn _) (T.nn _),
    S.finite.subset (fun i h => lt_of_lt_of_le (a := 0) h (min_le_left (S.h i) (T.h i)))⟩⟩

@[simp] lemma inf_h (T : Step F m) (i) :
    (S ⊓ T).h i = S.h i ⊓ T.h i := rfl

@[simp] lemma inf_prof (T : Step F m) :
    (S ⊓ T).prof = S.prof ⊓ T.prof := by
  ext; simp [prof_apply]

/-- Rescale (heights only). -/
def scale {a : ℝ} (ha : 0 ≤ a) : Step F m where
  h i := a * S.h i
  nn i := mul_nonneg ha (S.nn i)
  finite := S.finite.subset (fun _ h => pos_of_mul_pos_right h ha)

@[simp] lemma scale_h {a : ℝ} (ha : 0 ≤ a) (i) :
    (S.scale ha).h i = a * S.h i := rfl

@[simp] lemma scale_prof {a : ℝ} (ha : 0 ≤ a) :
    (S.scale ha).prof = a • S.prof := by
  ext; simp [prof_apply]

/-- Frequency mass computed with lower endpoints. -/
def lower := ∑ i ∈ S.supp, S.h i * (Real.exp (m.stripe i).x * (m.stripe i).κ)

lemma lower_le_nu : S.lower ≤ S.prof.nu := by
  rw [nu_prof]
  exact Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (Stripe.lower_le _) (S.nn _))

lemma nu_le_exp_mul_lower : S.prof.nu ≤ Real.exp m.d * S.lower := by
  rw [nu_prof, lower, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm, ← mul_assoc (Real.exp m.d), ← Real.exp_add]
  have : m.d + (m.stripe i).x = (m.stripe i).y :=
    (eq_sub_iff_add_eq.mp (m.stripe_len i).symm)
  rw [this]
  exact mul_le_mul_of_nonneg_left (Stripe.le_upper _) (S.nn _)

lemma tendsto_lower {m : ℕ → Mesh} (hm : Tendsto (fun n => (m n).d) atTop (𝓝 0))
    (t : ∀ n, Step F (m n)) {c}
    (h : Tendsto (fun n => (t n).prof.nu) atTop (𝓝 c)) :
    Tendsto (fun n => (t n).lower) atTop (𝓝 c) := by
  have h' : Tendsto (fun n => (t n).prof.nu / Real.exp (m n).d) atTop (𝓝 c) := by
    simpa using! h.div hm.rexp (Real.exp_pos _).ne'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h' h
    (fun n => (div_le_iff₀' (Real.exp_pos _)).mpr (nu_le_exp_mul_lower _))
    (fun _ => lower_le_nu _)

end Step

end BSD.P2.Film

namespace BSD.P2.Profile
open Film MeasureTheory

/-- Minorants converging pointwise. -/
structure Rises (p : Profile) (f : ℕ → Profile) : Prop where
  nn (n) : 0 ≤ f n
  le (n) : f n ≤ p
  lim (z) : Tendsto (fun n => f n z) atTop (𝓝 (p z))

variable {p q : Profile} {f g : ℕ → Profile}

lemma Rises.mu (h : p.Rises f) : Tendsto (fun n => (f n).mu) atTop (𝓝 p.mu) := by
  refine tendsto_integral_of_dominated_convergence p
    (fun n => (f n).integrable.1) p.integrable ?_ (.of_forall h.lim)
  intro n
  refine .of_forall fun z => ?_
  rw [Real.norm_of_nonneg (h.nn n z)]
  exact h.le n z

lemma Rises.nu (h : p.Rises f) : Tendsto (fun n => (f n).nu) atTop (𝓝 p.nu) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (f n).integrable_R.1) p.integrable_R ?_ (.of_forall fun z => (h.lim z).const_mul _)
  intro n
  refine .of_forall fun z => ?_
  rw [Real.norm_of_nonneg (mul_nonneg z.R_pos.le (h.nn n z))]
  exact mul_le_mul_of_nonneg_left (h.le n z) z.R_pos.le

lemma Rises.add (h : p.Rises f) (k : q.Rises g) :
    (p + q).Rises fun n => f n + g n :=
  ⟨fun _ => add_nonneg (h.nn _) (k.nn _), fun _ => add_le_add (h.le _) (k.le _),
   fun z => (h.lim z).add (k.lim z)⟩

lemma Rises.inf (h : p.Rises f) (k : q.Rises g) :
    (p ⊓ q).Rises fun n => f n ⊓ g n :=
  ⟨fun _ => le_inf (h.nn _) (k.nn _), fun _ => inf_le_inf (h.le _) (k.le _),
   fun z => (h.lim z).min (k.lim z)⟩

lemma Rises.smul (h : p.Rises f) {a : ℝ} (ha : 0 ≤ a) :
    (a • p).Rises fun n => a • f n :=
  ⟨fun _ => smul_nonneg ha (h.nn _), fun _ => smul_le_smul_of_nonneg_left (h.le _) ha,
   fun z => (h.lim z).const_mul a⟩

variable {F : Level}

/-- A condition on profile values holding in a neighbourhood will hold on the closed
stripe containing the point (closed extension of the stripe), for all fine meshes. -/
lemma AtLevel.eventually_stripe (h : p.AtLevel F)
    {m : ℕ → Mesh} (hm : Tendsto (fun n => (m n).d) atTop (𝓝 0))
    (z : TimeAxis) {P : ℝ → Prop} (hz : ∀ᶠ y in 𝓝 z, P (p y)) :
    ∀ᶠ n in atTop, ∀ y ∈ closure ((m n).stripe ((m n).index F z)).set, P (p y) := by
  have h' : ∀ᶠ t : ℝ in 𝓝 z.t, P (p ⟨t, z.g⟩) := by
    have hc : Continuous (fun t : ℝ => (⟨t, z.g⟩ : TimeAxis)) := by fun_prop
    exact hc.continuousAt.eventually hz
  obtain ⟨ε, hε, hf⟩ := Metric.eventually_nhds_iff.mp h'
  filter_upwards [hm.eventually (gt_mem_nhds hε)] with n hn y hy
  have he : p y = p ⟨y.t,z.g⟩ := by
    apply h
    apply TimeType.ext
    · rfl
    · exact ((Stripe.mem_closure _ _).mp hy).2
  rw [he]
  apply hf
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (Stripe.abs_sub_le _ hy (subset_closure ((m n).mem_stripe F z)))
  rwa [Mesh.stripe_len]

/-- Steps under the profile. -/
def Basic.inner (hp : p.Basic) (F : Level) (m : Mesh) : Step F m where
  h i := sInf (p '' (m.stripe i).set)
  nn i := le_csInf ((m.stripe i).nonempty_set.image p) (by rintro _ ⟨z,_,rfl⟩; exact hp.nonneg z)
  finite := by
    obtain ⟨C,hC⟩ := hp.compact
    refine (m.finite_meet F C).subset ?_
    intro i (hi : 0 < sInf (p '' (m.stripe i).set))
    obtain ⟨z,hz⟩ := (m.stripe i).nonempty_set
    refine ⟨z,hz,hC z (hi.trans_le (csInf_le ?_ ⟨z,hz,rfl⟩)).ne'⟩
    exact ⟨0, by rintro _ ⟨y,_,rfl⟩; exact hp.nonneg y⟩

lemma Basic.inner_le (hp : p.Basic) (F : Level) (m : Mesh) : (hp.inner F m).prof ≤ p := by
  intro z
  rw [Step.prof_apply]
  exact csInf_le ⟨0, by rintro _ ⟨y,_,rfl⟩; exact hp.nonneg y⟩ ⟨z, m.mem_stripe F z, rfl⟩

lemma Lsc.rises_inner (hp : p.Lsc) (hpF : p.AtLevel F)
    {m : ℕ → Mesh} (hm : Tendsto (fun n => (m n).d) atTop (𝓝 0)) :
    p.Rises fun n => (hp.toBasic.inner F (m n)).prof := by
  refine ⟨fun _ => Step.prof_nonneg _, fun _ => hp.toBasic.inner_le _ _, fun z => ?_⟩
  refine tendsto_order.2 ⟨?_, fun _ h => .of_forall fun n => ((hp.toBasic.inner_le _ _) z).trans_lt h⟩
  intro a ha
  obtain ⟨b, hab, hb⟩ := exists_between ha
  filter_upwards [hpF.eventually_stripe hm z (P := (b < ·)) (hp.lsc z b hb)] with n hn
  rw [Step.prof_apply]
  exact hab.trans_le (le_csInf (Stripe.nonempty_set _ |>.image p)
    (by rintro _ ⟨y,hy,rfl⟩; exact (hn y (subset_closure hy)).le))

end BSD.P2.Profile

end OAI.NumberTheory.BirchSwinnertonDyer
