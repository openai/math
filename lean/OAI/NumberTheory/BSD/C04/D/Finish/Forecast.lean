module

public import OAI.NumberTheory.BSD.C04.Down.Core
public import OAI.NumberTheory.HeckeWeil.AR.Rank

@[expose] public section

noncomputable section

open Set Filter MeasureTheory OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

namespace OAI.NumberTheory.BSD.C04.Finish

variable {α : Type} [Fintype α] {h : ℝ} {a : α → ℝ} {L : Type*} [RankLat L]

/-- A partial dictionary between events and cuts, valid at one age thickness
and one labeled frame. -/
structure Forecast (h : ℝ) (a : α → ℝ) (L : Type*) [RankLat L] where
  Raw : Set (Age α) → L → Prop
  empty : Raw ∅ ⊥
  univ : Raw univ ⊤
  inf {s t x y} : Raw s x → Raw t y → Raw (s ∩ t) (x ⊓ y)
  sup {s t x y} : Raw s x → Raw t y → Raw (s ∪ t) (x ⊔ y)
  rank {s x} : Raw s x → len x = total L * (ageMeasure h a).real s
  full : ∀ᵐ p ∂ageMeasure h a, p ∈ ageBox h a

namespace Forecast

variable (F : Forecast h a L)

/-- Event interpretation allowing one increasing limit. -/
def Has (s : Set (Age α)) (x : L) : Prop :=
  ∃ (S : ℕ → Set (Age α)) (X : ℕ → L),
    (∀ n, F.Raw (S n) (X n)) ∧
    Monotone (fun n => S n ∩ ageBox h a) ∧
    (∀ p ∈ ageBox h a, p ∈ s ↔ ∃ n, p ∈ S n) ∧
    Tendsto X atTop (𝓝 x)

lemma has {s x} (hx : F.Raw s x) : F.Has s x :=
  ⟨fun _ => s, fun _ => x, fun _ => hx, monotone_const, by simp, tendsto_const_nhds⟩

lemma bot : F.Has ∅ ⊥ := F.has F.empty
lemma top : F.Has Set.univ ⊤ := F.has F.univ


private lemma vol_limit
    {S : ℕ → Set (Age α)} {s : Set (Age α)}
    (full : ∀ᵐ p ∂ageMeasure h a, p ∈ ageBox h a)
    (le : ∀ n p, p ∈ ageBox h a → p ∈ S n → p ∈ s)
    (cov : ∀ p ∈ ageBox h a, p ∈ s → ∀ᶠ n in atTop, p ∈ S n) :
    Tendsto (fun n => (ageMeasure h a).real (S n)) atTop (𝓝 ((ageMeasure h a).real s)) := by
  let T (n : ℕ) := {p | ∀ m ≥ n, p ∈ S m}
  have union : (⋃ n, T n) =ᵐ[ageMeasure h a] s := by
    filter_upwards [full] with p hp
    rw [mem_iUnion]
    exact propext ⟨fun ⟨n,hn⟩ => le n p hp (hn n le_rfl),
      fun hs => eventually_atTop.mp (cov p hp hs)⟩
  simp only [measureReal_def, ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top _ _)]
  have hT : Tendsto (fun n => ageMeasure h a (T n)) atTop (𝓝 (ageMeasure h a s)) := by
    rw [← measure_congr union]
    exact tendsto_measure_iUnion_atTop
      (show Monotone T from fun _ _ h _ hp _ hy => hp _ (h.trans hy))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hT tendsto_const_nhds
    (fun _ => measure_mono (fun _ hp => hp _ le_rfl))
    (fun n => measure_mono_ae (full.mono (le n)))

namespace Has

variable {F} {s t : Set (Age α)} {x y : L}

lemma congr (hx : F.Has s x) (h : ∀ p ∈ ageBox h a, p ∈ s ↔ p ∈ t) :
    F.Has t x := by
  obtain ⟨S, X, h₁, h₂, h₃, h₄⟩ := hx
  exact ⟨S, X, h₁, h₂, fun p hp => (h p hp).symm.trans (h₃ p hp), h₄⟩

lemma inf (hx : F.Has s x) (hy : F.Has t y) : F.Has (s ∩ t) (x ⊓ y) := by
  obtain ⟨S, X, hxS, hxM, hxE, hxT⟩ := hx
  obtain ⟨T, Y, hyS, hyM, hyE, hyT⟩ := hy
  refine ⟨fun n => S n ∩ T n, fun n => X n ⊓ Y n,
    fun n => F.inf (hxS n) (hyS n), ?_, ?_, hxT.inf_nhds hyT⟩
  · rintro n m hnm p ⟨⟨h₁,h₂⟩,hb⟩
    exact ⟨⟨(hxM hnm ⟨h₁,hb⟩).1, (hyM hnm ⟨h₂,hb⟩).1⟩,hb⟩
  · intro p hb
    rw [mem_inter_iff, hxE p hb, hyE p hb]
    constructor
    · rintro ⟨⟨n,hn⟩, m, hm⟩
      exact ⟨max n m, (hxM (le_max_left ..) ⟨hn,hb⟩).1, (hyM (le_max_right ..) ⟨hm,hb⟩).1⟩
    · rintro ⟨n,h₁,h₂⟩
      exact ⟨⟨n,h₁⟩,n,h₂⟩

lemma sup (hx : F.Has s x) (hy : F.Has t y) : F.Has (s ∪ t) (x ⊔ y) := by
  obtain ⟨S, X, hxS, hxM, hxE, hxT⟩ := hx
  obtain ⟨T, Y, hyS, hyM, hyE, hyT⟩ := hy
  refine ⟨fun n => S n ∪ T n, fun n => X n ⊔ Y n,
    fun n => F.sup (hxS n) (hyS n), ?_, ?_, hxT.sup_nhds hyT⟩
  · rintro n m hnm p ⟨h₁|h₂,hb⟩
    · exact ⟨.inl (hxM hnm ⟨h₁,hb⟩).1,hb⟩
    · exact ⟨.inr (hyM hnm ⟨h₂,hb⟩).1,hb⟩
  · intro p hb
    rw [mem_union, hxE p hb, hyE p hb, ← exists_or]
    rfl

lemma len_eq (hx : F.Has s x) :
    len x = total L * (ageMeasure h a).real s := by
  obtain ⟨S, X, hxS, hxM, hxE, hxT⟩ := hx
  apply tendsto_nhds_unique hxT.len
  simp_rw [fun n => F.rank (hxS n)]
  apply tendsto_const_nhds.mul
  refine vol_limit F.full (fun n p hp he => (hxE p hp).mpr ⟨n,he⟩) ?_
  intro p hp hps
  obtain ⟨n,hpn⟩ := (hxE p hp).mp hps
  exact (eventually_ge_atTop n).mono fun m hm => (hxM hm ⟨hpn,hp⟩).1

lemma le (hx : F.Has s x) (hy : F.Has t y) (hst : ∀ p ∈ ageBox h a, p ∈ s → p ∈ t) :
    x ≤ y := by
  have hz : F.Has s (x ⊓ y) :=
    (hx.inf hy).congr fun p hp => ⟨fun he => he.1, fun he => ⟨he, hst p hp he⟩⟩
  exact inf_eq_left.mp (eq_of_len_eq inf_le_left (hz.len_eq.trans hx.len_eq.symm))

lemma eq (hx : F.Has s x) (hy : F.Has t y) (hst : ∀ p ∈ ageBox h a, p ∈ s ↔ p ∈ t) :
    x = y :=
  le_antisymm (hx.le hy fun p hp => (hst p hp).mp) (hy.le hx fun p hp => (hst p hp).mpr)

lemma uniq (hx : F.Has s x) (hy : F.Has s y) : x = y :=
  hx.eq hy fun _ _ => Iff.rfl

end Has

lemma has_iInf {ι : Type*} [Finite ι] {s : ι → Set (Age α)} {x : ι → L}
    (hx : ∀ i, F.Has (s i) (x i)) :
    F.Has (⋂ i, s i) (⨅ i, x i) := by
  classical
  cases nonempty_fintype ι
  have m (t : Finset ι) : F.Has (⋂ i ∈ t, s i) (⨅ i ∈ t, x i) := by
    induction t using Finset.induction_on with
    | empty => simpa using F.top
    | @insert i t _ ih => rw [Finset.iInf_insert, Finset.set_biInter_insert]; exact (hx i).inf ih
  simpa using m Finset.univ

lemma read_limit
    {X : ℕ → L} {S : ℕ → Set (Age α)}
    {s : Set (Age α)}
    (hx : ∀ n, F.Raw (S n) (X n))
    (m : ∀ ⦃n m⦄, n ≤ m → ∀ p ∈ ageBox h a, p ∈ S n → p ∈ S m)
    (e : ∀ p ∈ ageBox h a, p ∈ s ↔ ∃ n, p ∈ S n) :
    F.Has s (⨆ n, X n) ∧ Tendsto X atTop (𝓝 (⨆ n, X n)) := by
  have t := tendsto_atTop_iSup
    (show Monotone X from fun _ _ h => (F.has (hx _)).le (F.has (hx _)) (m h))
  exact ⟨⟨S, X, hx, fun _ _ h p hp => ⟨m h p hp.2 hp.1,hp.2⟩, e, t⟩, t⟩

/-- Convergence, without monotonicity, to an already understood cut.
Approximating events should be contained in the target on the age box and
eventually contain each of the target points. -/
lemma converges {S : ℕ → Set (Age α)} {X : ℕ → L} {s x}
    (hX : ∀ n, F.Has (S n) (X n)) (hx : F.Has s x)
    (le : ∀ n p, p ∈ ageBox h a → p ∈ S n → p ∈ s)
    (cov : ∀ p ∈ ageBox h a, p ∈ s → ∀ᶠ n in atTop, p ∈ S n) :
    Tendsto X atTop (𝓝 x) := by
  have m : Tendsto (fun n => len (X n)) atTop (𝓝 (len x)) := by
    simp_rw [hx.len_eq, fun n => (hX n).len_eq]
    exact tendsto_const_nhds.mul (vol_limit F.full le cov)
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq_d1, fun n => d1_of_le ((hX n).le hx (le n))]
  simpa using m.const_sub (len x)

/-! ### Special sequences -/

private lemma approx_imp {u y d e b : ℝ} (hu : 0 < u) (he : 0 ≤ e) (hb : 0 ≤ b)
    (hst : u + b*y < b*d-e) : y < d := by
  by_contra! h
  linarith [mul_le_mul_of_nonneg_left h hb]

private lemma approx_cov (u : ℝ) {y d : ℝ} (h : y < d) {b e : ℕ → ℝ} {M : ℝ}
    (hb : Tendsto b atTop atTop) (he : ∀ n, e n ≤ M) :
    ∀ᶠ n in atTop, u + b n * y < b n * d - e n := by
  filter_upwards [hb.eventually (eventually_gt_atTop ((u+M)/(d-y)))] with n hn
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [he n]

lemma rectangle {X : ℕ → L} (i : α) (d : ℝ)
    (hx : ∀ n : ℕ, F.Raw {p | p.1 + (n+1:ℝ)*p.2 i < (n+1:ℝ)*d} (X n)) :
    F.Has {p | p.2 i < d} (⨆ n, X n) := by
  have low (n : ℕ) (p : Age α) (hp : p ∈ ageBox h a)
      (he : p.1 + (n+1:ℝ)*p.2 i < (n+1:ℝ)*d) : p.2 i < d :=
    approx_imp hp.1.1 (e:=0) le_rfl (b:=n+1) (by positivity) (by rwa [sub_zero])
  refine (F.read_limit hx ?_ ?_).1
  · simp only [mem_ofPred]
    intro n m hnm p hp he
    linarith [mul_nonneg
      (sub_nonneg.mpr (show (n:ℝ) ≤ m by exact_mod_cast hnm))
      (sub_nonneg.mpr (low n p hp he).le)]
  · intro p hp
    simp only [mem_ofPred]
    refine ⟨fun he => ?_, fun ⟨n,he⟩ => low n p hp he⟩
    have hb : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using (approx_cov p.1 he hb (e := fun _ => 0) (fun _ => le_rfl)).exists

lemma rectangle_limit {X : ℕ → L} {i : α} {d : ℝ}
    {b e : ℕ → ℝ} {M : ℝ} {x : L}
    (hb : Tendsto b atTop atTop) (hb' : ∀ n, 0 ≤ b n)
    (he : ∀ n, e n ∈ Icc 0 M)
    (hx : ∀ n, F.Has {p | p.1 + b n * p.2 i < b n * d - e n} (X n))
    (hrect : F.Has {p | p.2 i < d} x) :
    Tendsto X atTop (𝓝 x) :=
  F.converges hx hrect
    (fun n _ hp => approx_imp hp.1.1 (he n).1 (hb' n))
    (fun p _ h => approx_cov p.1 h hb (fun n => (he n).2))

lemma age_limit {X : ℕ → L} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (hx : ∀ n, F.Has {p | p.1 < h - e n} (X n)) :
    Tendsto X atTop (𝓝 ⊤) :=
  F.converges hx F.top (fun _ _ _ _ => trivial)
    fun p hp _ =>
      (he.eventually (gt_mem_nhds (sub_pos.mpr hp.1.2))).mono fun n hn =>
        show p.1 < h - e n by change e n < h - p.1 at hn; linarith

end Forecast

end OAI.NumberTheory.BSD.C04.Finish
