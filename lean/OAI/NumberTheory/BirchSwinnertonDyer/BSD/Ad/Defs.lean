module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.BAmbient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.DCore


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


namespace Place

variable (p : Place) {A B : Slot}

def rateSeq (A : Slot) (i : ℕ) : ℝ := p.lam i ^ 2 * Real.log (A.dim i)

def rate (A : Slot) : ℝ := (p.ζ (p.rateSeq A)).std

/-- Finite rate. -/
def Rated (A : Slot) : Prop := (p.ζ (p.rateSeq A)).Finite

theorem rated_iff : p.Rated A ↔ ∃ r, Tendsto (p.rateSeq A) p.u (𝓝 r) :=
  exists_congr fun _ => p.ζ_cash

theorem Rated.tendsto {p} (h : Rated p A) :
    Tendsto (p.rateSeq A) p.u (𝓝 (p.rate A)) := Z.Finite.tendsto h

theorem Rated.of_tendsto {p} {r : ℝ}
    (h : Tendsto (rateSeq p A) p.u (𝓝 r)) : p.Rated A :=
  p.rated_iff.mpr ⟨_,h⟩

theorem rate_eq {p} {r : ℝ}
    (h : Tendsto (rateSeq p A) p.u (𝓝 r)) : p.rate A = r :=
  tendsto_nhds_unique (Rated.of_tendsto h).tendsto h

theorem rateSeq_perm (σ : Reindex A B) : p.rateSeq A = p.rateSeq B := by
  funext i; simp [rateSeq, Shape.dim, σ.card_eq]

theorem Rated.perm {p} (h : Rated p A) (σ : Reindex A B) : p.Rated B := by
  rw [Rated, ← rateSeq_perm p σ]
  exact h

theorem rate_perm (σ : Reindex A B) : p.rate A = p.rate B := by
  simp [rate, rateSeq_perm p σ]

@[simp] theorem rateSeq_one : p.rateSeq 1 = 0 := by funext i; simp [rateSeq]
@[simp] theorem rated_one : p.Rated 1 := by simp [Rated]
@[simp] theorem rate_one : p.rate 1 = 0 := by simp [rate]

variable [Live A] [Live B]

theorem rateSeq_nonneg (A : Slot) [Live A] (i : ℕ) : 0 ≤ p.rateSeq A i :=
  mul_nonneg (sq_nonneg _) (Real.log_nonneg (by
    unfold Shape.dim; exact_mod_cast (show 1 ≤ A.card i from Live.pos i)))

theorem rate_nonneg (A : Slot) [Live A] : 0 ≤ p.rate A := by
  by_cases h : p.Rated A
  · exact ge_of_tendsto' h.tendsto (p.rateSeq_nonneg A)
  unfold Rated at h
  rw [rate, Z.std, _root_.dite_eq_right h]

@[simp] theorem rateSeq_mul (A B : Slot) [Live A] [Live B] :
    p.rateSeq (A * B) = p.rateSeq A + p.rateSeq B := by
  funext i
  simp [rateSeq, Real.log_mul (A.dim_pos i).ne' (B.dim_pos i).ne', mul_add]

variable {p}

theorem Rated.mul (h : p.Rated A) (k : p.Rated B) : p.Rated (A * B) := by
  rw [Rated, rateSeq_mul, map_add]; exact Z.Finite.add h k

theorem rate_mul (h : p.Rated A) (k : p.Rated B) :
    p.rate (A * B) = p.rate A + p.rate B := by
  rw [rate, rateSeq_mul, map_add]; exact Z.Finite.std_add h k

theorem Rated.of_bound {c : ℝ} (h : ∀ᶠ i in p.u, p.rateSeq A i ≤ c) : p.Rated A :=
  Z.finite_of_bounds (p.ζ_mono (Eventually.of_forall (p.rateSeq_nonneg A))) (p.ζ_mono h)

@[simp] theorem rated_mul_iff :
    p.Rated (A * B) ↔ p.Rated A ∧ p.Rated B := by
  refine ⟨fun h => ?_, fun k => k.1.mul k.2⟩
  obtain ⟨c,hc⟩ := exists_gt (p.rate (A * B))
  have hc := h.tendsto.eventually (gt_mem_nhds hc)
  rw [rateSeq_mul] at hc
  constructor <;> apply Rated.of_bound (c:=c) <;> filter_upwards [hc] with i hi <;>
    change p.rateSeq A i + p.rateSeq B i < c at hi
  · linarith [p.rateSeq_nonneg B i]
  · linarith [p.rateSeq_nonneg A i]

end Place

/-- A nonempty finite set of temperatures in an interval, touching both ends. -/
structure Fan where
  lo : ℝ
  hi : ℝ
  taps : Finset ℝ
  lo_mem : lo ∈ taps
  hi_mem : hi ∈ taps
  within : ∀ t ∈ taps, lo ≤ t ∧ t ≤ hi

namespace Fan

theorem le (F : Fan) : F.lo ≤ F.hi := (F.within _ F.lo_mem).2

@[simps] def pair (s t : ℝ) : Fan where
  lo := min s t
  hi := max s t
  taps := {min s t, max s t}
  lo_mem := by simp
  hi_mem := by simp
  within x hx := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have h := (min_le_left s t).trans (le_max_left s t)
    rcases hx with rfl|rfl
    exacts [⟨le_rfl,h⟩, ⟨h,le_rfl⟩]

theorem pair_comm (s t : ℝ) : pair s t = pair t s := by
  simp [pair, min_comm s, max_comm s]

/-- Broadcast a label to the taps. -/
@[instance_reducible] def rack (F : Fan) (I : Type) [Finite I] (lam : ℝ) : Rack I where
  box := Box.legs (fun t : F.taps => coord 0 (lam * t)) (fun _ => I)
  code := ⟨fun i _ => i, fun _ _ e => congrFun e ⟨_, F.lo_mem⟩⟩

@[simp] theorem rack_code (F : Fan) (I : Type) [Finite I] (lam) (i) (t : F.taps) :
    (F.rack I lam).code i t = i := rfl

@[instance_reducible] def sheet (F : Fan) (p : Place) (A : Slot) : p.Sheet A where
  rack i := F.rack (A i) (p.lam i)
  near ε h := by
    have he : ∀ᶠ i in p.u, ∀ t : F.taps, |p.lam i * t| ≤ ε := by
      apply eventually_all.mpr
      intro t
      exact (p.tendsto.mul_const (t : ℝ)).abs.eventually
        (ge_mem_nhds (by simpa using h))
    filter_upwards [he] with i hi x hx
    have h' : x ∈ (F.rack (A i) (p.lam i)).box.fmt.support := by
      simpa [Box.support] using hx
    apply show (F.rack (A i) (p.lam i)).box.fmt.support ⊆
        {x | ∃ y, |y| ≤ ε ∧ x = coord 0 y} from
      (Format.on_iff _).mp (Format.legs_on (fun t => ⟨_,hi t,rfl⟩))
    exact h'

/-- Centering scalar factor. -/
def scalar (F : Fan) (A : Slot) (i : ℕ) : ℂ :=
  Real.exp (-((F.hi-F.lo) / 2 * Real.log (A.dim i)))

theorem scalar_ne_zero (F : Fan) (A : Slot) (i : ℕ) : F.scalar A i ≠ 0 := by
  simp [scalar]

end Fan

/-- Wire sheet for a temperature. -/
@[instance_reducible] def Place.qSheet (p : Place) (A : Slot) (t : ℝ) : p.Sheet A :=
  .leg A (fun i => p.lam i * t) (by simpa using p.tendsto.mul_const t)

namespace Ambient

variable (a : Ambient)

/-- Wire generator: identity rows, one-leg sheet. -/
@[instance_reducible] def qGen (A : Slot) (t : ℝ) : a.env.Gen A :=
  (a.qSheet A t).gen

theorem qGen_zero (A : Slot) : a.qGen A 0 = a.env.base A := by
  simp [qGen, Place.qSheet]
  rfl

theorem portal_qGen (A : Slot) (t : ℝ) : a.env.Portal (a.qGen A t) :=
  ⟨_,.leg ..,rfl⟩

/-- GHZ generator with any taps. -/
@[instance_reducible] def ghzGen (A : Slot) (F : Fan) : a.env.Gen A where
  col := A
  lay := F.sheet a.toPlace A
  row := F.scalar A • 1
  full := by
    refine ⟨(fun i => (F.scalar A i)⁻¹) • 1, ?_⟩
    have ho : F.scalar A * (fun i => (F.scalar A i)⁻¹) = 1 :=
      funext fun _ => mul_inv_cancel₀ (F.scalar_ne_zero _ _)
    rw [Mat.smul_mm, Mat.one_mm, smul_smul, ho, one_smul]

/-- The interval template (endpoints unordered). At finite rate,
given by any GHZ generator for this interval; see `ofProg_ghzGen`.
Outside finite rate declared zero. -/
def ghz (A : Slot) [Live A] (l u : ℝ) : Core a.env A :=
  if a.Rated A then
    (Cloud.ofProg (a.env.gen (a.ghzGen A (.pair l u)))).core
  else 0

/-- The single wire. -/
def q (A : Slot) [Live A] (t : ℝ) : Core a.env A :=
  a.ghz A t t

theorem ghz_comm (A : Slot) [Live A] (l u : ℝ) :
    a.ghz A l u = a.ghz A u l := by simp [ghz, Fan.pair_comm l u]

@[simp] theorem ghz_self (A : Slot) [Live A] (t : ℝ) :
    a.ghz A t t = a.q A t := rfl

end Ambient

/-- Template products tapping throughout a common interval.

Used for classical control of any template for a contained interval.
A syntactic sufficient criterion; see `Core.Taps.control`. -/
inductive Core.Taps {a : Ambient} :
    {A : Slot} → [Live A] → Core a.env A → ℝ → ℝ → Prop
  | ghz {A} [Live A] (r : a.Rated A) {l u} (o : l ≤ u) : Taps (a.ghz A l u) l u
  | ten {A B} [Live A] [Live B] {x : Core a.env A} {y : Core a.env B} {l u} :
      Taps x l u → Taps y l u → Taps (x ⊗ₛ y) l u
  | perm {A B} [Live A] [Live B] {x : Core a.env A} {l u}
      (h : Taps x l u) (σ : Reindex A B) : Taps (σ ◂ₛ x) l u
  | sub {A} [Live A] {x : Core a.env A} {l u} (h : Taps x l u)
      {p q} (hp : l ≤ p) (o : p ≤ q) (hq : q ≤ u) : Taps x p q

namespace Core.Taps

variable {a : Ambient} {A : Slot} [Live A] {x : Core a.env A} {l u : ℝ}

theorem q (r : a.Rated A) (t : ℝ) : (a.q A t).Taps t t :=
  .ghz r le_rfl

theorem atTemp (h : x.Taps l u) {t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    x.Taps t t := h.sub hl le_rfl hu

theorem rated (h : x.Taps l u) : a.Rated A := by
  induction h with
  | ghz r => exact r
  | ten _ _ ih jh => exact ih.mul jh
  | perm _ σ ih => exact ih.perm σ
  | sub _ _ _ _ ih => exact ih

theorem le (h : x.Taps l u) : l ≤ u := by induction h <;> assumption

end Core.Taps
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
