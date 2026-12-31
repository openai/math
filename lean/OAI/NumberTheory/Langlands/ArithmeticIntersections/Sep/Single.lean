module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Priced
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.TriAPI

/-!
# Single-site specialization
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter MeasureTheory Tensor
open scoped Classical

variable {F S : Type}

/-- Specialize all tape formats to one site. -/
def RawX.single (u : RawX F S) (b : S) : Raw F :=
  ⟨fun x => u.val (.single b) x⟩

lemma FitTape.single {T T' : Type} (b : S) (e : T ≃ T') :
    FitTape (.single b) (.single b) e :=
  fun _ _ _ => by simp

lemma single_prod {T T' : Type} (b : S) :
    ((Format.single b).prod (.single b) : Format S (T×T')) = .single b := by
  ext
  simp [Prod.ext_iff,imp_and]

lemma single_pi (I : Type) [Finite I] {T : Type} (b : S) :
    (Format.pi (fun _ : I => Format.single b) : Format S (I → T)) = .single b := by
  ext
  simp [funext_iff]
  exact forall_comm

lemma single_support {T : Type} (b : S) :
    ↑(Format.single b (α := T)).support ⊆ ({b} : Set S) := by
  rintro z hz
  obtain ⟨_,_,h⟩ := Format.mem_support.mp hz
  by_contra hn
  exact h (fun t => (hn (Finset.mem_singleton.mp t)).elim)

variable [Field F]

lemma RawX.Law.single {u : RawX F S} {τ} (h : u.Law τ) {b : S}
    (r : u.Reserve {b} 1)
    (base : ∀ (R T : Type) [Fintype R] [Fintype T] [Nonempty R] [Nonempty T],
      u.val (.single b) (.base F R T) = Real.log (Fintype.card T)) :
    (u.single b).Law τ where
  reindex hx i e c := h.reindex _ hx i e c _ (.single b e)
  shift hx := h.shift _ hx
  row_le hx := h.row_le _ hx
  col_le hx := h.col_le _ hx
  face_le hx := h.face_le _ hx
  base := base
  prod hx hy := by
    simpa only [RawX.single,single_prod] using h.prod (.single b) hx hy (.single b)
  pow hx I _ _ := by
    simpa only [RawX.single,single_pi] using h.pow (.single b) hx I
  reps hx := h.reps _ hx
  copies hx e := h.copies _ hx e _ (fun i => .single b (e i))
  pair hx hy := by
    simpa only [RawX.single,neg_mul,one_mul] using r.pair (.single b) hx hy (single_support b)

namespace Runway

variable [PseudoMetricSpace S] {r : Runway S}

lemma cover_single {b : S} (d : dist r.center b = 1) : r.Cover {b} 1 := by
  refine ⟨by norm_num, ?_⟩
  intro L _ g τ h _ s hs
  have ss : s ⊆ {b} := fun z hz => Finset.mem_singleton.mpr (hs hz)
  rcases Finset.subset_singleton_iff.mp ss with rfl|rfl
  · have e := h.gap_eq r.center r.center
    simp [Price.gap] at e
    simp [e]
  · exact ((h.gap_eq _ _).trans d).le

variable [VolXAPI] {τ : Tariff F}

lemma price_single (hr : Isometry r.far) {g : Price S F}
    (h : g.MetricLaw τ) (ha : τ.side = 0) {b : S} (d : dist r.center b = 1) :
    ((r.ofPrice g).single b).Law τ := by
  let hg := VolXAPI.price hr h ha
  exact hg.law.single (hg.reserve _ _ ((cover_single d).2 g τ h ha))
    (fun R T _ _ _ _ => by rw [hg.base,d,one_mul])

lemma mean_single (hr : Isometry r.far) {μ : ProbabilityMeasure (Price S F)}
    (h : ∀ᵐ g : Price S F ∂μ.toMeasure, g.MetricLaw τ)
    (ha : τ.side = 0) {b : S} (d : dist r.center b = 1) :
    ((r.mean μ).single b).Law τ := by
  let hm := VolXAPI.mean hr h ha
  refine hm.law.single (hm.reserve _ _ (cover_single d)) ?_
  intro R T _ _ _ _
  unfold mean
  trans ∫ _ : Price S F, Real.log (Fintype.card T) ∂μ
  · apply integral_congr_ae
    filter_upwards [h] with g hg
    exact (price_single hr hg ha d).base R T
  · simp

omit [VolXAPI]

def standard : Runway ℂ := ⟨Complex.ofReal⟩

lemma standard_iso : Isometry standard.far := Complex.isometry_ofReal

lemma standard_center : standard.center = 0 := rfl

lemma standard_dist : dist standard.center Complex.I = 1 := by simp [standard_center]

end Runway

/-- Restriction of the multisite volume theorem to the standard plane
and single spectator. -/
theorem VolXAPI.legacy [VolXAPI] : VolAPI where
  price hg ha :=
    let hr := VolXAPI.price Runway.standard_iso hg ha
    { law := Runway.price_single Runway.standard_iso hg ha Runway.standard_dist
      score := fun hx => hr.score (.single Complex.I) hx
      tendsto := fun hx => hr.tendsto (.single Complex.I) hx
      priced_pow := fun hx j i _ _ => by
        have h := hr.priced_pow (.single Complex.I) hx j i
        rw [single_pi] at h
        exact h }
  mean hm ha :=
    let hr := VolXAPI.mean Runway.standard_iso hm ha
    { law := Runway.mean_single Runway.standard_iso hm ha Runway.standard_dist
      integrable_priced := fun hx => hr.integrable_priced (.single Complex.I) hx
      tendsto := fun hx => hr.tendsto (.single Complex.I) hx }
  triangle := by
    intro F _ u hu R T C D E _ _ _ _ _ X Y Z hx hy hz
    have h := VolXAPI.triangle (S := Unit) hu.unplaced hu.unplaced_reserve
      (.single ()) (Set.subset_univ _) hx hy hz
    rw [mul_one] at h
    exact h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
