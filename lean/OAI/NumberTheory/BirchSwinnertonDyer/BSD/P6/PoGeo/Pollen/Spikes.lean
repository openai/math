module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Latch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UniversalCover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen.Paint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen.Variation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.FullJet

/-!
## Auxiliary jet ingredients: segment marking, probes, Veronese

Preparing spanning via period expansions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen

open Ad.Door Common.TruncPath Filter Topology

section Germ
variable {L : Latch} {b : L.U}

/-- Extend an auxiliary marker along a short segment. The chosen point of
the cover is arbitrary off a neighborhood of zero. -/
def auxGerm {b : L.U} (a : Arc b L.one) (z : ℂ) : Univ b := by
  classical
  let γ := Path.segment 1 (1+z)
  exact if h : ∀ t, γ t ∈ L.U then
    let y : L.U := ⟨1+z, γ.target ▸ h 1⟩
    let g : Path L.one y :=
      ⟨⟨fun t => ⟨γ t, h t⟩, by fun_prop⟩, Subtype.ext γ.source, Subtype.ext γ.target⟩
    ⟨y, a.trans (.mk g)⟩
  else
    ⟨_, a⟩

lemma auxGerm_near (a : Arc b L.one) {V : Set L.U} (hV : V ∈ 𝓝 L.one) :
    ∀ᶠ z : ℂ in 𝓝 0,
      ∃ (y : L.U) (g : Path L.one y), (y : ℂ) = 1+z ∧
        (∀ t, g t ∈ V) ∧ auxGerm a z = ⟨y, a.trans (.mk g)⟩ := by
  obtain ⟨r, hr, le⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨s, hs, sub⟩ := Metric.mem_nhds_iff.mp
    (L.minus.isOpen_U.mem_nhds L.one_mem)
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (lt_min hr hs)] with z hz
  have h (t) : Path.segment 1 (1+z) t ∈ Metric.ball 1 (min r s) :=
    (convex_ball ..).segment_subset (x := (1:ℂ)) (y := 1+z)
      (by simpa using lt_min hr hs) (by simpa [dist_eq_norm] using hz)
      (by rw [← Path.range_segment]; exact ⟨_, rfl⟩)
  have h' (t) : Path.segment 1 (1+z) t ∈ L.U :=
    sub ((lt_min_iff.mp (Metric.mem_ball.mp (h t))).2)
  simp only [auxGerm, _root_.dite_eq_left h']
  refine ⟨_, _, ?_, ?_, rfl⟩
  · rfl
  · exact fun t => le ((lt_min_iff.mp (Metric.mem_ball.mp (h t))).1)

end Germ

variable {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

lemma Tracks.fullJet {m N : ℕ} {r : V →ₗ[ℂ] W} (hr : Function.Injective r)
    {y : ℂ → V} {a : ℕ → W}
    (h : Tracks (𝓝[≠] 0) id (r ∘ y) a)
    (sparse : ∀ n < N, ¬m ∣ n → a n = 0)
    (cover : r.range ≤ Submodule.span ℂ (a '' Set.Iio N)) :
    FullJet m N y := by
  intro L hL
  obtain ⟨u, hu⟩ := r.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hr)
  let M := L.comp u
  have e v : M (r v) = L v := congrArg L (LinearMap.congr_fun hu v)
  obtain ⟨n, hn, hne⟩ : ∃ n < N, M (a n) ≠ 0 := by
    by_contra! bad
    have le : r.range ≤ M.ker := by
      apply cover.trans
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact bad j hj
    apply hL; ext v; rw [← e]
    exact le (show r v ∈ r.range from ⟨_, rfl⟩)
  obtain ⟨k, hk, nz, ht⟩ := h.detects tendsto_id M n hne
  refine ⟨k, hk.trans_lt hn, ?_, _, nz, ?_⟩
  · by_contra nd
    exact nz (by rw [sparse k (hk.trans_lt hn) nd, map_zero])
  simpa only [Function.comp_apply, e, id_eq] using ht

variable {K R : Type} [CommRing K] [CommRing R]
variable {d : ℕ}

theorem veronese (a : K →+* R) (x : Fin (d+1) → R)
    (e : Fin (d+1) →₀ ℕ) (he : branchDegree d ∣ e.degree) :
    ∃ ps : List R, (∀ c ∈ ps, ∃ h : Specimen d K, pigment h a x = c) ∧
      ps.prod = ∏ i, x i ^ e i := by
  obtain ⟨j, ej⟩ := he
  induction j generalizing e with
  | zero =>
    rw [mul_zero, Finsupp.degree_eq_zero_iff] at ej
    exact ⟨[], by simp, by simp [ej]⟩
  | succ j ih =>
    rw [Nat.mul_succ] at ej
    obtain ⟨f, hf, fdeg⟩ := Finsupp.exists_le_degree_eq e (branchDegree d) (by omega)
    obtain ⟨g, rfl⟩ := le_iff_exists_add.mp hf
    rw [map_add, fdeg] at ej
    obtain ⟨ps, hp, ep⟩ := ih g (by omega)
    refine ⟨(∏ i, x i ^ f i) :: ps, fun c hc => ?_, ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · refine ⟨Specimen.ofHomog _ (MvPolynomial.isHomogeneous_monomial 1 fdeg), ?_⟩
        rw [pigment, Specimen.ofHomog_Q, MvPolynomial.eval₂Hom_monomial,
          map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
      · exact hp c hc
    · simp [ep, pow_add, Finset.prod_mul_distrib]

open PowerSeries

variable [Algebra ℚ R]
variable {a : K →+* R} {x : Fin (d+1) → R} {ℓ : R →+ W}
  {m N : ℕ} {p : Blueprint d K}

/-- Auxiliary inverse-root jet. -/
def spike (a : K →+* R) (x : Fin (d+1) → R) (p : Blueprint d K) : PowerSeries R :=
  root (window p a x 1 : PowerSeries R)

lemma spike_root (hx : pigment (fermat d K) a x = 1) :
    IsRoot (window p a x 1 : PowerSeries R) (spike a x p) := by
  apply isRoot
  rw [window_const, p.at_one, hx]

lemma Colorful.jet_le (hp : Colorful ℂ a x ℓ m N p) :
    Submodule.span ℂ (Set.range fun e : {e : Fin (d+1) →₀ ℕ // branchDegree d ∣ e.degree}
      => ℓ (∏ i, x i ^ e.val i)) ≤ MaxJet.jets ℂ ℓ N ↑(window p a x 1) := by
  rw [Submodule.span_le]
  rintro _ ⟨e, rfl⟩
  obtain ⟨ps, he, eq⟩ := veronese a x e.val e.prop
  dsimp only
  rw [← eq]
  exact hp.sees _ he

theorem Colorful.fullJet (hp : Colorful ℂ a x ℓ m N p)
    {r : V →ₗ[ℂ] W} (hr : Function.Injective r) {y : ℂ → V}
    (cover : r.range ≤ Submodule.span ℂ
      (Set.range fun e : {e : Fin (d+1) →₀ ℕ // branchDegree d ∣ e.degree}
        => ℓ (∏ i, x i ^ e.val i)))
    (h : Tracks (𝓝[≠] 0) id (r ∘ y) (fun n => ℓ (coeff n (spike a x p)))) :
    FullJet m N y :=
  h.fullJet hr (fun n hn hnm => by
    simp [spike, hp.sparse n hn hnm]) (cover.trans hp.jet_le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen
