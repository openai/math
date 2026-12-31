module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Gauge

/-!
# Single cuts and their properties
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open NNReal

variable {ι : Type} {X Y : Sky ι} {p : Page ι} {u v : Ray ι} {b d : ℝ} {x : X.R}

namespace Sky

/-- Low projection. The high projection is `slice (-u) (-b)`. -/
def slice (X : Sky ι) (p : Page ι) (u : Ray ι) (b : ℝ) : X.R →+ X.R :=
  X.cut p u.dir (b * u.scale)

theorem slice_lo (X : Sky ι) (p : Page ι) (u : Ray ι) (b : ℝ) (x : X.R) :
    X.Edge p u b (X.slice p u b x) :=
  X.cut_mem ..

theorem slice_hi (X : Sky ι) (p : Page ι) (u : Ray ι) (b : ℝ) (x : X.R) :
    X.Edge p (-u) (-b) (x - X.slice p u b x) := by
  rw [Edge, wall, neg_mul]
  exact X.cut_gap p u.dir _ x

theorem Edge.slice (h : X.Edge p u b x) (v : Ray ι) (d : ℝ) :
    X.Edge p u b (X.slice p v d x) :=
  X.cut_keeps p _ _ u.dir _ _ h

theorem has_plot (p : Page ι) (L : Cuts ι) (x : X.R) :
    X.has (plot p L) x ↔ ∀ u b, (u,b) ∈ L → X.Edge p u b x :=
  plot_iff p L (fun d b => x ∈ X.face p d b)

theorem vacant (p : Page ι) (L : Cuts ι)
    (hx : ∀ u b, (u,b) ∈ L → X.Edge p u b x)
    (h : ∀ ξ : Mom ι, 0 < rad ξ → ¬∀ u b, (u,b) ∈ L → u.val ξ < b) :
    x = 0 :=
  X.empty (plot p L) (fun ξ hξ hr => h ξ hr ((inside_plot ..).mp hξ))
    x ((has_plot ..).mpr hx)

theorem Edge.conflict (hl : X.Edge p u b x) (hh : X.Edge p (-u) (-b) x) : x = 0 := by
  apply vacant p [(u,b), (-u,-b)]
  · intro v d h
    simp at h
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact hl
    · exact hh
  · intro ξ _ h
    have h₁ := h u b (by simp)
    have h₂ := h (-u) (-b) (by simp)
    simp [h₁.not_gt] at h₂

theorem slice_unique {y : X.R} (hl : X.Edge p u b y)
    (hh : X.Edge p (-u) (-b) (x-y)) :
    X.slice p u b x = y := by
  rw [← sub_eq_zero]
  apply ((X.slice_lo p u b x).sub hl).conflict
  rw [show X.slice p u b x - y = (x-y)-(x-X.slice p u b x) by abel]
  exact hh.sub (X.slice_hi ..)

theorem Edge.fixed (hl : X.Edge p u b x) : X.slice p u b x = x :=
  slice_unique hl (by rw [sub_self]; exact .zero)

theorem slice_kill (hh : X.Edge p (-u) (-b) x) : X.slice p u b x = 0 :=
  slice_unique .zero (by rwa [sub_zero])

theorem slice_flip (X : Sky ι) (p : Page ι) (u : Ray ι) (b : ℝ) (x : X.R) :
    X.slice p (-u) (-b) x = x - X.slice p u b x := by
  apply slice_unique (X.slice_hi ..)
  simpa using X.slice_lo p u b x

theorem slice_pair (X : Sky ι) (p : Page ι) (u : Ray ι) (b : ℝ) (x : X.R) :
    X.slice p u b x + X.slice p (-u) (-b) x = x := by
  rw [slice_flip]
  abel

theorem slice_comm (X : Sky ι) (p : Page ι) (u : Ray ι) (b : ℝ)
    (v : Ray ι) (d : ℝ) (x : X.R) :
    X.slice p u b (X.slice p v d x) = X.slice p v d (X.slice p u b x) := by
  apply slice_unique ((X.slice_lo ..).slice v d)
  rw [← map_sub]
  exact (X.slice_hi ..).slice v d

theorem slice_nested (X : Sky ι) (p : Page ι) (u : Ray ι) (h : b ≤ d) (x : X.R) :
    X.slice p u b (X.slice p u d x) = X.slice p u b x := by
  rw [slice_comm]
  exact ((X.slice_lo ..).mono h).fixed

theorem Moves.slice {f : X.R →+* Y.R} (hf : Moves f)
    (p : Page ι) (u : Ray ι) (b : ℝ) (x : X.R) :
    f (X.slice p u b x) = Y.slice p u b (f x) := by
  refine (slice_unique (hf.edge (X.slice_lo ..)) ?_).symm
  rw [← map_sub]
  exact hf.edge (X.slice_hi ..)

theorem entails (p : Page ι) (L : Cuts ι)
    (hx : ∀ v d, (v,d) ∈ L → X.Edge p v d x)
    (h : ∀ ξ : Mom ι, 0 < rad ξ →
      (∀ v d, (v,d) ∈ L → v.val ξ < d) → u.val ξ ≤ b) :
    X.Edge p u b x := by
  have heq : x = X.slice p u b x := by
    rw [← sub_eq_zero, ← slice_flip]
    apply vacant p ((-u,-b)::L)
    · intro v d hmem
      rcases List.mem_cons.mp hmem with he|hl
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact X.slice_lo ..
      · exact (hx _ _ hl).slice ..
    · intro ξ hr hξ
      have hle := h ξ hr (fun _ _ hl => hξ _ _ (List.mem_cons_of_mem _ hl))
      have hgt := hξ (-u) (-b) (by simp)
      exact hle.not_gt (by simpa using hgt)
  rw [heq]
  exact X.slice_lo ..

theorem positive (X : Sky ι) (p : Page ι) (x : X.R) :
    X.Edge p (-radial) 0 x :=
  entails p [] (by simp) (fun _ hr _ => by simpa using hr.le)

theorem slice_nonpos (X : Sky ι) (p : Page ι) (hb : b ≤ 0) (x : X.R) :
    X.slice p radial b x = 0 :=
  slice_kill ((X.positive p x).mono (neg_nonneg.mpr hb))

end Sky

variable {c c' : ℝ≥0} {a a' : ℝ}

namespace Gauge.Cap

theorem sliced (h : X.Bound p u b x) (v : Ray ι) (d : ℝ) :
    X.Bound p u b (X.slice p v d x) :=
  fun _ hd => (h.edge hd).slice ..

theorem clash (hl : X.Bound p u b x) (hh : X.Bound p (-u) d x) (h : b+d < 0) :
    x = 0 := by
  obtain ⟨r,h₁,h₂⟩ := exists_between (show b < -d by linarith)
  exact (hl.edge h₁).conflict (hh.edge (by linarith))

theorem slice (h : X.Tick c a x) (p : Page ι) (u : Ray ι) (b : ℝ) :
    X.Tick c a (X.slice p u b x) :=
  X.tick_cut _ _ _ h

/-- Raise tilt on an upper piece (earning order). -/
theorem raise (h : X.Tick c a x) (he : X.Edge p (-radial) b x) (hc : c ≤ c')
    (hcost : a + ((c' : ℝ) - c) * b ≤ a') :
    X.Tick c' a' x := by
  rw [Sky.tick_iff]
  rw [Sky.Edge, Sky.wall] at he
  refine X.weaken p _ _ ?_ he h
  intro ξ _ hr
  change -rad ξ < b * 1 at hr
  rw [mul_one] at hr
  linarith [mul_le_mul_of_nonneg_left hr.le
    (sub_nonneg.mpr (show (c : ℝ) ≤ c' from hc))]

/-- Lower tilt on a lower piece (paying order). -/
theorem lower (h : X.Tick c a x) (he : X.Edge p radial b x) (hc : c' ≤ c)
    (hcost : a + ((c : ℝ) - c') * b ≤ a') :
    X.Tick c' a' x := by
  rw [Sky.tick_iff]
  rw [Sky.Edge, Sky.wall] at he
  refine X.weaken p _ _ ?_ he h
  intro ξ _ hr
  change rad ξ < b * 1 at hr
  rw [mul_one] at hr
  linarith [mul_le_mul_of_nonneg_left hr.le
    (sub_nonneg.mpr (show (c' : ℝ) ≤ c from hc))]

theorem tilt (h : X.Tick c a x) (hc : c ≤ c') : X.Tick c' a x :=
  h.raise (X.positive home x) hc (by simp)

end Gauge.Cap

namespace Sky

open Filter Topology

private theorem open_good (he : X.Edge p radial b x) (h : X.better c 0 x) :
    ∀ᶠ d in 𝓝 c, X.better d 0 x := by
  obtain ⟨m, hm, hx⟩ := h
  replace hx := tick_neg.mpr hx
  have f : Continuous (fun d : ℝ≥0 => -m + ((c:ℝ) - d)*b) := by fun_prop
  filter_upwards [(f.tendsto c).eventually_lt (tendsto_const_nhds (x := (0:ℝ)))
    (by simpa)] with d hd
  rcases le_total d c with h|h
  · exact (hx.lower he h le_rfl).better (neg_pos.mpr hd)
  · exact (hx.tilt h).better (by simpa)

private theorem open_bad (he : X.Edge p radial b x) (h : ¬X.Tick c 0 x) :
    ∀ᶠ d in 𝓝 c, ¬X.Tick d 0 x := by
  obtain ⟨m, hm, hx⟩ : ∃ m > 0, ¬X.Tick c m x := by
    by_contra! H
    exact h (tick_closed' H)
  have f : Continuous (fun d : ℝ≥0 => 0 + ((d:ℝ) - c)*b) := by fun_prop
  filter_upwards [(f.tendsto c).eventually_lt (tendsto_const_nhds (x := m))
    (by simpa)] with d hd hy
  rcases le_total c d with hcd|hcd
  · exact hx (hy.lower he hcd hd.le)
  · exact h (hy.tilt hcd)

/-- After paying, balance the seeds at a common tilt. -/
theorem balance {σ : Type*} [Finite σ] (s : σ → X.R)
    (he : ∀ i, ∃ b, X.Edge p radial b (s i))
    (h₁ : ∃ i, ¬X.better 1 0 (s i))
    (h₂ : ∀ i, X.Tick 2 0 (s i)) :
    ∃ c ∈ Set.Icc 1 2, (∀ i, X.Tick c 0 (s i)) ∧ ∃ i, ¬X.better c 0 (s i) := by
  choose r hr using he
  by_contra! contra
  let bad := {c | ¬∀ i, X.Tick c 0 (s i)}
  let good := {c | ∀ i, X.better c 0 (s i)}
  have hb : IsOpen bad := by
    apply isOpen_iff_mem_nhds.mpr
    intro c hc
    obtain ⟨i,hi⟩ := not_forall.mp hc
    exact mem_of_superset (open_bad (hr i) hi) (fun _ h g => h (g i))
  have hg : IsOpen good :=
    isOpen_iff_mem_nhds.mpr fun _ hc =>
      eventually_all.mpr (fun i => open_good (hr i) (hc i))
  let I : Set ℝ≥0 := Set.Icc 1 2
  have h₁' : 1 ∈ I := ⟨le_rfl,by norm_num⟩
  have h₂' : 2 ∈ I := ⟨h₁'.2,le_rfl⟩
  have cover : I ⊆ bad ∪ good :=
    fun c hc => or_iff_not_imp_left.mpr fun h => contra c hc (not_not.mp h)
  obtain ⟨i,hi⟩ := h₁
  have h₁b : 1 ∈ bad := fun g => hi (contra 1 h₁' g i)
  obtain ⟨c, -, hc, hc'⟩ := isPreconnected_Icc _ _ hb hg cover
    ⟨1,h₁',h₁b⟩ ⟨2,h₂',contra 2 h₂' h₂⟩
  apply hc
  intro j
  obtain ⟨m, hm, hj⟩ := hc' j
  exact tick_zero.mpr (X.tick_mono c hm.le hj)

end Sky
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
