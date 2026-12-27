module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Convex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Rigidity

/-! Asymptotic widths in the tangent flat via TF compactness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity
open BSD.H

variable {P Q K L M : Type}

open Set _root_.Filter Filter Topology
open scoped RealInnerProductSpace Classical
variable {n : ℕ}

variable [Field K]

section Model

variable {ι X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [DecidableEq X]

theorem width_bound (F : TF P K) (s : Finset Q) (x y : Q → P) :
    dist (F.width (s.image x)) (F.width (s.image y)) ≤
      ∑ q ∈ s, F.dist (x q) (y q) := by
  have h := F.width_image_le s y x
  simp_rw [F.dist_comm (y _)] at h
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor <;> linarith only [h,F.width_image_le s x y]

variable [AddCommGroup P] [Module ℝ P] [Infinite K]

theorem width_model {F : TF P K} (ht : F.Triv) (v : P →ₗ[ℝ] X)
    (hd : ∀ a b, F.dist a b = dist (v a) (v b)) (s : Finset P) :
    F.width s = gwidth (s.image v) := by
  let S := LinearMap.range v
  let u : P → S := v.rangeRestrict
  have hu : Function.Surjective u := v.surjective_rangeRestrict
  choose j hj using hu
  have he : ∀ a b, F.dist a b = dist (u a) (u b) := hd
  have hreal : (F.pull j).Realizes := by
    intro a b
    rw [F.pull_dist, he, hj, hj]
  have hh := (F.pull j).width_eq hreal (TF.large_of_triv ((F.pull_triv j).mpr ht)) (s.image u)
  rw [F.pull_width, ← Frequency.gwidth_image_impl _ S.subtypeₗᵢ,
    Finset.image_image, Finset.image_image] at hh
  refine Eq.trans ?_ hh
  have hb := width_bound F s id (j ∘ u)
  simpa [he,hj] using hb

theorem width_model_limit (l : Filter ι) (F : ι → TF P K) (ht : ∀ i, (F i).Triv)
    (v : P →ₗ[ℝ] X) (hd : ∀ a b,
      Tendsto (fun i => (F i).dist a b) l (𝓝 (dist (v a) (v b)))) (s : Finset P) :
    Tendsto (fun i => (F i).width s) l (𝓝 (gwidth (s.image v))) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨G,hG⟩ := TF.ultralimit u F (fun x => ⟨LogVal.trivial K x,
      Eventually.of_forall fun i => by rw [ht]⟩)
    (fun a b => ⟨dist (v a) (v b) + 1, ((hd a b).mono_left hu).eventually_le_const
      (by simp)⟩)
  have ht' : G.Triv := TF.isClosed_triv.mem_of_tendsto hG (Eventually.of_forall ht)
  have hd' a b : G.dist a b = dist (v a) (v b) :=
    tendsto_nhds_unique (((TF.continuous_dist a b).tendsto G).comp hG)
      ((hd a b).mono_left hu)
  rw [← width_model ht' v hd']
  exact ((TF.continuous_width s).tendsto G).comp hG

end Model

/-! We move to a point a little way along the geodesic (time t*h) before
computing the speed. In the iterated limit, the model flat is entire,
so we can use the whole-flat result rather than convex-subset rigidity. -/

abbrev Scale := ℝ × ℝ

def zoom : Filter Scale := atTop.curry (𝓝[>] 0)

instance : zoom.NeBot := by
  refine ⟨fun h => ?_⟩
  have : ∀ᶠ _ in zoom, False := by rw [h]; simp
  exact (eventually_curry_iff.mp this).exists.choose_spec.exists.choose_spec

lemma zoom_tendsto {α : Type} {f : Scale → α} {l : Filter α}
    (h : ∀ᶠ t in atTop, Tendsto (fun r => f (t,r)) (𝓝[>] 0) l) :
    Tendsto f zoom l := Tendsto.curry (f := fun t r => f (t,r)) h

lemma zoom_pos : ∀ᶠ k in zoom, 0 < k.2 :=
  eventually_curry_iff.mpr (Eventually.of_forall fun _ => Motion.small_pos)

def zoomTF (F : TF P K) (k : Scale) : TF P K :=
  if h : 0 < k.2 then F.scale _ (inv_pos.mpr h) else F

lemma zoom_triv {F : TF P K} (ht : F.Triv) (k) : (zoomTF F k).Triv := by
  rw [zoomTF]; split
  · exact ht.scale ..
  · exact ht

lemma zoom_width (F : TF P K) {k : Scale} (hk : 0 < k.2) (s) :
    (zoomTF F k).width s = F.width s / k.2 := by
  simp [zoomTF,hk,div_eq_inv_mul]

open CAT

variable [MetricSpace P] {F : TF P K}

lemma zoom_dist (hr : F.Realizes) {k : Scale} (hk : 0 < k.2) (x y) :
    (zoomTF F k).dist x y = dist x y / k.2 := by
  simp [zoomTF,hk,div_eq_inv_mul,hr x y]

namespace Motion

variable (m : Motion P n)

def plane : E n × ℝ →ₗ[ℝ] D n where
  toFun p := m.pose p.1 p.2
  map_add' p q := by simp [pose, add_smul]; abel
  map_smul' t p := by simp [pose, smul_add, smul_smul]

variable [CAT0 P]

def chart (k : Scale) (p : E n × ℝ) : P :=
  m.send k.2 p.1 (k.1 + p.2)

lemma chart_dist (hr : F.Realizes) (p q) :
    Tendsto (fun k => (zoomTF F k).dist (m.chart k p) (m.chart k q))
      zoom (𝓝 (dist (m.plane p) (m.plane q))) := by
  refine Tendsto.congr' (f₁ := fun k => dist (m.chart k p) (m.chart k q) / k.2)
    (zoom_pos.mono fun k hk => (zoom_dist hr hk ..).symm) ?_
  apply zoom_tendsto
  filter_upwards [eventually_ge_atTop (-p.2), eventually_ge_atTop (-q.2)] with t hp hq
  have e (x : E n × ℝ) : m.pose x.1 (t+x.2) = m.plane x + t • m.v := by
    simp [pose, plane, add_smul]; abel
  have h := m.send_dist p.1 q.1 (s := t+p.2) (t := t+q.2) (by linarith) (by linarith)
  rw [e, e, dist_add_right] at h
  exact h

def Near (p : E n × ℝ) (x : Scale → P) : Prop :=
  Tendsto (fun k => dist (m.chart k p) (x k) / k.2) zoom (𝓝 0)

lemma near_before :
    m.Near (0,-1) (fun k => mix ((k.1-1)*k.2) (m.f 0) m.y) := by
  simp [Near,chart,send,base,sub_eq_add_neg]

lemma near_chord (w : E n) (Y : P) {R : ℝ} (hR : 0 ≤ R) :
    m.Near (R • w,0) (fun k => mix (R*k.2)
      (mix (k.1*k.2) (m.f 0) m.y) (mix (k.1*k.2) (m.f w) Y)) := by
  refine zoom_tendsto ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simpa [chart,chord,send,base] using m.chord_close w Y hR ht

variable [Infinite K] (ht : F.Triv) (hr : F.Realizes)
include ht hr

lemma chart_width (s : Finset (E n × ℝ)) :
    Tendsto (fun k => (zoomTF F k).width (s.image (m.chart k)))
      zoom (𝓝 (gwidth (s.image m.plane))) := by
  simp_rw [← TF.pull_width]
  refine width_model_limit zoom (fun k => (zoomTF F k).pull (m.chart k))
    (fun k => (TF.pull_triv ..).mpr (zoom_triv ht k)) m.plane ?_ s
  simp_rw [TF.pull_dist]
  exact m.chart_dist hr

lemma near_width (s : Finset Q) (p : Q → E n × ℝ) (x : Scale → Q → P)
    (h : ∀ j, m.Near (p j) (fun k => x k j)) :
    Tendsto (fun k => F.width (s.image (x k)) / k.2) zoom
      (𝓝 (gwidth (s.image (m.plane ∘ p)))) := by
  have hw := m.chart_width ht hr (s.image p)
  simp_rw [Finset.image_image] at hw
  refine hw.congr_dist ?_
  have hsum : Tendsto (fun k => ∑ j ∈ s, dist (m.chart k (p j)) (x k j) / k.2)
      zoom (𝓝 0) := by simpa using tendsto_finsetSum s (fun j _ => h j)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hsum
  filter_upwards [zoom_pos] with k hk
  rw [← zoom_width _ hk]
  exact (width_bound ..).trans (Finset.sum_le_sum fun j _ => (zoom_dist hr hk ..).le)

lemma near_increment (i : Corner n) (R : ℝ)
    (x : Scale → Corner n → P) (y : Scale → P)
    (hx : ∀ j, m.Near (R • (vertex j - vertex i),0) (fun k => x k j))
    (hy : m.Near (0,-1) y) :
    Tendsto (fun k => (F.width (insert (y k) (Finset.univ.image (x k))) -
      F.width (Finset.univ.image (x k))) / k.2) zoom
      (𝓝 (gain i (-m.v) R)) := by
  let p (j : Corner n) : E n × ℝ := (R • (vertex j - vertex i),0)
  have he : Finset.univ.image (m.plane ∘ p) = patch i R := by
    simp [plane, pose, Function.comp_def, p, patch]
  have h0 := m.near_width ht hr Finset.univ p x hx
  rw [he] at h0
  have h1 := m.near_width ht hr (insert none (Finset.univ.image some))
    (fun j => j.elim (0,-1) p) (fun k j => j.elim (y k) (x k))
    (by rintro (_|j); exact hy; exact hx _)
  simp_rw [Finset.image_insert, Finset.image_image] at h1
  change Tendsto (fun k => F.width (insert (y k) (Finset.univ.image (x k))) / k.2) zoom
    (𝓝 (gwidth (insert (m.plane (0,-1)) (Finset.univ.image (m.plane ∘ p))))) at h1
  rw [he, show m.plane (0,-1) = -m.v from by simp [plane,pose]] at h1
  simp_rw [sub_div]
  exact h1.sub h0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity.Motion
