module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Armada.Detect
import OAI.NumberTheory.Langlands.BlochKato.SR.Lower
import OAI.NumberTheory.Langlands.BlochKato.SR.Pool.Law.Inc

/-!
# Illumination through fleets

Local solar isometry and heat data read by beams.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR
open Filter _root_.MeasureTheory
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Spectrum ι} {D : Deck} {L : Layer R D}

theorem Slot.scaled (s : Slot L) {c : ℝ} (hc : 0 < c) : R.Tile (c • s.f) := by
  obtain ⟨a,b,d,e⟩ := s.paper.smul hc.le
  exact ⟨a,b,d,e⟩

namespace Armada

variable (A : Armada L) {s : Slot L} (p : s.Place)

private lemma ratio {X Y : A.Sample → ℝ}
    {x : ∀ i, (L.s i).Ω → ℝ}
    {t : R.Time → ℝ} (ht : Continuous t) (hp : 0 < t p.z)
    (g : A.Guard s X)
    (e : (fun r => t (A.lab r) * X r) =ᶠ[A.active s] Y)
    (h : ∀ᶠ i in L.U.f, A.Captures i (fun j ω => Y ⟨⟨i,j⟩,ω⟩)
      (fun ω => t ((L.s i).label ω) * x i ω)) :
    Tendsto (fun q => x q.1 q.2) p.val.U.f (𝓝 ((A.meter p).e X)) := by
  have pin : (A.meter p).Pin (fun r => t (A.lab r)) (t p.z) := (A.beam p).loc ht
  have u := (pin.scale ((A.meter p).read g)).congr e
  have v := A.reports p u.guard h
  have w := Slot.tendsto p ht
  have n := v.div w hp.ne'
  rw [u.eq, mul_div_cancel_left₀ _ hp.ne'] at n
  exact n.congr' ((w.eventually (lt_mem_nhds hp)).mono fun _ hq => mul_div_cancel_left₀ _ hq.ne')

private lemma guard_sep (s : Slot L) (x y : D.X) :
    A.Guard s (fun r => dist (A.relay.rep x r.1) (A.relay.rep y r.1)) :=
  Guarded.of_tendsto ((A.relay.sep (A.relay.here x) (A.relay.here y)).comp (A.along s))

theorem iso {c : ℝ} (hc : 0 < c) {x y}
    (h : s.pane.Preserves (c • s.f) x y) :
    (A.beam p).m.Read (A.relay.sunSq (c • s.f) x y) (dist x y ^ 2) := by
  let f := c • s.f
  have hf := s.scaled hc
  have he : ∀ᶠ r in A.active s, 0 < A.relay.age f r := (A.beam p).pos hc
  have g : A.Guard s (A.relay.sunSq f x y) := by
    refine Guarded.sq ((A.guard_sep s x y).mono' (he.mono fun r hr => ?_))
    rw [abs_of_nonneg (Pool.δ_nonneg _ hr.le _ _)]
    exact ((A.relay.law r.1).pool r.2).δ_le hr _ _
  let b i ω := (L.s i).solar f (L.rep i x) (L.rep i y) ω ^ 2
  let Y (r : A.Sample) := dist
    ((A.relay.B r.1).solar f (A.relay.rep x r.1) r.2)
    ((A.relay.B r.1).solar f (A.relay.rep y r.1) r.2) ^ 2
  refine ⟨g, tendsto_nhds_unique (ratio A p (x := b) (Y := Y) (t := fun z => f z ^ 2)
    (hf.continuous.pow 2)
    (pow_pos (mul_pos hc p.val.pos) _) g ?_ ?_) ((h _ p.property).pow 2)⟩
  · filter_upwards [he] with r hr
    unfold Relay.sunSq Pool.δ
    rw [show (c • s.f) (A.lab r) = A.relay.age f r from rfl, ← mul_pow,
      mul_div_cancel₀ _ hr.ne']
    rfl
  · refine .of_forall fun i => ?_
    simp only [b, ← mul_pow]
    exact (A.sails i).sees hf (L.rep i x) (L.rep i y)

set_option backward.isDefEq.respectTransparency.types false in
private lemma warm_aux {c : ℝ} (hc : 0 < c) {N : R.Time → ℝ} (hN : Continuous N) {test : R.Time → D.X → D.X → ℝ → Prop}
    (n : A.relay.Edit) (b : D.X → D.X → ∀ i, (L.s i).Ω → ℝ)
    (size : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in A.active s,
      |dist (n r) 0 ^ 2 - (c • s.f) (A.lab r) ^ 2 * N (A.lab r)| ≤
        δ * (c • s.f) (A.lab r) ^ 2)
    (weak : ∀ x y, ∀ᶠ i in L.U.f, A.Captures i (fun j =>
        (A.relay.B ⟨i,j⟩).inc (A.relay.stage n ⟨i,j⟩)
          (A.relay.rep x ⟨i,j⟩) (A.relay.rep y ⟨i,j⟩))
      (fun ω => (c • s.f) ((L.s i).label ω) * b x y i ω))
    (target : ∀ x y a, test p.z x y a → Lower p.val.U.f (fun q => b x y q.1 q.2) a) :
    (A.beam p).Warm (c • s.f) n N test := by
  let f := c • s.f
  let z r := dist (n r) 0 ^ 2 / f (A.lab r) ^ 2
  have he : ∀ᶠ r in A.active s, 0 < f (A.lab r) := (A.beam p).pos hc
  have rz : (A.meter p).Read z (N p.z) := by
    have d : Tendsto (fun r => z r - N (A.lab r)) (A.active s) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [he, size (δ/2) (by positivity)] with r hr h
      rw [Real.dist_eq, sub_zero]
      refine lt_of_le_of_lt ?_ (half_lt_self hδ)
      have hp := sq_pos_of_pos hr
      apply le_of_mul_le_mul_right _ hp
      have t : (z r - N (A.lab r)) * _ = _ := sub_mul _ _ (f (A.lab r) ^ 2)
      rw [show z r * _ = _ from div_mul_cancel₀ _ hp.ne', mul_comm (N _)] at t
      change |dist (n r) 0 ^ 2 - f (A.lab r)^2 * N (A.lab r)| ≤ _ at h
      rw [← t, abs_mul, abs_of_pos hp] at h
      exact h
    have := ((A.normal p).read_of_tendsto d).add (A.loc_read p hN)
    simpa only [sub_add_cancel, zero_add] using this
  refine ⟨rz, ?_⟩
  intro x y a h
  let J (r : A.Sample) := (A.relay.B r.1).inc (A.relay.stage n r.1)
    (A.relay.rep x r.1) (A.relay.rep y r.1) r.2
  have g : A.Guard s (fun r => J r / f (A.lab r)) := by
    have gn : A.Guard s (fun r => dist (n r) 0 / f (A.lab r)) :=
      Guarded.of_sq (rz.guard.congr (.of_forall fun r => (div_pow ..).symm))
    refine (gn.mul (A.guard_sep s y x)).mono' (he.mono fun r hr => ?_)
    rw [abs_div, abs_of_pos hr, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (((A.relay.law r.1).pool r.2).abs_inc ..) hr.le
  refine ⟨_, (target _ _ _ h).le (ratio A p (Y := J) (s.scaled hc).continuous
    (mul_pos hc p.val.pos) g (he.mono fun _ hr => mul_div_cancel₀ _ hr.ne') (weak x y))
    (.of_forall fun _ => le_rfl), (A.meter p).read g⟩

theorem warm {c : ℝ} (hc : 0 < c) {N : R.Time → ℝ} (hN : Continuous N)
    {reserve test} (h : s.pane.Hot (c • s.f) N reserve test) :
    ∃ (n : A.relay.Edit) (a : A.I → ℝ),
      A.relay.Earn (c • s.f) n
        (fun i => a i - (A.relay.B i).deduction (c • s.f) (A.relay.stage n i)) ∧
      Lower A.U.f a reserve ∧
      ∀ p : s.Place, (A.beam p).Warm (c • s.f) n N test := by
  obtain ⟨ε,χ,b,hot,small,base,target⟩ := h
  have : ∀ i j, Nonempty ((A.F i).B j).Edit := fun _ _ => ⟨fun _ => 0⟩
  have h i (k : (L.s i).Hot (c • s.f) N (ε i) (χ i) (b i)) :=
    (A.sails i).swims (s.scaled hc) hN k
  unfold Fleet.Swims at h
  choose! m a ha using h
  let n (r : A.Sample) := m r.1.1 r.1.2 r.2
  refine ⟨n, fun i => a i.1 i.2, ?_, base.bind (hot.mono fun i hi => (ha i hi).2.1), ?_⟩
  · exact hot.mono fun i hi => (ha i hi).1
  intro p
  refine warm_aux A p hc hN n (fun x y i => b i (L.rep i x) (L.rep i y)) ?_ ?_
    (target p.val p.property)
  · intro δ hδ
    rw [A.eventually_iff]
    have hp : 0 < δ / 2 := by positivity
    filter_upwards [hot, small.eventually (ge_mem_nhds hp)] with i hi hε
    refine ((ha i hi).2.2.1 _ hp).mono fun j hj => hj.mono fun ω hω _ => hω.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hε]) (sq_nonneg _)
  · exact fun x y => hot.mono fun i hi => (ha i hi).2.2.2 (L.rep i x) (L.rep i y)

def light (h : ∀ {f}, R.Tile f → Nonempty (L.Pane f)) : A.relay.Light L where
  full := h
  b := A.beam
  detect s _ hc _ hx := A.detect s hc hx
  iso hc _ _ he p := A.iso p hc he
  warm hc _ _ _ hN := A.warm hc hN

end Armada
end OAI.NumberTheory.Langlands.BlochKato.SR
