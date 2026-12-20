module

public import OAI.NumberTheory.HeckeWeil.AR.TraSun
public import OAI.NumberTheory.HeckeWeil.AR.Busemann

/-!
# Transverse space: the longitude coordinate

Use flow EVI twice for rigidity of the parallel lines metric.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology
namespace Tra

variable {X : Type*}

section
variable [Cat X] {D : Tits X}

lemma longitude_origin : longitude (0 : Tra D) = 0 := pair_zero_left _

/-- Between representing paths the flow variational inequality is asymptotically
an equality. Indeed after flowing both, limiting distance returns to its initial
value. Write this as a formula for Busemann differences. -/
private lemma asymptote {x y : ℝ → X} {a b : Tra D} (hx : Lim x a) (hy : Lim y b)
    {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun t => s * (rayPair D (y t) - rayPair D (x t))) atTop
      (𝓝 ((dist a b ^ 2 + (s * size (D 1)) ^ 2 - dist (slide a s) b ^ 2) / 2)) := by
  have h := ((hx.slide_flow hs).dist (hy.slide_flow hs)).pow 2
  rw [dist_slide] at h
  have k := ((hx.slide_flow hs).dist hy).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (((h.add_const _).sub k).div_const 2)
    (((((hx.dist hy).pow 2).add_const _).sub k).div_const 2) (fun t => ?_) (fun t => ?_)
  · have h := dist_sq_flow_le D (y t) (flow D (x t) s) hs
    rw [rayPair_flow _ _ hs, dist_comm, dist_comm (y t)] at h
    linarith
  · linarith [dist_sq_flow_le D (x t) (y t) hs]

lemma Lim.longitude_limit {p : ℝ → X} {a : Tra D} (hp : Lim p a) :
    Tendsto (fun t => rayPair D (p t) - t * AR.size (D 1) ^ 2) atTop (𝓝 (longitude a)) := by
  have hs : AR.size (Tra.slide (0 : Tra D) 1) = AR.size (D 1) := by
    simpa [dist_origin] using dist_slide_self (0 : Tra D) 1 0
  have h := asymptote lim_zero hp zero_le_one
  rw [dist_origin_left, one_mul, dist_comm] at h
  rw [longitude, pair, hs]
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [rayPair_self _ ht, one_mul]

lemma slide_distance (a b : Tra D) (s : ℝ) :
    dist (slide a s) b ^ 2 =
      dist a b ^ 2 + 2 * s * (longitude a - longitude b) + s ^ 2 * size (D 1) ^ 2 := by
  have aux (x y : Tra D) {s : ℝ} (hs : 0 ≤ s) :
      dist (slide x s) y ^ 2 =
        dist x y ^ 2 + 2 * s * (longitude x - longitude y) + s ^ 2 * size (D 1) ^ 2 := by
    have h := (y.lim_rep.longitude_limit.sub x.lim_rep.longitude_limit).const_mul s
    simp only [sub_sub_sub_cancel_right] at h
    linarith [tendsto_nhds_unique h (asymptote x.lim_rep y.lim_rep hs)]
  rcases le_total 0 s with hs | hs
  · exact aux a b hs
  rw [← dist_slide (slide a s) _ (-s), slide_slide, add_neg_cancel, slide_zero,
    dist_comm, aux b a (neg_nonneg.mpr hs), dist_comm]
  ring

lemma slide_size (a : Tra D) (s : ℝ) :
    size (slide a s) ^ 2 = size a ^ 2 + 2 * s * longitude a + s ^ 2 * size (D 1) ^ 2 := by
  simpa only [dist_origin, longitude_origin, sub_zero] using slide_distance a 0 s

lemma longitudeTheory (D : Tits X) : LongitudeTheory D where
  longitude_lim := Lim.longitude_limit
  longitude_proj x := by
    apply tendsto_nhds_unique (lim_proj D x).longitude_limit
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [rayPair_flow _ _ ht, add_sub_cancel_right]
  longitude_slide a s := by
    apply tendsto_nhds_unique (a.lim_rep.slide s).longitude_limit
    exact (((a.lim_rep.longitude_limit).comp
      (tendsto_atTop_add_const_right _ s tendsto_id)).add_const _).congr fun _ => by
        simp only [Function.comp_apply, id_eq]
        ring
  dist_sq_slide := slide_distance
  pair_slide a b s := by
    rw [pair, pair, slide_size, slide_distance]
    ring

end

/-- Rebase Busemann function when a direction is also realized in the
transverse space. -/
lemma rebase [Cat X] {D : Tits X} (B : Tits X) (E : Tits (Tra D))
    (he : ∀ s : ℝ, 0 ≤ s → Lim (fun t => flow B (D t) s) (E s))
    {p : ℝ → X} {a : Tra D} (hp : Lim p a) :
    Tendsto (fun t => rayPair B (p t) - rayPair B (D t)) atTop (𝓝 (rayPair E a)) := by
  rw [← sub_zero (rayPair E a), ← rayPair_origin E]
  apply tendsto_sub_of_flow
  · simpa only [dist_flow_self _ _ zero_le_one, one_mul] using (he 1 zero_le_one).size
  · intro s hs
    rw [flow_zero]
    exact (he s hs).dist hp

variable [Cone X] {D : Tits X}

attribute [local instance] longitudeTheory

lemma slide_cone (a : Tra D) (s : ℝ) :
    slide a s = cadd a (slide 0 s) := by
  let z : Tra D := slide 0 s
  have h (b : Tra D) : pair (slide a s) b = pair a b + pair z b := by
    simp only [z, pair_slide, pair_zero_left, zero_add]
  have e : size (slide a s) ^ 2 = size (cadd a z) ^ 2 := by
    simp only [z, slide_size, size_sq_cadd, pair_comm a, pair_slide, pair_zero_left,
      size_zero, longitude_origin]
    ring
  have k := pair_cadd a z (slide a s)
  rw [← h, pair_self, pair_comm] at k
  exact eq_of_pair k (e.ge.trans k)

lemma tendsto_pair_proj {d : X} {p : ℝ → X} {a : Tra (rad d)}
    (hp : Lim p a) (x : X) :
    Tendsto (fun t => pair x (p t) - t * pair x d) atTop (𝓝 (pair (proj (rad d) x) a)) := by
  rw [← rayPair_rad _ a]
  apply (rebase (rad x) _ (fun s hs => ?_) hp).congr'
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [rayPair_rad, rayPair_rad, rad_apply, pair_dil_right ht]
  · rw [rad_apply, dil_proj hs]
    refine (lim_proj ..).congr (.of_forall fun t => ?_)
    rw [flow_eq_cadd, flow_eq_cadd, cadd_comm]
    rfl

end OAI.NumberTheory.HeckeWeil.AR.Tra
