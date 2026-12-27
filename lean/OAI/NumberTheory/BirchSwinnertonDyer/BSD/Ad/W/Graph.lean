module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Tint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Zoom

/-!
# Graph formula on flats

Costs on flats are computed by pairing the squared distances against
the slope graph (trace against the slope matrix).
Use bounded-convex rigidity of the paint variance deficit
as observer varies in the flat.
Then the antisymmetric part of the summed frozen flux
is exactly the change in this graph pairing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal


namespace W

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]

section
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Finite ι] [Nonempty ι]

def graph (H : Config S ι) : (ι → ι → ℝ) →ₗ[ℝ] ℝ where
  toFun f := π / 2 * ∑ᶠ i, H.slope (f i) i
  map_add' f g := by
    let := Fintype.ofFinite ι
    simp [finsum_eq_sum_of_fintype,H.slope_add,Finset.sum_add_distrib,mul_add]
  map_smul' c f := by
    let := Fintype.ofFinite ι
    simp [finsum_eq_sum_of_fintype,H.slope_smul,← Finset.mul_sum,mul_left_comm c]

omit [GoodMetric S] in
lemma graph_prod (H : Config S ι) (a b : ι → ℝ) :
    graph H (fun i k => a i * b k) =
      π / 2 * ∑ᶠ i, a i * H.slope b i := by
  change π / 2 * ∑ᶠ i, H.slope (a i • b) i = _
  simp [H.slope_smul]

lemma graph_symm (H : Config S ι) (f : ι → ι → ℝ) :
    graph H (fun i k => f k i) = graph H f := by
  classical
  let := Fintype.ofFinite ι
  let a (n i : ι) : ℝ := if i = n then 1 else 0
  have h : (fun i k => f k i) = ∑ n, fun i k => f n i * a n k := by
    ext
    simp [Finset.sum_apply,a]
  have g : f = ∑ n, fun i k => a n i * f n k := by
    ext
    simp [Finset.sum_apply,a]
  rw [h,map_sum]
  conv_rhs => rw [g,map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [graph_prod,graph_prod,H.slope_symm]

omit [GoodMetric S] in
lemma graph_zero (H : Config S ι) (a : ι → ℝ) :
    graph H (fun i _ => a i) = 0 := by
  change π / 2 * ∑ᶠ i, H.slope (fun _ => a i) i = _
  simp

lemma graph_sq (H : Config S ι) (d : ι → ℝ) :
    graph H (fun i k => (d i - d k)^2) = H.P d := by
  let a i := d i ^ 2
  rw [show (fun i k => (d i - d k)^2) =
    (fun i _ => a i) + (fun _ k => a k) - (2:ℝ) • (fun i k => d i * d k) from by
      ext; simp [a]; ring,
    map_sub,map_add,map_smul,graph_zero,graph_symm H (fun i _ => a i),
    graph_zero,graph_prod,Config.P,smul_eq_mul]
  ring

end

variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Fintype ι] [Nonempty ι]

lemma solve_sq (H : Config S ι) (x : ι → X) (p : S) (a : X) :
    dist a (solve H x p)^2 ≤ H.paint (fun i => dist a (x i)^2) p := by
  let d := dist a (solve H x p)
  have hd : 0 ≤ d := dist_nonneg
  let r i := dist a (x i)
  have le : d ≤ H.paint r p := by
    unfold d
    rw [dist_comm]
    exact solve_le H (fun i => (dist_comm ..).le) p
  have h : (2*d) • r - (fun _ => d^2) ≤ fun i => dist a (x i)^2 := by
    intro i
    change 2*d*r i - d^2 ≤ r i^2
    linarith only [sq_nonneg (d-r i)]
  apply le_trans _ (H.paint_mono h p)
  rw [H.paint_sub,H.paint_smul,H.paint_const]
  change d^2 ≤ 2*d*H.paint r p - d^2
  linarith only [mul_le_mul_of_nonneg_left le hd]

namespace Flat
variable {s : Set X} (hs : Flat s)
include hs

lemma deficit (H : Config S ι) {x : ι → X} (hx : ∀ i, x i ∈ s)
    (p : S) {a b : X} (ha : a ∈ s) (hb : b ∈ s) :
    dist a (solve H x p)^2 - dist b (solve H x p)^2 =
      H.paint (fun i => dist a (x i)^2 - dist b (x i)^2) p := by
  let d (v : X) (i) := dist v (x i)^2
  let u := solve H x p
  let R v := dist v u ^ 2 - H.paint (d v) p
  suffices R a = R b by
    change dist a u ^ 2 - dist b u ^ 2 = H.paint (d a - d b) p
    rw [H.paint_sub,Pi.sub_apply]
    unfold R at this
    linarith
  refine midpoint_rigid (fun v _ => sub_nonpos.mpr (solve_sq H x p v)) ?_ ha hb
  intro v hv w hw
  obtain ⟨z,hz,rfl,eq⟩ := hs.bisect v hv w hw
  refine ⟨z,hz,?_⟩
  have he : d (mid v z) = (1/2:ℝ) • (d v + d z) - (fun _ => dist v z ^ 2 / 4) := by
    ext i
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    dsimp [d]
    rw [dist_comm _ (x i), dist_comm v (x i), dist_comm z (x i),eq _ (hx i)]
    ring
  change 2 * R (mid v z) ≤ R v + R z
  unfold R
  rw [he,H.paint_sub,H.paint_smul,H.paint_add,H.paint_const,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply,
    dist_comm _ u,dist_comm v u,dist_comm z u,mid]
  linarith only [dist_mix_sq_le in_half u v z]

end Flat

def graphD (H : Config S ι) (x y : ι → X) : ℝ :=
  graph H (fun i k => dist (x i) (y k)^2)

omit [CAT0 X] [CompleteSpace X] [WSpace X] in
lemma graphD_symm (H : Config S ι) (x y : ι → X) :
    graphD H y x = graphD H x y := by
  unfold graphD
  rw [← graph_symm]
  simp_rw [dist_comm (y _)]

namespace Flat
variable {s : Set X} (hs : Flat s)
include hs

lemma spray (H : Config S ι) {x y : ι → X}
    (hx : ∀ i, x i ∈ s) (hy : ∀ i, y i ∈ s)
    {t} (ht : 0 < t) (hr : H.Room (Real.exp t)) :
    ∑ i, sprayMean H x y t i =
      π / t * ∑ i, dist (x i) (y i)^2 + 2 * (graphD H y x - graphD H x x) := by
  let g i k := dist (y i) (x k)^2 - dist (x i) (x k)^2
  rw [graphD,graphD,← map_sub]
  change _ = _ + 2 * (π / 2 * ∑ᶠ i, H.slope (g i) i)
  rw [finsum_eq_sum_of_fintype, ← mul_assoc,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := (mean_spray hr x y i).eq ((mean_paint ht.le hr (g i) i).scale (π/t)) (by
    intro z _
    dsimp only [W.spray]
    rw [hs.deficit H hx _ (hy i) (hx i)]
    rfl)
  rw [e, show g i i = dist (x i) (y i)^2 by simp [g,dist_comm]]
  field_simp

lemma change_le (H : Config S ι) {x y : ι → X}
    (hx : ∀ i, x i ∈ s) (hy : ∀ i, y i ∈ s) :
    j H y - graphD H y y ≤ j H x - graphD H x x := by
  let z := seg x y
  have hz {r} (hr : r ∈ dom) (i) : z r i ∈ s :=
    hs.mix.mix_mem hr (hx i) (hy i)
  obtain ⟨d,hd⟩ := (finite_range (fun i => dist (x i) (y i))).bddAbove
  have tr := (tracks_seg H x y).sub (Tracks.direct fun r => graphD H (z r) (z r))
  have h := tr.bound_err (a:=0) (Fintype.card ι * π * d^2) (by
    filter_upwards [small_room H] with u hu
    rw [zero_mul,zero_add]
    have dd (i) : dist (z u.r i) (z u.s i) ≤ u.h * d :=
      (step_dist x y u i).trans_le
        (mul_le_mul_of_nonneg_left (hd (mem_range_self i)) u.pos.le)
    have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => spray_rev H dd u.t_pos hu i
    have fwd := hs.spray H (hz u.rm) (hz u.sm) u.t_pos hu
    have rev := hs.spray H (hz u.sm) (hz u.rm) u.t_pos hu
    simp_rw [graphD_symm H (z u.s) (z u.r),dist_comm (z u.s _)] at rev
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    change ∑ i, sprayMean H (z u.r) (z u.s) u.t i - _ ≤ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left u.sq_div_le_debt (by positivity))
    rw [mul_pow,mul_div_right_comm] at h
    linarith only [fwd,rev,h])
  simpa [z] using h

lemma j_eq (H : Config S ι) {x : ι → X} (hx : ∀ i, x i ∈ s) :
    j H x = graph H (fun i k => dist (x i) (x k)^2) := by
  let y := fun _ : ι => x (Classical.arbitrary ι)
  have hy : ∀ i, y i ∈ s := fun _ => hx _
  have h := (hs.change_le H hy hx).antisymm (hs.change_le H hx hy)
  rw [show j H y = 0 from j_const ..,
    show graphD H y y = 0 from graph_zero H (fun i => dist (y i) (y i)^2),
    sub_zero, sub_eq_zero] at h
  exact h

end Flat

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
