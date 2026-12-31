module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Blend
public import OAI.NumberTheory.Langlands.LMS.LimitAPI
import OAI.NumberTheory.Langlands.LMS.LimitBasic
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.BT.LimitComplete
import OAI.NumberTheory.Langlands.LMS.TestGeometry
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.Tits

/-!
# Flow data on a strong system limit

Caps represented by caps of a constant price suffice. Busemann comparisons
pass to the limit: the finite-distance Busemann approximations only depend
on distances, with uniform error control.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen
open LMS _root_.Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C] {A B : Row C}
  {u : Ultrafilter ℕ} {S : ℕ → Step → LMS C} {T : Step → LMS C} {w : ℝ}

variable (L : ∀ i, Limit u (fun n => S n i) (T i)) (G : ∀ n, Flow (S n) w)

structure LimitCap (x : ∀ i, ℝ → T i A) (c : ℝ) : Prop where
  represented : ∃ y : (∀ n i, ℝ → S n i A), (∀ n, (G n).cap (A := A) (y n) c) ∧
    ∀ i t, ((L i).row A).Strong (fun n => y n i t) (x i t)
  bounded : ∃ H : ℝ, ∀ i t, 0 ≤ t →
    (shift (0 : T i A) (-(t * H)) ≤ x i t ∧ x i t ≤ shift 0 (t * H))

variable {L G}

private lemma centered {i : Step} {a} {p : T i A}
    (ha : ((L i).row A).Strong a p)
    (h : ∀ n, (S n i).Centered (shift (a n) (-rk (a n)))) :
    (T i).Centered (shift p (-rk p)) := by
  have k := ((L i).row A).tendsto_rk ha.rep
  have he : (T i).cross p p = rk p * rk p :=
    tendsto_nhds_unique ((L i).tendsto_cross ha.rep ha)
      ((k.mul k).congr fun n => ((S n i).cross_eq_of_centered_shift _ (h n) _).symm)
  rw [(T i).centered_iff, (T i).cross_shift_left, (T i).cross_shift_right,
    rk_shift, (T i).mass, he]
  ring

variable {x : ∀ i, ℝ → T i A} {c : ℝ}

lemma candidate (hx : LimitCap L G x c) : Candidate T x := by
  obtain ⟨y,h,rep⟩ := hx.represented
  have k (n) := (G n).candidate (h n)
  refine ⟨?_, ?_, hx.bounded, fun i t ht => centered (rep i t) (fun n => (k n).centered i t ht)⟩
  · intro i
    apply (rep i 0).rep.unique
    simp only [(k _).zero]
    exact ((L i).row A).rep_zero
  · intro i t s ht hs
    refine tendsto_nhds_unique ((rep i t).tendsto_dist (rep i s))
      ((((rep i 1).tendsto_dist (.zero _)).const_mul _).congr fun n =>
        ((k n).ray i ht hs).symm)

private def slope {X : Type} [MetricSpace X] [Zero X] (f : ℝ → X) (a : X) (t : ℝ) : ℝ :=
  (dist a (f t) ^ 2 - dist 0 (f t) ^ 2) / (2*t)

private lemma approx (hx : Candidate T x) (i : Step) (a : T i A) :
    Tendsto (slope (x i) a) atTop (𝓝 (buse (x i) a)) ∧
    ∀ t > 0, buse (x i) a ≤ slope (x i) a t ∧
      slope (x i) a t ≤ buse (x i) a + dist 0 a ^ 2 / (2*t) := by
  have hg : IsGeoRay (x i) := by intro t s ht hs; rw [hx.ray i ht hs, hx.zero]
  let η := titsEnd (x i)
  have e t (ht : 0 < t) : η.Q 0 a t = slope (x i) a t := by
    have he : η.ray 0 t = x i t := by simpa only [hx.zero] using hg.titsEnd_ray ht.le
    rw [slope, ← he, dist_comm 0, η.dist_ray_base 0 ht.le, mul_pow]
    rfl
  have h := (η.tendsto_Q 0 a).congr' ((eventually_gt_atTop 0).mono e)
  rw [show buse (x i) a = η.busemann 0 a from h.limUnder_eq]
  refine ⟨h, fun t ht => ?_⟩
  rw [← e t ht]
  exact ⟨η.busemann_le_Q 0 a ht, η.Q_le 0 a ht⟩

private lemma test_strong (L : ∀ i, Limit u (fun n => S n i) (T i))
    (i : Step) (m : Test A) :
    ((L i).row A).Strong (fun n => m.eval (S n i)) (m.eval (T i)) := by
  induction m with
  | zero => exact .zero _
  | shift _ _ ih => exact ih.shift _
  | act _ _ ih => exact (L i).strong_act ih _
  | sum _ _ _ k l => exact (L i).strong_sum k l _

lemma pass (hx : LimitCap L G x c) (m : Test A) (i j : Step) (e : ℝ)
    (h : ∀ n y, (G n).cap y c →
      buse (y i) (m.eval (S n i)) ≤ buse (y j) (m.eval (S n j)) + e) :
    buse (x i) (m.eval (T i)) ≤ buse (x j) (m.eval (T j)) + e := by
  obtain ⟨y,hy,hr⟩ := hx.represented
  let err := dist 0 (m.eval (T i)) ^ 2
  have k : Tendsto (fun t : ℝ => err / (2*t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  rw [← add_zero (_ + e)]
  apply le_of_tendsto_of_tendsto (approx (candidate hx) i _).1
    (((approx (candidate hx) j _).1.add_const e).add k)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have lim (z : Step) : Tendsto (fun n => slope (y n z) (m.eval (S n z)) t)
      u (𝓝 (slope (x z) (m.eval (T z)) t)) :=
    ((((test_strong L z m).tendsto_dist (hr z t)).pow 2).sub
      ((BT.Limit.Strong.tendsto_dist (.zero _) (hr z t)).pow 2)).div_const _
  refine le_of_tendsto_of_tendsto' (lim i)
    (((lim j).add_const e).add
      (((BT.Limit.Strong.tendsto_dist (.zero _) (test_strong L i m)).pow 2).div_const _))
    (fun n => ?_)
  have hk := (G n).candidate (hy n)
  exact ((approx hk i _).2 t ht).2.trans (add_le_add
    ((h n _ (hy n)).trans (add_le_add ((approx hk j _).2 t ht).1 le_rfl)) le_rfl)

private lemma test (m : Test A) :
    LimitCap L G (fun i => m.path (T i)) 0 :=
  ⟨⟨_, fun n => (G n).test m, fun i t => test_strong L i (m.scale t)⟩,
   _, fun _ _ ht => m.path_bounds _ ht⟩

private lemma dil (hx : LimitCap L G x c) (s) (hs : 0 < s) :
    LimitCap L G (fun i t => x i (s*t)) (s*c) := by
  obtain ⟨_, hy, hr⟩ := hx.represented
  obtain ⟨H, hk⟩ := hx.bounded
  refine ⟨⟨_, fun n => (G n).cap_dilate (hy n) _ hs, fun i t => hr i _⟩, s*H, fun i t ht => ?_⟩
  rw [← mul_assoc, mul_comm t s]
  exact hk i _ (mul_nonneg hs.le ht)

private lemma mul (hx : LimitCap L G x c) {y : ∀ i, ℝ → T i B} {d}
    (hy : LimitCap L G y d) :
    LimitCap L G (fun i t => (T i).mul (x i t) (y i t)) (c+d) := by
  obtain ⟨_, hk, hr⟩ := hx.represented
  obtain ⟨_, hj, hu⟩ := hy.represented
  obtain ⟨H, hl⟩ := hx.bounded
  obtain ⟨J, hm⟩ := hy.bounded
  refine ⟨⟨_, fun n => (G n).mul (hk n) (hj n),
    fun i t => (L i).strong_mul (hr i t) (hu i t)⟩, H+J, fun i t ht => ?_⟩
  have k := hl i t ht
  have r := hm i t ht
  rw [mul_add, neg_add, ← (T i).mul_zero_zero,
    ← (T i).shift_mul_shift, ← (T i).shift_mul_shift]
  exact ⟨(T i).mul_mono k.1 r.1, (T i).mul_mono k.2 r.2⟩

variable (L G)

def limitFlow : Flow T w where
  pos := (G 0).pos
  pure i := by
    constructor
    intro A z hz
    obtain ⟨_,hk⟩ := ((L (.geo i)).row A).strong_surj z
    have hc := centered (L := L) hk (fun n =>
      letI := (G n).pure i
      LMS.centered_shift _ _)
    simpa [hz] using hc
  cap := LimitCap L G
  candidate := candidate
  nonneg hx := by
    obtain ⟨_,h,_⟩ := hx.represented
    exact (G 0).nonneg (h 0)
  test := by exact test
  cap_dilate := by exact dil
  mul hx hy := by exact mul hx hy
  budget hx m i := by
    refine ⟨?_, pass hx m _ _ _ (fun n _ hy => ((G n).budget hy m i).2)⟩
    exact (pass hx m _ _ 0 (fun n _ hy => by rw [add_zero]; exact ((G n).budget hy m i).1)).trans
      (add_zero _).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen
