module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Midpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.ULCAT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Crossing
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT


open Set _root_.Filter Filter Topology

namespace Rigidity

def wire {X : Type*} [MetricSpace X] (a b c d x x' : X) : ℝ :=
  2 * dist x x' - dist x a - dist x' b - dist x c - dist x' d

def Flux (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b c d x x' y y' : X, ∀ t ≥ 0, ∀ u ≥ 0,
    t*wire a b c d x x' + u*wire a b d c y y' ≤
      t^2 + u^2 + (dist a b ^ 2 + dist c d ^ 2)/2

private theorem dual {i j a b t u : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : i ≤ (t+u)*a) (hj : j ≤ (t+u)*b)
    (h : ∀ p > 0, ∀ q > 0, 2*(t^2+u^2)<p^2+q^2 → i ≤ p*a ∨ j ≤ q*b) :
    i+j ≤ t^2+u^2 + (a^2+b^2)/2 := by
  by_contra! h'
  obtain ⟨ε,he,hbig⟩ : ∃ ε > 0, t^2+u^2+(a^2+b^2)/2 < i+j-2*ε := by
    exact ⟨(i+j-(t^2+u^2+(a^2+b^2)/2))/3, by linarith, by linarith⟩
  have hi' : 0 < i-ε := by
    linarith only [he,hbig,hj,sq_nonneg (t+u-b),sq_nonneg (t-u),sq_nonneg a]
  have hj' : 0 < j-ε := by
    linarith only [he,hbig,hi,sq_nonneg (t+u-a),sq_nonneg (t-u),sq_nonneg b]
  have ha' : 0 < a := ha.lt_of_ne (by rintro rfl; linarith)
  have hb' : 0 < b := hb.lt_of_ne (by rintro rfl; linarith)
  let p := (i-ε)/a
  let q := (j-ε)/b
  have pi : p*a=i-ε := div_mul_cancel₀ _ ha'.ne'
  have qj : q*b=j-ε := div_mul_cancel₀ _ hb'.ne'
  have hsq : 2*(t^2+u^2)<p^2+q^2 := by
    linarith only [hbig,pi,qj,sq_nonneg (p-a),sq_nonneg (q-b)]
  rcases h p (div_pos hi' ha') q (div_pos hj' hb') hsq with h|h <;>
    linarith only [h,pi,qj,he]

variable {X : Type*} [MetricSpace X]

theorem flux (h : CrossingIneq X) : Flux X := by
  intro a b c d x x' y y'
  have pos (t u : ℝ) (ht : 0 < t) (hu : 0 < u) :
      t*wire a b c d x x'+u*wire a b d c y y' ≤ t^2+u^2+(dist a b^2+dist c d^2)/2 := by
    let K := t * dist x x' + u * dist y y'
    let i := K - (t*(dist x a+dist x' b) + u*(dist y a+dist y' b))
    let j := K - (t*(dist x c+dist x' d) + u*(dist y' c+dist y d))
    rw [show _+_ = i+j by unfold wire i j K; ring]
    apply dual dist_nonneg dist_nonneg
    · have h1 := mul_le_mul_of_nonneg_left (dist_triangle4 x a b x') ht.le
      have h2 := mul_le_mul_of_nonneg_left (dist_triangle4 y a b y') hu.le
      rw [dist_comm b x'] at h1; rw [dist_comm b y'] at h2
      unfold i K; linarith only [h1,h2]
    · have h1 := mul_le_mul_of_nonneg_left (dist_triangle4 x c d x') ht.le
      have h2 := mul_le_mul_of_nonneg_left (dist_triangle4 y' c d y) hu.le
      rw [dist_comm d x'] at h1; rw [dist_comm d y,dist_comm y' y] at h2
      unfold j K; linarith only [h1,h2]
    · intro p hp q hq hsq
      exact (le_max_iff.mp (h ht hu hp hq hsq x x' y y' a b c d)).imp
        sub_le_iff_le_add'.mpr sub_le_iff_le_add'.mpr
  intro t ht u hu
  have eps (t : ℝ) : Tendsto (fun r => t+r) (𝓝[>] (0:ℝ)) (𝓝 t) := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h.const_add t
  apply le_of_tendsto_of_tendsto (((eps t).mul_const _).add ((eps u).mul_const _))
    ((((eps t).pow 2).add ((eps u).pow 2)).add_const _)
  filter_upwards [self_mem_nhdsWithin] with r hr using pos _ _ (add_pos_of_nonneg_of_pos ht hr) (add_pos_of_nonneg_of_pos hu hr)

theorem Flux.zoom (H : Flux X) (r : ℝ) : Flux (Zoom r X) := by
  intro a b c d x x' y y' t ht u hu
  let s := Zoom.factor r
  have hs := Zoom.factor_pos r
  obtain ⟨T,rfl⟩ : ∃ T, t = T*s := ⟨t/s,(div_mul_cancel₀ _ hs.ne').symm⟩
  obtain ⟨U,rfl⟩ : ∃ U, u = U*s := ⟨u/s,(div_mul_cancel₀ _ hs.ne').symm⟩
  have h := mul_le_mul_of_nonneg_left (H a.val b.val c.val d.val x.val x'.val y.val y'.val
    T (nonneg_of_mul_nonneg_left ht hs) U (nonneg_of_mul_nonneg_left hu hs)) (sq_nonneg s)
  unfold wire at h ⊢
  simp only [Zoom.dist_def]
  unfold s at *
  linarith only [h]

section Ultra

variable {I : Type*} {Y : I → Type*} [∀ i, MetricSpace (Y i)]
    (l : Ultrafilter I) (o : ∀ i, Y i)

private theorem wire_lim (a b c d x z : UL l o) :
    Tendsto (fun i => wire (a.repr i) (b.repr i) (c.repr i) (d.repr i)
        (x.repr i) (z.repr i)) l (𝓝 (wire a b c d x z)) :=
  (((((x.rep.dist_lim z.rep).const_mul 2).sub (x.rep.dist_lim a.rep)).sub
    (z.rep.dist_lim b.rep)).sub (x.rep.dist_lim c.rep)).sub (z.rep.dist_lim d.rep)

theorem flux_ul (H : ∀ i, Flux (Y i)) : Flux (UL l o) := by
  intro a b c d x z y w t ht u hu
  exact le_of_tendsto_of_tendsto'
    (((wire_lim l o a b c d x z).const_mul t).add ((wire_lim l o a b d c y w).const_mul u))
    (((((a.rep.dist_lim b.rep).pow 2).add ((c.rep.dist_lim d.rep).pow 2)).div_const 2).const_add _)
    (fun i => H i _ _ _ _ _ _ _ _ t ht u hu)

end Ultra

def Aligned (x y : X) (t : ℝ) (z : X) : Prop :=
  dist x z = t ∧ dist z y = dist x y - t

private theorem aligned_prev (hm : HasMix X) {x y b : X} {t h : ℝ}
    (ht : 0 ≤ t) (hh : 0 < h) (hb : Aligned x y (t+h) b) :
    ∃ a, Aligned x y t a ∧ dist a b = h := by
  have hpos : 0 < t+h := add_pos_of_nonneg_of_pos ht hh
  obtain ⟨a,ha⟩ := hm (show t/(t+h) ∈ Icc 0 1 from ⟨by positivity,
    (div_le_one hpos).mpr (by linarith)⟩) x b
  have f := ha.left
  have g := ha.right
  rw [hb.1, div_mul_cancel₀ _ hpos.ne'] at f
  rw [hb.1, sub_mul, div_mul_cancel₀ _ hpos.ne'] at g
  exact ⟨a,⟨f, by linarith only [f,g,hb.2,dist_triangle x a y,dist_triangle a b y]⟩,
    by linarith only [g]⟩

private theorem grid (hm : HasMix X) (H : Flux X)
    {x y : X} {h : ℝ} (hh : 0 < h) {N i j : ℕ} (hN : i+j < N)
    {b d : X} (hb : Aligned x y (i*h) b) (hd : Aligned x y (j*h) d) :
    dist b d ^ 2 ≤ ((i-j:ℝ)^2+i+j)*h^2 := by
  induction N generalizing i j b d with
  | zero => omega
  | succ N ih =>
    cases i with
    | zero =>
      obtain rfl : x = b := by simpa using hb.1
      rw [hd.1,Nat.cast_zero]
      linarith only [show (0:ℝ) ≤ j*h^2 by positivity]
    | succ i =>
    cases j with
    | zero =>
      obtain rfl : x = d := by simpa using hd.1
      rw [dist_comm,hb.1,Nat.cast_zero]
      linarith only [show (0:ℝ) ≤ i.succ*h^2 by positivity]
    | succ j =>
    have hb' : Aligned x y (i*h+h) b := by simpa [add_mul] using hb
    have hd' : Aligned x y (j*h+h) d := by simpa [add_mul] using hd
    obtain ⟨a,ha,hab⟩ := aligned_prev hm (by positivity) hh hb'
    obtain ⟨c,hc,hcd⟩ := aligned_prev hm (by positivity) hh hd'
    have hf : wire a b c d x y = 2*h := by
      rw [wire,ha.1,hc.1,dist_comm y b,dist_comm y d,hb'.2,hd'.2]
      ring
    have hg : wire a b d c d b ≤ 0 := by
      by_contra! g
      have k := H a b c d x y d b h hh.le _ (half_pos g).le
      rw [hf,hab,hcd] at k
      linarith only [k,sq_pos_of_pos g]
    have bound : dist b d ≤ (dist a d + dist b c)/2 := by
      rw [wire,dist_self,dist_self,dist_comm d b,dist_comm d a] at hg
      linarith only [hg]
    apply (pow_le_pow_left₀ dist_nonneg bound 2).trans
    have h1 := ih (by omega) ha hd
    have h2 := ih (by omega) hb hc
    push_cast at h1 h2 ⊢
    linarith only [h1,h2,sq_nonneg (dist a d - dist b c)]

theorem Flux.unique (H : Flux X) (hm : HasMix X) {x y b d : X} {t : ℝ}
    (hb : IsMix t x y b) (hd : IsMix t x y d) : b = d := by
  let s := t * dist x y
  rcases le_or_gt s 0 with hs|hs
  · obtain rfl : x = b := dist_le_zero.mp (hb.left.trans_le hs)
    exact dist_le_zero.mp (hd.left.trans_le hs)
  by_contra h
  obtain ⟨n, hn⟩ := exists_nat_gt (2*s^2 / dist b d ^ 2)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have aux (z) (hz : IsMix t x y z) : Aligned x y (n*(s/n)) z := by
    rw [mul_div_cancel₀ _ hn'.ne']
    exact ⟨hz.left, hz.right.trans (by unfold s;ring)⟩
  have bound := grid hm H (div_pos hs hn') (Nat.lt_succ_self _) (aux _ hb) (aux _ hd)
  rw [show _ * (s/(n:ℝ))^2 = 2*s^2/n by field_simp; ring] at bound
  exact ((div_lt_iff₀' hn').mpr ((div_lt_iff₀ (sq_pos_of_pos (dist_pos.mpr h))).mp hn)).not_ge bound

theorem busemann_ul {I : Type*} {Y : I → Type*} [∀ i, MetricSpace (Y i)]
    [∀ i, Busemann (Y i)] (l : Ultrafilter I) (o : ∀ i, Y i)
    (H : ∀ i, Flux (Y i)) : Busemann (UL l o) := by
  have hex (t : ℝ) (ht : t ∈ Icc 0 1) (x y : UL l o) : ∃ z, IsMix t x y z ∧
      z.Rep (fun i => mix t (x.repr i) (y.repr i)) := by
    have h := (x.rep.bd.mix y.rep.bd (fun _ => t)).rep
    exact ⟨_, x.rep.isMix y.rep h (Eventually.of_forall fun _ => isMix_mix ht ..)
      tendsto_const_nhds, h⟩
  have hm : HasMix (UL l o) := fun ht x y => (hex _ ht x y).imp fun _ h => h.1
  refine ⟨hm, ?_⟩
  intro t ht x y z a b c hz hc
  obtain ⟨z',hz',gz⟩ := hex t ht x y
  obtain ⟨c',hc',gc⟩ := hex t ht a b
  obtain rfl := (flux_ul l o H).unique hm hz hz'
  obtain rfl := (flux_ul l o H).unique hm hc hc'
  exact le_of_tendsto_of_tendsto' (gz.dist_lim gc)
    (((x.rep.dist_lim a.rep).const_mul _).add ((y.rep.dist_lim b.rep).const_mul _))
    (fun _ => dist_mix_mix_le ht ..)

end Rigidity

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
