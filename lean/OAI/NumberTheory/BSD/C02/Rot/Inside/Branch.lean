module

public import OAI.NumberTheory.BSD.C02.Rot.Inside.Transfer
public import OAI.NumberTheory.BSD.C02.Rot.Twist.Triangle

/-!
## Branch geometry

A new tripod in page coordinates. If the triangle of crossings attains
its full value, a rigidity argument gives exact rates on all pairs.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Inside

open HeckeWeil.T Transcendence.Tensor EllipticRank.Star Twist

namespace Board

def center {E ι : Type} [Zero E] : Board E ι :=
  WithLp.toLp _ (0,WithLp.toLp _ (fun _ => 0))

abbrev Pad (E ι : Type) := WithLp 2 (E × EuclideanSpace ℝ ι)

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Conic chart covering any pair of points. -/
lemma pad (x y : Board E ι) :
    ∃ (g : Pad E ι → Board E ι) (v w : Pad E ι), g v = x ∧ g w = y ∧
      (∀ a b, dist (g a) (g b) = dist a b) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ a, g (t • a) = t • g a) ∧ g 0 = center := by
  choose r s h hr hs using fun i => Hub.pair_line (x.snd i) (y.snd i)
  choose v hv using hr
  choose w hw using hs
  let g (a : Pad E ι) : Board E ι :=
    WithLp.toLp _ (a.fst,WithLp.toLp _ (fun i => Hub.line (r i) (s i) (a.snd i)))

  refine ⟨g, WithLp.toLp _ (x.fst,WithLp.toLp _ v),
    WithLp.toLp _ (y.fst,WithLp.toLp _ w), ?_, ?_, ?_, ?_, ?_⟩
  · simp [g, hv]; rfl
  · simp [g, hw]; rfl
  · intro a b
    rw [Site.dist_prod₂, Site.dist_prod₂ a, Site.dist_pi₂, Site.dist_pi₂]
    simp [g, (Hub.isometry_line (h _)).dist_eq]
  · intro t ht a
    simp [g, ← WithLp.toLp_smul, ← Hub.smul_line ht]
    rfl
  · simp [g, center]

lemma interpolate (x y : Board E ι) {t : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ 1-t) :
    ∃ z, dist x z = t * dist x y ∧ dist z y = (1-t) * dist x y := by
  obtain ⟨g,v,w,rfl,rfl,h,-⟩ := pad x y
  exact ⟨g (AffineMap.lineMap v w t), by
    simp [h, dist_left_lineMap, dist_lineMap_right, abs_of_nonneg ht, abs_of_nonneg ht']⟩

lemma antipode (x : Board E ι) :
    ∃ z, dist x center = dist x z / 2 ∧ dist center z = dist x z / 2 := by
  obtain ⟨g,v,w,rfl,-,h,-,r⟩ := pad x x
  refine ⟨g (-v), ?_⟩
  rw [← r, h, h, h]
  simp [dist_eq_norm_sub, ← two_smul ℝ v, norm_smul]

lemma scale (x y : Board E ι) {r : ℝ} (hr : 0 ≤ r) :
    dist (r • x) (r • y) = r * dist x y := by
  obtain ⟨g,v,w,rfl,rfl,h,s,-⟩ := pad x y
  rw [← s _ hr, ← s _ hr, h, h, dist_smul₀, Real.norm_of_nonneg hr]

lemma assoc (x : Board E ι) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r • s • x = (r*s) • x := by
  obtain ⟨g,v,w,rfl,-,-,k,-⟩ := pad x x
  rw [← k _ hs, ← k _ hr, smul_smul, k _ (mul_nonneg hr hs)]

lemma zero (x : Board E ι) : (0:ℝ) • x = center := by
  obtain ⟨g,v,w,rfl,-,-,k,z⟩ := pad x x
  rw [← k _ le_rfl, zero_smul, z]

lemma line (x : Board E ι) {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) :
    dist (r • x) (s • x) = (s-r) * dist center x := by
  obtain ⟨g,v,w,rfl,-,h,k,z⟩ := pad x x
  rw [← k _ hr, ← k _ (hr.trans hs), ← z, h, h, dist_zero_left, dist_comm,
    dist_eq_norm_sub, ← sub_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs)]

end Board

/-- Triplicate the wall on adding one tripod. -/
@[ext]
structure Branch (E ι : Type) where
  page : Page
  x : Board E ι
  r : ℝ
  nonneg : 0 ≤ r

namespace Branch
variable {E ι : Type}

instance [SMul ℝ E] : SMul ℝ (Branch E ι) where
  smul t u := ⟨u.page, t • u.x, max t 0 * u.r, mul_nonneg (le_max_right ..) u.nonneg⟩

def root [Zero E] : Branch E ι := ⟨0, Board.center, 0, le_rfl⟩

def tip [Zero E] (a : Page) : Branch E ι := ⟨a, Board.center, 1, zero_le_one⟩

def rel (u v : Branch E ι) : Prop :=
  u.page = v.page ∧ parallel u.x v.x ∧ u.r = v.r

lemma scale_rel [SMul ℝ E] {u v : Branch E ι} (h : rel u v) (t : ℝ) : rel (t • u) (t • v) :=
  ⟨h.1, congrArg (t • ·) h.2.1, congrArg (_ * ·) h.2.2⟩

def switch (u v : Branch E ι) : Prop :=
  u.r = 0 ∧ v.r = 0 ∧ u.x = v.x

def hypot (a b : ℝ) := √(a^2 + b^2)

lemma hypot_mul {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) :
    hypot (t*a) (t*b) = t * hypot a b := by
  simp only [hypot, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]

lemma hypot_neg (a b : ℝ) : hypot a (-b) = hypot a b := by simp [hypot]

lemma hypot_swap (a b c : ℝ) : hypot a (b-c) = hypot a (c-b) := by
  rw [← neg_sub c, hypot_neg]

variable [NormedAddCommGroup E] [Fintype ι]

def d (u v : Branch E ι) : ℝ :=
  hypot (dist u.x v.x) (if u.page = v.page then u.r-v.r else u.r+v.r)

lemma d_root (u : Branch E ι) :
    d root u = hypot (dist Board.center u.x) u.r := by
  unfold d root
  dsimp
  split <;> simp [hypot_neg]

lemma d_horiz (a : Page) (x y : Board E ι) (r : ℝ) (hr) :
    d ⟨a,x,r,hr⟩ ⟨a,y,r,hr⟩ = dist x y := by
  simp [d, hypot, Real.sqrt_sq dist_nonneg]

lemma d_vert (a : Page) (x : Board E ι) (r s : ℝ) (hr hs) :
    d ⟨a,x,r,hr⟩ ⟨a,x,s,hs⟩ = |r-s| := by
  simp [d, hypot, Real.sqrt_sq_eq_abs]

lemma d_cross {a b : Page} (ne : a ≠ b) (x : Board E ι) (r s : ℝ) (hr hs) :
    d ⟨a,x,r,hr⟩ ⟨b,x,s,hs⟩ = r+s := by
  simp [d, ne, hypot, Real.sqrt_sq (add_nonneg hr hs)]

variable [NormedSpace ℝ E]

omit [Fintype ι] in
lemma smul_eq (u : Branch E ι) {t : ℝ} (ht : 0 ≤ t) :
    t • u = ⟨u.page, t • u.x, t * u.r, mul_nonneg ht u.nonneg⟩ := by
  refine Branch.ext rfl rfl ?_
  exact congrArg (· * u.r) (max_eq_left ht)

def conic : Conic (E := Branch E ι) d where
  o := root
  root x := by simp [smul_eq x le_rfl, d_root, Board.zero, hypot]
  scale x y r hr := by
    rw [smul_eq x hr.le, smul_eq y hr.le]
    simp only [d, Board.scale _ _ hr.le]
    split
    · rw [← mul_sub, hypot_mul hr.le]
    · rw [← mul_add, hypot_mul hr.le]
  assoc x r s hr hs := by
    rw [smul_eq _ hr.le, smul_eq _ hs.le, smul_eq _ (mul_nonneg hr.le hs.le)]
    exact Branch.ext rfl (Board.assoc x.x hr.le hs.le) (mul_assoc ..).symm
  line x r s hr hs := by
    rw [smul_eq _ hr, smul_eq _ (hr.trans hs), d_root]
    simp only [d, Board.line _ hr hs, ite_true]
    rw [hypot_swap, ← sub_mul, hypot_mul (sub_nonneg.mpr hs)]

private lemma fraction {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ t : ℝ, 0 ≤ t ∧ 0 ≤ 1-t ∧ t * (r+s) = r ∧ (1-t) * (r+s) = s := by
  rcases (add_nonneg hr hs).eq_or_lt with h|h
  · exact ⟨0, le_rfl, by linarith, by linarith, by linarith⟩

  · refine ⟨r / (r+s), by positivity, sub_nonneg.mpr ((div_le_one h).mpr (by linarith)),
      div_mul_cancel₀ _ h.ne', ?_⟩
    rw [sub_mul, div_mul_cancel₀ _ h.ne']
    ring

def sheet : Sheet (Branch E ι) where
  d := d
  page := page
  switch := switch
  radius := d root
  nonneg _ := Real.sqrt_nonneg _
  via u v ne := by
    obtain ⟨t, ht, ht', hr, hs⟩ := fraction u.nonneg v.nonneg
    obtain ⟨z,hz,hz'⟩ := Board.interpolate u.x v.x ht ht'
    refine ⟨⟨u.page,z,0,le_rfl⟩, ⟨v.page,z,0,le_rfl⟩, rfl, ⟨rfl,rfl,rfl⟩, rfl, ?_⟩
    simp only [d, ite_true, ite_eq_right ne, hz, hz', sub_zero, zero_sub, hypot_neg]
    have e := hypot_mul ht (dist u.x v.x) (u.r+v.r)
    have f := hypot_mul ht' (dist u.x v.x) (u.r+v.r)
    rw [hr] at e
    rw [hs] at f
    rw [e,f]
    ring

end Branch

section
variable {X : Type}

def Mid (W : X → X → ℝ) (x z y : X) :=
  W x z = W x y / 2 ∧ W z y = W x y / 2

structure MidRule (d W : X → X → ℝ) : Prop where
  le (x y) : W x y ≤ d x y
  mid {a b m x y z} : Mid W a m b → Mid W x z y →
    2 * W m z ≤ W a x + W b y

/-- Transfer of exactness *out* from midpoint to endpoint. -/
lemma MidRule.transfer {d W : X → X → ℝ} (h : MidRule d W) {a m x z : X}
    (ok : W m z = d m z) (b y : X)
    (e : d a x + d b y = 2 * d m z)
    (l : Mid W a m b) (r : Mid W x z y) : W a x = d a x := by
  linarith [h.mid l r, h.le a x, h.le b y]

lemma mid_price {K : Type} [Field K] {d : X → X → ℝ} {p : Book X K}
    (h : Perfect d (Tariff.cold K) p) [DecidableEq X] :
    MidRule d (fun x y => p.rate {x,y}) where
  le x y := by simpa [Tariff.cold_c] using h.rate_pair_le x y
  mid {a b m x y z} l r := by
    let f (u v : X) (i : Bool) := cond i u v
    have val (u v : X) :
        p.real ((Layout.wire true false Bool).map (f u v)) (wire Bool K) =
          p.rate {u,v} * Real.log 2 := by

      have map : (Layout.wire true false Bool).map (f u v) = Layout.wire u v Bool := by
        simp [Layout.wire, f]
      simp [map, Book.real, h.val_wire]
    have g := h.real_between (fun h => h) (ExtendedRiemannHypothesis.trivAV K)
      (by intro u; simp [Tariff.cold])
      (Layout.wire true false Bool) (wire Bool K) (f a x) (f b y) (f m z)
      (t := 1/2) (by constructor <;> norm_num)
      (by
        unfold Mid at l r
        intro i; cases i <;> simp only [f, cond] <;> constructor <;> linarith)
    rw [val,val,val] at g
    rw [← mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    linarith

end

namespace Branch
variable {E ι : Type} [NormedAddCommGroup E] [Fintype ι]
  {W : Branch E ι → Branch E ι → ℝ}

structure Rigid (w : Branch E ι → Branch E ι → ℝ) : Prop extends MidRule d w where
  flat {u v : Branch E ι} (e : u.page = v.page) : w u v = d u v
  tips {a b} (ne : a ≠ b) : w (tip a) (tip b) = d (tip a : Branch E ι) (tip b)

namespace Rigid

variable (h : Rigid W) {a b : Page} (ne : a ≠ b)
include h

lemma horiz (a : Page) (x y : Board E ι) (r : ℝ) (hr) :
    W ⟨a,x,r,hr⟩ ⟨a,y,r,hr⟩ = dist x y :=
  (h.flat (by rfl)).trans (d_horiz ..)

lemma vert (a : Page) (x : Board E ι) (r s : ℝ) (hr hs) :
    W ⟨a,x,r,hr⟩ ⟨a,x,s,hs⟩ = |r-s| :=
  (h.flat (by rfl)).trans (d_vert ..)

/-- Vertical reflection. -/
lemma vertMid (a : Page) (x : Board E ι) (r m s : ℝ) (hr hm hs) (e : 2*m = r+s) :
    Mid W ⟨a,x,r,hr⟩ ⟨a,x,m,hm⟩ ⟨a,x,s,hs⟩ := by
  simp only [Mid, h.vert]
  rw [show r-m = (r-s)/2 by linarith, show m-s = (r-s)/2 by linarith]
  simp [abs_div]

variable [NormedSpace ℝ E]
include ne

lemma one (x : Board E ι) :
    W ⟨a,x,1,zero_le_one⟩ ⟨b,x,1,zero_le_one⟩ = d ⟨a,x,1,zero_le_one⟩ ⟨b,x,1,zero_le_one⟩ := by
  obtain ⟨y,hy⟩ := Board.antipode x
  have hm (c : Page) : Mid W ⟨c,x,1,zero_le_one⟩ (tip c) ⟨c,y,1,zero_le_one⟩ := by
    simpa only [Mid, tip, h.horiz] using hy
  exact h.transfer (h.tips ne) _ _ (by simp [tip, d_cross ne, two_mul]) (hm a) (hm b)

omit [NormedSpace ℝ E] in
lemma double (x : Board E ι) (m : ℝ) (hm)
    (full : W ⟨a,x,m,hm⟩ ⟨b,x,m,hm⟩ = d ⟨a,x,m,hm⟩ ⟨b,x,m,hm⟩)
    (r s : ℝ) (hr hs) (ir : r ≤ 2*m) (is : s ≤ 2*m) :
    W ⟨a,x,r,hr⟩ ⟨b,x,s,hs⟩ = d ⟨a,x,r,hr⟩ ⟨b,x,s,hs⟩ :=
  h.transfer full _ _ (by rw [d_cross ne,d_cross ne,d_cross ne]; ring)
    (h.vertMid a x r m _ hr hm (sub_nonneg.mpr ir) (by ring))
    (h.vertMid b x s m _ hs hm (sub_nonneg.mpr is) (by ring))

lemma cross (x : Board E ι) (r s : ℝ) (hr hs) :
    W ⟨a,x,r,hr⟩ ⟨b,x,s,hs⟩ = r+s := by
  rw [← d_cross ne x r s hr hs]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max r s) (by norm_num : (1:ℝ) < 2)
  have pos (j : ℕ) : (0:ℝ) ≤ 2^j := by positivity
  apply h.double ne x _ (pos n)
  · clear hn
    induction n with
    | zero => simpa only [pow_zero] using h.one ne x
    | succ n ih => exact h.double ne x _ (pos n) ih _ _ _ _ (pow_succ' _ _).le (pow_succ' _ _).le
  · linarith [le_max_left r s, pos n]
  · linarith [le_max_right r s, pos n]

omit ne in
lemma all (u v : Branch E ι) : W u v = d u v := by
  obtain ⟨i,x,r,hr⟩ := u
  obtain ⟨j,y,s,hs⟩ := v
  by_cases e : i = j
  · exact h.flat e
  have hm : Mid W ⟨j,y,s,hs⟩ ⟨i,y,0,le_rfl⟩ ⟨i,y,s,hs⟩ := by
    simp only [Mid, h.cross (Ne.symm e), h.vert, zero_sub, abs_neg, abs_of_nonneg hs]
    constructor <;> ring

  refine h.transfer (h.flat (by rfl)) _ _ ?_
    (h.vertMid i x r (r+s) (r+s+s) hr (by positivity) (by positivity) (by ring)) hm
  simp [d, e, two_mul]

end Rigid
end Branch
end OAI.NumberTheory.BSD.C02.Rot.Inside

namespace OAI.NumberTheory.BSD.C02.Rot.Inside.Branch
open HeckeWeil.T Transcendence.Tensor Twist

private lemma next (a : Page) : a ≠ a+1 := by
  revert a; decide

private lemma edge {a b : Page} : a ≠ b → b = a+1 ∨ a = b+1 := by
  revert a b; decide

variable {E ι K : Type} [NormedAddCommGroup E] [Fintype ι] [Field K]
  {p : Book (Branch E ι) K}

lemma tips_d {a b : Page} (ne : a ≠ b) :
    d (tip a : Branch E ι) (tip b) = 2 := by
  rw [tip, tip, d_cross ne]; norm_num

lemma triangle_value (hp : Perfect d (Tariff.cold K) p) [DecidableEq (Branch E ι)] :
    p.val (triangleLayout.map tip) (triangle K) =
    ↑((∑ a, p.rate {tip a,tip (a+1)}) * Real.log 2) := by
  have mw (a b : Page) :
      (Layout.wire a b Bool).map tip = Layout.wire (tip a : Branch E ι) (tip b) Bool := by
    simp [Layout.wire]
  rw [triangleLayout, Layout.map_pi, triangle, hp.val_tpi, Finset.sum_mul, WithBot.coe_sum]
  simp [mw, hp.val_wire]

/-- Exact triangle crossing forces exact rate everywhere. -/
theorem triangle_rigidity [NormedSpace ℝ E] (hp : Perfect d (Tariff.cold K) p)
    (full : ↑(6 * Real.log 2) ≤ p.val (triangleLayout.map tip) (triangle K))
    [DecidableEq (Branch E ι)]
    (flat : ∀ {u v : Branch E ι}, u.page = v.page → p.rate {u,v} = d u v)
    (u v : Branch E ι) : p.rate {u,v} = d u v := by

  rw [triangle_value hp, WithBot.coe_le_coe, mul_le_mul_iff_left₀ (Real.log_pos (by norm_num))]
    at full
  have le (a : Page) : p.rate {tip a,tip (a+1)} ≤ 2 :=
    ((mid_price hp).le ..).trans (tips_d (next a)).le
  have total : (6:ℝ) = ∑ _a : Page, (2:ℝ) := by norm_num [Page]
  have eq (a : Page) : p.rate {tip a,tip (a+1)} = 2 :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ => le i)).mp
      (le_antisymm (Finset.sum_le_sum fun i _ => le i) (total.symm.le.trans full))
      a (Finset.mem_univ a)
  refine Rigid.all ⟨mid_price hp, flat, ?_⟩ u v
  intro a b ne
  rw [tips_d ne]
  rcases edge ne with rfl|rfl
  · exact eq a
  · rw [Finset.pair_comm, eq]

end OAI.NumberTheory.BSD.C02.Rot.Inside.Branch
