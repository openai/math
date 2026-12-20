module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Threshold
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Refine

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Energy OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace Cone

structure Vec where
  a : ℝ
  b : ℝ
  z : ℝ

def dot (k : ℝ) (p q : Vec) : ℝ :=
  p.a * q.b + p.b * q.a - 2*k*p.z*q.z

structure Inner (p : Vec) : Prop where
  left : 0 < p.a
  right : 0 < p.b
  det : p.z^2 < p.a * p.b

def ray (t : ℝ) : Vec := ⟨t,1,0⟩

variable {p q y : Vec} {k t : ℝ}

theorem dot_comm (k : ℝ) (p q : Vec) : dot k p q = dot k q p := by
  unfold dot; ring

theorem inner_ray (ht : 0 < t) : Inner (ray t) :=
  ⟨ht, one_pos, by simpa [ray]⟩

@[simp] theorem dot_ray (k t : ℝ) (x : Vec) :
    dot k (ray t) x = x.a + t * x.b := by
  simp [dot, ray, add_comm]

theorem dot_ray_self (k t : ℝ) : dot k (ray t) (ray t) = 2*t := by
  simp [dot, ray, two_mul]

variable (hk : k ∈ Set.Icc 0 1)

private theorem dot_identity (k : ℝ) (p q : Vec) :
    p.a * q.a * dot k p q =
      p.a^2 * (dot k q q / 2) + q.a^2 * (dot k p p / 2) +
      k * (q.a * p.z - p.a * q.z)^2 := by
  unfold dot; ring

include hk in
theorem Inner.self_pos (hp : Inner p) : 0 < dot k p p := by
  unfold dot
  linarith only [hp.det, mul_le_mul_of_nonneg_right hk.2 (sq_nonneg p.z)]

private theorem no_nonpos (hp : Inner p) (hq : 0 < dot k q q)
    (hn : p.a * q.a * dot k p q ≤ 0) (hk : k ∈ Set.Icc 0 1) : False := by
  rw [dot_identity] at hn
  have h₁ := hp.left
  have h₂ := hp.self_pos hk
  have h₃ := hk.1
  exact (not_lt_of_ge hn) (by positivity)

include hk in
theorem Inner.dot_pos (hp : Inner p) (hq : Inner q) : 0 < dot k p q := by
  by_contra! hn
  exact no_nonpos hp (hq.self_pos hk)
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos hp.left hq.left).le hn) hk

private def sub (x : Vec) (t : ℝ) (y : Vec) : Vec :=
  ⟨x.a-t*y.a, x.b-t*y.b, x.z-t*y.z⟩

private theorem dot_sub (k : ℝ) (p x : Vec) (t : ℝ) (y : Vec) :
    dot k p (sub x t y) = dot k p x - t * dot k p y := by
  simp only [dot, sub]; ring

private theorem sub_dot (k : ℝ) (x : Vec) (t : ℝ) (y p : Vec) :
    dot k (sub x t y) p = dot k x p - t * dot k y p := by
  simp only [dot, sub]; ring

include hk in
theorem reference (hp : Inner p) (m : Vec) :
    ∃ y, dot k y p = 0 ∧
      dot k p p * (dot k y m - dot k y y / 2) =
        dot k p p * (dot k m m / 2) - (dot k p m)^2 / 2 := by
  have h := hp.self_pos hk
  refine ⟨sub m (dot k p m / dot k p p) p, ?_, ?_⟩
  · rw [sub_dot, div_mul_cancel₀ _ h.ne', dot_comm, sub_self]
  · simp only [sub_dot, dot_sub, dot_comm k m p]
    field_simp
    ring

include hk in
theorem fit (hp : Inner p) (hq : Inner q) (hy : dot k y p = 0) (m : Vec) :
    let s := dot k p p * ((dot k q m - dot k q y) / dot k q p)
    dot k p p * (dot k m m / 2) ≤
      dot k p p * (dot k y m - dot k y y / 2) +
      (s * dot k p m - s^2 / 2) := by
  let t := (dot k q m - dot k q y) / dot k q p
  let z := sub (sub m 1 y) t p
  have hz : dot k q z = 0 := by
    unfold z t
    rw [dot_sub, dot_sub, one_mul,
      div_mul_cancel₀ _ (hq.dot_pos hk hp).ne', sub_self]
  have nonpos : dot k z z ≤ 0 := by
    by_contra! h
    exact no_nonpos hq h (by rw [hz, mul_zero]) hk
  have h' := mul_nonpos_of_nonneg_of_nonpos (hp.self_pos hk).le nonpos
  simp only [z, sub_dot, dot_sub, dot_comm k m p, dot_comm k m y,
    dot_comm k p y, hy] at h'
  dsimp only
  rw [show (dot k q m - dot k q y) / dot k q p = t from rfl]
  linarith only [h']

end Cone

variable {L : Type*} [RankLat L] {b c : FChain L}

/-- Centered energy (real-valued version, when finite) on a grading. -/
def spreadEnergy (D : Deg L ℝ) (c : FChain L) :=
  (D.grade c).s - D.betweenV c / 2

variable {D : Deg L ℝ} {U : FChain L → Prop}

theorem spreadEnergy_lt (h : (D.grade c).EFin) {δ : ℝ}
    (hs : D.withinV c < ((2*δ : ℝ) : EReal)) :
    D.spreadEnergy c < δ := by
  rw [withinV, ← h.coe_s] at hs
  have lt : 2 * (D.grade c).s - D.betweenV c < 2*δ := by
    rw [← EReal.coe_lt_coe_iff, EReal.coe_sub, EReal.coe_mul]
    have two : ((2:ℝ) : EReal) = 2 := by
      rw [← one_add_one_eq_two, EReal.coe_add, EReal.coe_one]; exact one_add_one_eq_two
    rw [two]
    exact hs
  unfold spreadEnergy
  linarith only [lt]

theorem EBase.spreadEnergy_nonneg (h : D.EBase) (hc : D.ChainReg c)
    (g : (D.grade c).EFin) : 0 ≤ D.spreadEnergy c :=
  sub_nonneg.mpr ((h.obj_center_means hc).symm.trans_le
    (g.obj_le_fin (h.finReg_center hc _)))

/-- Energy system certifying the strict chains U are usable, and
characterized by finiteness on regular strict chains. -/
structure Windows (D : Deg L ℝ) (U : FChain L → Prop) : Prop extends D.EGood where
  reg {c : FChain L} : U c → D.ChainReg c
  good {c : FChain L} : U c → (D.grade c).EGood
  of_energy {c : FChain L} : D.ChainReg c → c.Strict → (D.grade c).Small → U c

namespace Windows

variable (h : D.Windows U) {δ : ℝ}
include h

theorem window' (hδ : 0 < δ) :
    ∃ c, U c ∧ Antitone (D.means c) ∧ (D.grade c).s = D.s ∧ D.spreadEnergy c < δ := by
  obtain ⟨c,hst,hc,ha,he,hs⟩ := h.window (mul_pos zero_lt_two hδ)
  have hu := h.of_energy hc hst (by rw [Small, he]; exact h.small)
  exact ⟨c,hu,ha,by rw [s,s,he], spreadEnergy_lt (h.good hu).toEFin hs⟩

theorem window_refine' (hb : U b) (hδ : 0 < δ) :
    ∃ c, ∃ r : b.Refine c, U c ∧ r.Anti (D.means c) ∧ D.spreadEnergy c < δ := by
  obtain ⟨c,r,hst,hc,ha,he,hs⟩ :=
    h.window_refine (h.reg hb) (h.good hb) (mul_pos zero_lt_two hδ)
  have hu := h.of_energy hc hst (by rw [Small, he]; exact (h.good hb).small)
  exact ⟨c,r,hu,ha,spreadEnergy_lt (h.good hu).toEFin hs⟩

end Windows

namespace Cone

def quadratic (k : ℝ) (c : FChain L) (m : c.ι → Vec) :=
  ∑ i, c.mass i * (dot k (m i) (m i) / 2)

def offset (k : ℝ) (d : Vec → Deg L ℝ) (c : FChain L) (y : c.ι → Vec) :=
  ∑ i, c.mass i * ((d (y i)).means c i - dot k (y i) (y i) / 2)

def Weak (k : ℝ) (U : FChain L → Prop) (d : Vec → Deg L ℝ)
    (R : ℝ) (p : Vec) (m : (c : FChain L) → c.ι → Vec) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ c, U c →
    R ≤ quadratic k c (m c) + C * (d p).spreadEnergy c

def Strong (k : ℝ) (U : FChain L → Prop) (d : Vec → Deg L ℝ)
    (R : ℝ) (p : Vec) : Prop :=
  ∀ c, U c → ∀ y : c.ι → Vec, (∀ i, dot k (y i) p = 0) →
    dot k p p * R ≤ dot k p p * offset k d c y + ((d p).grade c).s

def Certificate (k : ℝ) (U : FChain L → Prop) (d : Vec → Deg L ℝ) (R : ℝ) :=
  ∀ p, Inner p → Strong k U d R p

structure Setup (k : ℝ) (U : FChain L → Prop) (d : Vec → Deg L ℝ)
    (m : (c : FChain L) → c.ι → Vec) : Prop where
  hk : k ∈ Set.Icc 0 1
  means (c : FChain L) (y : Vec) (i : c.ι) : (d y).means c i = dot k y (m c i)
  win : ∀ p, Inner p → (d p).Windows U

variable {k R : ℝ} {d : Vec → Deg L ℝ} {m : (c : FChain L) → c.ι → Vec}
variable {p q : Vec}

theorem offset_refine (r : b.Refine c) (y : b.ι → Vec) :
    offset k d c (y ∘ r.parent) = offset k d b y := by
  let F (p : Vec) (A : L) := (d p).deg A - len A * (dot k p p / 2)
  have cell (a : FChain L) (p : Vec) (i : a.ι) :
      a.mass i * ((d p).means a i - dot k p p / 2) = F p (a.hi i) - F p (a.lo i) := by
    rw [mul_sub, ← smul_eq_mul, mass_smul_means]
    simp only [FChain.mass, F]
    ring
  simp only [offset, Function.comp_apply, cell]
  rw [← Finset.sum_fiberwise _ r.parent]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← r.telesc i (F (y i))]
  exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]

theorem Strong.quadratic (hs : Strong k U d R p)
    (h : Setup k U d m) (hp : Inner p) (hc : U c) :
    dot k p p * (R - Cone.quadratic k c (m c)) ≤ (d p).spreadEnergy c := by
  choose y hy eq using fun i => reference h.hk hp (m c i)
  have he : dot k p p * offset k d c y =
      dot k p p * Cone.quadratic k c (m c) - (d p).betweenV c / 2 := by
    simp only [offset, Cone.quadratic, betweenV, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.means, h.means, mul_left_comm, eq]
    ring
  rw [spreadEnergy, mul_sub]
  linarith only [he, hs c hc y hy]

theorem Strong.weak (hs : Strong k U d R p)
    (h : Setup k U d m) (hp : Inner p) : Weak k U d R p m := by
  have pos := hp.self_pos h.hk
  refine ⟨_, inv_pos.mpr pos, fun c hc => ?_⟩
  rw [← sub_le_iff_le_add', ← div_eq_inv_mul, le_div_iff₀' pos]
  exact hs.quadratic h hp hc

/-- Switching directions. -/
theorem Weak.cert (w : Weak k U d R q m)
    (h : Setup k U d m) (hq : Inner q) : Certificate k U d R := by
  intro p hp b hb y hy
  have pos := hp.self_pos h.hk
  obtain ⟨C,hC,hw⟩ := w
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c,r,hc,ha,hsmall⟩ := (h.win q hq).window_refine' hb
    (div_pos (div_pos hε pos) hC)
  let s i := dot k p p * (((d q).means c i - dot k q (y (r.parent i))) / dot k q p)
  have hs : r.Anti s := by
    intro i j he hij
    unfold s
    rw [he]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (sub_le_sub_right (ha he hij) _) (hq.dot_pos h.hk hp).le)
      pos.le
  have g := h.win p hp
  have fee := (g.good hb).obj_le_fin (g.finReg_scoreFlag (g.reg hc) hs)
  have agg : dot k p p * quadratic k c (m c) ≤
      dot k p p * offset k d b y + ((d p).grade b).obj (r.scoreFlag s) := by
    rw [← offset_refine r, g.obj_scoreFlag (g.reg hc) hs, offset, quadratic,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm, mul_left_comm (dot k p p) (c.mass i), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (c.mass_nonneg i)
    unfold s
    simp only [h.means]
    exact fit h.hk hp hq (hy (r.parent i)) _
  rw [lt_div_iff₀' hC, lt_div_iff₀' pos] at hsmall
  have gain := mul_le_mul_of_nonneg_left (hw c hc) pos.le
  rw [mul_add] at gain
  linarith only [gain, agg, fee, hsmall]

theorem Certificate.charge {d' : Vec → Deg L ℝ} {R' : ℝ}
    (w : Certificate k U d R) (h' : Setup k U d' m) (hp : Inner p)
    (h : (d p).Windows U)
    {x : F L} (hx : (d p).FinReg x)
    (hmove : ∀ y, d' y = (d y).charge x (dot k y p))
    (hR : R' = R + (d p).fd x + dot k p p * size x ^ 2 / 2) :
    Certificate k U d' R' := by
  suffices hs : Strong k U d' R' p from (hs.weak h' hp).cert h' hp
  intro c hc y hy
  have offset_eq : offset k d' c y = offset k d c y := by
    simp [offset, hmove, hy]
  rw [offset_eq, hR, hmove, charge_grade]
  have hn := (hp.self_pos h'.hk).le
  have pay := w p hp c hc y hy
  have fd := mul_le_mul_of_nonneg_left (h.le_fd_grade (h.reg hc) hx) hn
  have gain := (h.good hc).s_charge_lower (h.finReg_grade (h.reg hc) hx) hn
  rw [FChain.size_gradeF] at gain
  linarith only [pay, fd, gain]

private theorem ray_cell (hk : 0 ≤ k) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (z : Vec) :
    let a := dot k (ray t) z
    a^2 / 2 + (1-t) * (dot k z z / 2) ≤ a * dot k (ray 1) z - a^2 / 2 := by
  have hn := add_nonneg (mul_nonneg ht (sq_nonneg z.b)) (mul_nonneg hk (sq_nonneg z.z))
  simp only [dot_ray]
  unfold dot
  linarith only [mul_nonneg (sub_nonneg.mpr ht1) hn]

theorem Certificate.ray_bound (w : Certificate k U d R) (h : Setup k U d m)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (d (ray t)).s + (1-t) * R ≤ (d (ray 1)).s := by
  have g := h.win _ (inner_ray ht)
  have f := h.win _ (inner_ray zero_lt_one)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c,hc,ha,eq,small⟩ := g.window' (mul_pos ht hε)
  have fee : (d (ray t)).betweenV c / 2 + (1-t) * quadratic k c (m c) ≤
      (d (ray 1)).s := by
    refine le_trans ?_ (f.obj_le_fin (f.finReg_flag (f.reg hc) ha))
    rw [FChain.flag_eq_catF ha, f.obj_cat (FChain.canCatF_center ha),
      f.obj_center (f.reg hc), quadratic, betweenV, Finset.sum_div,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm (1-t), mul_div_assoc, ← mul_add, h.means, h.means]
    exact mul_le_mul_of_nonneg_left (ray_cell h.hk.1 ht.le ht1 _) (c.mass_nonneg i)
  have claim : R - quadratic k c (m c) ≤ ε := by
    have a := ((w _ (inner_ray ht)).quadratic h (inner_ray ht) hc).trans small.le
    rw [dot_ray_self] at a
    exact le_of_mul_le_mul_left
      (a.trans (mul_le_mul_of_nonneg_right (by linarith only [ht]) hε.le))
      (mul_pos zero_lt_two ht)
  rw [spreadEnergy, eq] at small
  linarith only [small, fee, mul_le_mul_of_nonneg_left claim (sub_nonneg.mpr ht1)]

end Cone

open Filter
open scoped Topology

theorem EFin.direction_gap {d e : Deg L ℝ} (h : d.EFin) (g : e.EFin)
    {r : ℝ} (hr : ∀ t : ℝ, 0 < t → d.s + t*r ≤ (d+t•e).s) :
    d.s + r + dist (d+e).opt d.opt ^ 2 / 2 ≤ (d+e).s := by
  obtain ⟨x,hx,f,s,hs,f'⟩ := (h.direction_iff g r).mp hr
  have conv := h.tendsto_opt (.of_forall fun i => h.adm (hx i).1) f
  have distconv : Tendsto (fun i => dist (d+e).opt (x i)) atTop
      (𝓝 (dist (d+e).opt d.opt)) := tendsto_const_nhds.dist conv
  refine (add_le_add_left (add_le_add_right hs _) _).trans ?_
  refine le_of_tendsto ((f.add f').add ((distconv.pow 2).div_const 2))
    (.of_forall fun i => ?_)
  have hd := h.adm (hx i).1
  have he := g.adm (hx i).2
  have fee := (h.add g).gap (hd.add he)
  rw [obj, fd_add hd he] at fee
  dsimp only [obj]
  linarith only [fee]

theorem Windows.direction_between {d e f : Deg L ℝ} (h : d.Windows U)
    (g : e.Windows U) (k : f.Windows U) (hc : U c)
    (hf : f.grade c = d.grade c + e.grade c) {r : ℝ}
    (hr : ∀ t : ℝ, 0 < t →
      (d.grade c).s + t*r ≤ (d.grade c + t • e.grade c).s) :
    (d.grade c).s + r + e.betweenV c / 2 ≤ (f.grade c).s := by
  have hd := h.good hc
  have he := g.good hc
  have gap := hd.direction_gap he.toEFin hr
  rw [← hf] at gap
  let a := e.means c
  have fee : e.betweenV c ≤ dist (f.grade c).opt (d.grade c).opt * size (c.center a) := by
    have ad := hd.adm (h.finReg_center (h.reg hc) a)
    have ae := he.adm (g.finReg_center (g.reg hc) a)
    refine Eq.trans_le ?_ (le_of_abs_le
      (abs_pair_sub_left (f.grade c).opt (d.grade c).opt (c.center a)))
    rw [k.pair_opt_center (k.reg hc) (k.good hc).small,
      h.pair_opt_center (h.reg hc) hd.small,
      hf, fd_add ad ae, add_sub_cancel_left]
    exact (g.fd_center_means_self (g.reg hc)).symm
  have sq : size (c.center a)^2 = e.betweenV c := e.size_center_means_sq _
  linarith only [fee, gap, sq, sq_nonneg
    (dist (f.grade c).opt (d.grade c).opt - size (c.center a))]

end OAI.NumberTheory.BSD.RADCOM.Deg
