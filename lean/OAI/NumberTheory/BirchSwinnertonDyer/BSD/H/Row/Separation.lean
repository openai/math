module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Good

/-!
# Separation at infinity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat Filter Topology Mat
open scoped Classical ENNReal

variable {J K : Type} [Field K] {A B C D : Shape J} {m : Hub J K}

open Plane
variable {e : Axis} {g l : Lot J} {d : ℝ}
variable {p q p' q' : Plane m A} {u v : Plane m B}

/-- First-order term of a function of separation d. -/
def First (f : ℝ → ℝ) (n v : ℝ) : Prop :=
  Tendsto (fun d => d * (f d - n)) atTop (𝓝 v)

namespace First
variable {f g : ℝ → ℝ} {n n' v w : ℝ}

theorem const (c : ℝ) : First (fun _ => c) c 0 := by simp [First]

theorem unique (h : First f n v) (k : First f n w) : v = w :=
  tendsto_nhds_unique h k

theorem tendsto (h : First f n v) :
    Tendsto (fun d => d * (f d - n)) atTop (𝓝 v) := h

theorem congr (h : First f n v) (e : ∀ d, 0 < d → f d = g d) :
    First g n v :=
  h.tendsto.congr' ((eventually_gt_atTop _).mono fun _ hd => by rw [e _ hd])

theorem lim (h : First f n v) : Tendsto f atTop (𝓝 n) := by
  have hf := (h.tendsto.div_atTop tendsto_id).add_const n
  rw [zero_add] at hf
  refine hf.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun d hd => ?_)
  rw [id_eq,mul_div_cancel_left₀ _ hd.ne',sub_add_cancel]

theorem add (h : First f n v) (k : First g n' w) :
    First (fun d => f d + g d) (n+n') (v+w) :=
  (h.tendsto.add k.tendsto).congr (fun _ => by ring)


theorem sub (h : First f n v) (k : First g n' w) :
    First (fun d => f d - g d) (n-n') (v-w) :=
  (h.tendsto.sub k.tendsto).congr (fun _ => by ring)

theorem mul (h : First f n v) (k : First g n' w) :
    First (fun d => f d * g d) (n*n') (v*n' + n*w) :=
  ((h.tendsto.mul k.lim).add (k.tendsto.const_mul n)).congr (fun _ => by ring)

theorem le (h : First f n v) (k : First g n w) (hfg : ∀ d, 0 < d → f d ≤ g d) :
    v ≤ w :=
  le_of_tendsto_of_tendsto h.tendsto k.tendsto ((eventually_gt_atTop 0).mono
    fun d hd => mul_le_mul_of_nonneg_left (by gcongr; exact hfg _ hd) hd.le)


theorem exp (v : ℝ) : First (fun d => Real.exp (v/d)) 1 v := by
  have h : Tendsto (fun d => v * Real.exp (v/d)) atTop (𝓝 v) := by
    simpa using ((tendsto_const_nhds (x:=v)).div_atTop tendsto_id).rexp.const_mul v
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have h := Real.add_one_le_exp (v/d)
    field_simp at h; linarith
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have h := Real.add_one_le_exp (-(v/d))
    rw [Real.exp_neg] at h
    field_simp at h; linarith

theorem mul_exp (h : First f n w) (v : ℝ) :
    First (fun d => Real.exp (v/d) * f d) n (w + v*n) := by
  rw [add_comm]; simpa using (exp v).mul h

end First


/-- Error coefficient. -/
def slope (e : Axis) (g : Lot J) (p q : Plane m A) (d : ℝ) :=
  d * (Q e g d p q - g.size m A)

/-- Contraction value at infinity. -/
def At (e : Axis) (g : Lot J) (p q : Plane m A) (z : ℝ) :=
  First (fun d => Q e g d p q) (g.size m A) z

namespace At
variable {x y : ℝ}

theorem slope_lim (h : At e g p q x) :
    Tendsto (slope e g p q) atTop (𝓝 x) := h

theorem first (h : At e g p q x) :
    First (fun d => Q e g d p q) (g.size m A) x := h

theorem unique (h : At e g p q x) (k : At e g p q y) : x = y :=
  h.first.unique k.first

theorem bound (h : At e g p q x) (hp : Good e g p) (hq : Good (rev e) g q)
    (hd : 0 < d) :
    x ≤ slope e g p q d :=
  le_of_tendsto h.slope_lim ((eventually_ge_atTop d).mono fun _ ht => Q_move hd ht hp hq)

theorem shift (h : At e g p q x) (c) :
    At e g (shift c p) q (x + c * g.size m A) :=
  (h.first.mul_exp c).congr fun _ hd => (Q_shift hd ..).symm

end At

/-- Full charge at the origin comparison. -/
structure Full (e : Axis) (g : Lot J) (p : Plane m A) : Prop where
  good : Good e g p
  limit : ∃ x, At e g p (base m A) x


def V (e : Axis) (g : Lot J) (p : Plane m A) :=
  limUnder atTop (slope e g p (base m A))

theorem At.value {x} (h : At e g p (base m A) x) : V e g p = x :=
  h.slope_lim.limUnder_eq

theorem Full.fits (hp : Full e g p) : g.Fits A := hp.good.fits

theorem Full.origin_limit (hp : Full e g p) : At e g p (base m A) (V e g p) := by
  obtain ⟨x,h⟩ := hp.limit
  rwa [h.value]

private theorem first_of_anti {f : ℝ → ℝ} {n : ℝ} (c : ℝ)
    (hanti : AntitoneOn (fun d => d * (f d - n)) (Set.Ioi 0))
    (h : ∀ d ≥ 1, c ≤ d * (f d - n)) : ∃ x, First f n x := by
  let g d := d * (f d - n)
  have hb : BddBelow (g '' Set.Ici 1) := ⟨c,by rintro _ ⟨_,hd,rfl⟩; exact h _ hd⟩
  refine ⟨sInf (g '' Set.Ici 1), tendsto_order.mpr ⟨fun b hb' =>
    (eventually_ge_atTop 1).mono fun _ hd => hb'.trans_le (csInf_le hb ⟨_,hd,rfl⟩), ?_⟩⟩
  intro b hb'
  obtain ⟨_,⟨d,hd,rfl⟩,hdb⟩ := exists_lt_of_csInf_lt (Set.nonempty_Ici.image g) hb'
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  filter_upwards [eventually_ge_atTop d] with t ht
  exact (hanti hd0 (hd0.trans_le ht) ht).trans_lt hdb


theorem Full.mk_bound (hp : Good e g p) (c : ℝ)
    (h : ∀ d ≥ 1, c ≤ slope e g p (base m A) d) : Full e g p :=
  ⟨hp,first_of_anti c
    (fun _ hd _ _ h => Q_move hd h hp (.origin hp.fits)) h⟩

theorem slope_mid (hp : Good e g p) (hq : Good (rev e) g q) (hd : 0 < d) :
    slope e g p q d ≤
      slope e g p (base m A) (d/2) + slope (rev e) g q (base m A) (d/2) := by
  have h := Q_mid hd hp hq
  unfold slope; nlinarith

theorem Opp.at_opp (h : Opp e g p q) : At e g p q 0 :=
  (First.const (g.size m A)).congr fun _ hd => (h.equal hd).symm

theorem Opp.full (h : Opp e g p q) : Full e g p := by
  refine .mk_bound h.left (-(slope (rev e) g q (base m A) 1)) ?_
  intro d hd
  have hd' := mul_pos (by norm_num : (0:ℝ) < 2) (zero_lt_one.trans_le hd)
  have ht := (h.at_opp.bound h.left h.right hd').trans (slope_mid h.left h.right hd')
  rw [mul_div_cancel_left₀ d (by norm_num : (2:ℝ) ≠ 0)] at ht
  have hm : slope (rev e) g q (base m A) d ≤ slope (rev e) g q (base m A) 1 :=
    Q_move one_pos hd h.right (.origin h.fits)
  linarith

theorem Aligned.full (h : Aligned e g p) : Full e g p :=
  h.elim fun _ h => h.full


section separation

variable (hp : Full e g p) (hq : Full (rev e) g q)
include hp hq

-- Add cheap base branches on both sides.
private theorem lower_aux (hd : 0 < d) (c : ℝ) :
    V e g p + V (rev e) g q ≤ slope e g
      (p ⊔ shift c (base m A)) (q ⊔ shift c (base m A)) d := by
  let n : ℝ := g.size m A
  let a := shift c (base m A)
  have hl : First (fun t => Q e g t p a) n (V e g p + c*n) :=
    (hp.origin_limit.first.mul_exp c).congr (fun _ ht => (Q_shift' ht ..).symm)
  have hr : First (fun t => Q e g t a q) n (V (rev e) g q + c*n) := by
    refine (hq.origin_limit.first.mul_exp c).congr ?_
    intro t ht; rw [Q_rev ht, Q_shift ht]
  have hoo : First (fun t => Q e g t a a) n (0 + c*n + c*n) := by
    refine (((Opp.origin (m:=m) (e:=e) hp.fits).at_opp.shift c).first.mul_exp c).congr ?_
    exact fun _ ht => (Q_shift' ht ..).symm
  have hs := (hl.add hr).sub hoo
  rw [add_sub_cancel_right, show V e g p + c*n + (V (rev e) g q + c*n) -
    (0+c*n+c*n) = V e g p + V (rev e) g q by ring] at hs
  refine le_of_tendsto hs.tendsto ?_
  filter_upwards [eventually_ge_atTop d] with t ht
  have hal := (Good.origin (m:=m) (e:=e) hp.fits).shift c
  have har := (Good.origin (m:=m) (e:=rev e) hp.fits).shift c

  refine le_trans ?_ (Q_move hd ht (hp.good.sup hal) (hq.good.sup har))
  apply mul_le_mul_of_nonneg_left _ (hd.le.trans ht)
  apply sub_le_sub_right
  rw [sub_le_iff_le_add, add_comm (Q e g t p a)]
  exact Q_cross (hd.trans_le ht) hp.good hal hq.good har

private theorem lower (hd : 0 < d) :
    V e g p + V (rev e) g q ≤ slope e g p q d := by
  let x := Q e g d p q
  let y := Q e g d p (base m A)
  let z := Q e g d (base m A) q
  let n : ℝ := g.size m A
  have h0 : Tendsto (fun c => Real.exp (c/d)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const hd)
  have h := (((h0.mul_const y).const_add x).add
    (h0.mul ((h0.mul_const n).const_add z))).sub_const n |>.const_mul d
  rw [zero_mul,zero_mul,add_zero,add_zero] at h
  refine ge_of_tendsto h (.of_forall fun c => (lower_aux hp hq hd c).trans ?_)
  have hal := (Good.origin (m:=m) (e:=e) hp.fits).shift c
  have har := (Good.origin (m:=m) (e:=rev e) hp.fits).shift c
  apply mul_le_mul_of_nonneg_left _ hd.le
  apply sub_le_sub_right
  refine (Q_sup hd hp.good hal (hq.good.sup har)).trans (add_le_add ?_ ?_)
  · exact (Q_sup' hd hp.good hq.good har).trans_eq (by rw [Q_shift' hd])
  · rw [Q_shift hd]
    gcongr
    exact (Q_sup' hd (.origin hp.fits) hq.good har).trans_eq (by rw [Q_shift' hd,Q_mass hd hp.fits])


theorem separation : At e g p q (V e g p + V (rev e) g q) := by
  have h := (hp.origin_limit.slope_lim.add hq.origin_limit.slope_lim).comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    ((eventually_gt_atTop 0).mono fun _ hd => lower hp hq hd)
    ((eventually_gt_atTop 0).mono fun _ hd => slope_mid hp.good hq.good hd)

end separation

theorem Opp.opposite (h : Opp e g p q) : V e g p + V (rev e) g q = 0 :=
  (separation h.full h.flip.full).unique h.at_opp

theorem V_base (h : g.Fits A) : V e g (base m A) = 0 :=
  (Opp.origin h).at_opp.value

namespace Full

theorem origin (h : g.Fits A) : Full e g (base m A) := (Opp.origin h).full

theorem bound (hp : Full e g p) (hd : 0 < d) :
    V e g p ≤ slope e g p (base m A) d :=
  hp.origin_limit.bound hp.good (.origin hp.fits) hd

theorem le (hp : Full e g p) (hq : Full e g q) (h : p ≤ q) :
    V e g p ≤ V e g q :=
  hp.origin_limit.first.le hq.origin_limit.first (fun _ hd =>
    Q_mono hd hq.good (.origin hq.fits) h le_rfl)

theorem mono (hp : Full e g p) (hq : Good e g q) (h : p ≤ q) : Full e g q := by
  refine mk_bound hq (V e g p) ?_
  intro d hd
  have hd0 := zero_lt_one.trans_le hd

  exact (hp.bound hd0).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Q_mono hd0 hq (.origin hq.fits) h le_rfl) _) hd0.le)

theorem sup (hp : Full e g p) (hq : Good e g q) : Full e g (p ⊔ q) :=
  hp.mono (hp.good.sup hq) le_sup_left

theorem V_shift (hp : Full e g p) (c) :
    V e g (shift c p) = V e g p + c * g.size m A :=
  (hp.origin_limit.shift c).value

theorem shift (hp : Full e g p) (c) : Full e g (shift c p) :=
  ⟨hp.good.shift _,_,hp.origin_limit.shift c⟩

theorem at_basis (hp : Full e g p)
    {a : Mat B A K} {b} (ha : m.Basis a b) :
    At e g (act a p) (base m B)
      (V e g p + V (rev e) g (act a.tr (base m B))) := by
  have h := separation hp ((Opp.origin (ha.fits hp.fits)).basis ha.tr).full
  unfold At; rw [ha.size]
  exact h.first.congr fun _ hd => (Q_act hd ..).symm

theorem basis (hp : Full e g p) {a : Mat B A K} {b} (ha : m.Basis a b) :
    Full e g (act a p) :=
  ⟨hp.good.basis ha,_,hp.at_basis ha⟩


theorem V_frame (hp : Full e g p) {a : Mat B A K} {b} (ha : m.Frame a b) :
    V e g (act a p) = V e g p := by
  rw [(hp.at_basis ha.basis).value,ha.tr.act_base,V_base hp.fits,add_zero]

theorem V_invol (hp : Full e g p) {a : Mat A A K} (ha : m.Basis a a) :
    V e g (act a p) = V e g p := by
  have h := ((hp.basis ha).at_basis ha).value
  rw [ha.act_ab] at h; linarith [(hp.at_basis ha).value]

theorem at_ten (hp : Full e g p) (hu : Full e l u) :
    At e (g*l) (p.ten u) (base m (A*B))
      (V e g p * l.size m B + g.size m A * V e l u) := by
  unfold At; rw [Lot.size_mul hp.fits hu.fits,← ten_base]
  exact (hp.origin_limit.first.mul hu.origin_limit.first).congr fun _ hd =>
    (Q_ten hd hp.good (.origin hp.fits) hu.good (.origin hu.fits)).symm

theorem V_ten (hp : Full e g p) (hu : Full e l u) :
    V e (g*l) (p.ten u) = V e g p * l.size m B + g.size m A * V e l u :=
  (hp.at_ten hu).value

theorem ten (hp : Full e g p) (hu : Full e l u) :
    Full e (g*l) (p.ten u) := ⟨hp.good.ten hu.good,_,hp.at_ten hu⟩


theorem at_sum (hp : Full e g p) (hu : Full e g u) :
    At e g (p.sum u) (base m (A+B)) (V e g p + V e g u) := by
  unfold At; rw [Lot.size_add hp.fits hu.fits,← sum_base]
  exact (hp.origin_limit.first.add hu.origin_limit.first).congr fun _ hd =>
    (Q_sum hd hp.good (.origin hp.fits) hu.good (.origin hu.fits)).symm

theorem V_sum (hp : Full e g p) (hu : Full e g u) :
    V e g (p.sum u) = V e g p + V e g u :=
  (hp.at_sum hu).value

theorem sum (hp : Full e g p) (hu : Full e g u) : Full e g (p.sum u) :=
  ⟨hp.good.sum hu.good,_,hp.at_sum hu⟩

theorem summands (hp : Good e g p) (hu : Good e g u) (h : Full e g (p.sum u)) :
    Full e g p ∧ Full e g u := by
  let a := slope e g p (base m A)
  let b := slope e g u (base m B)
  let x := V e g (p.sum u)
  have he d (hd : 0 < d) : x ≤ a d + b d := by
    refine (h.bound hd).trans_eq ?_
    unfold a b slope
    rw [← sum_base, Q_sum hd hp (.origin hp.fits) hu (.origin hu.fits),
      Lot.size_add hp.fits hu.fits]
    ring
  refine ⟨mk_bound hp (x - b 1) ?_,mk_bound hu (x - a 1) ?_⟩
  · intro d hd
    have hm : b d ≤ b 1 := Q_move one_pos hd hu (.origin hu.fits)
    show _ ≤ a d
    linarith [he d (zero_lt_one.trans_le hd)]

  · intro d hd
    have hm : a d ≤ a 1 := Q_move one_pos hd hp (.origin hp.fits)
    show _ ≤ b d
    linarith [he d (zero_lt_one.trans_le hd)]

variable {z : Plane m (A+B)}

theorem projections (h : Full e g z) :
    Full e g (act (fst A B K) z) ∧ Full e g (act (snd A B K) z) := by
  have hx := h.good.act h.fits.left (m.limited_fst A B)
  have hy := h.good.act h.fits.right (m.limited_snd A B)
  exact summands hx hy (h.mono (hx.sum hy) ((le_sum ..).mpr ⟨le_rfl,le_rfl⟩))

theorem fst (h : Full e g z) : Full e g (act (fst A B K) z) :=
  h.projections.1

theorem snd (h : Full e g z) : Full e g (act (snd A B K) z) :=
  h.projections.2


end Full

theorem origin_le_act {a : Mat B A K} {b : Mat A B K} (hb : m.OK b) (h : a ◆ b = 1) :
    base m B ≤ act a (base m A) := by
  simpa [h] using act_mono a ((act_base_le b).mpr hb)

/-- Triangular valuation inequality. Effective when i,r are split block maps. -/
theorem V_triangle {z : Plane m C}
    (hz : Full e g z) (hp : Full e g p)
    {i : Mat C A K} {r : Mat B C K}
    (hi : base m A ≤ act i.tr (base m C)) (hr : m.OK r) (zero : r ◆ i = 0)
    (h : act i p ≤ z)
    (hy : Full e g (act r z))
    (mass : g.size m C = g.size m A + g.size m B) :
    V e g p + V e g (act r z) ≤ V e g z := by
  have hx := hp.origin_limit.first.add hy.origin_limit.first
  rw [←mass] at hx
  refine hx.le hz.origin_limit.first ?_
  intro d hd
  have hb : Good (rev e) g (base m C) := .origin hz.fits
  have ht := Q_triangle hd hz.good hb h ((act_base_le _).mpr hr.tr) (by rw [← tr_mm,zero,tr_zero])
  rw [tr_tr] at ht
  have hfin : rate e g.val d p (act i.tr (base m C)) ≠ ∞ := by
    rw [← rate_act hd]
    exact (hz.good.of_le h).finite hb hd
  exact le_trans (add_le_add (ENNReal.toReal_mono hfin (rate_mono hd le_rfl hi)) le_rfl) ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
