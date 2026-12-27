module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Limited

/-!
# Finite rates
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

/-- Finiteness relative to the origin. -/
structure Good (e : Axis) (g : Lot J) (p : Plane m A) : Prop where
  fits : g.Fits A
  fin : ∀ {d}, 0 < d → rate e g.val d p (base m A) ≠ ∞

namespace Good

theorem opp_opp (hp : Good e g p) : Good (rev (rev e)) g p := by simpa

theorem fin' (hq : Good (rev e) g q) (hd : 0 < d) :
    rate e g.val d (base m A) q ≠ ∞ := by
  rw [← rate_rev hd]; exact hq.fin hd

theorem finite (hp : Good e g p) (hq : Good (rev e) g q) (hd : 0 < d) :
    rate e g.val d p q ≠ ∞ := by
  have h := rate_sq hd (hp.fin (half_pos hd)) (hq.fin' (half_pos hd))
  have := ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (hp.fin (half_pos hd)) (hq.fin' (half_pos hd))) h
  intro he; exact this (by simp [he,sq])

theorem of_le (hp : Good e g p) (h : p' ≤ p) : Good e g p' :=
  ⟨hp.fits,fun hd => ne_top_of_le_ne_top (hp.fin hd) (rate_mono hd h le_rfl)⟩


theorem origin (h : g.Fits A) : Good e g (base m A) :=
  ⟨h,fun hd => by rw [rate_mass hd h]; exact ENNReal.ofReal_ne_top⟩

theorem bot (h : g.Fits A) : Good e g (⊥ : Plane m A) :=
  (origin h).of_le bot_le

theorem shift (hp : Good e g p) (c) : Good e g (shift c p) :=
  ⟨hp.fits,fun hd => by rw [rate_shift hd]; exact ENNReal.mul_ne_top (fire_ne_top _ _) (hp.fin hd)⟩

theorem sup (hp : Good e g p) (hp' : Good e g p') : Good e g (p ⊔ p') :=
  ⟨hp.fits,fun hd => ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hp.fin hd,hp'.fin hd⟩)
    (rate_sup hd ..)⟩

theorem act (hp : Good e g p) (hb : g.Fits B)
    {a : Mat B A K} (ha : m.Limited a) : Good e g (act a p) := by
  obtain ⟨c,h⟩ := ha.tr
  exact ⟨hb,fun hd => by
    rw [rate_act hd]; exact hp.finite (((origin hp.fits).shift c).of_le h) hd⟩

theorem basis (hp : Good e g p) {a : Mat B A K} {b} (ha : m.Basis a b) :
    Good e g (Plane.act a p) := hp.act (ha.fits hp.fits) ha.ha

theorem sum (hp : Good e g p) (hu : Good e g u) : Good e g (p.sum u) := by
  have hf := hp.fits.add hu.fits
  exact (hp.act hf (m.limited_inl ..)).sup (hu.act hf (m.limited_inr ..))


theorem ten (hp : Good e g p) (hu : Good e l u) :
    Good e (g*l) (p.ten u) := by
  constructor
  · exact hp.fits.mul hu.fits
  · intro d hd
    change rate e (g.val*l.val) _ _ _ ≠ ∞
    rw [← ten_base,rate_ten hd g.property l.property (hp.fin hd) (hu.fin hd)]
    exact ENNReal.mul_ne_top (hp.fin hd) (hu.fin hd)

end Good

/-- Real rate. -/
def Q (e : Axis) (g : Lot J) (d : ℝ) (p q : Plane m A) : ℝ :=
  (rate e g.val d p q).toReal

theorem Q_nonneg : 0 ≤ Q e g d p q := ENNReal.toReal_nonneg

section
variable (hd : 0 < d)
include hd

theorem Q_rev (p q : Plane m A) :
    Q (rev e) g d q p = Q e g d p q := by rw [Q,rate_rev hd]; rfl

theorem Q_act (p : Plane m A) (q : Plane m B) (a : Mat B A K) :
    Q e g d (act a p) q = Q e g d p (act a.tr q) := by rw [Q,rate_act hd]; rfl

theorem Q_act' (p : Plane m A) (q : Plane m B) (a : Mat A B K) :
    Q e g d p (act a q) = Q e g d (act a.tr p) q := by rw [Q,rate_act' hd]; rfl

theorem Q_shift (c) (p q : Plane m A) :
    Q e g d (shift c p) q = Real.exp (c/d) * Q e g d p q := by
  rw [Q,rate_shift hd,ENNReal.toReal_mul,fire_coe,ENNReal.toReal_ofReal (by positivity)]
  rfl


theorem Q_shift' (c) (p q : Plane m A) :
    Q e g d p (shift c q) = Real.exp (c/d) * Q e g d p q := by
  rw [← Q_rev hd,Q_shift hd,Q_rev hd]

theorem Q_mass (h : g.Fits A) : Q e g d (base m A) (base m A) = g.size m A := by
  rw [Q,rate_mass hd h,ENNReal.toReal_ofReal h.nonneg]

theorem ofReal_Q (hp : Good e g p) (hq : Good (rev e) g q) :
    ENNReal.ofReal (Q e g d p q) = rate e g.val d p q :=
  ENNReal.ofReal_toReal (hp.finite hq hd)

theorem Q_mono (hp : Good e g p') (hq : Good (rev e) g q')
    (h : p ≤ p') (k : q ≤ q') : Q e g d p q ≤ Q e g d p' q' :=
  ENNReal.toReal_mono (hp.finite hq hd) (rate_mono hd h k)

theorem Q_sum (hp : Good e g p) (hq : Good (rev e) g q)
    (hu : Good e g u) (hv : Good (rev e) g v) :
    Q e g d (p.sum u) (q.sum v) = Q e g d p q + Q e g d u v := by
  rw [Q,rate_sum hd]
  exact ENNReal.toReal_add (hp.finite hq hd) (hu.finite hv hd)

theorem Q_ten (hp : Good e g p) (hq : Good (rev e) g q)
    (hu : Good e l u) (hv : Good (rev e) l v) :
    Q e (g*l) d (p.ten u) (q.ten v) = Q e g d p q * Q e l d u v := by
  unfold Q
  rw [← ENNReal.toReal_mul,← rate_ten hd g.property l.property (hp.finite hq hd) (hu.finite hv hd)]
  rfl


theorem Q_sup (hp : Good e g p) (hp' : Good e g p') (hq : Good (rev e) g q) :
    Q e g d (p ⊔ p') q ≤ Q e g d p q + Q e g d p' q := by
  unfold Q
  rw [← ENNReal.toReal_add (hp.finite hq hd) (hp'.finite hq hd)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hp.finite hq hd,hp'.finite hq hd⟩)
    (rate_sup hd ..)

theorem Q_sup' (hp : Good e g p) (hq : Good (rev e) g q) (hq' : Good (rev e) g q') :
    Q e g d p (q ⊔ q') ≤ Q e g d p q + Q e g d p q' := by
  simpa only [Q_rev hd] using Q_sup hd hq hq' hp.opp_opp

theorem Q_triangle {i : Mat A B K} {j : Mat A C K} {v : Plane m C}
    (hp : Good e g p) (hq : Good (rev e) g q)
    (h : act i u ≤ p) (k : act j v ≤ q) (z : i.tr ◆ j = 0) :
    Q e g d u (act i.tr q) + Q e g d (act j.tr p) v ≤ Q e g d p q := by
  have ht := rate_triangle (n:=g.val) (e:=e) hd h k z
  obtain ⟨hl,hr⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top (hp.finite hq hd) ht)
  unfold Q
  rw [← ENNReal.toReal_add hl hr]; exact ENNReal.toReal_mono (hp.finite hq hd) ht


theorem Q_cross (hp : Good e g p) (hp' : Good e g p')
    (hq : Good (rev e) g q) (hq' : Good (rev e) g q') :
    Q e g d p' q + Q e g d p q' ≤ Q e g d (p ⊔ p') (q ⊔ q') + Q e g d p' q' := by
  have h := (hp.sup hp').finite (hq.sup hq') hd
  unfold Q
  rw [← ENNReal.toReal_add (hp'.finite hq hd) (hp.finite hq' hd),
    ← ENNReal.toReal_add h (hp'.finite hq' hd)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h,hp'.finite hq' hd⟩) (rate_cross hd ..)

theorem Q_mid (hp : Good e g p) (hq : Good (rev e) g q) :
    Q e g d p q ≤
      (Q e g (d/2) p (base m A) + Q (rev e) g (d/2) q (base m A))/2 := by
  have h := half_pos hd
  rw [Q_rev h]
  set x := Q e g (d/2) p (base m A)
  set y := Q e g (d/2) (base m A) q
  have h1 : Q e g d p q ^2 ≤ x*y := by
    unfold x y Q
    rw [← ENNReal.toReal_mul,← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (hp.fin h) (hq.fin' h))
      (rate_sq hd (hp.fin h) (hq.fin' h))
  exact le_of_sq_le_sq (h1.trans (by nlinarith [sq_nonneg (x-y)]))
    (div_nonneg (add_nonneg Q_nonneg Q_nonneg) (by norm_num))

end


/-- Per-row normalization. -/
def R (e : Axis) (d : ℝ) (p q : Plane m A) :=
  (rate e A.card d p q).toReal

theorem R_nonneg : 0 ≤ R e d p q := ENNReal.toReal_nonneg

theorem Q_size (hd : 0 < d) (h : g.Fits A) (ha : 0 < g.size m A) (p q : Plane m A) :
    Q e g d p q = g.size m A * R e d p q := by
  rw [Q, rate_size hd h ha, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, R]

theorem Good.finite_row (hp : Good e g p) (hq : Good (rev e) g q)
    (hd : 0 < d) (ha : 0 < g.size m A) :
    rate e A.card d p q ≠ ∞ := by
  intro he; apply hp.finite hq hd
  rw [rate_size hd hp.fits ha,he, ENNReal.mul_top (by positivity)]

theorem Q_interp {s t} (hs : 0 < s) (hst : s ≤ t)
    (hp : Good e g p) (hq : Good (rev e) g q) :
    Q e g t p q ≤ Q e g s p q ^(s/t) * g.size m A ^(1-s/t) := by
  rcases hst.eq_or_lt with rfl|h
  · simp [hs.ne']
  have ht := hs.trans h
  have k := hp.finite hq hs
  have mov := rate_move hs h hp.fits k
  have hn : 0 ≤ 1-s/t := sub_nonneg.mpr ((div_le_one ht).mpr hst)
  have mov' := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) k)
    (ENNReal.rpow_ne_top_of_nonneg hn ENNReal.ofReal_ne_top)) mov
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hp.fits.nonneg] at mov'
  exact mov'

theorem Q_null (hd : 0 < d) (hp : Good e g p) (hq : Good (rev e) g q)
    (hz : g.size m A = 0) : Q e g d p q = 0 := by
  have h := Q_interp (half_pos hd) (half_le_self hd.le) hp hq
  rw [hz, show 1 - d/2/d = 1/2 by field_simp; ring, Real.zero_rpow (by norm_num), mul_zero] at h
  exact h.antisymm Q_nonneg

theorem R_move {s t} (hs : 0 < s) (hst : s ≤ t)
    (hp : Good e g p) (hq : Good (rev e) g q) (ha : 0 < g.size m A) :
    R e t p q ≤ R e s p q ^(s/t) := by
  have k := Q_interp hs hst hp hq
  rw [Q_size (hs.trans_le hst) hp.fits ha, Q_size hs hp.fits ha,
    Real.mul_rpow ha.le R_nonneg, mul_right_comm, ← Real.rpow_add ha,
    add_sub_cancel, Real.rpow_one] at k
  exact le_of_mul_le_mul_left k ha


/-- Anti-slope inequality. -/
theorem Q_move {s t} (hs : 0 < s) (hst : s ≤ t)
    (hp : Good e g p) (hq : Good (rev e) g q) :
    t * (Q e g t p q - g.size m A) ≤ s * (Q e g s p q - g.size m A) := by
  have ht := hs.trans_le hst
  have hn : 0 ≤ 1-s/t := sub_nonneg.mpr ((div_le_one ht).mpr hst)
  have h := (Q_interp hs hst hp hq).trans
    (Real.geom_mean_le_arith_mean2_weighted (by positivity) hn Q_nonneg hp.fits.nonneg (by ring))
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_right h (g.size m A)) ht.le).trans_eq ?_
  field_simp; ring

/-- Opposition at every scale. -/
structure Opp (e : Axis) (g : Lot J) (p q : Plane m A) : Prop where
  left : Good e g p
  right : Good (rev e) g q
  equal : ∀ {d}, 0 < d → Q e g d p q = g.size m A

namespace Opp

theorem fits (h : Opp e g p q) : g.Fits A := h.left.fits

theorem origin (h : g.Fits A) : Opp e g (base m A) (base m A) :=
  ⟨.origin h,.origin h,fun hd => Q_mass hd h⟩


theorem flip (h : Opp e g p q) : Opp (rev e) g q p :=
  ⟨h.right,h.left.opp_opp,fun hd => (Q_rev hd ..).trans (h.equal hd)⟩

theorem one (h : Opp e g p q) (ha : 0 < g.size m A) (hd : 0 < d) :
    R e d p q = 1 := by
  apply mul_left_cancel₀ (a:= (g.size m A : ℝ)) (by positivity)
  rw [← Q_size hd h.fits ha,h.equal hd,mul_one]

theorem shift (h : Opp e g p q) (v) :
    Opp e g (shift v p) (shift (-v) q) := by
  refine ⟨h.left.shift _,h.right.shift _,?_⟩
  intro d hd
  rw [Q_shift hd,Q_shift' hd,h.equal hd, ← mul_assoc, ← Real.exp_add]
  simp [neg_div]

theorem basis (h : Opp e g p q) {a : Mat B A K} {b} (ha : m.Basis a b) :
    Opp e g (act a p) (act b.tr q) := by
  refine ⟨h.left.basis ha,h.right.basis ha.symm.tr,?_⟩
  intro d hd
  rw [Q_act hd,ha.tr.act_ab,h.equal hd,ha.size]

theorem sum (h : Opp e g p q) (k : Opp e g u v) : Opp e g (p.sum u) (q.sum v) := by
  refine ⟨h.left.sum k.left,h.right.sum k.right,?_⟩
  intro d hd
  rw [Q_sum hd h.left h.right k.left k.right,h.equal hd,k.equal hd,Lot.size_add h.fits k.fits]


theorem ten (h : Opp e g p q) (k : Opp e l u v) : Opp e (g*l) (p.ten u) (q.ten v) := by
  refine ⟨h.left.ten k.left,h.right.ten k.right,?_⟩
  intro d hd
  rw [Q_ten hd h.left h.right k.left k.right,h.equal hd,k.equal hd,Lot.size_mul h.fits k.fits]

end Opp

def Aligned (e : Axis) (g : Lot J) (p : Plane m A) := ∃ q, Opp e g p q

theorem Opp.aligned (h : Opp e g p q) : Aligned e g p := ⟨_,h⟩

namespace Aligned

theorem good (h : Aligned e g p) : Good e g p :=
  h.elim (fun _ h => h.left)

theorem fits (h : Aligned e g p) : g.Fits A := h.good.fits

theorem origin (h : g.Fits A) : Aligned e g (base m A) := (Opp.origin h).aligned

theorem shift (h : Aligned e g p) (c) : Aligned e g (shift c p) :=
  h.elim (fun _ h => (h.shift c).aligned)

theorem basis (h : Aligned e g p) {a : Mat B A K} {b} (ha : m.Basis a b) :
    Aligned e g (act a p) := h.elim (fun _ h => (h.basis ha).aligned)

theorem sum (h : Aligned e g p) (k : Aligned e g u) : Aligned e g (p.sum u) := by
  obtain ⟨_,h⟩ := h; obtain ⟨_,k⟩ := k; exact (h.sum k).aligned

theorem ten (h : Aligned e g p) (k : Aligned e l u) : Aligned e (g*l) (p.ten u) := by
  obtain ⟨_,h⟩ := h; obtain ⟨_,k⟩ := k; exact (h.ten k).aligned

end Aligned
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
