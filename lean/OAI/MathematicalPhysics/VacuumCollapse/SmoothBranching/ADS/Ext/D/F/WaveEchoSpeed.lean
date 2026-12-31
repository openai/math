module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Gateway.WaveEchoMixed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Speed test

Momentum pairing with the null direction of a short echo. For D waves this
sees the opposite meridian; gliders audited via apex; E moves near-parallel
but has nonvanishing axial tilt. We need the small mismatch in this last case
to know there is no cancellation with the glider contribution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J Geo Geo.Meridian Filter

namespace Chance

/-- Checked forward null velocity of a short ride. -/
structure VectorTest (c : Chance) (z : Place) (v : KV 4) : Prop where
  price : Price 0 v
  time : 0.9 ≤ v 0
  y : v 3 = 1
  axial : (c.gp z *ᵥ v) 1 = 0
  null : v ⬝ᵥ (c.gp z *ᵥ v) = 0
  tangent : Price c.db (v 2)

namespace VectorTest

variable {c : Chance} {z : Place} {v} (h : c.VectorTest z v) (p : c.Pillar z)
include h p

private theorem lock (d) (t : K) (te : t = -(c.gp z *ᵥ v) 0)
    (speed : 0 ≤ t * c.fwd z d 3) :
    Price c.db (v - t • c.fwd z d) := by
  let x := -(c.gp z *ᵥ v)
  let y := t • c.head z d
  have X : (c.gp z)⁻¹ *ᵥ x = -v := by
    dsimp only [x]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (p.frame d).g_det), Matrix.one_mulVec]
  have Y : (c.gp z)⁻¹ *ᵥ y = -(t • c.fwd z d) := by
    dsimp only [y, head]; rw [Matrix.mulVec_smul, (p.dir d).dual, smul_neg]
  have e : Price c.db (y - x) := by
    refine Radar.catch_up (by xpay c.y.pos []) p.sharp_symm Y X p.cost_inv
      (Radar.inverse_radial (p.frame d)) h.price.neg ?_ ?_ ?_ ?_ h.tangent.neg ?_
    · refine Low.of_abs_le ExactPrice.one.low ?_
      rw [abs_one, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.neg_apply, h.y, smul_eq_mul]
      exact le_trans (by linarith only [speed]) (neg_le_abs _)
    · dsimp only [y, x, head]
      rw [Pi.sub_apply, Pi.smul_apply, (p.dir d).leading, Pi.neg_apply, smul_eq_mul,
        mul_one, te, sub_self]
      exact .zero
    · dsimp only [y, x, head]
      rw [Pi.sub_apply, Pi.smul_apply, (p.dir d).axial, Pi.neg_apply, h.axial,
        zero_mul, smul_zero, neg_zero, sub_self]
      exact .zero
    · rw [Pi.neg_apply, Pi.smul_apply, fwd, (p.dir d).tangent, smul_zero, neg_zero]
      exact .zero
    · dsimp only [y, x, head, fwd]
      rw [dotProduct_neg, smul_dotProduct, dotProduct_smul, (p.dir d).null,
        smul_zero, smul_zero, neg_zero, neg_dotProduct, dotProduct_neg,
        dotProduct_comm, h.null, neg_zero, neg_zero, sub_self]
      exact .zero
  have a := p.price_sharp e
  rwa [sharp, Matrix.mulVec_sub, Y, X, neg_sub_neg] at a

theorem aims :
    ∃ t : K, ExactPrice 0 t ∧ Price c.db (v - t • c.fwd z false) := by
  let t := -(c.gp z *ᵥ v) 0
  have db : 0 < c.db := by xpay c.y.pos []
  rcases le_total t 0 with ht|ht
  · have y : c.fwd z true 3 - -1 ≤ 0.01 :=
      (abs_le.mp ((p.frame true).bound 3 0)).2
    have e : High 0 (v 0 - t * c.fwd z true 0) :=
      ((h.lock p true t rfl (mul_nonneg_of_nonpos_of_nonpos ht
        (by linarith only [y]))).high db).apply 0
    have b : -0.01 ≤ c.fwd z true 0 - 1 :=
      (abs_le.mp ((p.frame true).bound 0 0)).1
    have g := mul_nonpos_of_nonpos_of_nonneg ht
      (show 0 ≤ c.fwd z true 0 by linarith only [b])
    have a := e.abs_lt (show Low 0 (0.5 : K) by zprice [])
    rw [abs_of_pos (by norm_num : (0 : K) < 0.5)] at a
    linarith only [(abs_lt.mp a).2, h.time, g]
  · have y : -0.01 ≤ c.fwd z false 3 - 1 :=
      (abs_le.mp ((p.frame false).bound 3 0)).1
    have e := h.lock p false t rfl (mul_nonneg ht (by linarith only [y]))
    refine ⟨t, ⟨?_, ?_⟩, e⟩
    · have b := (Radar.metric_price p.close).mulVec h.price
      rw [zero_add] at b
      exact (b 0).neg
    · have a : High 0 (v 3 - t * c.fwd z false 3) := (e.high db).apply 3
      zprice [a, h.y, p.fwd_price false 3]

theorem exact {r q} {X : KV 4} (b : Price q X)
    (e : ExactPrice r (X ⬝ᵥ c.fwd z false)) (hr : r < q + c.db) :
    ExactPrice r (X ⬝ᵥ v) := by
  obtain ⟨_, t, m⟩ := h.aims p
  have a := t.mul e
  rw [zero_add] at a
  simpa only [dotProduct_sub, dotProduct_smul, smul_eq_mul, add_sub_cancel]
    using a.add ((b.dotZ m).high hr)

end VectorTest

/-- Coordinates by meridian frame. -/
abbrev coords (c : Chance) (z : Place) (X : KV 4) := (frame (c.gp z) false)ᵀ *ᵥ X

namespace Pillar

omit [Request] [Design] [Forecast] in
private theorem gram (w : KV 4) :
    nullGram *ᵥ w = ![-w 1, -w 0, w 2, w 3] := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i <;> simp [nullGram]

variable {c : Chance} {z : Place} (p : c.Pillar z)

omit [Request] [Design] [Forecast] in
private theorem unit_entry {a : K} (h : Price 0 a) (b : |a - 1| ≤ 0.01) :
    ExactPrice 0 a := by
  refine ⟨h, Low.of_abs_le (show Low 0 (0.5 : K) by zprice []) ?_⟩
  rw [abs_of_pos (by norm_num : (0 : K) < 0.5)]
  exact le_trans (by linarith only [(abs_le.mp b).1]) (le_abs_self _)

include p

theorem coords_axial {X} {q : ℝ} (h : ExactPrice q (X 1)) :
    ExactPrice q (c.coords z X 2) := by
  have fr := p.frame false
  have e := unit_entry (fr.price 1 2) (fr.bound 1 2)
  change ExactPrice _ ((Geo.frame (c.gp z) false).col 2 1) at e
  rw [frame_axial, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at e
  change ExactPrice _ ((Geo.frame (c.gp z) false).col 2 ⬝ᵥ X)
  rw [frame_axial, smul_dotProduct, single_dotProduct, one_mul]
  exact zero_add q ▸ e.mul h

theorem coords_radial {X} {q : ℝ} (h : ExactPrice q (c.sharp z X 2)) :
    ExactPrice q (c.coords z X 3) := by
  have fr := p.frame false
  have k := unit_entry (fr.price 2 3) (fr.bound 2 3)
  let M := Geo.frame (c.gp z) false
  have e w : (M *ᵥ w) 2 = M 2 3 * w 3 := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ (3 : Fin 4)) ?_
    intro i _ hi
    rw [show M 2 i = 0 from fr.tangent i hi, zero_mul]
  rw [sharp, fr.g_inv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e, gram] at h
  change ExactPrice _ (M 2 3 * c.coords z X 3) at h
  simpa only [M, neg_zero, zero_add, inv_mul_cancel_left₀ k.low.ne_zero] using k.inv.mul h

theorem coords_meet (X) :
    2 * (X ⬝ᵥ c.fwd z false) * (X ⬝ᵥ c.aft z false) =
      (c.coords z X 2)^2 + (c.coords z X 3)^2 - c.meet z X X := by
  let w := c.coords z X
  have e : c.meet z X X = w ⬝ᵥ (nullGram *ᵥ w) := by
    unfold meet sharp
    rw [(p.frame false).g_inv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [dotProduct_comm, dotProduct_comm X, e, gram]
  change 2 * w 0 * w 1 = (w 2)^2 + (w 3)^2 - _
  rw [dotProduct, Fin.sum_univ_four]
  change _ = _ - (w 0 * -w 1 + w 1 * -w 0 + w 2 * w 2 + w 3 * w 3)
  ring

end Pillar

theorem TrueNote.parallel_price {c : Chance} {z q P} (h : c.TrueNote P q z)
    (p : c.Pillar z) (m : q ∈ c.eKeys) :
    ExactPrice (q + 0.8 * c.db) (P z ⬝ᵥ c.fwd z false) := by
  have g : ExactPrice q (P z ⬝ᵥ c.aft z false) := h.gain
  have d : Price (-1.0011 * c.ω) (c.meet z (P z) (P z)) := h.defect
  have e₁ : 0 < c.db := by xpay c.y.pos []
  have e₂ : 2 * (q + 0.4 * c.db) < -1.0011 * c.ω := by xpay c.y.pos [And.intro m.1 m.2]
  zprice [p.coords_axial h.axial, p.coords_radial h.radial, g, d, p.coords_meet (P z), e₁, e₂]

end Chance

namespace Gateway

open Classical in
/-- Gap-price cutoff for possible detection of nonempty waves by
short-chord echoes. -/
def ear (f : Gateway) (ℓ : f.register.Label) :=
  (if ℓ.D = 0 then f.c.ω else f.c.Hfreq) - 0.09 * f.c.ω

theorem ear_lo (f : Gateway) (ℓ) : 0.91 * f.c.ω ≤ f.ear ℓ := by
  unfold ear; split <;> xpay f.c.y.pos []

namespace Sturdy

variable [ArcTheory] [MeridianTheory] {f : Gateway} {z : Place} {ℓ : f.register.Label}
variable (s : f.Sturdy) (h : f.RigStage ℓ z)

include s h

theorem strength :
    Price (-f.ear ℓ - 0.1 * f.c.ω) (f.road.momentum ℓ z) := by
  by_cases hd : ℓ.D = 0
  · rw [ear, ite_eq_left hd, (s.layer ℓ).eqn h, hd, dSum_zero, Pi.zero_apply, zero_add]
    exact ((s.layer ℓ).murmur_price s h).mono (by xpay f.c.y.pos [])
  · rw [ear, ite_eq_right hd]
    exact ((s.layer ℓ).base_d s h hd).price.mono (le_trans (by xpay f.c.y.pos [])
      (s.dd_mem h hd).1)

theorem strength_dp (j) :
    Price (-f.ear ℓ - 0.111 * f.c.ω) (f.c.dp j (f.road.momentum ℓ) z) := by
  have a := (s.layer ℓ).dp_error s h j
  by_cases hd : ℓ.D = 0
  · have e : f.c.dp j (f.dSum ℓ.D) z = 0 := by
      rw [hd, dSum_zero]; exact difZ_const ..
    rw [e, sub_zero] at a
    rw [ear, ite_eq_left hd]
    exact a.mono (by xpay f.c.y.pos [])
  · have e := (s.dSum_dp h j).add (a.mono (by xpay f.c.y.pos []))
    rw [add_sub_cancel] at e
    rw [ear, ite_eq_right hd]
    exact e.mono (by xpay f.c.y.pos [])

theorem strength_change {x : Place} (hx : x.2 ∈ f.dCell z) :
    Price (-f.ear ℓ + 0.089 * f.c.ω) (f.road.momentum ℓ x - f.road.momentum ℓ z) := by
  refine Road.hood_change (s.rig_at h).hol ?_
    (fun _ hx => s.strength_dp (s.move h hx) _) (fun _ hx => s.strength_dp (s.move h hx) _)
    ?_ ?_ hx
  · intro _ _ e
    simp only [Road.momentum, Chance.momentum, e]
  · refine le_trans ?_ (add_le_add_left (s.valid.normal_ge ..) _)
    linarith only [show 0 < f.c.ω by xpay f.c.y.pos []]
  · refine le_trans ?_ (add_le_add_left (s.valid.angular_ge ..) _)
    linarith only

variable {v} (t : f.c.VectorTest z v)
include t

theorem e_speed : High (-f.c.ω + f.c.gleamFee) (f.eSum ℓ.E z ⬝ᵥ v) ∧
    (ℓ.E ≠ 0 → Low (-f.c.ω + 0.075 * f.c.ω) (f.eSum ℓ.E z ⬝ᵥ v)) := by
  by_cases he : ℓ.E = 0
  · refine ⟨?_, fun ne => (ne he).elim⟩
    rw [he, eSum_zero, Pi.zero_apply, zero_dotProduct]; exact .zero
  obtain ⟨i, _, hn, hi, eq⟩ := h.e_leaf s.won he
  rw [s.eSum_one h hn eq]
  have p := s.pillar h.rock
  have m := And.intro (s.ee_mem i).1 (s.ee_mem i).2
  have n := (s.railsE hi).note hn
  have e := t.exact p n.price (n.parallel_price p (s.ee_mem i)) (by xpay f.c.y.pos [m])
  exact ⟨e.price.high (by xpay f.c.y.pos [m]), fun _ => e.low.mono (by xpay f.c.y.pos [m])⟩

theorem speed (hne : ℓ ≠ 0) :
    Low (-f.ear ℓ - 0.015 * f.c.ω) (f.road.momentum ℓ z ⬝ᵥ v) := by
  have p := s.pillar h.rock
  by_cases hd : ℓ.D ≠ 0
  · have b := (s.layer ℓ).base_d s h hd
    have e := t.exact p b.price (b.aimed.facing p)
      (lt_add_of_pos_right _ (by xpay f.c.y.pos []))
    rw [ear, ite_eq_right hd]
    exact e.low.mono ((s.dd_mem h hd).2.trans (by xpay f.c.y.pos []))
  replace hd := not_ne_iff.mp hd
  rw [ear, ite_eq_left hd, s.won.decompose h, hd, dSum_zero, Pi.zero_apply, zero_add]
  obtain ⟨e, m⟩ := s.e_speed h t
  by_cases hg : ℓ.G = 0
  · rw [hg, gSum_zero, Pi.zero_apply, add_zero]
    have he : ℓ.E ≠ 0 := fun he => hne (Register.Label.ext hd he hg)
    exact (m he).mono (by xpay f.c.y.pos [])
  have g := s.won.glint_sum s.valid s.geometry h hg
  have b := gKey_le s.geometry h.glow false
  have a := t.exact p ((s.layer ℓ).glare.raw_price h.glow)
    (g.facing s.geometry h.glow p false) (b.trans_lt (by xpay f.c.y.pos []))
  rw [add_dotProduct, add_comm]
  exact (a.add (e.mono b)).low.mono (b.trans (by xpay f.c.y.pos []))

end Sturdy
end Gateway

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
