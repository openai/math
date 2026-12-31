module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Toll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Basic prices and liftability at ray stations

* frame control
* action bowls and the pilot Hamiltonian on them
* old pilot tube

See also `rtoll` (`Ray.Toll`) for budgets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Tour

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Toll ZoomCalc.ZMove ZoomCalc.ZMove.Side

open ZoomCalc

open Rotor T.Glide
variable [Zoom] [Request] [Design] [Forecast]
variable {s : Tour} {i : s.index}

theorem scale_pos (s : Tour) : 0 < s.scale := mon_pos _

theorem exact_scale (s : Tour) : ExactPrice s.unit s.scale := ExactPrice.mon _

/-! ## Frame -/

namespace Ready

variable (h : s.Ready)
include h

theorem frame_valid (i) : (s.frame i).Valid s.geo :=
  h.scene.flown.frame h.scene.regular (h.quiet i) s.scale_pos

theorem p_near (i) : s.b.Near (s.p i) := h.scene.regular.quiet_near (h.quiet i)

theorem p_wide (i) : s.b.Wide (s.p i) := h.scene.regular.near_wide (h.p_near i)

theorem ell_pos (i) : 0 < s.b.ℓ (s.p i) :=
  lt_trans one_half_pos (h.scene.regular.ℓ_pos (h.p_wide i)).1

theorem cu_pos (i) : 0 < (s.frame i).cu :=
  div_pos h.scene.regular.vz.pos (h.ell_pos i)

theorem lifts_ell : Lifts (fun i => s.b.ℓ (s.p i)) :=
  h.scene.regular.ℓ_reg.lifts.comp h.lifts (fun i _ => h.p_wide i)

theorem lifts_τ : Lifts (fun i => (s.frame i).τ) :=
  h.scene.regular.τ_reg.lifts.comp h.lifts (fun i _ => h.p_wide i)

theorem lifts_dz : Lifts (fun i => (s.frame i).dz) :=
  h.scene.regular.dz_reg.lifts.comp h.lifts (fun i _ => h.p_wide i)

theorem lifts_cz : Lifts (fun i => (s.frame i).cz) := by
  change Lifts (fun i => s.b.cz (s.p i))
  unfold Spine.cz Spine.E
  zmove [h.lifts_ell, h.lifts]
  exact fun i _ => (h.ell_pos i).ne'

theorem lifts_ct : Lifts (fun i => (s.frame i).ct) := by
  change Lifts (fun i => s.b.ct (s.p i))
  unfold Spine.ct
  zmove [h.lifts_ell]
  exact fun i _ => (h.ell_pos i).ne'

theorem lifts_cu : Lifts (fun i => (s.frame i).cu) :=
  (LiftsOn.const _).div h.lifts_ell (fun i _ => (h.ell_pos i).ne')

theorem lifts_lab : Lifts (fun x : s.index × Actions => s.lab x.1 x.2) := by
  unfold lab Frame.lab
  zmove [h.lifts_cu, h.lifts_ct, h.lifts_cz, h.lifts_dz, h.lifts_τ]
  · exact .const s.scale
  · zside

theorem lifts_dρ [TransferTheory] [FilterTheory] :
    Lifts (fun x : s.index × K => difZ (s.frame x.1).ρ x.2 1) :=
  LiftsOn.difZ_family (by zmove [h.lifts_ρ]; zside)
    (fun _ _ => (h.frame_valid _).plane.ρ_reg.hol _) (.snd .id) (.const _)

theorem lifts_dξ [TransferTheory] [FilterTheory] :
    Lifts (fun x : s.index × K => difZ (s.frame x.1).ξ x.2 1) :=
  LiftsOn.difZ_family (by zmove [h.lifts_ξ]; zside)
    (fun _ _ => (h.frame_valid _).plane.ξ_reg.hol _) (.snd .id) (.const _)

variable [IntegrationTheory]

theorem lifts_ψ : Lifts (fun x : s.index × K => (s.frame x.1).ψ x.2) := by
  unfold Plane.ψ
  apply liftsOn_boxZ (.const _) (.snd .id)
  zmove [h.lifts_ρ]
  · zside
  exact fun _ _ => pow_ne_zero _ ((h.frame_valid _).plane.ρ_pos _).ne'

theorem lifts_W : Lifts (fun x : s.index × K => (s.frame x.1).W x.2) := by
  unfold Plane.W Plane.f
  apply liftsOn_boxZ (.const _) (.snd .id)
  zmove [h.lifts_A,h.lifts_B,h.lifts_ξ]
  · zside
  exact fun _ _ => pow_ne_zero _ ((h.frame_valid _).plane.A_pos _).ne'

theorem lifts_Φ : Lifts (fun i => (s.frame i).Φ) := by
  unfold Plane.Φ
  zmove [h.lifts_ψ]; zside

theorem lifts_c : Lifts (fun i => (s.frame i).c) := by
  unfold Plane.c
  zmove [h.lifts_W]; zside

variable [PlaneTheory]

theorem lifts_θ : Lifts (fun x : s.index × K => (s.frame x.1).θ x.2) := by
  unfold Plane.θ
  zmove [h.lifts_ψ, h.lifts_Φ]
  · zside
  exact fun _ _ => (h.frame_valid _).plane.bounds.Φ.ne

theorem lifts_iθ : Lifts (fun x : s.index × K => (s.frame x.1).iθ x.2) := by
  rw [Lifts, liftsOn_iff_graph]
  have a : LiftsOn (fun z : (s.index × K) × K => (s.frame z.1.1).θ z.2)
      (Set.univ ×ˢ Set.univ) := by zmove [h.lifts_θ]; zside
  refine ⟨(DetectOn.lt a (.snd (.fst .id))).congr (fun z _ => ?_),
    (DetectOn.lt (.snd (.fst .id)) a).congr (fun z _ => ?_)⟩
  all_goals
    have c := (h.frame_valid z.1.1).plane.calculus
    rw (occs := .pos [1]) [← c.θ_iθ z.1.2]
    exact c.θ_strictMono.lt_iff_lt

end Ready

/-! ## Radii -/

theorem radius_mono (s : Tour) : Monotone s.radius := by
  intro a b hab
  rw [s.radius_step a, s.radius_step b]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hab (by rtoll s))

theorem lip_anti (s : Tour) : Antitone s.lip :=
  fun _ _ h => sub_le_sub_left (s.radius_mono h) _

variable {k k' : ℝ}

/-- Within our range of logarithmic radii. -/
def Fits (s : Tour) (k : ℝ) : Prop :=
  s.radius 0 ≤ s.radius k ∧ s.radius k ≤ s.radius 12

theorem fits (s : Tour) (a : 0 ≤ k) (b : k ≤ 12) : s.Fits k :=
  ⟨s.radius_mono a, s.radius_mono b⟩

theorem fit0 (s : Tour) : s.Fits 0 := s.fits (by norm_num) (by norm_num)
theorem fit1 (s : Tour) : s.Fits 1 := s.fits (by norm_num) (by norm_num)
theorem fit2 (s : Tour) : s.Fits 2 := s.fits (by norm_num) (by norm_num)
theorem fit3 (s : Tour) : s.Fits 3 := s.fits (by norm_num) (by norm_num)
theorem fit4 (s : Tour) : s.Fits 4 := s.fits (by norm_num) (by norm_num)
theorem fit5 (s : Tour) : s.Fits 5 := s.fits (by norm_num) (by norm_num)
theorem fit6 (s : Tour) : s.Fits 6 := s.fits (by norm_num) (by norm_num)
theorem fit7 (s : Tour) : s.Fits 7 := s.fits (by norm_num) (by norm_num)
theorem fit8 (s : Tour) : s.Fits 8 := s.fits (by norm_num) (by norm_num)
theorem fit9 (s : Tour) : s.Fits 9 := s.fits (by norm_num) (by norm_num)
theorem fit12 (s : Tour) : s.Fits 12 := s.fits (by norm_num) (by norm_num)

/-! ## Momentum bookkeeping

First the part of a bowl not referring to the energy.
-/

structure Zone (s : Tour) (i : s.index) (k : ℝ) (a : Actions) : Prop where
  pos : 0 < a 1
  axial : ExactPrice 0 (a 1)
  pitch : Price (-s.radius k) (s.lab i a).pitch
  osc : Price (-2 * s.radius k) (a 3 / (s.lab i a).q)

variable {a b : Actions}

theorem lab_b : (s.lab i a).b =
    s.scale * ((s.frame i).ct * a 0 + (s.frame i).cz * a 1) := rfl

theorem lab_q : (s.lab i a).q = s.scale ^ 2 * (s.frame i).cu * a 1 := rfl

theorem lab_ell : (s.lab i a).ell = (s.frame i).τ * a 0 + (s.frame i).dz * a 1 := rfl

omit [Request] [Design] [Forecast] in
private theorem low_inv {x : K} {r} (hx : x ≠ 0) (p : Price (-r) x⁻¹) : Low r x := by
  simpa only [neg_neg, inv_inv] using p.inv (inv_ne_zero hx)

theorem Ready.q_low (h : s.Ready) (ha : Low 0 (a 1)) :
    Low (2*s.unit + s.geo) (s.lab i a).q := by
  have d := (h.frame_valid i).drift
  rw [lab_q, sq]
  have p := s.exact_scale.low
  exact (((p.mul p).mul (low_inv d.cu_ne d.cu_inv_price)).mul ha).mono (by rtoll s)

theorem Ready.q_price (h : s.Ready) {r} (ha : Price r (a 1)) :
    Price (2*s.unit - s.geo + r) (s.lab i a).q := by
  rw [lab_q, sq]
  have p := s.exact_scale.price
  exact (((p.mul p).mul (h.frame_valid i).drift.cu_price).mul ha).mono (by rtoll s)

theorem Ready.b_price (h : s.Ready) {r} (ha : Price r a) :
    Price (s.unit + (-s.geo + r)) (s.lab i a).b :=
  s.exact_scale.price.mul
    (((h.frame_valid i).drift.ct_price.mul (ha.apply 0)).add
      ((h.frame_valid i).drift.cz_price.mul (ha.apply 1)))

theorem lab_sub : s.lab i (a-b) = s.lab i a - s.lab i b := by
  simp only [lab, Frame.lab, Pi.sub_apply, mul_sub, sub_add_sub_comm, Prod.mk_sub_mk]

namespace Zone

theorem mono (z : s.Zone i k a) (e : k ≤ k') : s.Zone i k' a where
  pos := z.pos
  axial := z.axial
  pitch := z.pitch.mono (by rtoll s [s.radius_mono e])
  osc := z.osc.mono (by rtoll s [s.radius_mono e])

variable (z : s.Zone i k a) (h : s.Ready)
include z h

theorem q_low : Low (2*s.unit + s.geo) (s.lab i a).q :=
  h.q_low z.axial.low

theorem q_price : Price (2*s.unit - s.geo) (s.lab i a).q :=
  (h.q_price z.axial.price).mono (by rtoll s)

theorem q_pos : 0 < (s.lab i a).q :=
  mul_pos (mul_pos (pow_pos s.scale_pos _) (h.cu_pos i)) z.pos

theorem b_price : Price (s.unit + s.lip k - s.geo) (s.lab i a).b := by
  rw [← div_mul_cancel₀ (s.lab i a).b (z.q_pos h).ne']
  exact (z.pitch.mul (z.q_price h)).mono (by rtoll s)

theorem pitch_phys :
    Price (s.lip k - s.geo) ((s.frame i).ct * a 0 + (s.frame i).cz * a 1) := by
  rw [← mul_div_cancel_left₀ (_ + _) s.scale_pos.ne', ← lab_b]
  exact ((z.b_price h).div s.exact_scale.low).mono (by rtoll s)

theorem price_three : Price (2*s.lip k - s.geo) (a 3) := by
  rw [← div_mul_cancel₀ (a 3) (z.q_pos h).ne']
  exact (z.osc.mul (z.q_price h)).mono (by rtoll s)

theorem price_zero (hk : s.Fits k) : Price (-2*s.geo) (a 0) := by
  have d := (h.frame_valid i).drift
  rw [← mul_div_cancel_left₀ (a 0) d.ct_ne,
    ← add_sub_cancel_right ((s.frame i).ct * a 0) ((s.frame i).cz * a 1)]
  exact (((z.pitch_phys h).mono (by rtoll s [hk.2])).sub (d.cz_price.mul z.axial.price)
    |>.div (low_inv d.ct_ne d.ct_inv_price)).mono (by rtoll s)

theorem ell_price (hk : s.Fits k) : Price (-3*s.geo) (s.lab i a).ell := by
  have d := (h.frame_valid i).drift
  exact ((d.τ_price.mul (z.price_zero h hk)).mono (by rtoll s)).add
    ((d.dz_price.mul z.axial.price).mono (by rtoll s))

omit h in
theorem pair_two : Price (s.unit + -2*s.radius k) (s.pair i a).2 :=
  s.exact_scale.price.mul z.osc

omit h in
theorem pair_price (hk : s.Fits k) : Price (-s.radius k) (s.pair i a) :=
  ⟨z.pitch, z.pair_two.mono (by rtoll s [hk.2])⟩

omit h in
theorem square (hk : s.Fits k) : s.pair i a ∈ s.square := by
  change High _ (_ - 0)
  rw [sub_zero]
  exact (z.pair_price hk).high (by rtoll s [hk.2])

end Zone

omit [Request] [Design] [Forecast] in
theorem sameUnit {x y : K} (xp : 0 < x) (e : ExactPrice 0 x) (d : High 0 (y-x)) :
    0 < y ∧ ExactPrice 0 y := by
  have q := d.abs_lt e.low
  rw [abs_of_pos xp, abs_lt, neg_lt_sub_iff_lt_add] at q
  rw [← add_sub_cancel x y]
  exact ⟨by simpa using q.1, e.add d⟩

omit [Request] [Design] [Forecast] in
theorem ratio_shift {x y a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    y/b - x/a = (y-x)/b - (x/a) * ((b-a)/b) := by
  field_simp
  ring

namespace Zone

variable (z : s.Zone i k a) (h : s.Ready) (hk : s.Fits k)
include z h hk

theorem pitch_lip {r} (hr : s.g ≤ r) (d : Price r (b-a)) :
    Price (r-s.unit-2*s.geo) ((s.lab i b).pitch - (s.lab i a).pitch) := by
  have b1 := (sameUnit z.pos z.axial ((d.apply 1).high (by rtoll s [hr]))).2
  have q := h.q_low (i:=i) b1.low
  rw [Label.pitch, Label.pitch, ratio_shift (z.q_pos h).ne' q.ne_zero]
  have δ := h.q_price (i:=i) (a:=b-a) (d.apply 1)
  have β := h.b_price (i:=i) d
  rw [lab_sub] at δ β
  exact ((β.div q).mono (by rtoll s)).sub
    ((z.pitch.mul (δ.div q)).mono (by rtoll s [hk.2]))

theorem stable (d : Price s.g (b-a)) : s.Zone i k b := by
  obtain ⟨p,c⟩ := sameUnit z.pos z.axial ((d.apply 1).high s.g_pos)
  refine ⟨p,c,?_,?_⟩
  · rw [← add_sub_cancel (s.lab i a).pitch (s.lab i b).pitch]
    exact z.pitch.add ((z.pitch_lip h hk le_rfl d).mono (by rtoll s [hk.1]))
  have q := h.q_low (i:=i) c.low
  have δ := h.q_price (i:=i) (a:=b-a) (d.apply 1)
  rw [lab_sub] at δ
  rw [← add_sub_cancel (a 3 / (s.lab i a).q) (b 3 / (s.lab i b).q),
    ratio_shift (z.q_pos h).ne' q.ne_zero]
  exact z.osc.add
    ((((d.apply 3).div q).mono (by rtoll s [hk.1])).sub
      ((z.osc.mul (δ.div q)).mono (by rtoll s)))

end Zone

theorem lab_smul (x : K) : s.lab i (x • a) = x • s.lab i a := by
  simp only [lab, Frame.lab, Pi.smul_apply, Prod.smul_mk, smul_eq_mul]
  rw [mul_left_comm _ x, mul_left_comm (s.frame i).cz x, ← mul_add,
    mul_left_comm _ x, mul_left_comm (_ * _) x,
    mul_left_comm _ x (a 0), mul_left_comm (s.frame i).dz x, ← mul_add]

theorem pitch_smul {x : K} (hx : x ≠ 0) :
    (s.lab i (x • a)).pitch = (s.lab i a).pitch := by
  rw [lab_smul]
  exact mul_div_mul_left _ _ hx

private theorem osc_smul {x : K} (hx : x ≠ 0) :
    (x • a) 3 / (s.lab i (x • a)).q = a 3 / (s.lab i a).q := by
  rw [lab_smul]
  exact mul_div_mul_left _ _ hx

theorem pair_smul {x : K} (hx : x ≠ 0) : s.pair i (x • a) = s.pair i a := by
  rw [pair, pitch_smul hx, osc_smul hx]
  rfl

theorem Zone.smul (z : s.Zone i k a) {x : K} (xp : 0 < x) (xe : ExactPrice 0 x) :
    s.Zone i k (x • a) where
  pos := mul_pos xp z.pos
  axial := (zero_add (0:ℝ)) ▸ xe.mul z.axial
  pitch := by rw [pitch_smul xp.ne']; exact z.pitch
  osc := by rw [osc_smul xp.ne']; exact z.osc

theorem hol_lab : Hol (s.lab i) Set.univ := by
  unfold lab Frame.lab
  zmove

def zone (s : Tour) (i : s.index) (k : ℝ) : Set Actions := {a | s.Zone i k a}
def zones (s : Tour) (k : ℝ) : Set (s.index × Actions) := {x | s.Zone x.1 k x.2}

theorem Zone.disc (z : s.Zone i k a) (h : s.Ready) (hk : s.Fits k) :
    disc s.g a ⊆ s.zone i k :=
  fun _ d => z.stable h hk (High.price d)

theorem Ready.hol_pair [ArcTheory] (h : s.Ready) : Hol (s.pair i) (s.zone i k) := by
  obtain ⟨r,p⟩ := exists_exact
    (mul_pos (pow_pos s.scale_pos 2) (h.cu_pos i)).ne'
  have e (b) (z : b ∈ s.zone i k) : ExactPrice (r+0) (s.lab i b).q :=
    p.mul (Zone.axial z)
  have l := hol_lab (s:=s) (i:=i) |>.mono (Set.subset_univ (s.zone i k))
  exact (l.fst.fst.div l.fst.snd e).pair
    ((Hol.const _).mul ((Hol.id.apply 3).div l.fst.snd e))

theorem Ready.lifts_pair (h : s.Ready) :
    LiftsOn (fun x => s.pair x.1 x.2) (s.zones k) := by
  have l := h.lifts_lab.mono (Set.subset_univ (s.zones k))
  have e (x) (z : x ∈ s.zones k) := (Zone.q_pos z h).ne'
  exact (l.fst.fst.div l.fst.snd e).pair
    ((LiftsOn.const _).mul ((LiftsOn.id.snd.apply 3).div l.fst.snd e))

namespace Pilot

/-! ## Hamiltonian on the zone -/

variable {p : s.Pilot}

theorem ham_smul {x : K} (hx : x ≠ 0) :
    p.ham i (x • a) = x * p.ham i a := by
  unfold ham
  rw [pair_smul hx, lab_smul, Pi.smul_apply, Pi.smul_apply]
  simp only [Label.ell, Label.q, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  rw [mul_left_comm (s.frame i).Φ, mul_assoc, ← mul_add, ← mul_add, ← mul_add]

namespace Valid

variable (hp : p.Valid) (h : s.Ready) (hk : s.Fits k)
include hp h hk

theorem hol_ham [ArcTheory] : Hol (p.ham i) (s.zone i k) := by
  have l := hol_lab (s:=s) (i:=i) |>.mono (Set.subset_univ (s.zone i k))
  exact (((Hol.id.apply 2).add l.snd).add ((Hol.const _).mul (Hol.id.apply 3))).add
    (l.fst.snd.mul ((hp.hol i).comp h.hol_pair (fun _ z => Zone.square z hk)))

theorem lifts_ham [IntegrationTheory] :
    LiftsOn (Function.uncurry p.ham) (s.zones k) := by
  unfold Function.uncurry ham Label.ell Label.q
  zmove [h.lifts_lab,h.lifts_Φ,hp.lifts,h.lifts_pair (k:=k)] <;> try zside
  exact fun _ z => ⟨Set.mem_univ _, Zone.square z hk⟩

variable [PlaneTheory]

theorem W_price (z : s.Zone i k a) :
    Price (-2*s.radius k) (p.W i (s.pair i a)) := by
  have y := (z.pair_price hk).fst
  have j := z.pair_two
  have c := (h.frame_valid i).plane.bounds.c.price
  have q : Price (-2*s.radius k) (p.quadratic i (s.pair i a)) := by
    unfold quadratic
    rw [sq, sq]
    refine (((c.mul (y.mul y)).mono (by rtoll s)).add ?_).add ?_
    · exact ((((Price.ofNat 2).mul (hp.cross i)).mul y).mul j).mono (by rtoll s [hk.2])
    · exact ((hp.last i).mul (j.mul j)).mono (by rtoll s [hk.2])
  rw [← add_sub_cancel (p.quadratic i _) (p.W i _)]
  exact q.add ((hp.cubic (z.square hk) (z.pair_price hk)).mono (by rtoll s [hk.2]))

theorem error_price (z : s.Zone i k a) :
    Price (2*s.lip k - s.geo) (p.ham i a - (a 2 + (s.lab i a).ell)) := by
  rw [ham, add_assoc, add_sub_cancel_left]
  exact (((h.frame_valid i).plane.bounds.Φ.price.mul (z.price_three h)).mono (by rtoll s)).add
    (((z.q_price h).mul (hp.W_price h hk z)).mono (by rtoll s))

theorem minus_price (z : s.Zone i k a) : Price (-3*s.geo) (p.ham i a - a 2) := by
  rw [← add_sub_cancel (s.lab i a).ell (_ - _), sub_sub]
  exact (z.ell_price h hk).add ((hp.error_price h hk z).mono (by rtoll s [hk.2]))

theorem lip_ham [ArcTheory] (z : s.Zone i k a) {r} (hr : s.g < r) (d : Price r (b-a)) :
    Price (-3*s.geo + r - s.g) (p.ham i b - p.ham i a) := by
  have w := ((hp.hol_ham h hk).sub (Hol.id.apply 2)).mono (z.disc h hk)
  have x := w.price_sub_disc
    (fun _ hy => hp.minus_price h hk (z.disc h hk hy)) (d.high hr) mem_disc_self d
  rw [sub_sub_sub_comm] at x
  exact add_sub_cancel (b 2 - a 2) (p.ham i b - p.ham i a) ▸
    ((d.apply 2).mono (by rtoll s)).add x

end Valid

/-! ## Bowl -/

theorem bowl_iff :
    p.Bowl i k a ↔ s.Zone i k a ∧ Price (s.gy 300) (p.ham i a) :=
  ⟨fun w => ⟨⟨w.pos, w.axial, w.pitch, w.osc⟩,w.shell⟩,
   fun ⟨z,w⟩ => ⟨z.pos, z.axial, z.pitch, z.osc, w⟩⟩

namespace Bowl

variable (w : p.Bowl i k a)
include w

theorem zone : s.Zone i k a := (bowl_iff.mp w).1

theorem mono (e : k ≤ k') : p.Bowl i k' a :=
  bowl_iff.mpr ⟨w.zone.mono e, w.shell⟩

theorem smul {x : K} (xp : 0 < x) (xe : ExactPrice 0 x) :
    p.Bowl i k (x • a) := by
  refine bowl_iff.mpr ⟨w.zone.smul xp xe, ?_⟩
  rw [ham_smul xp.ne']
  exact (xe.price.mul w.shell).mono (by rtoll s)

variable [PlaneTheory] (hp : p.Valid) (h : s.Ready) (hk : s.Fits k)
include hp h hk

theorem ellipse : Price (2*s.lip k - s.geo) (a 2 + (s.lab i a).ell) := by
  rw [← sub_sub_cancel (p.ham i a) (_ + _)]
  exact (w.shell.mono (by rtoll s [hk.1])).sub (hp.error_price h hk w.zone)

theorem price : Price (-3*s.geo) a := by
  apply Plane.byFour
  · exact (w.zone.price_zero h hk).mono (by rtoll s)
  · exact w.axial.price.mono (by rtoll s)
  · rw [← sub_sub_cancel (p.ham i a) (a 2)]
    exact (w.shell.mono (by rtoll s)).sub (hp.minus_price h hk w.zone)
  · exact (w.zone.price_three h).mono (by rtoll s [hk.2])

theorem stable [ArcTheory] (d : Price (s.gy 302) (b-a)) :
    p.Bowl i k b := by
  refine bowl_iff.mpr ⟨w.zone.stable h hk (d.mono (by rtoll s)), ?_⟩
  rw [← add_sub_cancel (p.ham i a) (p.ham i b)]
  exact w.shell.add ((hp.lip_ham h hk w.zone (by rtoll s) d).mono (by rtoll s))

end Bowl

/-! ## On orbits -/

variable {z y : Orbit}

omit [Request] [Design] [Forecast] in
theorem action_shift (v : X4) (v2 : v 2 = 0) :
    action (z.1+v,z.2) = action z := by
  simp only [action, osc, yy, xx, ax, Pi.add_apply, v2, add_zero]

theorem R_scale {x : K} (hx : x ≠ 0) :
    p.R i (OpticK.scale x z) = x * p.R i z := by
  rw [R, action_scale hx, ham_smul hx]
  rfl

theorem R_shift (v : X4) (v2 : v 2 = 0) :
    p.R i (z.1+v,z.2) = p.R i z := by rw [R, action_shift v v2]; rfl

omit [Request] [Design] [Forecast] in
private theorem two_low : Low 0 (2:K) :=
  ExactPrice.one.low.of_abs_le (by norm_num)

omit [Request] [Design] [Forecast] in
theorem lip_action [ArcTheory] (za : ExactPrice 0 (ax z))
    (zx : Price 0 (xx z)) (z2 : Price 0 (z.2 2))
    {r} (hr : 0 < r) (d : Price r (y-z)) :
    Price r (action y - action z) := by
  apply Plane.byFour
  · exact d.snd.apply 0
  · exact d.snd.apply 1
  · exact d.snd.apply 3
  have p (v : Orbit) (hv : High 0 (v-z)) : Price 0 (action v 3) := by
    have va := ax_disc za hv
    have x : Price 0 (xx v) := by
      rw [← add_sub_cancel (xx z) (xx v)]
      exact zx.add (hv.price.fst.apply 2)
    have y : Price 0 (yy v) := by
      rw [yy, ← add_sub_cancel (z.2 2) (v.2 2)]
      exact ((z2.add (hv.price.snd.apply 2)).div va.low).mono (by simp)
    change Price 0 (osc v)
    rw [osc, sq, sq]
    exact ((va.price.mul ((x.mul x).add (y.mul y))).div two_low).mono (by simp)
  have ph := ((hol_action za).apply 3).price_sub_disc p (d.high hr) mem_disc_self d
  rw [zero_add, sub_zero] at ph
  exact ph

namespace New

variable (w : p.New i k z)
include w

theorem exact_ax : ExactPrice 0 (ax z) := w.axial
theorem ax_pos : 0 < ax z := w.pos

theorem act_new (t : Actions) : p.New i k (act t z) := by
  rwa [New, action_act w.ax_pos.ne']

theorem shift (v : X4) (v2 : v 2 = 0) : p.New i k (z.1+v,z.2) := by
  rwa [New, action_shift v v2]

theorem scale_new {x : K} (xp : 0 < x) (xe : ExactPrice 0 x) :
    p.New i k (OpticK.scale x z) := by
  rw [New, action_scale xp.ne']
  exact w.smul xp xe

theorem mono_new (e : k ≤ k') : p.New i k' z := w.mono e

variable (hp : p.Valid) (h : s.Ready)
include h

private theorem xy : Price (s.lip k - s.geo) (xx z) ∧ Price (s.lip k - s.geo) (yy z) := by
  let r := s.lip k - s.geo
  have p : Price (2*r) (xx z ^ 2 + yy z ^ 2) := by
    rw [← mul_div_cancel_left₀ (_ + _) w.ax_pos.ne',
      ← div_mul_cancel₀ (ax z * _) two_ne_zero, ← osc]
    have e := w.zone.price_three h
    exact ((e.mul (Price.ofNat 2)).div w.exact_ax.low).mono (by unfold r; rtoll s)
  have take (v : K) (hv : v^2 ≤ xx z ^ 2 + yy z ^ 2) : Price r v := by
    have e := (p.of_le (sq_nonneg _) hv).sqrt
    rw [mul_div_cancel_left₀ _ two_ne_zero, K.sqrt_sq_eq_abs] at e
    exact e.of_abs_le (by rw [abs_abs])
  exact ⟨take _ (le_add_of_nonneg_right (sq_nonneg _)),
    take _ (le_add_of_nonneg_left (sq_nonneg _))⟩

theorem price_xx : Price (s.lip k - s.geo) (xx z) := (w.xy h).1
theorem price_yy : Price (s.lip k - s.geo) (yy z) := (w.xy h).2

theorem price_two : Price (s.lip k - s.geo) (z.2 2) := by
  rw [← div_mul_cancel₀ (z.2 2) w.ax_pos.ne']
  exact ((w.price_yy h).mul w.exact_ax.price).mono (by rtoll s)

variable (hk : s.Fits k)
include hk

theorem action_lip [ArcTheory] {r} (hr : 0 < r) (d : Price r (y-z)) :
    Price r (action y - action z) :=
  lip_action w.exact_ax ((w.price_xx h).mono (by rtoll s [hk.2]))
    ((w.price_two h).mono (by rtoll s [hk.2])) hr d

variable [PlaneTheory]
include hp

theorem stable_new [ArcTheory] (d : Price (s.gy 302) (y-z)) :
    p.New i k y :=
  w.stable hp h hk (w.action_lip h hk (by rtoll s) d)

theorem price_mom : Price (-3*s.geo) z.2 := by
  have e := w.price hp h hk
  exact Plane.byFour (e.apply 0) (e.apply 1)
    ((w.price_two h).mono (by rtoll s [hk.2])) (e.apply 2)

end New

theorem Valid.hol_R [ArcTheory] (hp : p.Valid) (h : s.Ready) (hk : s.Fits k)
    (w : p.New i k z) : Hol (p.R i) (disc s.g z) :=
  (hp.hol_ham h hk).comp
    ((hol_action w.exact_ax).mono (disc_anti s.g_pos.le))
    (fun _ d => w.zone.stable h hk (w.action_lip h hk s.g_pos (High.price d)))

theorem Valid.lifts_R [IntegrationTheory] (hp : p.Valid) (h : s.Ready) (hk : s.Fits k) :
    LiftsOn (Function.uncurry p.R) {x | p.New x.1 k x.2} :=
  (hp.lifts_ham h hk).comp
    (LiftsOn.id.fst.pair (liftsOn_action (.snd .id) (fun _ w => (New.ax_pos w).ne')))
    (fun _ w => Bowl.zone w)

end Pilot

/-! ## Pilot tube -/

variable {z y : Point}

theorem Ready.close_of_price (h : s.Ready) (hk : s.Fits k)
    {p} (e : Price (s.lip k) (p - s.p i)) :
    |s.ann.x p - s.center| ≤ 0.0002 * s.center := by
  have d : Price (-s.geo + s.lip k) (s.ann.x p - s.ann.x (s.p i)) := by
    rw [Ann.x, Ann.x, ← mul_sub, sub_sub_sub_cancel_right]
    exact h.scene.scale.val.mul e
  have t := (Price.ofNat 10000).mul d
  have b := (t.high (by rtoll s [hk.2])).abs_lt h.center_low
  rw [abs_mul, abs_of_pos (by norm_num : (0:K)<10000),
    abs_of_pos h.scene.center_pos] at b
  apply (abs_sub_le _ (s.ann.x (s.p i)) _).trans
  linarith only [b,h.close i]

namespace Tube

variable (t : s.Tube i k z)
include t

theorem mono (e : k ≤ k') : s.Tube i k' z :=
  ⟨t.pos, t.pitch.mono (s.lip_anti e), t.dir.mono (s.lip_anti e)⟩

theorem ne : z.2 ≠ 0 := fun hz => t.pos.ne' (congrFun hz 0)

theorem scale {x : K} (xp : 0 < x) : s.Tube i k (z.1, x • z.2) := by
  refine ⟨mul_pos xp t.pos, t.pitch, ?_⟩
  change Price _ ((x * z.2 0)⁻¹ • x • z.2 - _)
  rw [mul_inv_rev, mul_smul, inv_smul_smul₀ xp.ne']
  exact t.dir

theorem near (hk : s.Fits k) : s.Near z.1 :=
  ⟨i,t.pitch.high (by rtoll s [hk.2])⟩

variable (h : s.Ready) (hk : s.Fits k)
include h hk

theorem uniq {j} (t' : s.Tube j k z) : i = j := by
  by_contra d
  exact h.spaced d ((t.pitch.sub_symm.sub_trans t'.pitch).high (by rtoll s [hk.2]))

theorem on_stage : s.On z :=
  (h.close_of_price hk t.pitch).trans
    (mul_le_mul_of_nonneg_right (by norm_num) h.scene.center_pos.le)

variable [GeometryTheory]

theorem heading : s.Heading z.1 := h.geometry.heading (t.near hk)

theorem optical : s.Optical z := h.geometry.optical (t.near hk) t.ne

theorem shift (v : X4) (v2 : v 2 = 0) (v3 : Turn (v 3)) : s.Tube i k (z.1+v,z.2) where
  pos := t.pos
  pitch := by simpa only [Pi.add_apply,v2,add_zero] using t.pitch
  dir := by simpa only [(t.heading h hk).periodic v v2 v3] using t.dir

theorem dir_price : Price (-s.cost1) ((z.2 0)⁻¹ • z.2) := by
  rw [← add_sub_cancel (gl s.b z.1) (_ • _)]
  exact (t.heading h hk).price.add (t.dir.mono (by rtoll s [hk.2]))

end Tube

theorem Near.disc {q x : X4} (hq : s.Near q) (d : High s.cost1 (x-q)) : s.Near x := by
  obtain ⟨i,h⟩ := hq
  exact ⟨i, (d.apply 2).sub_trans h⟩

theorem Ready.gl_lip [GeometryTheory] [ArcTheory] (h : s.Ready)
    {q x : X4} (hq : s.Near q) {r} (hr : s.cost1 < r) (d : Price r (x-q)) :
    Price (r-2*s.cost1) (gl s.b x - gl s.b q) :=
  ((h.geometry.heading hq).hol.price_sub_disc
    (fun _ hy => (h.geometry.heading (hq.disc hy)).price)
    (d.high hr) mem_disc_self d).mono (by rtoll s)

namespace Old

variable (w : s.Old i k z)
include w

theorem mono (e : k ≤ k') : s.Old i k' z :=
  ⟨w.toTube.mono e, w.axial⟩

theorem scale {x : K} (xp : 0 < x) (xe : ExactPrice 0 x) : s.Old i k (z.1, x • z.2) :=
  ⟨w.toTube.scale xp, (zero_add (0:ℝ)) ▸ xe.mul w.axial⟩

theorem low : Low 0 z.2 := fun e => w.axial.low (e.apply 0)

theorem aligned : Price (s.lip k) (z.2 - (z.2 0) • gl s.b z.1) := by
  have d := w.axial.price.smul w.dir
  rwa [zero_add, smul_sub, smul_inv_smul₀ w.pos.ne'] at d

variable [GeometryTheory] (h : s.Ready) (hk : s.Fits k)
include h hk

theorem shift (v : X4) (v2 : v 2 = 0) (v3 : Turn (v 3)) : s.Old i k (z.1+v,z.2) :=
  ⟨w.toTube.shift h hk v v2 v3, w.axial⟩

theorem price : Price (-s.cost1) z.2 := by
  have d := w.axial.price.smul (w.dir_price h hk)
  rwa [zero_add, smul_inv_smul₀ w.pos.ne'] at d

theorem stable [ArcTheory] (d : Price s.g (y-z)) : s.Old i k y := by
  have e : Price s.g (y.2 0 - z.2 0) := d.snd.apply 0
  obtain ⟨p,c⟩ := sameUnit w.pos w.axial (e.high s.g_pos)
  refine ⟨⟨p, ?_, ?_⟩, c⟩
  · exact ((d.fst.apply 2).mono (by rtoll s [hk.1])).sub_trans w.pitch
  have u := h.gl_lip (w.near hk) (by rtoll s) d.fst
  have v : Price (s.lip k) (y.2 - (y.2 0) • gl s.b y.1) := by
    apply (d.snd.mono (by rtoll s [hk.1])).sub_trans
    apply w.aligned.sub_trans
    apply Price.sub_trans (b:=(y.2 0) • gl s.b z.1)
    · rw [← sub_smul]
      exact (e.sub_symm.smul (w.heading h hk).price).mono (by rtoll s [hk.1])
    · rw [← smul_sub]
      exact (c.price.smul u.sub_symm).mono (by rtoll s [hk.1])
  have a := c.inv.price.smul v
  rwa [neg_zero, zero_add, smul_sub, inv_smul_smul₀ p.ne'] at a

theorem price_pil : Price (-2*s.cost1) (pil s.b z) :=
  ((w.optical h hk).price (w.price h hk)).mono (by rtoll s)

theorem hol_pil : Hol (pil s.b) (disc s.cost3 z) :=
  (w.optical h hk).hol (w.low.mono (by rtoll s))

end Old

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Tour
