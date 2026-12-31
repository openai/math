module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveEchoWalls
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Rock and frame estimates on the wave station

Part of the kinematic input to ADS demit.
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

open Geo Geo.Meridian

namespace Rivets

omit [Request] [Design] [Forecast]

omit [Zoom] in
private theorem gram_det {A : Type} [Field A] : (nullGram : Geo.Mat A).det = -1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  change _ * 0 * _ + _ * (-1) * _ + _ * 0 * _ + _ * 0 * _ = _
  simp only [mul_zero, zero_mul, zero_add, add_zero, Matrix.det_fin_three]
  change (-1 : A)^1 * -1 *
    (-1 * 1 * 1 - -1 * 0 * 0 - 0 * 0 * 1 + 0 * 0 * 0 + 0 * 0 * 0 - 0 * 1 * 0) = _
  ring

theorem det_neg {g : Geo.Mat K} {d} (fr : IsFrame g d) : g.det < 0 := by
  have e := congrArg Matrix.det fr.basis
  rw [gram_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm] at e
  by_contra! h
  exact (mul_nonneg (mul_self_nonneg _) h).not_gt (by rw [e]; norm_num)

theorem det_exact {g : Geo.Mat K} (hg : Price 0 g) (hi : Price 0 g⁻¹) (hn : g.det ≠ 0) :
    ExactPrice 0 g.det := by
  refine ⟨by simpa using hg.detZ, ?_⟩
  have e : Price 0 g.det⁻¹ := by simpa [Matrix.det_nonsing_inv] using hi.detZ
  simpa using e.inv (inv_ne_zero hn)

end Rivets

namespace Chance
variable {c : Chance} {z : Place}

theorem rock_move (hz : z ∈ c.rock) {x : Place} (hx : x.2 ∈ disc c.flagFee z.2) :
    x ∈ c.rock := by
  show Price c.flagFee x.2.1
  change Price c.flagFee z.2.1 at hz
  simpa using (High.fst hx).price.add hz

theorem Stratum.inv [ArcTheory] {A R : Type} [Reps A R]
    [Field A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [Prices A] [Arcs A] [Cart A] [PriceMul A] [PriceOne A] [PriceInv A]
    [Field R] [RepsGroup A R] [RepsMul A R] [RepsOne A R] [RepsInv A R]
    {M : Place → Geo.Mat A} (h : c.Stratum M)
    (hd : ∀ z ∈ c.rock, ExactPrice 0 (M z).det) :
    c.Stratum (fun z => (M z)⁻¹) where
  deck hz hy := congrArg Inv.inv (h.deck hz hy)
  price hz := by simpa using (h.price hz).matrix_invZ (hd _ hz).low
  wide hz := (h.wide hz).matrix_invZ (fun _ hx => hd _ (rock_move hz hx.2))
  lifts := ⟨fun x => (h.lifts.model x)⁻¹, fun _ hz _ hx =>
    (h.lifts.models hz hx).inv_mat (hd _ hz).low.ne_zero⟩

theorem Stratum.complexify {M : Place → KMat 4 4} (h : c.Stratum M) :
    c.Stratum (fun z => (M z).map KC.ofK) where
  deck hz hy := congrArg (fun t => Matrix.map t KC.ofK) (h.deck hz hy)
  price hz i j := (h.price hz i j).ofK
  wide hz := fun _ ha hm i j => ((h.wide hz) ha hm i j).ofK
  lifts := .matrix fun i j => (h.lifts.entry i j).ofK

namespace Valid
variable (v : c.Valid)
include v

theorem rock_close (hz : z ∈ c.rock) : Close (c.gp z) := v.flag_close hz

variable [MeridianTheory]

theorem rock_det (hz : z ∈ c.rock) : (c.gp z).det < 0 :=
  Rivets.det_neg (MeridianTheory.isFrame (v.rock_close hz) true)

theorem rock_det_price (hz : z ∈ c.rock) : ExactPrice 0 (c.gp z).det :=
  Rivets.det_exact (Radar.metric_price (v.rock_close hz))
    (Radar.inverse_price (MeridianTheory.isFrame (v.rock_close hz) true)) (v.rock_det hz).ne

theorem rock_met_price (hz : z ∈ c.rock) : ExactPrice 0 (c.met z).det := by
  change ExactPrice 0 ((algebraMap K KC).mapMatrix (c.gp z)).det
  rw [← RingHom.map_det]
  exact (v.rock_det_price hz).ofK

theorem rock_vol_price (hz : z ∈ c.rock) : ExactPrice 0 (c.volume z) := by
  simpa only [volume, zero_div] using ((v.rock_det_price hz).neg.sqrt
    (neg_nonneg.mpr (v.rock_det hz).le)).ofK

theorem rock_frame_price (d) (hz : z ∈ c.rock) :
    ExactPrice 0 (frame (c.gp z) d).det := by
  have fr := MeridianTheory.isFrame (v.rock_close hz) d
  exact Rivets.det_exact fr.price fr.price_inv fr.det

variable [PocketTheory]

omit [MeridianTheory] in
theorem rock_pocket (hz : z ∈ c.rock) {u} (hu : tailXY u = z.2) :
    c.gp z = c.b.gPocket u := by
  have e : slide (u 0) (u 1) (mid z) = u := by
    funext i; fin_cases i <;> simp [slide, mid, ← hu, tailXY]
  simpa only [gp, e] using
    (v.regular.pocket_slide (q := mid z) (v.flag_pocket hz) (u 0) (u 1)).symm

omit [MeridianTheory] in
theorem rock_gp : c.Stratum c.gp where
  price hz := Radar.metric_price (v.rock_close hz)
  wide {z} hz := by
    have hm : Hol mid (Set.univ ×ˢ disc c.flagFee z.2) := by
      apply hol_pi_iff.mpr; intro i; fin_cases i
      exacts [.const _, .const _, Hol.id.snd.fst, Hol.id.snd.snd]
    refine (v.regular.pocket_reg.hol (mid z) (v.flag_pocket hz)).comp hm ?_
    intro y hy
    refine disc_anti (show geo c.y ≤ c.flagFee by xpay c.y.pos []) (high_pi_iff.mpr ?_)
    intro i; fin_cases i
    exacts [mem_disc_self, mem_disc_self, High.fst hy.2, High.snd hy.2]
  lifts := by
    have hm : LiftsOn mid c.rock := by
      apply LiftsOn.pi; intro i; fin_cases i
      exacts [.const _, .const _, LiftsOn.id.snd.fst, LiftsOn.id.snd.snd]
    exact v.regular.pocket_reg.lifts.comp hm (fun _ h => v.flag_pocket h)
  deck {z y} hz hy := by
    unfold gp
    have e : mid (z + (0, 0, y)) = mid z + Pi.single 3 y := by
      funext i; fin_cases i <;> simp [mid]
    rw [e]
    obtain ⟨t, ht, rfl⟩ := hy
    exact v.regular.pocket_deck (v.flag_pocket hz) ht

theorem rock_frame (d) : c.Stratum (fun z => frame (c.gp z) d) where
  price hz := (MeridianTheory.isFrame (v.rock_close hz) d).price
  wide hz := fun _ ha hm => MeridianTheory.arc_frame (v.rock_gp.wide hz ha hm)
    (fun _ ht => v.rock_close (rock_move hz (hm ht).2)) d
  lifts := ⟨fun x => frame (v.rock_gp.lifts.model x) d, fun _ hz _ hx =>
    MeridianTheory.reads_frame (v.rock_gp.lifts.models hz hx) (v.rock_close hz) d⟩
  deck hz hy := congrArg (frame · d) (v.rock_gp.deck hz hy)

variable [ElemTheory]

theorem rock_vol : c.Stratum c.volume where
  price hz := (v.rock_vol_price hz).price
  wide {z} hz := by
    intro a ha hm
    have g t (ht : t ∈ delta) := (v.rock_det_price (rock_move hz (hm ht).2)).neg
    have g0 := g 0 zero_mem_delta
    exact ((v.rock_gp.wide hz ha hm).detZ.neg.sqrt g0.low
      (fun t ht => (g t ht).price.sub g0.price)).ofK
  lifts := by
    have h : LiftsOn (fun z => (c.gp z).det) c.rock :=
      ⟨fun x => (v.rock_gp.lifts.model x).det, fun _ hz _ hx =>
        (v.rock_gp.lifts.models hz hx).det⟩
    exact h.neg.sqrt.ofK
  deck hz hy := by rw [volume, volume, v.rock_gp.deck hz hy]

theorem rock [ArcTheory] : c.Rock where
  gp := v.rock_gp
  gp_inv := v.rock_gp.inv (fun _ => v.rock_det_price)
  met := v.rock_gp.complexify
  met_inv := v.rock_gp.complexify.inv (fun _ => v.rock_met_price)
  frame := v.rock_frame
  frame_inv d := (v.rock_frame d).inv (fun _ => v.rock_frame_price d)
  vol := v.rock_vol
  vol_inv := {
    price := fun hz => by simpa using (v.rock_vol_price hz).inv.price
    wide := fun hz => (v.rock_vol.wide hz).inv
      (fun _ hx => v.rock_vol_price (rock_move hz hx.2))
    lifts := v.rock_vol.lifts.inv (fun _ hz => (v.rock_vol_price hz).low.ne_zero)
    deck := fun hz hy => congrArg Inv.inv (v.rock_vol.deck hz hy)
  }
  close := v.rock_close
  det := v.rock_det
  pocket hz := v.rock_pocket hz

end Valid
end Chance

/-! ## Meridian arithmetic -/

namespace Chance

variable (c : Chance) (z : Place)

abbrev sharp (X : KV 4) := (c.gp z)⁻¹ *ᵥ X
abbrev meet (X Y : KV 4) := X ⬝ᵥ (c.sharp z Y)

abbrev fwd (d) := forward (c.gp z) d 0
abbrev head (d) := heading (c.gp z) d 0
abbrev aft (d) := counter (c.gp z) d

/-- Close to a multiple of a meridian heading. -/
def Aimed (X : KV 4) (d : Bool) (q : ℝ) :=
  ∃ t : K, ExactPrice q t ∧ Price (q + 0.3 * c.db) (X - t • c.head z d)

/-- Pillar at a point: good geometry for reading angles. -/
structure Pillar : Prop where
  close : Close (c.gp z)
  frame (d) : IsFrame (c.gp z) d
  dir (d) : IsDirection (c.gp z) d 0

variable {c z}

theorem Valid.pillar [MeridianTheory] (v : c.Valid) (hz : z ∈ c.rock) : c.Pillar z :=
  ⟨v.rock_close hz, MeridianTheory.isFrame (v.rock_close hz),
    fun d => MeridianTheory.isDirection (v.rock_close hz) d (by norm_num)⟩

namespace Pillar
variable (s : c.Pillar z) (d : Bool)
include s

theorem fwd_price : Price 0 (c.fwd z d) := Radar.forward_price (s.frame d)

theorem aft_price : Price 0 (c.aft z d) := fun i => (s.frame d).price i 1

theorem head_price : Price 0 (c.head z d) := Radar.heading_price s.close (s.frame d)

theorem cost_inv : Price 0 (c.gp z)⁻¹ := Radar.inverse_price (s.frame true)

theorem pair (i j : Fin 4) :
    (Geo.frame (c.gp z) d).col i ⬝ᵥ ((c.gp z) *ᵥ (Geo.frame (c.gp z) d).col j) =
      nullGram i j :=
  congrArg (fun M => M i j) ((mul_assoc ..).symm.trans (s.frame d).basis)

theorem head_dot_aft : c.head z d ⬝ᵥ c.aft z d = 1 := by
  unfold head heading
  rw [dotProduct_comm, dotProduct_neg]
  exact (congrArg Neg.neg (s.pair d 1 0)).trans (neg_neg 1)

theorem fwd_time : Low 0 (c.fwd z d 0) := by
  have h : -(0.01 : K) ≤ c.fwd z d 0 - 1 := (abs_le.mp ((s.frame d).bound 0 0)).1
  exact (show Low 0 (0.1 : K) by zprice []).of_abs_le
    (by rw [abs_of_pos (by norm_num : (0 : K) < 0.1)]; exact le_trans (by linarith) (le_abs_self _))

theorem turn : ExactPrice 0 (normT (c.gp z) ^ 2 / 2) := by
  -- aft is a priced multiple; head dot aft nonzero ensures turn not small
  have hp := s.aft_price true 0
  have ht := s.head_dot_aft true
  change Price 0 ((normT (c.gp z)^2 / 2) * c.fwd z false 0) at hp
  change _ ⬝ᵥ ((_ / 2) • c.fwd z false) = 1 at ht
  rw [dotProduct_smul, smul_eq_mul] at ht
  zprice [hp, ht, s.fwd_time false, s.fwd_price false, s.head_price true]

variable {X Y : KV 4} {p q : ℝ}

theorem price_sharp (h : Price p X) : Price p (c.sharp z X) :=
  (s.cost_inv.mulVec h).mono (zero_add _).symm.le

theorem price_meet (hx : Price p X) (hy : Price q Y) : Price (p + q) (c.meet z X Y) :=
  hx.dotZ (s.price_sharp hy)

theorem sharp_symm : ((c.gp z)⁻¹).IsSymm := Matrix.IsSymm.inv s.close.symm

theorem symm (X Y) : c.meet z X Y = c.meet z Y X := by
  unfold meet sharp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, s.sharp_symm.eq, dotProduct_comm]

theorem sq_add (X Y) : c.meet z (X + Y) (X + Y) =
    2 * c.meet z X Y + c.meet z X X + c.meet z Y Y := by
  unfold meet sharp
  rw [add_dotProduct, Matrix.mulVec_add, dotProduct_add, dotProduct_add]
  have e := s.symm Y X
  unfold meet sharp at e
  rw [e]; ring

theorem meet_head (Y) : c.meet z (c.head z d) Y = -(Y ⬝ᵥ c.fwd z d) := by
  rw [s.symm]
  unfold meet sharp head
  rw [(s.dir d).dual, dotProduct_neg]

end Pillar

namespace Aimed
variable {X Y : KV 4} {d : Bool} {q : ℝ}

theorem add (hx : c.Aimed z X d q) (hy : Price (q + 0.3 * c.db) Y) :
    c.Aimed z (X+Y) d q := by
  obtain ⟨_, e, h⟩ := hx
  exact ⟨_, e, by rw [add_sub_right_comm]; exact h.add hy⟩

variable (hx : c.Aimed z X d q) (s : c.Pillar z)
include hx s

theorem price : Price q X := by
  obtain ⟨_, e, h⟩ := hx
  simpa using (e.price.smul (s.head_price d)).add (h.mono
    (add_le_add_right (by xpay c.y.pos []) q))

theorem align :
    ExactPrice q (X ⬝ᵥ c.aft z d) ∧
    Price (q + 0.3 * c.db) (X - (X ⬝ᵥ c.aft z d) • c.head z d) := by
  obtain ⟨t, e, h⟩ := hx
  have a := h.dotZ (s.aft_price d)
  rw [add_zero, sub_dotProduct, smul_dotProduct, s.head_dot_aft, smul_eq_mul, mul_one] at a
  constructor
  · simpa using e.add (a.high (lt_add_of_pos_right _ (by xpay c.y.pos [])))
  · have b := a.smul (s.head_price d)
    rw [add_zero, sub_smul] at b
    simpa using h.sub b

theorem aft : ExactPrice q (X ⬝ᵥ c.aft z d) := (hx.align s).1

theorem facing : ExactPrice q (X ⬝ᵥ c.fwd z (!d)) := by
  have h := hx.aft s
  change ExactPrice _ (_ ⬝ᵥ (_ • c.fwd z (!d))) at h
  rw [dotProduct_smul, smul_eq_mul] at h
  zprice [s.turn, h]

theorem headed : Price (0.3 * c.db)
    ((X ⬝ᵥ c.aft z d)⁻¹ • X - c.head z d) := by
  obtain ⟨e, h⟩ := hx.align s
  have a := e.inv.price.smul h
  rwa [neg_add_cancel_left, smul_sub, inv_smul_smul₀ e.low.ne_zero] at a

theorem cross {r p : ℝ} (h : Price p Y)
    (g : ExactPrice r (Y ⬝ᵥ c.fwd z d)) (hpr : r < 0.3 * c.db + p) :
    ExactPrice (q + r) (c.meet z X Y) := by
  obtain ⟨t, e, k⟩ := hx
  have m := s.price_meet k h
  rw [add_assoc] at m
  have head : ExactPrice r (c.meet z (c.head z d) Y) := by rw [s.meet_head]; exact g.neg
  have a := (e.mul head).add (m.high (add_lt_add_right hpr q))
  unfold meet at a
  rwa [sub_dotProduct, smul_dotProduct, smul_eq_mul, add_sub_cancel] at a

theorem meet {p : ℝ} (hy : c.Aimed z Y (!d) p) :
    ExactPrice (q + p) (c.meet z X Y) :=
  hx.cross s (hy.price s) (by simpa using hy.facing s)
    (lt_add_of_pos_left _ (by xpay c.y.pos []))

end Aimed

variable {P : Covector} {d : Bool} {q : ℝ}

theorem base_of (s : c.Pillar z) (h : c.Aimed z (P z) d q)
    (h' : ∀ i, Price (q - (if d then 0.098 else 0.03) * c.ω) (c.dp i P z)) :
    c.RigBase d P q z := ⟨h.aft s, h.price s, h.headed s, h'⟩

theorem RigBase.aimed (h : c.RigBase d P q z) : c.Aimed z (P z) d q := by
  have a := h.gain.price.smul h.headed
  rw [smul_sub, smul_inv_smul₀ h.gain.low.ne_zero] at a
  exact ⟨_, h.gain, a⟩

theorem sq_exact (s : c.Pillar z) {X Y : KV 4}
    (h : ExactPrice q (c.meet z X Y)) (x : High q (c.meet z X X))
    (y : High q (c.meet z Y Y)) :
    ExactPrice q (c.meet z (X + Y) (X + Y)) := by
  have two : ExactPrice 0 (2 : K) := by zprice []
  rw [s.sq_add]
  exact ((show ExactPrice q _ by simpa only [zero_add] using two.mul h).add x).add y

end Chance

/-! ## Pairing a glow with a meridian -/

namespace Chance
variable {c : Chance} {z x : Place}

abbrev flare (c : Chance) (z : Place) (d) :=
  c.apex (mid z) ⬝ᵥ c.fwd z d

abbrev gKey (c : Chance) (z : Place) (d) := -c.ω + RoadRates.price (c.flare z d)

theorem Rock.fwd_change [ArcTheory] (r : c.Rock) (hz : z ∈ c.rock)
    (hx : Price (0.2 * c.ω) (x.2 - z.2)) (d) :
    Price (0.18 * c.ω) (c.fwd x d - c.fwd z d) := by
  have a := Rivets.delta_fee ((r.frame d).wide hz)
    (fun _ hy => (r.frame d).price (rock_move hz hy)) (by xpay c.y.pos []) hx
  intro i
  exact (a i 0).mono (by xpay c.y.pos [])

end Chance

namespace Gateway
variable {f : Gateway} {z x : Place} (geo : Glider.Geometry f)

include geo

theorem flare_fee (hz : f.GlowStage z) (d) : Low f.c.gleamFee (f.c.flare z d) :=
  (geo.apex (u := mid z) hz).meridian d

theorem gKey_le (hz : f.GlowStage z) (d) :
    f.c.gKey z d ≤ -f.c.ω + f.c.gleamFee :=
  let h := flare_fee geo hz d
  add_le_add_right ((RoadRates.exact_price h.ne_zero).price.le h) _

variable {G : Chance.Covector}

theorem Glint.facing (h : f.Glint G z) (hz : f.GlowStage z) (s : f.c.Pillar z) (d) :
    ExactPrice (f.c.gKey z d) (G z ⬝ᵥ f.c.fwd z d) := by
  obtain ⟨t, ht, e⟩ := h
  have k := flare_fee geo hz d
  have exact := RoadRates.exact_price k.ne_zero
  have low := exact.price.le k
  have a := ht.mul exact
  rw [zero_add, Chance.flare] at a
  have b := e.dotZ (s.fwd_price d)
  rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at b
  have val := a.add (b.high (low.trans_lt (by xpay f.c.y.pos [])))
  rw [add_sub_cancel] at val
  simpa only [inv_mul_cancel_left₀ (mon_pos _).ne'] using (ExactPrice.mon f.c.ω).inv.mul val

theorem Glare.facing [ArcTheory] (g : f.Glare G) (h : f.Glint G z) (hz : f.GlowStage z)
    (s : f.c.Pillar z) (r : f.c.Rock) (hx : Price (0.2 * f.c.ω) (x.2 - z.2)) (d) :
    ExactPrice (f.c.gKey z d) (G x ⬝ᵥ f.c.fwd x d) := by
  have hr : z ∈ f.c.rock := hz.mono (by xpay f.c.y.pos [])
  have hg := glow_move hz (hx.high (by xpay f.c.y.pos []))
  have k := gKey_le geo hz d
  have a := h.facing geo hz s d
  have b := (g.change hz hx).dotZ (s.fwd_price d)
  have e := (g.raw_price hg).dotZ (r.fwd_change hr hx d)
  rw [sub_dotProduct] at b
  rw [dotProduct_sub] at e
  have d' := (a.add (b.high (k.trans_lt (by xpay f.c.y.pos [])))).add
    (e.high (k.trans_lt (by xpay f.c.y.pos [])))
  rwa [add_sub_cancel, add_sub_cancel] at d'

end Gateway

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
