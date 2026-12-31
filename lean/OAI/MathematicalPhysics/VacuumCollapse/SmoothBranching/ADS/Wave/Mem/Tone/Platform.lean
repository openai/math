module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ToneDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Cloth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemFreight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeIncline
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS3.WaveMachineMainAzimuth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Station properties

Reflecting proof (ADS §hcell). We obtain the true cell data on
the large tube, still leaving the two scalar equations to be solved.
This is done through the principal solution and cell solver. We
also use the symmetry of these equations at the pole, the horizontal
non-rotating point, and on flipping inclination.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Platform

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Matrix

section

open ZoomCalc Ultra WGeo Hart Reel ClothCalc

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [RimTheory]
variable [Through] [Limit] [Selection] [Hart.Theory]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [GenericTheory] [ElemTheory] [KmanTheory]
variable [Stages] [CoverTheory] [ReleaseTheory] [SolTheory] [IrregularTheory]
variable [CellarTheory] [WardLaw] [WhiskLaw] [PressFrame]

-- Uniform parameters in this internal namespace.

set_option linter.unusedSectionVars false

/-! ## The seat -/

section

variable {p : Reel} (h : p.Reach) (α : K)
include h

theorem canvas : Canvas p.hue := (cloth h).light

theorem baseOK : p.BaseOK p.hue := Stages.base h (canvas h)

theorem stage : p.Stage p.bodyW (p.pose α) (α • p.wind) := Stages.stage h (cloth h) ..

theorem head : (p.front α).Head p.meter true := (stage h α).head

theorem hot : (p.front α).Hot false p.r p.sat (p.drift α) := (head h α).resolution.toHot

theorem ember : (p.front α).Ember false p.r (p.drift α) := ReleaseTheory.ember (hot h α)

theorem ready : (p.stem α).Ready false p.r := (ember h α).ready

theorem air : (p.stem α).toBud.Air := ⟨_,_,_,_, (ready h α).deck,le_rfl,(ready h α).fits⟩

theorem stop : (p.front α).Stop false p.r p.sat p.r (p.drift α) :=
  ⟨(hot h α).toSound,le_rfl,(ready h α).top,(hot h α).normal.toVisit⟩

theorem permit : (p.front α).Permit p.sat p.r 0 := ⟨.zero,fun n => (n rfl).elim⟩

theorem handy : (p.front α).Hardy false p.r p.sat (p.drift α) := by
  let M := p.meter
  have f := (head h α).resolution.near.light
  have ledger := (head h α).good.ledger
  refine ⟨hot h α,(stage h α).skew, f.price.mono ?_, f.f.mono ?_⟩
  · change M.a * c 18 ≤ _
    price [ledger]
  · change M.r - 100 * M.a * c 19 ≤ _
    price [ledger]

theorem half : (p.stem α).Half false p.r := IrregularTheory.half (handy h α)

theorem ears : (p.stem α).ears = p.wire 0 p.mass :=
  (ember h α).ears.trans (baseOK h).energy

theorem balance :
    ∑ i ∈ Finset.univ.erase 0, (p.front α).β i * (p.stem α).ears i = p.σ * p.j := by
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (baseOK h).balance
  change p.wire 1 Species.σ i * _ = _
  rw [ears h α, (baseOK h).energy, flag, wire, wire, wire]
  split
  · rfl
  · simp

theorem active (i) : (p.front α).Active i ↔ p.Active i := by
  change p.flag i ≠ 0 ↔ _
  rw [flag,wire]
  split
  · next a =>
    exact iff_of_true (by rw [Species.σ]; split <;> norm_num) a
  · exact iff_of_false (by simp) (by assumption)

theorem unit {i} (a : (p.front α).Active i) : |p.flag i| = 1 := by
  rw [flag,wire,ite_eq_left ((active h α i).mp a), Species.σ]
  split <;> norm_num

theorem sat : (p.front α).Active 0 ↔ p.ts ≠ 0 := by
  rw [active h α]
  exact (active_col .sat).trans (or_iff_right (not_not_intro rfl))

theorem ear (n : p.ts ≠ 0) : (p.stem α).ears 0 = 1 := by
  rw [ears h α]
  exact wire_col (i := .sat) (Or.inr n) _ _

theorem ts_exact (n : p.ts ≠ 0) : ExactPrice (p.sat-p.r) p.ts := by
  obtain ⟨_,q⟩ := exists_exact n
  simpa only [Reel.sat,exactPrice_iff_valZ.mp q,EReal.toReal_coe,add_sub_cancel_left]

theorem width {q} :
    (p.stem α).can.Fits q ↔ Low q p.ell ∧ (p.ts ≠ 0 → Low q (p.ts*p.ell)) := by
  refine ((CoverTheory.frame (stop h α) (permit h α)).view.fits _).trans ?_
  rw [sat h α,h.ell_price.low_iff]
  apply and_congr_right'
  refine imp_congr_right fun n => ?_
  rw [((ts_exact h n).mul h.ell_price).low_iff, sub_add_cancel]

theorem wind_eq : (p.front α).wind (p.front α).base = p.wind := (stage h α).wind

theorem wind_zero {i} (a : ¬(p.front α).Active i) : p.wind i = 0 :=
  ite_eq_right (mt (active h α i).mpr a)

theorem wind_price : Price (-3) p.wind := by
  have m : Low 0.1 p.ghost := by
    rw [ghost]
    split
    · exact (ExactPrice.mon _).low.mono (by price [])
    · exact (ts_exact h (by assumption)).low.mono (by price [h.sat_hi,h.r_lo])
  intro i
  rw [wind,wire]
  split
  · have k : Price (-0.3) (p.freq (shade i)) := by
      rw [freq]
      split
      · exact ((rounded_price _).price.div (m.pow 2)).mono (by norm_num)
      · exact (rounded_price _).price.mono (by norm_num)
    have v : Price 0 (shade i).σ := by rw [Species.σ]; split; exact Price.one.neg; exact .one
    exact ((v.mul k).div (h.ell_price.pow 2).low).mono (by price [h.r_hi])
  · exact .zero

theorem row : (p.pose α).rotate 2 = arr3 p.s 0 p.c :=
  (funext (vertical_az α p.frm)).trans (by rw [FrameCalc.matrix h]; rfl)

theorem w : (p.stem α).w = p.beta • axisZ := by
  have u : (p.pose α)⁻¹.rotate *ᵥ axisZ = arr3 p.s 0 p.c := by
    rw [KS3.rotate_inv,← row h α]
    ext
    simp [axisZ,Matrix.mulVec]
  change (p.pose α).rotate *ᵥ (p.beta • arr3 p.s 0 p.c) = _
  rw [← u, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← KS3.rotate_mul,
    mul_inv_cancel, KS3.rotate_one,Matrix.one_mulVec]

theorem W : (p.stem α).W = Prime.stem.W := by
  funext n
  change Prime.stem.W (KS2.rotate p.frm (KS2.rotate (p.pose α)⁻¹ n)) = _
  rw [Polar.rim.polar,Polar.rim.polar]
  change F ((p.frm.rotate *ᵥ ((p.pose α)⁻¹.rotate *ᵥ n.1)) 2) = _
  rw [Matrix.mulVec_mulVec,← KS3.rotate_mul,pose,mul_inv_rev,mul_inv_cancel_left,
    ← KS3.az_neg,KS3.az_mulVec]
  rfl

end

/-! ## Covariance -/

def paint (p : Reel) (α : K) := (p.front α).heat (p.drift α)

structure Match (p : Reel) (α : K) (q : Reel) (δ θ : K) : Prop where
  drift : q.drift δ = (p.drift α).turn θ
  target : q.target δ = (p.target α).turn θ
  heat : paint q δ = (paint p α).turn θ
  bud : (q.stem δ).toBud = (p.stem α).toBud.act
    (q.pose δ * KS3.az θ * (p.pose α)⁻¹) (δ • q.wind - α • p.wind + θ • p.wind)

theorem change_seat {p q : Reel} {α δ θ} (h : p.Reach) (g : q.Reach)
    (e : (p.front α).next θ (q.pose δ) (δ • q.wind) = q.front δ)
    (em : q.meter = p.meter) : Match p α q δ θ := by
  have a := CoverTheory.turns (stop h α) (permit h α) θ (q.pose δ) (δ • q.wind)
  have d : q.drift δ = (p.drift α).turn θ := by
    rw [drift, ← e, em]
    exact SolTheory.rotate (head h α) (by rw [e, ← em]; exact head g δ)
  refine ⟨d,?_,?_,?_⟩
  · rw [Reel.target, d, ← e]
    exact a.actual
  · rw [paint, d, ← e]
    exact a.knobs
  · rw [stem, d, ← e]
    have y := a.bud
    rw [wind_eq h] at y
    exact y

theorem geo_zero (a : GeoVec) : a.turn 0 = a := by
  funext i k
  fin_cases k <;> simp [GeoVec.turn]

theorem zero (z : Vars) : z.turn 0 = z := by
  simp [Vars.turn, geo_zero]

theorem stem_ext {s t : Stem} : s.toBud = t.toBud → s.can = t.can → s = t := by
  cases s; cases t; intro e h; cases e; cases h; rfl

section
variable {p : Reel} (h : p.Reach) (α : K)
include h

theorem own {δ θ}
    (vw : (KS3.az θ).rotate *ᵥ p.spin = p.spin)
    (field : ∀ n, p.bodyW (KS2.rotate (KS3.az (-θ)) n) = p.bodyW n)
    (base : (p.base p.hue).turn θ = p.base p.hue) : Match p α p δ θ :=
  change_seat h h (Seat.ext rfl rfl rfl rfl rfl rfl vw
    (funext fun n => show p.bodyW (KS2.rotate (KS3.az θ)⁻¹ n) = _ from
      by rw [← KS3.az_neg]; exact field n) rfl base) rfl

theorem rest (δ) : Match p α p δ 0 :=
  own h α (by rw [KS3.az_zero, KS3.rotate_one,Matrix.one_mulVec])
    (fun _ => by rw [neg_zero,KS3.az_zero,KS2.rotate_one]) (zero _)

theorem same_drift : p.drift α = p.drift 0 :=
  (rest h 0 α).drift.trans (zero _)

theorem same_paint : paint p α = paint p 0 :=
  (rest h 0 α).heat.trans (geo_zero _)

theorem same_knob : p.knob α = p.knob 0 :=
  congrFun (congrFun (same_paint h α) 1) 3

theorem turn (θ) : p.stem (α+θ) = (p.stem α).turn p.wind θ := by
  have a := rest h α (α+θ)
  have e : p.pose (α+θ) = KS3.az θ * p.pose α := by
    rw [pose,pose,add_comm, KS3.az_add,mul_assoc]
  refine stem_ext ?_ (Canopy.ext e rfl rfl rfl ?_)
  · rw [a.bud,e,KS3.az_zero,mul_one,mul_inv_cancel_right,add_smul,zero_smul,
      add_sub_cancel_left,add_zero]
    rfl
  · change ((p.front (α+θ)).can (p.target (α+θ))).f = _
    rw [a.target,zero]
    rfl

theorem same_stress : p.stress α = p.stress 0 := by
  have e := turn h 0 α
  rw [zero_add] at e
  rw [stress, e]
  exact (CellarTheory.solo (air h 0)).stress_turn _ _

end

/-! ## Vertical pole -/

theorem invariant {x : Vars} (h : x.Rest) (θ : K) : x.turn θ = x := by
  refine Vars.ext ?_ ?_ ?_ rfl rfl ?_ ?_
  · funext i j ψ
    exact (h.m i j _).trans (h.m i j ψ).symm
  · funext i j ψ
    exact (h.f i j _).trans (h.f i j ψ).symm
  · funext i j ψ
    exact (h.u i j _).trans (h.u i j ψ).symm
  · funext i k
    fin_cases k <;> simp [Vars.turn,GeoVec.turn,(h.geo i).1,(h.geo i).2]
  · simp [Vars.turn,h.harm]
    rfl

theorem turn_climb (p : Reel) (θ) (n) :
    climb p (KS2.rotate (KS3.az θ) n) =
      p.s * (K.cos θ * n.1 0 - K.sin θ * n.1 1) + p.c * n.1 2 := by
  simp [climb,KS2.rotate,KS3.az_mulVec]

section
variable {p : Reel} (h : p.Reach) (α : K) (s : p.s = 0)
include h s

theorem vertical (θ) : Match p α p α θ := by
  apply own h α
  · rw [KS3.az_mulVec]
    apply ext3 <;> simp [spin,s]
  · intro n
    rw [ClothCalc.bodyW h, ClothCalc.bodyW h, turn_climb, climb,
      s,zero_mul,zero_mul]
  · exact invariant ((baseOK h).flat
      (by simp [hue, axial h, E, s])) _

theorem pole : (p.stem α).Pole p.wind := by
  have e : p.pose α = KS3.az α := by rw [pose,(FrameCalc.frm_pole h s).2,mul_one]
  refine ⟨fun θ => ?_,⟨α,e⟩,fun {i} _ φ => ?_⟩
  · have u := (vertical h α s θ).bud
    rw [e, ← KS3.az_add,add_comm α θ,KS3.az_add,mul_inv_cancel_right,
      sub_self,zero_add] at u
    exact u.symm
  · change ((p.front α).can (p.target α)).f i φ =
      ((p.front α).can (p.target α)).f i 0
    conv_lhs => rw [(vertical h α s φ).target]
    simp [Menu.can,Vars.turn]

theorem vertical_stress : p.stress α = 0 := by
  have a := (pole h α s).axial
  have r := ready h α
  have t : (p.stem α).toBud.Tilt (-(c 24 : ℝ)) 0 p.wind := fun θ =>
    priceTilt_zero_iff.mpr (by rw [a,sub_self])
  have v := ((CellarTheory.sky r.deck le_rfl).tilt (by price []) r.fits r.price.1 t
    (fun _ _ => by rw [a]; exact r.fits)).2.1
  rw [zero_pow (by decide),priceTilt_zero_iff] at v
  exact v

end

/-! ## Half turns -/

theorem match_pi {p : Reel} {α} (a : Match p α p α K.pi) :
    paint p α 1 2 = 0 ∧ p.knob α = 0 := by
  have e := congrFun a.heat 1
  have v := congrFun e 2
  have u := congrFun e 3
  simp [GeoVec.turn] at v u
  change _ ∧ paint p α 1 3 = 0
  constructor
  · linarith
  · linarith

theorem axis (p : Reel) (h : p.Reach) (α) (v : Fin 3 → K) :
    ((p.pose α).rotate *ᵥ v) 2 = p.s * v 0 + p.c * v 2 := by
  simp [Matrix.mulVec,row h,dotProduct,Fin.sum_univ_three]

theorem pi_stress {p q : Reel} {α} (h : p.Reach) (g : q.Reach)
    (a : Match p α q α K.pi) :
    ∃ v : Fin 3 → K,
      p.stress α = p.s * v 0 + p.c * v 2 ∧
      q.stress α = -q.s * v 0 + q.c * v 2 := by
  let vector (x : Bud) := Through.stressVec x.ρ x.impact
  let t := vector (p.stem α).toBud
  refine ⟨(p.pose α)⁻¹.rotate *ᵥ t,?_,?_⟩
  · rw [← axis p h α,Matrix.mulVec_mulVec,← KS3.rotate_mul,mul_inv_cancel,KS3.rotate_one,
      Matrix.one_mulVec]
    rfl
  · change Through.stressVec (q.stem α).toBud.ρ (q.stem α).toBud.impact 2 = _
    rw [a.bud,PressFrame.act (air h α),KS3.rotate_mul,KS3.rotate_mul,
      ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec, axis q g α,KS3.az_mulVec]
    simp [t,vector]

section
variable {p : Reel} (h : p.Reach) (α : K)
include h

theorem horizontal_zero (w : p.w = 0) (e : p.c = 0) :
    p.knob α = 0 ∧ p.stress α = 0 := by
  have a : Match p α p α K.pi := by
    apply own h α
    · simp [spin,beta,w]
    · intro n
      rw [ClothCalc.bodyW h,ClothCalc.bodyW h]
      convert Polar.rim.even (ClothCalc.unit h n) using 2
      rw [turn_climb]; simp [climb,e]
    · exact (baseOK h).half
  obtain ⟨v,v1,v2⟩ := pi_stress h h a
  simp [e] at v1 v2
  exact ⟨(match_pi a).2, by linarith⟩

theorem flip_match (g : {p with s := -p.s}.Reach) : Match p α {p with s := -p.s} α K.pi := by
  have cv : {p with s := -p.s}.hue = p.hue := by
    rw [hue,hue,axial g,axial h]
    funext φ
    change F (-p.s * K.cos φ) / _ = _
    rw [neg_mul,← Polar.Z,Polar.rim.even (Polar.unitZ (unit_s h) φ)]
    rfl
  apply change_seat h g
  · refine Seat.ext rfl rfl rfl rfl rfl rfl ?_ ?_ rfl ?_
    · change (KS3.az K.pi).rotate *ᵥ p.spin = {p with s := -p.s}.spin
      rw [KS3.az_mulVec]
      apply ext3 <;> simp [spin,beta]
    · funext n
      change p.bodyW (KS2.rotate _ n) = {p with s := -p.s}.bodyW n
      rw [ClothCalc.bodyW h,ClothCalc.bodyW g,← KS3.az_neg,turn_climb]
      simp [climb]
    · change (p.base p.hue).turn K.pi = {p with s := -p.s}.base {p with s := -p.s}.hue
      rw [(baseOK h).half,cv,(baseOK h).flip]
  · simp only [meter,inclination,size,abs_neg]; rfl

theorem flip (g : {p with s := -p.s}.Reach) :
    {p with s := -p.s}.stress α = p.stress α := by
  obtain ⟨v,v1,v2⟩ := pi_stress h g (flip_match h α g)
  rw [v1,v2]
  simp only [neg_neg]

end

/-! ## Clearing the other columns -/

section
variable {p : Reel} (h : p.Reach) (α : K)
include h

theorem focal {i} (pin : (p.front α).Pin i) : i = 1 := by
  have a : (i.val : K) = 1 := pin.2.symm.trans (unit h α pin.1)
  have b : i.val = 1 := by exact_mod_cast a
  have n : 1 < Loom.nclr := by have := Loom.nclr_ge; omega
  exact Fin.ext (by simp [b,Nat.mod_eq_of_lt n])

theorem idle {i} (n : i ≠ 1) : paint p α i = 0 := (ember h α).idle (mt (focal h α) n)

theorem early : paint p α 1 0 = 0 ∧ paint p α 1 1 = 0 := (ember h α).ordinary rfl _

local notation "x" => p.stem α

theorem equation : (x).G +
    (paint p α 1 2 • (x).geoCol 1 2 + p.knob α • (x).geoCol 1 3) = 0 := by
  have a : (x).G + (x).cols { (0:Aux) with geo := paint p α } = 0 := (ember h α).G
  simp only [Stem.cols,Aux.zero_phase,Pi.zero_apply,zero_smul,add_zero] at a
  rw [Finset.sum_eq_single 1] at a
  · rw [Fin.sum_univ_four,(early h α).1,(early h α).2] at a
    simp only [zero_smul,zero_add] at a
    exact a
  · intro i _ n
    simp [idle h α n]
  · simp

theorem ward (a) : cross3 a (p.beta • axisZ) ⬝ᵥ (x).toBud.Ω + whisk a Prime.stem.W (x).ρ +
    (paint p α 1 2 * (a ⬝ᵥ (x).body 0) + p.knob α * (a ⬝ᵥ (x).body 1)) = 0 := by
  have z : budPair (x).lam _ ((x).X.rTurn a) = 0 :=
    (congrArg (fun r => budPair (x).lam r _) (equation h α)).trans (budPair_bilinear.zero_left _)
  have t := (WardLaw.tests (ready h α) le_rfl).turn (ready h α).pin_one
  rw [budPair_bilinear.add_left,budPair_bilinear.add_left,budPair_bilinear.smul_left,
    budPair_bilinear.smul_left,WhiskLaw.turn (air h α),t,t,w h α,W h α] at z
  exact z

theorem two : paint p α 1 2 = 0 := by
  by_cases s : p.s = 0
  · exact (match_pi (vertical h α s K.pi)).1
  have v : cross3 axisZ (p.beta • axisZ) = 0 := by
    apply ext3 <;> simp [cross3,axisZ]
  have a : whisk axisZ Prime.stem.W (x).ρ = 0 := by
    simp [whisk,axisZ,Polar.kR,kRframe,cross3,Pi.single_apply]
  have b (i) : axisZ ⬝ᵥ (x).body i = arr3 p.s 0 p.c i := by
    rw [← row h α,axisZ,single_dotProduct,one_mul]
    rfl
  have t := ward h α axisZ
  rw [v,zero_dotProduct,a,b,b] at t
  change (0:K) + 0 + (_*p.s + _*0) = 0 at t
  simpa [s] using t

theorem gap : (x).G + p.knob α • (x).geoCol 1 3 = 0 := by
  simpa only [two h α,zero_smul,zero_add] using equation h α

theorem gust : p.knob α = p.gust := by
  let a : Fin 3 → K := Pi.single 1 (-1)
  have b : a ⬝ᵥ (p.stem 0).body 1 = -1 := by
    rw [show a = Pi.single 1 (-1) from rfl,single_dotProduct]
    change _ * (p.pose 0).rotate 1 1 = _
    simp [pose,KS3.az_zero,FrameCalc.matrix h]
  have v : cross3 a (p.beta • axisZ) = Pi.single 0 (-p.beta) := by
    apply ext3 <;> simp [cross3,a,axisZ]
  have t := ward h 0 a
  rw [v,single_dotProduct,two h,b,zero_mul,zero_add,mul_neg_one,← sub_eq_add_neg] at t
  rw [same_knob h,Reel.gust]
  exact (sub_eq_zero.mp t).symm

theorem dial (a : p.knob 0 = 0) :
    (p.front α).Dial false p.r p.sat (p.drift α) := by
  apply (head h α).dial
  apply (ember h α).silent.mp
  funext i
  by_cases n : i = 1
  · subst i
    funext k
    fin_cases k
    · exact (early h α).1
    · exact (early h α).2
    · exact two h α
    · exact (same_knob h α).trans a
  · exact idle h α n

theorem station : p.Station α where
  reach := h
  cloth := cloth h
  canvas := canvas h
  base := baseOK h
  axial := congrFun (axial h)
  stage := stage h α
  head := head h α
  resolution := (head h α).resolution
  hot := hot h α
  ears := ears h α
  balance := balance h α
  mass := (ember h α).mass.trans (baseOK h).mass
  w := w h α
  W := W h α
  active := active h α
  sat := sat h α
  ears_sat := ear h α
  flag := unit h α
  width := width h α
  wind i := by rw [← wind_eq h α]; exact (hot h α).wind_even i
  wind_zero := wind_zero h α
  wind_price := wind_price h
  ready := ready h α
  turn := turn h α
  drift := same_drift h α
  stress := same_stress h α
  knob := same_knob h α
  gap := gap h α
  gust := gust h α
  pole := pole h α
  pole_zero s := ⟨(match_pi (vertical h α s K.pi)).2,vertical_stress h α s⟩
  half_zero := horizontal_zero h α
  flip := flip h α
  dial := dial h α
  half := half h α
  perfect a := (ReleaseTheory.playbook (dial h α a) (half h α)).perfect

end

/-! ## Joint families -/

section

variable {P R : Type} [Reps P R] {p : P → Reel} {α : P → K} {U : Set P}
variable (h : ∀ t ∈ U, (p t).Reach) (l : LiftsOn p U)
include h l

theorem joint_wind : LiftsOn (fun t => (p t).wind) U := by
  let s t := (p t).seat (p t).bodyW 1 0
  have j : Seat.Joint s U := (Stages.joint (thread h l) (.const _) (.const _)).joint
  suffices a : LiftsOn (fun t => (s t).wind (s t).base) U from
    a.congr (fun t ht => (Stages.stage (h t ht) (cloth (h t ht)) 1 0).wind)
  refine LiftsOn.pi fun i => LiftsOn.div ?_ (j.menu.ell.pow 2)
    (fun t ht => pow_ne_zero _ (h t ht).ell_pos.ne')
  exact GenericAPI.FubiniTheory.integralZ_finite
    (((j.menu.β.apply i).comp LiftsOn.id.fst (fun _ ht => ht.1)).mul
      ((j.base.f i 0).mono (fun _ ht => ht.1)))

variable (a : LiftsOn α U)
include a

theorem joint_head : Seat.HeadJoint (fun t => (p t).front (α t)) (fun t => (p t).meter) U true :=
  Stages.joint (thread h l)
    ((KS3.lifts_az.comp a (fun _ _ => trivial)).mul (FrameCalc.lifts_frm h l))
    (a.smul (joint_wind h l))

theorem chorus :
    Seat.Chorus U (fun t => (p t).front (α t)) false (fun t => (p t).r) (fun t => (p t).sat)
      (fun t => (p t).drift (α t)) := by
  have b := joint_head h l a
  constructor
  · intro _ _ f j v _ e
    exact b.returner_joint (fun t ht => ⟨e,f t ht,v t ht⟩) j
  · intro _ _ f m j v
    exact IrregularTheory.joint b.joint (SolTheory.joint b)
      (fun t ht => ⟨_,_,handy (h t ht) _⟩) j (fun t ht => ⟨f t ht,m t ht,v t ht⟩)

theorem joint : Reel.Joint p α U := by
  have f := joint_head h l a
  have v := SolTheory.joint f
  have b := CoverTheory.joint (fun t ht => ⟨_,_,_,stop (h t ht) _,permit (h t ht) _⟩)
    f.joint v (.const 0)
  have j : Stem.Joint (fun t => (p t).stem (α t)) U := b.2.1
  have e := CellarTheory.joint (fun t ht => air (h t ht) _) j.bud
    (fun t ht => (ready (h t ht) _).price.1)
  refine ⟨joint_wind h l,f.joint,v,j,e.2.2.1,(b.2.2.1.apply 1).apply 3,?_⟩
  intro _ _ silent ju price fits lock
  exact ReleaseTheory.joint (fun t ht => dial (h t ht) _ (silent t ht))
    (fun t ht => half (h t ht) _) f.joint v (chorus h l a) fits ju price (by simp)

end

/-! ## Analytic paths -/

section

variable {A : Type} [Arcs A] [AddCommGroup A] [Module K A] [Prices A] [Gauze A]
variable {r s : ℝ} {f : K → A}

theorem mono (h : Delay r f) (l : r ≤ s) : Delay s f :=
  Gauze.arc (fun e => Delay.mono (f := fun t => e (f t)) (e.arc h) l)

theorem close {t} (h : After f) (p : ∀ t ∈ delta, Price (-10) (f t)) (d : t ∈ delta) :
    Price 300 (f (mon 1000*t) - f 0) := by
  apply Gauze.price
  intro e
  have u : 50*flare ≤ 100 := by unfold flare; price []
  have a : Delay (50*flare) (fun t => e (f t)) := e.arc h
  rw [e.sub,show (1000:ℝ)=100+900 by norm_num]
  exact ((a.mono u).price (by norm_num) (fun t ht => e.price (p t ht)) (by norm_num) d).mono
    (by norm_num)
end

theorem wires {p q : Reel} (s : p.ts = q.ts) {X : Type} (o : X) (f : Species → X) :
    p.wire o f = q.wire o f := by
  funext i
  have e : p.Active i ↔ q.Active i := by simp only [Active, used, s]
  by_cases hi : q.Active i
  · rw [wire,wire, ite_eq_left (e.mpr hi), ite_eq_left hi]
  · rw [wire,wire, ite_eq_right (hi ∘ e.mp), ite_eq_right hi]

theorem tags {p q : Reel} (l : p.ell = q.ell) (s : p.ts = q.ts) (α β : K) :
    p.wind = q.wind ∧
    (p.front α).β = (q.front β).β ∧
    (p.front α).flag = (q.front β).flag ∧
    (p.front α).sign = (q.front β).sign := by
  refine ⟨?_, wires s 1 _, wires s 0 _, wires s 1 _⟩
  have e : p.freq = q.freq := by
    funext i
    simp only [Reel.freq, ghost, s]
  rw [wind, wind, l, e, wires s]

variable {p : K → Reel} (h : Sweep 3 p)
include h

section
variable (α : K)

theorem head_arc : Seat.HeadArc (fun t => (p (mon flare*t)).front α) (p 0).meter true :=
  Stages.arc (loop h) (fun t => (p (mon flare*t)).pose α)
    (fun t => α • (p (mon flare*t)).wind)

theorem after_base : After (fun t => ((p t).front α).base) :=
  mono (r := flare) (s := 50*flare) (f := fun t => ((p t).front α).base)
    (head_arc h α).base (by linarith [flare_pos])

theorem after_drift : After (fun t => (p t).drift α) := by
  have a : Delay (flare+40*flare) (fun t => ((p t).front α).solve (p 0).meter) :=
    Delay.accumulate _ _ ((head_arc h α).arc (a := mon (40*flare)) (.mon _))
  have b : After (fun t => ((p t).front α).solve (p 0).meter) :=
    mono a (by linarith [flare_pos])
  unfold After
  apply Arc.congr b
  intro t ht
  change _ = (p _).drift α
  rw [drift,Stages.sweep_meter h _ (patch_subset (mul_mem_patch ht))]

theorem frm_arc : Arc (fun t => (p t).frm) := FrameCalc.arc_frm h.reach h.s.arc h.c.arc

theorem spin_arc : Arc (fun t => (p t).spin) := by
  have a : Arc (fun t => arr3 (p t).s 0 (p t).c) := by
    intro i; fin_cases i
    · exact h.s.arc
    · exact .const 0
    · exact h.c.arc
  exact (h.σ.arc.mul h.w.arc).smul a

omit h in
theorem arc_apply₂ (m : KS3 → KS3 → KS3) (t : TightZ (fun x : KS3 × KS3 => m x.1 x.2))
    {f g : K → KS3} (a : Arc f) (b : Arc g) : Arc (fun u => m (f u) (g u)) :=
  t.arc (a.pair b)

omit h in
theorem arc_mul {f g : K → KS3} (a : Arc f) (b : Arc g) : Arc (fun t => f t * g t) :=
  arc_apply₂ (· * ·) KGeom.tightZ_ks3_mul a b

theorem step (t) (ht : t ∈ patch) :
    Price (a₁ * SmoothBranching.ADS.c 16) (((p t).front α).base.f - ((p 0).front α).base.f) := by
    have d := (mem_patch.mp ht).div (ExactPrice.mon flare).low
    have k := (head_arc h α).step _ (d.mono (show 0 ≤ _ by linarith [flare_pos]))
    rw [mul_zero,mul_div_cancel₀ _ (mon_pos _).ne'] at k
    exact k.2.2.1

theorem path : Reel.Path p α where
  loop := loop h
  hue := hue_fog h
  slope := slope_fog h
  baseFog := Stages.base_fog h (fun t ht => canvas (h.reach t ht)) (hue_fog h)
  wind t ht := (tags (h.ell t ht) (h.ts t ht) α α).1
  marks t ht := by
    obtain ⟨a,b,v,s⟩ := tags (h.ell t ht) (h.ts t ht) α α
    rw [Seat.marks,Seat.marks,b,v,s,wind_eq (h.reach t ht),
      wind_eq (h.reach 0 zero_mem_delta),a]
    exact Prod.ext (h.ell t ht) rfl
  base := after_base h α
  drift := after_drift h α
  step := step h α
  pose := arc_mul (.const (KS3.az α)) (frm_arc h)
  spin := spin_arc h

end

omit h in
theorem high_apply₂ (m : KS3 → KS3 → KS3) (t : TightZ (fun x : KS3 × KS3 => m x.1 x.2))
    {a b c d : KS3} {r} (r0 : 0 ≤ r) (e : High r (a.1 - c.1)) (f : High r (b.1 - d.1)) :
    High r ((m a b).1 - (m c d).1) := by
  have ea : a ∈ kBall r c := KSph.mem_kBall_iff.mpr (mem_disc.mpr e)
  have fb : b ∈ kBall r d := KSph.mem_kBall_iff.mpr (mem_disc.mpr f)
  have z : m a b ∈ kBall r (m c d) :=
    t.mapsTo r0 (c,d) trivial (show (a,b) ∈ kBall r (c,d) from mem_kBall_prod.mpr ⟨ea,fb⟩)
  exact mem_disc.mp (KSph.mem_kBall_iff.mp z)

section

variable {α : K → K} (a : Arc α) (b : ∀ t ∈ delta, Price 500 (α t - α 0))

local notation "q" t:arg => p (mon 1000 * t)
local notation "s" t:arg => Reel.front (q t) (α t)
local notation "z" t:arg => Reel.drift (q t) (α t)

theorem shrink_mem {t} (d : t ∈ delta) : mon 1000 * t ∈ delta := Delay.mem (by norm_num) d

theorem shrink_reach {t} (d : t ∈ delta) : (q t).Reach := h.reach _ (shrink_mem h d)

theorem shrink_frm : Arc (fun t => (q t).frm) :=
  Delay.of_arc (frm_arc h).ksph_val (by norm_num : (0:ℝ) ≤ 1000)

theorem shrink_meter {t} (d : t ∈ delta) : (q t).meter = (p 0).meter :=
  Stages.sweep_meter h _ (shrink_mem h d)

theorem stable {t} (d : t ∈ delta) :
    (q t).wind = (q 0).wind ∧
    (s t).β = (s 0).β ∧ (s t).flag = (s 0).flag ∧ (s t).sign = (s 0).sign := by
  rw [mul_zero]
  exact tags (h.ell _ (shrink_mem h d)) (h.ts _ (shrink_mem h d)) _ _

theorem width_const {t} (d : t ∈ delta) : (q t).ell = (q 0).ell := by
  rw [mul_zero,h.ell _ (shrink_mem h d)]

omit h in
theorem shrink_after {f : K → Vars} (e : After f) : Delay 1000 f :=
  mono (r := 50*flare) e (by unfold flare; price [])

theorem shrink_drift : Arc (fun t => z t) :=
  Arc.congr (shrink_after (after_drift h 0)).arc
    (fun _ ht => (same_drift (shrink_reach h ht) _).symm)

include a b

theorem shrink_pose : Arc (fun t => (q t).pose (α t)) :=
  arc_mul (KS3.arc_az a (fun t ht => (b t ht).mono (by norm_num))) (shrink_frm h)

omit h a b in
theorem seat_arc {q₀ : K → Seat} :
    Arc (fun t => (q₀ t).ell) →
    Arc (fun t => (q₀ t).frm) →
    Arc (fun t => (q₀ t).flag) →
    Arc (fun t => (q₀ t).τ) →
    Arc (fun t => (q₀ t).β) →
    Arc (fun t => (q₀ t).sign) →
    Arc (fun t => (q₀ t).w) →
    Arc (fun t => (q₀ t).W) →
    Arc (fun t => (q₀ t).χ) →
    Arc (fun t => (q₀ t).base) → Arc q₀ :=
  fun l f g t u v w y i j => ⟨⟨l,f,g,t,u,v,w,y,i⟩,j⟩

omit h a b in
theorem front_base (r : Reel) (θ : K) : (r.front θ).base = r.base r.hue := rfl

theorem shrink_seat : Arc (fun t => s t) := by
  have j {t} (ht : t ∈ delta) := stable (α := α) h ht
  have k : Arc (fun t => (q t).wind) :=
    (Arc.const (q 0).wind).congr (fun _ d => (j d).1.symm)
  refine seat_arc ?_ (shrink_pose h a b) ?_ (.const 0) ?_ ?_ ?_ ?_ (a.smul k)
    (Arc.congr (show Arc (fun t => ((q t).front 0).base) from
      shrink_after (after_base h 0))
      (fun t _ => (front_base (q t) 0).trans (front_base (q t) (α t)).symm))
  · exact (Arc.const _).congr (fun _ d => (width_const h d).symm)
  · exact (Arc.const _).congr (fun _ d => (j d).2.2.1.symm)
  · exact (Arc.const _).congr (fun _ d => (j d).2.1.symm)
  · exact (Arc.const _).congr (fun _ d => (j d).2.2.2.symm)
  · exact Delay.of_arc (spin_arc h) (by norm_num : (0:ℝ) ≤ 1000)
  · exact fun n => (arc_bodyW h n).mono (by norm_num : (2:ℝ) ≤ 1000)

omit a in
theorem pose_close {t} (d : t ∈ delta) : Price 300 ((s t).frm.1 - (s 0).frm.1) := by
  have u : High 300 ((q t).frm.1 - (q 0).frm.1) := by
    have v := (Delay.zero_iff.mpr (frm_arc h).ksph_val).price le_rfl
      (p := 0) (fun _ _ => KSph.price_zero _) (by norm_num : (0:ℝ) ≤ 1000) d
    rw [zero_add] at v
    rw [mul_zero]
    exact v.high (by norm_num)
  exact (high_apply₂ (· * ·) KGeom.tightZ_ks3_mul (by norm_num)
    ((KS3.price_sub_az (b t d)).high (by norm_num : (300:ℝ) < 500)) u).price

omit a in
theorem motion {t} (d : t ∈ delta) : Price 300 ((s t).motion (z t) - (s 0).motion (z 0)) := by
  have e := stable (α := α) h d
  refine ⟨?_,pose_close h b d,?_,?_,?_,?_,?_⟩
  · change Price _ ((q t).ell - (q 0).ell)
    rw [width_const h d,sub_self]; exact .zero
  · change Price _ ((0 : Word) - 0)
    rw [sub_self]; exact .zero
  · change Price _ ((s t).β - (s 0).β)
    rw [e.2.1,sub_self]; exact .zero
  · change Price _ (α t • (q t).wind - α 0 • (q 0).wind)
    rw [← e.1,← sub_smul]
    exact ((b t d).smul (wind_price (shrink_reach h d))).mono (by norm_num)
  · rw [mul_zero]
    exact (close (after_base h 0) (fun u du => (hot (h.reach u du) 0).rough.1) d).2.1
  · change Price _ ((z t).f - (z 0).f)
    rw [same_drift (shrink_reach h d),same_drift (shrink_reach h zero_mem_delta),mul_zero]
    exact (close (after_drift h 0)
      (fun u du => (handy (h.reach u du) 0).hardy_price.mono
        (by change _ ≤ a₁ * c 18; price [])) d).2.1

theorem micro : Arc (fun t => (q t).stem (α t)) := by
  have v t (d : t ∈ delta) :
      (s t).Stop false (p 0).meter.r (p 0).meter.sat (p 0).meter.r (z t) ∧
      (s t).Permit (p 0).meter.sat (p 0).meter.r 0 := by
    rw [← shrink_meter h d]
    exact ⟨stop (shrink_reach h d) _,permit (shrink_reach h d) _⟩
  have e i : Arc (fun t => |(s t).β i|) :=
    (Arc.const |(s 0).β i|).congr (fun _ d => by rw [(stable (α := α) h d).2.1])
  exact (CoverTheory.arc v (shrink_seat h a b) (shrink_drift h)
    (.const 0) e (fun _ d => motion h b d)).1

end

omit h in
public theorem deck : Deck :=
  ⟨station,joint,path,fun e a b => micro e a b⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Tone.Platform.deck

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Platform
