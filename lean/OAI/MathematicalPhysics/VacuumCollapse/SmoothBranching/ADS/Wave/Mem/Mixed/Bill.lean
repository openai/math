module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment

/-!
# Pricing the mixed residual (ADS hcell)

* Interaction estimates with whole mixed rows, keeping the tester local
  for a power gain.
* Comparison for the kinetic terms; the same gain.
* Sum over labels, showing all that's left is to prove essentially
  algebraic identities (`Desk.Account`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped ZoomCalc.KGrow

open ZoomCalc Pack Hunt
open scoped Matrix ComplexConjugate

/-!
## The mixed-slot kernels

Integrate `Office` estimates in one leg. We retain label resolution:
the mixed input even here is a whole row of a sheaf, and we have
one formula for a box for any two pure labels, rather than just
those surviving after pairing. To obtain the differential we'll
have to sum over labels as well.
-/

section

open Stitch

section
variable [Zoom]

/-- Functional suitable for one shutter expansion. -/
structure Fold (F : Rad → KC) : Prop where
  add {x y} : RadNice x → RadNice y → F (x+y) = F x + F y
  scale {x} : RadNice x → ∀ a : K, F (a • x) = a • F x
  lifts {f : K → Rad} : Gang f Set.univ → Lifts (fun t => F (f t))
  pass {f x} : Spray circleZ f x → F x = ∫ᶻ t, F (f t) ∂circleZ

namespace Fold
variable {F G : Rad → KC}

theorem zero (h : Fold F) : F 0 = 0 := by simpa using h.scale RadNice.locus.zero 0

theorem sub (h : Fold F) (k : Fold G) : Fold (fun x => F x - G x) where
  add hx hy := by rw [h.add hx hy,k.add hx hy,add_sub_add_comm]
  scale hx a := by rw [h.scale hx,k.scale hx,smul_sub]
  lifts p := (h.lifts p).sub (k.lifts p)
  pass p := by rw [h.pass p,k.pass p,integralZ_sub]

theorem smul (h : Fold F) (a : K) : Fold (fun x => a • F x) where
  add hx hy := by rw [h.add hx hy,smul_add]
  scale hx b := by rw [h.scale hx,smul_comm]
  lifts p := (.smul (.const _) (h.lifts p))
  pass p := by rw [h.pass p,integralZ_smul]

variable [Mill] {x y z t : Rad} {A : Form}

theorem kip (hz : RadNice z) : Fold (kip2 z) where
  add _ _ := kip2_add_right ..
  scale _ _ := kip2_real_right ..
  lifts p := liftsOn_kip2 (Gang.const hz).lifts p.lifts (fun _ _ a hn _ =>
    hz.choose_spec.band.support a hn)
  pass p := by
    rw [← kip2_conj_symm,p.kip hz.ess.softZ.lifts,conj_integralZ]
    simp only [kip2_conj_symm]

theorem fst (g : BoxCore A) (hy : RadNice y) (hz : RadNice z) (ht : RadNice t) :
    Fold (fun x => A x y z t) :=
  ⟨(g.fst hy hz ht).add,(g.fst hy hz ht).smulK,
    fun p => lifts_form g p (.const hy) (.const hz) (.const ht),fun p => p.one g hy hz ht⟩

theorem snd (g : BoxCore A) (hx : RadNice x) (hz : RadNice z) (ht : RadNice t) :
    Fold (fun y => A x y z t) :=
  ⟨(g.snd hx hz ht).add,(g.snd hx hz ht).smulK,
    fun p => lifts_form g (.const hx) p (.const hz) (.const ht),fun p => p.two g hx hz ht⟩

theorem fourth (g : BoxCore A) (hx : RadNice x) (hy : RadNice y) (hz : RadNice z) :
    Fold (fun t => A x y z t) :=
  ⟨(g.fourth hx hy hz).add,(g.fourth hx hy hz).smulK,
    fun p => lifts_form g (.const hx) (.const hy) (.const hz) p,fun p => p.four g hx hy hz⟩

end Fold
end

namespace Desk
variable [Request] [Design] [Block] [Loom] [Through]
variable {D : Desk} {w u v v' : Word} {e : Bool} {φ : K} {x y z : Rad} {F : Rad → KC}

theorem Angular.add {p q} (h : D.Angular φ p) (k : D.Angular φ q) :
    D.Angular φ (p+q) :=
  ⟨h.1.add k.1,fun n => (h.2 n).add (k.2 n)⟩

abbrev cost (D : Desk) := D.r + D.A*c 18/4

theorem Angular.cheap {p} (h : Price (2.5*D.r) p) : D.Angular φ p :=
  ⟨h.mono (by price [D.budget]),fun _ => h⟩

variable [Mill] [TubeTheory]

theorem Chip.money (h : D.Chip w e x) (px : Price 0 (D.film x))
    (hf : Fold F) (localize : ∀ {ψ y}, D.Lobe w e ψ y → D.Angular (ψ-φ) (F y)) :
    Price D.cost (F x) := by
  let y θ := D.bit D.reed x θ 0 + D.bit D.reed x θ 1
  let g := 2*K.pi/D.ell
  have b θ j := h.lobe D.reed_glass px θ j
  have n θ j := (b θ j).toChip.band
  have ny θ : RadBand auxTop (y θ) := RadBand.locus.add (n θ 0) (n θ 1)
  have l {U} : Gang y U := ⟨((h.lifts_bit D.reed_glass 0).add
    (h.lifts_bit D.reed_glass 1)).restrict _,_,fun _ _ => ny _⟩
  have nz : g ≠ 0 := div_ne_zero K.two_pi_pos.ne' D.ell_pay.ne_zero
  have p : Spray circleZ y (g⁻¹ • x) := by
    refine ⟨l,(h.smul _).band.nice, fun z => ?_⟩
    exact
      ((congrArg (g⁻¹ • ·) (h.expand z)).symm.trans (inv_smul_smul₀ nz _))
  have a θ : D.Angular (θ-φ) (F (y θ)) := by
    rw [show F (y θ) = _ from hf.add (n θ 0).nice (n θ 1).nice]
    exact (localize (b θ 0)).add (localize (b θ 1))
  have q := D.angular_estimate (hf.lifts l) a
  rw [← hf.pass p,hf.scale h.band.nice] at q
  have wg : Price (-D.r) g := by unfold g; kgrow [D.ell_pay]
  rw [← smul_inv_smul₀ nz (F x)]
  exact (wg.smul q).mono (by price [])

theorem Sheet.money (h : D.Sheet w x) (px : Price 0 (D.film x)) (φ : K)
    (hf : Fold F) (localize : ∀ {e ψ y}, D.Lobe w e ψ y → D.Angular (ψ-φ) (F y)) :
    Price D.cost (F x) :=
  (h.split (P := fun x => RadNice x ∧ Price D.cost (F x)) px
    ⟨RadNice.locus.zero, hf.zero.symm ▸ (Price.zero : Price D.cost (0 : KC))⟩
    (fun hx hy => ⟨RadNice.locus.add hx.1 hy.1,
      by rw [hf.add hx.1 hy.1]; exact hx.2.add hy.2⟩)
    (fun c p => ⟨c.band.nice,c.money p hf localize⟩)).2

omit [Mill] in
theorem lamp_nice (D : Desk) (v) : RadNice (D.lamp.X v) := by
  by_cases hz : D.lamp.X v = 0
  · rw [hz]; exact RadNice.locus.zero
  have g := D.good_top (D.ready.fits.X.shot hz) false
  obtain ⟨s,t,hs,ht,eq⟩ := D.ready.fits.X.tube v _ D.ready.top (.inr D.ready.full)
  rw [eq]; exact RadNice.locus.add (hs.rad g).nice (ht.rad g).nice

omit [TubeTheory] [Mill] in
theorem factor_lit {k} (labels : u = w → v' = v)
    (ne : D.factor k w e φ u v ≠ 0) :
    D.lamp.X v ≠ 0 ∧ D.lamp.X v' ≠ 0 := by
  unfold factor at ne
  split at ne
  · rename_i eq
    have a := D.slipTab_ne (right_ne_zero_of_mul ne)
    exact ⟨a,(labels eq) ▸ a⟩
  · exact (ne rfl).elim

variable [QuadTheory] [Echo.Rays.RowSeparation] [OfficeTheory]

namespace Lobe
variable (t : D.Lobe w e φ z) (h : D.Sheet u x) (px : Price 0 (D.film x))
include t h px

theorem first (labels : u = w → v' = v) (k : Fabric) :
    Price D.cost (k.box x (D.lamp.X v) z (D.lamp.X v') - D.factor k w e φ u v • kip2 z x) := by
  have g := fabric_core k
  have nx := h.band.nice
  have nz := t.toChip.band.nice
  have a := D.lamp_nice v
  have b := D.lamp_nice v'
  by_cases hv : D.lamp.X v = 0
  · have e : D.factor k w e φ u v = 0 := by_contra fun hn => (factor_lit labels hn).1 hv
    rw [e,hv,(g.snd nx nz b).zero,zero_smul,sub_zero]
    exact .zero
  by_cases hv' : D.lamp.X v' = 0
  · have e : D.factor k w e φ u v = 0 := by_contra fun hn => (factor_lit labels hn).2 hv'
    rw [e,hv',(g.fourth nx a nz).zero,zero_smul,sub_zero]
    exact .zero
  exact h.money px φ ((Fold.fst g a nz b).sub ((Fold.kip nz).smul _))
    (fun s => t.pinch.hit s.pinch hv hv' labels k)

theorem others (v v') (k : Fabric) :
    Price D.cost (k.box (D.lamp.X v) x z (D.lamp.X v')) ∧
    Price D.cost (k.box (D.lamp.X v) (D.lamp.X v') z x) := by
  have g := fabric_core k
  have nx := h.band.nice
  have nz := t.toChip.band.nice
  have a := D.lamp_nice v
  have b := D.lamp_nice v'
  by_cases hv : D.lamp.X v = 0
  · rw [hv,(g.fst nx nz b).zero,(g.fst b nz nx).zero]
    exact ⟨.zero,.zero⟩
  by_cases hv' : D.lamp.X v' = 0
  · rw [hv',(g.fourth a nx nz).zero,(g.snd a nz nx).zero]
    exact ⟨.zero,.zero⟩
  exact ⟨h.money px φ (Fold.snd g a nz b)
      (fun s => .cheap (t.pinch.skip s.pinch hv hv' k).1),
    h.money px φ (Fold.fourth g a b nz)
      (fun s => .cheap (t.pinch.skip s.pinch hv hv' k).2.1)⟩

end Lobe
end Desk

end

/-!
## Cost of motion

Mixed tube norms of the linear actions in radiation coordinates.
The kinetic terms of `dG` act by the `tariff` of the mixed ray, up
to cheaper terms. On subtraction of the `draft`, this leaves the
ledger of nonlinear delays, which can be frozen on narrow angular
apertures.
-/

section

variable [Request] [Design] [Block] [Loom] [Through]

open scoped Stitch

namespace Desk

variable (D : Desk)

def driftPot (n : KS2) : KC := (D.lamp.W n - D.lamp.b : K)

def motion (w : Word) (x : Rad) : Rad :=
  mADens D.driftPot x - rang D.lamp.w x - (w ⬝ᵥ D.lamp.nu) • x

def gapFee (w : Word) (e : Bool) (φ : K) :=
  (D.pin w e φ).f * D.adjust w e φ

def deficit (w : Word) (e : Bool) (φ : K) (x : Rad) :=
  D.ell^2 • D.motion w x - D.weighRow w false x + D.gapFee w e φ • x

theorem pot_reg : RegularZ auxTop D.driftPot Set.univ := by
  have h := D.ready.fits.W.reg.weaken D.ready.top
  exact ⟨(h.lifts.sub (.const _)).ofK, fun x hx _ a b =>
    ((h.hol x hx a b).sub (.const _)).ofK⟩

omit [Loom] [Through] in
theorem rotate_cancel (r : KS3) (z) : KS2.rotate r⁻¹ (KS2.rotate r z) = z :=
  ((Reads.rep r).ks3_inv.ks2_rotate ((Reads.rep r).ks2_rotate (.rep z))).eq (.rep z)
    (.of_forall (by intro; rw [← S2.rotate_mul,inv_mul_cancel,S2.rotate_one]))

theorem pot_eq (φ z) :
    D.driftPot (lon D.frm φ z) = ((D.W (KS2.longitude φ z)-D.x.b : K) : KC) := by
  change ((D.W (KS2.rotate D.frm⁻¹ _) - D.x.b : K) : KC) = _
  rw [lon,rotate_cancel]

theorem nu_eq (w : Word) : D.ell^2 * (w ⬝ᵥ D.lamp.nu) = w ⬝ᵥ D.x.nu := by
  change _ * (w ⬝ᵥ ((D.ell^2)⁻¹ • D.x.nu)) = _
  rw [dotProduct_smul,smul_eq_mul,mul_inv_cancel_left₀ (pow_ne_zero _ D.ell_pay.ne_zero)]

variable {w : Word} {e b : Bool} {φ : K} {x y : Rad}

theorem motion_add [MomentTheory] (w) (hx : RadNice x) (hy : RadNice y) :
    D.motion w (x+y) = D.motion w x + D.motion w y := by
  unfold motion
  rw [(dens_laws.act_lin D.pot_reg.smoothZ).add hx hy,
      (ang_laws.lin _).add hx.ess.softZ hy.ess.softZ, smul_add, add_sub_add_comm,add_sub_add_comm]

theorem deficit_add [MomentTheory] (w e φ) (hx : RadNice x) (hy : RadNice y) :
    D.deficit w e φ (x+y) = D.deficit w e φ x + D.deficit w e φ y := by
  unfold deficit
  rw [D.motion_add w hx hy,map_add,smul_add,smul_add,add_sub_add_comm,add_add_add_comm]

theorem deficit_zero [MomentTheory] (w e φ) : D.deficit w e φ 0 = 0 := by
  simpa using (D.deficit_add w e φ RadNice.locus.zero RadNice.locus.zero)

namespace Chip
variable {D} (h : D.Chip w e x)
include h

theorem motion [MomentTheory] : D.Chip w e (D.motion w x) :=
  ⟨h.index, Tube.locus.sub
    (Tube.locus.sub (dens_laws.act_tube h.good D.pot_reg h.tube)
      (ang_laws.tube h.good h.tube _))
    (Tube.locus.smulK h.tube _)⟩

variable [TubeTheory] [Mill]

theorem deficit [MomentTheory] (b φ) : D.Chip w e (D.deficit w b φ x) :=
  ⟨h.index, Tube.locus.add
    (Tube.locus.sub ((h.motion.smul _).tube) (h.weigh false).tube)
    (Tube.locus.smulK h.tube _)⟩

variable (px : Price 0 (D.film x))
include px

/-- Principal part of the directional derivative on a tube. -/
theorem principal (z) {u} {q} (pu : Price q u) :
    Price (q-auxTop) (difZ (D.film x) z u +
      (KC.I * D.freqPhase w e z.2.1 u) • D.film x z) := by
  let g := D.modulate w e x z.2.1
  have pg : Price 0 g := fun a => by
    unfold g modulate
    simpa only [add_zero] using (show Price 0 (KC.phase _) from by zprice []).smul (px a)
  have a : Price (q-auxTop) (difZ g z u) := by
    simpa only [zero_add] using
      (h.modulate_hol z).price_difZ_disc (fun y _ => pg y) (y := z) (by zprice []) pu
  have hol : Hol (D.film x) _ := h.good.tubeRules.hol_screen h.screen z
  have dif := (hol.atZ (.disc ..)).hasDifZ u
  let f := D.freqPhase w e z.2.1
  have b : HasDifZ f z u (f u) :=
    (HasDifZ.id.fst.const_smul _).sub (HasDifZ.id.snd.fst.const_smul _)
  have df : difZ g z u = _ := (b.phase.smul' dif).difZ
  rw [df,mul_assoc,mul_smul,add_comm,← smul_add] at a
  replace a := (show Price 0 (KC.phase (-f z)) from by zprice []).smul a
  rw [← mul_smul,← KC.phase_add,neg_add_cancel,KC.phase_zero,one_smul,zero_add] at a
  exact a

variable [MomentTheory]

omit px [Mill] [TubeTheory] in
theorem dens_eval (t φ z) :
    D.film (mADens D.driftPot x) (t,φ,z) =
      (D.W (KS2.longitude φ z) - D.x.b) •
        KC.I • difZ (D.film x) (t,φ,z) (1,0,0) := by
  refine ((radiation_act h.good h.tube).dens _ t φ z).trans ?_
  rw [show (D.C.row e w).r = D.frm from rfl, D.pot_eq]
  exact algebraMap_smul KC _ _

theorem density {z} (hz : Price (D.r-2*D.A) z) (t φ) :
    Price (500*D.A*c 19-2*D.r) (D.film (mADens D.driftPot x) (t,φ,z) -
      ((D.C.row e w).F φ * (D.level φ - D.x.b)) • D.film x (t,φ,z)) := by
  let P := D.W (KS2.longitude φ z) - D.x.b
  have p : Price 0 P := (D.skew.W _).sub D.b_pay
  have d : Price 0.5 (P - (D.level φ - D.x.b)) := by
    have b := D.skew.field φ (.zero (p := _) : Price _ (0 : K)) (hz.mono (by price [D.budget]))
    rw [add_zero] at b
    simpa only [P,level,sub_sub_sub_cancel_right] using b
  let F := (D.C.row e w).F φ
  let g := D.film x (t,φ,z)
  let v := KC.I • difZ (D.film x) (t,φ,z) (1,0,0)
  have a := h.principal px (t,φ,z) (show Price 0 ((1,0,0) : Polar) from by zprice [])
  simp only [freqPhase,mul_one,mul_zero,sub_zero] at a
  replace a := (show Price 0 KC.I from by zprice []).smul a
  have eq : (F : KC) • g = F • g := algebraMap_smul KC _ _
  rw [zero_add,smul_add,← mul_smul,← mul_assoc,KC.I_mul_I,
    neg_one_mul,neg_smul,eq,← sub_eq_add_neg] at a
  rw [h.dens_eval]
  apply Price.sub_trans (b := P • F • g)
  · change Price _ (P • v - _)
    rw [← smul_sub]
    exact (p.smul a).mono (by price [D.budget])
  · rw [smul_comm, mul_smul, ← smul_sub, ← sub_smul]
    exact ((D.row_freq h.index.pos.1 e φ).price.smul (d.smul (px _))).mono
      (by price [D.budget,D.ew w])

theorem angular {z} (hz : Price (D.r-2*D.A) z) (t φ) :
    Price (500*D.A*c 19-2*D.r) (D.film (rang D.lamp.w x) (t,φ,z) -
      (D.w 2 * D.C.G w φ) • D.film x (t,φ,z)) := by
  let r := K.sqrt (1-z^2)
  let b := D.w 0*K.cos φ + D.w 1*K.sin φ
  let d := D.w 1*K.cos φ - D.w 0*K.sin φ
  let u := z*b/r
  let v := D.w 2 - u
  let q := -D.r+1000*D.A*c 19
  have pr : ExactPrice 0 r := by unfold r; kgrow [hz,D.funds]
  have pw : Price q D.w := D.w_pay
  have pb : Price q b := by unfold b; zprice [pw 0,pw 1]
  have pd : Price q d := by unfold d; zprice [pw 0,pw 1]
  have pu : Price (q+(D.r-2*D.A)) u := by unfold u; zprice [pb,pr,hz]
  have pv : Price q v := (pw 2).sub (pu.mono (by price [D.funds]))
  let g := D.film x (t,φ,z)
  let G := D.C.G w φ
  let core := (-KC.I) • difZ (D.film x) (t,φ,z) (0,v,-(r*d))
  have a : Price (q-auxTop) (core - (G*v) • g) := by
    have k := h.principal px (t,φ,z)
      (show Price q ((0,v,-(r*d)) : Polar) from ⟨.zero,pv,by dsimp; zprice [pr,pd]⟩)
    replace k := (show Price 0 (-KC.I) from by zprice []).smul k
    simp only [freqPhase,mul_zero,zero_sub,zero_add] at k
    rw [smul_add,← mul_smul,← mul_assoc,neg_mul, KC.I_mul_I, neg_neg, one_mul,
      KC.ofK_neg,show (D.C.row e w).G φ = G from rfl,
      neg_smul (((G*v : K) : KC)),
      show ((G*v : K) : KC) • g = (G*v) • g from algebraMap_smul KC _ _,← sub_eq_add_neg] at k
    exact k
  apply Price.sub_trans (b := core)
  · intro j
    have eq : D.film (rang D.lamp.w x) (t,φ,z) j =
      core j + (winding j * (-b/(2*r))) • g j :=
      (radiation_act h.good h.tube).ang D.w t φ z j
    rw [Pi.sub_apply,eq,add_sub_cancel_left]
    have pj : Price 0 (winding j) := by fin_cases j <;> simp [winding] <;> zprice []
    have c : Price q (winding j * (-b/(2*r))) := by zprice [pj,pr,pb]
    exact (c.smul (px _ j)).mono (by unfold q; price [D.budget])
  · refine (a.mono (by unfold q; price [D.budget])).sub_trans ?_
    change Price _ ((G*v) • g - (D.w 2 * G) • g)
    rw [mul_comm (D.w 2),← sub_smul,← mul_sub,show v - D.w 2 = -u by unfold v; ring]
    exact (((D.row_angular h.index.pos.1 e φ).price.mul pu.neg).smul (px _)).mono
      (by unfold q; price [D.budget,D.ew w])

theorem kinetic {z} (hz : Price (D.r-2*D.A) z) (t φ) :
    Price (500*D.A*c 19) (D.ell^2 • D.film (D.motion w x) (t,φ,z) -
      D.tariff w e φ • D.film x (t,φ,z)) := by
  have gap : D.tariff w e φ = D.ell^2 *
      ((D.C.row e w).F φ * (D.level φ - D.x.b) - (D.w 2 * D.C.G w φ) - w ⬝ᵥ D.lamp.nu) := by
    unfold tariff; dsimp only [pin]
    rw [mul_sub (D.ell^2),D.nu_eq]; ring
  rw [gap, mul_smul, ← smul_sub, Desk.motion, map_sub,map_sub,map_smul]
  simp only [Pi.sub_apply, Pi.smul_apply]
  rw [sub_smul,sub_sub_sub_cancel_right,sub_smul,sub_sub_sub_comm]
  exact ((D.ell_pay.price.pow 2).smul
    ((h.density px hz t φ).sub (h.angular px hz t φ))).mono (by price [])

end Chip

variable [TubeTheory] [Mill]

variable {D}

omit [TubeTheory] in
theorem Speck.fee_close (h : D.Speck w e) {φ ψ}
    (hp : Price D.r (wrapAngle (φ - ψ))) :
    Price (D.A*c 19) (D.gapFee w e φ - D.gapFee w e ψ) := by
  let θ := wrapAngle (φ-ψ)+ψ
  have eq : Price (D.r-10^6*D.A) (θ-ψ) := by
    unfold θ; rw [add_sub_cancel_right]; exact hp.mono (by price [D.apos])
  obtain ⟨k,hk,a⟩ := KC.exists_turn (phase_wrapAngle (φ-ψ))
  have b : θ = φ + 2*K.pi*k := by unfold θ; rw [a]; abel
  have d := (h.draft_close eq).sub (h.tariff_close eq)
  rw [b,h.draft_band.periodic _ hk,(D.tariff_band w e).periodic _ hk,sub_sub_sub_comm] at d
  simp only [draft, add_sub_cancel_left] at d
  exact d

variable [MomentTheory]

theorem Lobe.deficit_one (h : D.Lobe w e φ y)
    (hx : D.Chip w b x) (px : Price 0 (D.film x)) :
    Price (3*D.r + 100*D.save) (kip2 y (D.deficit w e φ x)) := by
  have d := hx.deficit e φ
  rw [h.toChip.kip d.band.nice]
  refine (h.estimate (p := D.A * c 19) d.screen.lifts d.returns ?_).mono
    (by price [D.budget])
  rintro ⟨t,ψ,z⟩ hy
  by_cases hz : D.film (D.deficit w e φ x) (t,ψ,z) = 0
  · rw [hz]; exact .zero
  have eq := (d.tag hz).symm.trans (h.toChip.tag hy)
  subst b
  have cost := hx.kinetic px (h.toChip.center hy).2 t ψ
  have fee := (hx.index.fee_close (h.zone hy)).sub_symm.smul (px (t,ψ,z))
  dsimp only at fee
  rw [add_zero] at fee
  rw [Desk.deficit,map_add,map_sub,map_smul,map_smul,Pi.add_apply,Pi.sub_apply,hx.film_weigh_apply]
  simp only [rate, Bool.false_eq_true, ↓reduceIte,draft,Pi.smul_apply]
  rw [add_smul, ← sub_sub,sub_add_eq_add_sub, add_sub_assoc,← sub_smul]
  exact (cost.mono (by price [D.budget])).add fee

theorem Lobe.deficit (h : D.Lobe w e φ y) (hx : D.Sheet w x) (px : Price 0 (D.film x)) :
    Price (3*D.r + 100*D.save) (kip2 y (D.deficit w e φ x)) := by
  let P x := RadNice x ∧ Price (3*D.r + 100*D.save) (kip2 y (D.deficit w e φ x))
  refine (hx.split (P := P) px ⟨RadNice.locus.zero,?_⟩ ?_
    (fun hx px => ⟨hx.band.nice,h.deficit_one hx px⟩)).2
  · rw [deficit_zero,kip2_zero_right]
    exact .zero
  · rintro _ _ ⟨r,p⟩ ⟨s,q⟩
    refine ⟨RadNice.locus.add r s,?_⟩
    rw [D.deficit_add _ _ _ r s,kip2_add_right]
    exact p.add q

end Desk

end

/-!
## Summing the mixed-slot kernels

Each slot estimate already localized the surviving pure labels.
Apply the model gradient formula and integrate its remainder (against
label grids). The terms of the diagonal draft come from carriers and are
especially simple to sum. Occupational division crosses through the
ordered interaction using `afGap`.
-/

section

variable [Request] [Design] [Block] [Loom] [Through]

open Stitch

section
omit [Through]

/-- Truncated grid is large enough. -/
abbrev basin := readZ.set ×ˢ readZ.set

def readBoth (f : Word × Word → KC) : KC :=
  ∫ᶻ u, (∫ᶻ v, f (u,v) ∂readZ) ∂readZ

def flats (z : Rad) (w : Word) (X : Sheaf) (s : Word × Word) : KC :=
  (0 : K)^afGap w s.1 s.2 • Fabric.flat.box (X s.1) (X s.2) z (X (s.1+s.2-w))

def tides (z x : Rad) (X : Sheaf) (v : Word) : KC :=
  (0 : K)^satDeg v • Fabric.through.box x (X v) z (X v)

end

namespace Desk

def lampPot (D : Desk) (n : KS2) : KC := (D.lamp.pot n : KC)

/-- Label formulas needed. -/
structure Account (D : Desk) : Prop where
  flat {z : Rad} {w} {X} (hz : RadNice z) (hw : Short w) (hx : Sheaf.Plain X) :
    LiftsOn (flats z w X) basin ∧
    kip2 z (afG 0 X w) = readBoth (flats z w X)
  tide {z x : Rad} (hz : RadNice z) (hx : RadNice x) :
    LiftsOn (tides z x D.lamp.X) readZ.set ∧
    kip2 z (mADens D.driftPot x) - kip2 z (mADens D.lampPot x) =
      integralZ readZ (tides z x D.lamp.X)

/-! ### Summing the slip table -/

section
open scoped ZoomCalc.ZMove
omit [Through]

theorem tiny (i) : Short (Stem.car i) := by
  constructor
  · intro j
    by_cases e : j = i <;> simp [Stem.car,e]
  · intro j n
    by_cases e : j = i
    · simpa [Stem.car,e] using Loom.L_large (n : ℝ)
    · simpa [Stem.car,e] using Loom.L_pos

def sticker (w v : Word) : K := if w = v then 1 else 0

theorem sticker_lifts {w} (hw : Short w) : LiftsOn (sticker w) readZ.set := by
  have g : Lifts (fun v : Word => 1 - min 1 (∑ i, (w i - v i)^2)) := by zmove
  apply (g.restrict _).congr
  intro v hv
  dsimp only
  unfold sticker
  split
  · subst v; simp
  rename_i ne
  have ⟨i,hi⟩ := Function.ne_iff.mp ne
  have q := (hw.int i).sub (int_readZ hv i)
  rw [min_eq_left,sub_self]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  simpa [sq] using IntK.zero.add_one_le (q.mul q) (mul_self_pos.mpr (sub_ne_zero.mpr hi))

end

section
variable (D : Desk) (k : Fabric) (w : Word) (e : Bool) (φ : K) (b : KC)

def net :=
  ((D.pin w e φ).f / D.ell^2 * D.balance k w e φ) • b

def tally (v) := ((0 : K)^satDeg v * D.factor k w e φ w v) • b

theorem tally_lifts : LiftsOn (D.tally k w e φ b) readZ.set := by
  have ws : LiftsOn (fun v => (0 : K)^satDeg v) readZ.set :=
    liftsOn_pow_satDeg.comp ((LiftsOn.const _).pair .id) (fun _ h => int_readZ h)
  unfold tally
  simp only [factor, ↓reduceIte, slipTab]
  refine (ws.mul ((LiftsOn.const _).mul (.sum (fun i _ => ?_)))).smul (.const _)
  exact ((sticker_lifts (tiny i)).mul (.const (D.tab k w e i φ))).congr
    (fun v _ => by by_cases g : Stem.car i = v <;> simp [sticker,g])

variable [Mill]

theorem tally_net : integralZ readZ (D.tally k w e φ b) = D.net k w e φ b := by
  unfold net tally
  simp only [factor,↓reduceIte,slipTab,balance,Finset.mul_sum,Finset.sum_smul,integralZ_sum]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Clr))]
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl (g := fun i =>
    ((D.pin w e φ).f / D.ell^2 * D.tab k w e i φ) • b) ?_) ?_).trans (add_zero _)
  · intro i hi
    have g : satDeg (Stem.car i) = 0 :=
      satDeg_eq_zero.mpr (by simp [Stem.car,(Finset.mem_erase.mp hi).1.symm])
    rw [IntegrationTheory.gridBoxZ_eq_single (tiny i).mem_readZ]
    · simp [g]
    · intro v _ hn; simp [hn.symm]
  · have g : satDeg (Stem.car 0) ≠ 0 := by simp [Stem.car]
    rw [IntegrationTheory.gridBoxZ_eq_single (tiny 0).mem_readZ]
    · rw [zero_pow g,zero_mul,zero_smul]
    · intro v _ hn; simp [hn.symm]

end

section
omit [Through]
variable [Mill] {w : Word} {q : ℝ}

theorem read_price {f : Word → KC} (l : LiftsOn f readZ.set) (p : Price q f) :
    Price q (integralZ readZ f) := by
  simpa using price_integralZ_finite mass_readZ l (fun x _ => p x)

theorem both_price {f : Word × Word → KC} (l : LiftsOn f basin) (p : Price q f) :
    Price q (readBoth f) := by
  have l' : LiftsOn (fun u => ∫ᶻ v, f (u,v) ∂readZ) readZ.set :=
    .integralZ_finite l
  rw [← zero_add q]
  apply price_integralZ_finite mass_readZ l'
  intro u hu
  exact read_price (l.comp ((LiftsOn.const u).pair .id) (fun _ h => ⟨hu,h⟩))
    (fun _ => p _)

theorem sticker_net (hw : Short w) (f : Word → KC) :
    readBoth (fun s => sticker w s.1 • f s.2) = integralZ readZ f := by
  simp only [readBoth, integralZ_smul]
  rw [IntegrationTheory.gridBoxZ_eq_single hw.mem_readZ]
  · simp [sticker]
  · intro u _ hu; simp [sticker,hu.symm]

end

theorem net_diff (D : Desk) (w e φ b) :
    D.ell^2 • (D.net .flat w e φ b - D.net .through w e φ b) = D.gapFee w e φ • b := by
  unfold net gapFee adjust
  rw [← sub_smul,← mul_smul,← mul_sub,← mul_assoc,mul_div_cancel₀ _
    (pow_ne_zero _ D.ell_pay.ne_zero)]

/-! ### Three mixed placements -/

variable {D : Desk} {w : Word} {e : Bool} {φ : K} {X : Sheaf} {z : Rad}

/-- Cubic polarization at the integrand level. -/
def trio (D : Desk) (z w X) (s) :=
  (1/2 : K) • (flats z w (D.lamp.X+X) s - flats z w (D.lamp.X-X) s) - flats z w X s

variable [Mill]

omit [Request] [Design] [Block] [Loom] [Through] in
theorem three [Zoom] {x y b p q r z : Rad} (k : Fabric)
    (hx : RadNice x) (hy : RadNice y) (hb : RadNice b)
    (hp : RadNice p) (hq : RadNice q) (hr : RadNice r) (hz : RadNice z) :
    (1/2 : K) • (k.box (p+x) (q+y) z (r+b) - k.box (p-x) (q-y) z (r-b)) - k.box x y z b =
      k.box x q z r + k.box p y z r + k.box p q z b := by
  have g := fabric_core k
  have l := RadNice.locus
  rw [(g.fst (l.add hq hy) hz (l.add hr hb)).add hp hx,
    (g.fst (l.sub hq hy) hz (l.sub hr hb)).sub hp hx,
    (g.snd hp hz (l.add hr hb)).add hq hy,
    (g.snd hx hz (l.add hr hb)).add hq hy,
    (g.snd hp hz (l.sub hr hb)).sub hq hy,
    (g.snd hx hz (l.sub hr hb)).sub hq hy]
  rw [(g.fourth hp hq hz).add hr hb,
    (g.fourth hp hy hz).add hr hb,
    (g.fourth hx hq hz).add hr hb,
    (g.fourth hx hy hz).add hr hb,
    (g.fourth hp hq hz).sub hr hb,
    (g.fourth hp hy hz).sub hr hb,
    (g.fourth hx hq hz).sub hr hb,
    (g.fourth hx hy hz).sub hr hb]
  module

omit [Through] [Mill] [Loom] in
theorem occupation (n : ℕ) {x : KC} {q} (h : Price q x) :
    Price q ((0 : K)^n • x) := by
  by_cases e : n = 0
  · simpa [e]
  rw [zero_pow e,zero_smul]
  exact .zero

variable [TubeTheory] [QuadTheory] [Echo.Rays.RowSeparation] [OfficeTheory]

namespace Lobe
variable (t : D.Lobe w e φ z) (h : D.Cabinet X) (px : Price 0 (D.films X))
include t h px

theorem bill_flat (s) :
    Price D.cost (D.trio z w X s -
      sticker w s.1 • D.tally .flat w e φ (kip2 z (X w)) s.2) := by
  obtain ⟨u,v⟩ := s
  have i := t.first (h.sheet u) (px u) (v := v) (v' := u+v-w) (by rintro rfl; abel) .flat
  have j := (t.others (h.sheet v) (px v) u (u+v-w) .flat).1
  have k := (t.others (h.sheet (u+v-w)) (px _) u v .flat).2
  have c := occupation (afGap w u v) ((i.add j).add k)
  rw [sub_add_eq_add_sub,sub_add_eq_add_sub,smul_sub] at c
  have eq : (0 : K)^afGap w u v • (D.factor .flat w e φ u v • kip2 z (X u)) =
      sticker w u • D.tally .flat w e φ (kip2 z (X w)) v := by
    by_cases h : u = w
    · subst u
      have g : afGap w w v = satDeg v := by
        unfold afGap; rw [add_sub_cancel_left]; omega
      rw [g,tally,mul_smul,sticker,ite_eq_left rfl,one_smul]
    · simp [sticker,Ne.symm h,factor,h]
  rw [eq] at c
  have nx a := (h.sheet a).band.nice
  simp only [trio,flats,Pi.add_apply,Pi.sub_apply]
  rw [← smul_sub,smul_comm (1/2 : K),← smul_sub,
    three _ (nx _) (nx _) (nx _) (D.lamp_nice _) (D.lamp_nice _) (D.lamp_nice _) t.toChip.band.nice]
  exact c

theorem bill_through (v) :
    Price D.cost (tides z (X w) D.lamp.X v -
      D.tally .through w e φ (kip2 z (X w)) v) := by
  rw [tally,tides,mul_smul,← smul_sub]
  exact occupation _ (t.first (h.sheet w) (px w) (fun _ => rfl) _)

variable (a : D.Account)
include a

theorem paid_tide :
    Price D.cost (kip2 z (mADens D.driftPot (X w)) -
      kip2 z (mADens D.lampPot (X w)) - D.net .through w e φ (kip2 z (X w))) := by
  obtain ⟨l,g⟩ := a.tide t.toChip.band.nice (h.sheet w).band.nice
  rw [g, ← tally_net, ← integralZ_sub]
  exact read_price (l.sub (D.tally_lifts ..)) (t.bill_through h px)

end Lobe

def cubic (D : Desk) (X) (w) :=
  (1 / 2 : K) • (afG 0 (D.lamp.X + X) w - afG 0 (D.lamp.X - X) w) - afG 0 X w

variable [FitTheory]

omit [TubeTheory] [QuadTheory] [Echo.Rays.RowSeparation] [OfficeTheory] [Mill] in
theorem lamp_plain (D : Desk) : Sheaf.Plain D.lamp.X :=
  D.ready.fits.X.plain (D.buffered bot_le le_rfl D.ready.top)

namespace Lobe
variable (t : D.Lobe w e φ z) (h : D.Cabinet X) (px : Price 0 (D.films X)) (a : D.Account)
include t h px a

theorem paid_flat :
    Price D.cost (kip2 z (D.cubic X w) - D.net .flat w e φ (kip2 z (X w))) := by
  have nz := t.toChip.band.nice
  have hw : Short w := t.index.pos.1.1
  have b := h.fits.plain D.top.buffered
  obtain ⟨lx,x⟩ := a.flat nz hw b
  obtain ⟨lp,p⟩ := a.flat nz hw (D.lamp_plain.add b)
  obtain ⟨lm,m⟩ := a.flat nz hw (D.lamp_plain.sub b)
  have l : LiftsOn (D.trio z w X) basin :=
    ((LiftsOn.const _).smul (lp.sub lm)).sub lx
  have r : LiftsOn (fun s => sticker w s.1 • D.tally .flat w e φ (kip2 z (X w)) s.2) basin :=
    ((sticker_lifts hw).comp (.fst .id) (fun _ h => h.1)).smul
      ((D.tally_lifts ..).comp (.snd .id) (fun _ h => h.2))
  rw [cubic,kip2_sub_right,kip2_real_right,kip2_sub_right,p,m,x,
      ← tally_net,← sticker_net hw]
  have q := both_price (l.sub r) (t.bill_flat h px)
  simpa only [trio,readBoth, integralZ_sub, integralZ_smul] using q

variable [HighCellarTheory] [MomentTheory]

theorem refund : Price (3*D.r + 100*D.save) (kip2 z (D.actor X w)) := by
  have nm : ¬D.lamp.can.Pure w := t.index.mix
  have vacant : D.lamp.X w = 0 := by_contra fun hn => nm (D.lit_of hn).pure
  have op : D.lamp.mixOp X w =
      D.motion w (X w) + (D.cubic X w -
        (mADens D.driftPot (X w) - mADens D.lampPot (X w))) := by
    rw [Stem.mixOp,Stem.mixed,ite_eq_right nm,D.top.laws.dG_vacant h.fits vacant]
    unfold lampPot motion cubic
    abel
  have s := (D.ell_pay.price.pow 2).smul ((t.paid_flat h px a).sub (t.paid_tide h px a))
  rw [sub_sub_sub_comm,smul_sub,D.net_diff] at s
  have q := t.deficit (h.sheet w) (px w)
  rw [Desk.deficit,kip2_add_right,kip2_real_right] at q
  have k := q.add (s.mono (by price [D.budget]))
  rw [add_add_sub_cancel, ← kip2_sub_right, ← kip2_sub_right,
    ← kip2_real_right, ← kip2_add_right, sub_add_eq_add_sub, ← smul_add, ← op] at k
  exact k

end Lobe

theorem rebate [HighCellarTheory] [MomentTheory] (a : D.Account) : D.Rebate :=
  fun h px => Cabinet.upgrade (h.actor D.top) (fun _ _ _ _ t => t.refund h px a)

end Desk

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed
