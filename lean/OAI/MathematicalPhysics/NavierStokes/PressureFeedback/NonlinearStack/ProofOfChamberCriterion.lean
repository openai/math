module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.ChamberCriterion
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Shield
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Offer
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Tread
import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialAlgebra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Play
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Structure
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility
import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.LayerNaturality
import OAI.Analysis.AsymptoticField.Vector


open OAI.Analysis.AsymptoticField GaugeSpace
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField MovingDomain SymbolAlgebra DifferentialLayer Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}
variable {b : Banner I J} {i : Slot J}

/-! ## Issuing one booth -/

section
variable {l : Pantry w}

theorem Pantry.Kit.paid (k : l.Kit) {a b p f} (h : (l.stock.test a b).B f p) : l.Ready f :=
  (k.test.mp h).toReady

theorem Banner.Ratchet.pref {x} (hx : b.Ratchet i x) (hf : b.Fits w) :
    (b.staff w).stack.pref i.castSucc (w.printZ x) :=
  hf.ratchet 1 hx

namespace Booth

theorem m_zero (s : Booth I) (F : DifferentialLayer.Defo w.Sym) :
    (s.jar F).m 0 = w.vertical s.reed.v := by
  simp [Jar.m, jar]

namespace Valid
variable {s : Booth I} (h : s.Valid b i) (hf : b.Fits w)
    (F : DifferentialLayer.Defo w.Sym) {x : Pt I} (hx : x ∈ w.S)
include h hf hx

theorem kRead : w.pathV x.2 (s.cup F).k x.1 = s.k x.2 :=
  funext fun j => hf.printZ (h.k j).toNice hx

omit hf in
/-- Angular derivative at any dial once issued, by scaling from zero. -/
theorem derivative {t a} (iss : (s.jar F).Issue b l t i a) {ξ} (legal : b.Legal i ξ) :
    w.pathV x.2 ((s.cup F).d ∘ (s.jar F).m ξ) x.1 = s.g ξ x.2 := by
  change w.pathV x.2 ((s.jar F).cup.d ∘ _) _ = _
  rw [(iss.scale legal).1, World.pathV, A.vec_smul, m_zero, Booth.g, mul_smul,
    iss.fits.printZ (iss.turn legal).toNice hx]
  congr 1
  funext j
  change w.daAngle s.tick
    ((Pi.single 2 (w.printZ s.reed.v) : DifferentialLayer.Vec w.Sym) j) (w.here x) = _
  rw [asymptoticUnitVec, Pi.smul_apply, smul_eq_mul]
  by_cases e : j = 2
  · rw [e, Pi.single_eq_same, Pi.single_eq_same, mul_one]
    exact iss.fits.da_printZ h.voice.toNice _ hx
  · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e, map_zero, A.zero_apply, mul_zero]

end Valid

/-! ### Static costs -/

structure Licensed (s : Booth I) (b : Banner I J) (i : Slot J) (l : Pantry w)
    (F : DifferentialLayer.Defo w.Sym) (p c : ℝ) : Prop extends b.Heading l where
  q0 : l.q0 = 0
  tame {f} : (b.staff w).Early i.succ f → l.tame f
  valid : s.Valid b i
  price : s.Price b p c c
  permit : s.Permit b i l F c
  pref : DifferentialLayer.DPred ((b.staff w).stack.pref i.castSucc) F
  det : ∀ x ∈ w.S, (w.pathM x.2 F.1 x.1).det = 1
  fee : l.stock.F.B F c
  pos : 0 < c
  le : c ≤ p

namespace Licensed

variable {s : Booth I} {F : DifferentialLayer.Defo w.Sym} {p c : ℝ}
variable (h : s.Licensed b i l F p c)
include h

theorem score : (b.staff w).OK := h.fits.score one_pos

theorem prior {f} (hf : ((b.staff w).stack.pref i.castSucc) f) : l.tame f :=
  h.tame fun _ hi => hf.1 _ (Fin.castSucc_lt_succ.le.trans hi)

theorem staticPay [PantryAPI] {a d f r} (ad : a + d ≤ 0)
    (hf : l.Ready f) (hs : A.Static f) (hr : ‖f‖ ≤ exp r) :
    (l.stock.test a d).B f r := by
  refine h.pantry.kit.test_static hf hs (fun t ht => hr.trans (Real.exp_le_exp.mpr ?_))
  rw [Pantry.weight, Pantry.q, h.q0, add_zero, ← add_mul]
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ad) (h.pantry.nonneg t ht)))

section
variable [PantryAPI]

theorem ratchetPay {a d f r} (hf : b.Ratchet i f)
    (bill : a + d ≤ 0 ∧ (∀ z ∈ b.S, ‖f z‖ ≤ exp r) ∨ ∀ z ∈ b.S, f z = 0) :
    (l.stock.test a d).B (w.printZ f) r := by
  rcases bill with ⟨ad, bill⟩ | bill
  · exact h.staticPay ad (h.ready hf.toNice (h.prior (hf.pref h.fits)))
      (h.fits.static hf.toNice) ((h.fits.norm_printZ hf.toNice).mpr bill)
  · have zero : w.printZ f = 0 := h.world.ext fun x hx =>
      (h.fits.printZ hf.toNice hx).trans (by rw [bill _ (h.fits.mem hx), A.zero_apply])
    rw [zero]
    exact Gauge.zero _

theorem kPay : (l.stock.test 0 0).vec.B (s.cup F).k p :=
  fun j => h.ratchetPay (h.valid.k j)
    (.inl ⟨le_rfl, fun _ hz => (norm_le_pi_norm ..).trans (h.price.k hz)⟩)

theorem rPay (j) : (l.stock.test (-LayerSplice.tilt j) 0).B ((s.cup F).r j) p := by
  apply h.ratchetPay (h.valid.r j)
  by_cases e : j = 2
  · subst j; right; exact fun _ => h.price.horizontal
  · left
    exact ⟨by simp [LayerSplice.tilt, e], fun _ hz => (norm_le_pi_norm ..).trans (h.price.r hz)⟩

theorem smallPay (j k) :
    (l.stock.test (2 + LayerSplice.tilt j + LayerSplice.tilt k) 0).B
      ((s.cup F).small j k) (-10 * c) := by
  apply h.ratchetPay (h.valid.small j k)
  by_cases e : j ≠ 2 ∧ k ≠ 2
  · exact .inr fun _ hz => h.price.block hz e.1 e.2
  · left
    refine ⟨by unfold LayerSplice.tilt; split_ifs <;> omega, fun z hz =>
      (norm_le_pi_norm ..).trans ((norm_le_pi_norm ..).trans (h.price.small hz))⟩

theorem basePay : l.stock.m.B ((s.jar F).m 0) c := by
  rw [m_zero]
  intro j
  by_cases e : j = 2
  · rw [e, World.vertical, Pi.single_eq_same]
    have n := h.valid.voice.toNice
    apply h.staticPay (by decide) (h.ready n _) (h.fits.static n)
    · exact (h.fits.norm_printZ n).mpr fun _ => h.price.loud
    · exact h.tame ((h.fits.early 1 n).mpr h.valid.voice.early)
  · rw [World.vertical, Pi.single_eq_of_ne e]
    exact Gauge.zero _

omit [PantryAPI] in
theorem daPay : ‖w.da s.tick‖ ≤ exp p := by rw [h.angles]; exact h.price.da

omit [PantryAPI] in
theorem speed (j) {x} (hx : x ∈ w.S) :
    ((s.cup F).k j * (s.cup F).d ((s.jar F).m 0 2)) (w.here x) = s.k x.2 j * s.dv x.2 := by
  rw [A.mul_apply, m_zero, World.vertical, Pi.single_eq_same]
  exact congrArg₂ (· * ·) (congrFun (h.valid.kRead h.fits F hx) j)
    (h.fits.da_printZ h.valid.voice.toNice _ hx)

theorem cheap : (s.cup F).Cheap l.stock c ((s.jar F).m 0) := by
  refine ⟨h.basePay, fun j k => ?_⟩
  change (l.stock.test _ 1).B ((s.cup F).k j * (s.cup F).d ((s.jar F).m 0 k)) c
  by_cases e : k = 2
  swap
  · rw [m_zero, World.vertical, Pi.single_eq_of_ne e, map_zero, mul_zero]
    exact Gauge.zero _
  subst k
  apply h.staticPay (by decide)
  · have kit := h.pantry.kit
    exact kit.paid (kit.stockOK.mul (h.kPay j) (kit.da _ _ _ h.daPay (h.basePay 2)))
  · refine h.world.ext (fun x hx => ?_)
    rw [h.world.initial _ hx, h.speed j hx, h.speed j (h.fits.start_mem (h.fits.mem hx))]
  · refine h.world.norm_le.mpr (fun x hx => ?_)
    rw [h.speed j hx, norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_le_pi_norm ..) (norm_nonneg _)).trans
      (h.price.chirp (h.fits.mem hx))

end

/-! ### Shielded projector -/

theorem kPref : DifferentialLayer.VPred ((b.staff w).stack.pref i.castSucc) (s.cup F).k :=
  fun j => (h.valid.k j).pref h.fits

theorem KPref : DifferentialLayer.VPred ((b.staff w).stack.pref i.castSucc) (s.cup F).K := by
  have inv := h.score.pref_inv (Fin.castSucc_lt_succ (i := i)).le
  exact inv.mulVec (fun j k => inv.adjugate h.pref.1 k j) h.kPref

theorem KReady [PantryAPI] : DifferentialLayer.VPred l.Ready (s.cup F).K := by
  have kit := h.pantry.kit
  have fee : (l.stock.test (-2) 0).mat3.B F.1 c := fun j k =>
    kit.stockOK.weaken (h.fee.1 j k) le_rfl (by unfold LayerSplice.tilt; split <;> decide)
  have prod a d : Gauge.Product (l.stock.test a 0) (l.stock.test d 0) (l.stock.test (a + d) 0) :=
    ⟨fun _ _ _ _ h₁ h₂ => kit.stockOK.mul h₁ h₂⟩
  exact fun j => kit.paid ((prod _ _).mulVec ((prod _ _).adjugate fee).transpose h.kPay j)

theorem KRead {x} (hx : x ∈ w.S) : Shield.atPt (s.cup F).K x = s.K F x := by
  rw [Shield.atPt, SingleAngleGeometry.K, SingleAngleGeometry.cof, A.vec_mulVec, A.mat_transpose, A.mat_adjugate,
    K, ← h.valid.kRead h.fits F hx]
  rfl

open Matrix in
theorem off {x} (hx : x ∈ w.S) (hb : s.buffer x.2 = 1) : s.K F x ≠ 0 := by
  have d := h.det x hx
  intro e
  apply h.valid.onBuffer (h.fits.mem hx) hb
  have eq := congrArg ((w.pathM x.2 F.1 x.1).transpose *ᵥ ·) e
  rwa [K, mulVec_mulVec, ← transpose_mul, adjugate_mul, d, one_smul, transpose_one,
    one_mulVec, mulVec_zero] at eq

theorem maskOn {x} (hx : x ∈ w.S) (hm : w.printZ s.mask (w.here x) ≠ 0) : s.mask x.2 ≠ 0 := by
  rwa [h.fits.printZ h.valid.mask.toNice hx] at hm

section
variable [PantryAPI]

theorem maskPay : (l.stock.test 0 0).B (w.printZ s.mask) 0 :=
  h.ratchetPay h.valid.mask (.inl ⟨le_rfl, fun _ hz => by
    rw [Real.exp_zero]
    exact h.valid.light hz⟩)

theorem guards : Shield.Guards (w.printZ s.mask) (s.cup F).K l c where
  nn := h.pos.le
  mask := h.maskPay
  fixed := h.fits.static h.valid.mask.toNice
  ready := h.KReady
  buffer := by
    refine ⟨w.printZ s.buffer, fun _ hx hm => ?_, fun x hx hb => ?_⟩
    · rw [h.fits.printZ h.valid.buffer hx]
      exact h.valid.onMask (h.fits.mem hx) (h.maskOn hx hm)
    · rw [h.fits.printZ h.valid.buffer hx] at hb
      rw [h.KRead hx]
      exact h.off hx hb
  lit := h.permit.lit _ _ (h.pantry.kit.paid h.maskPay) h.KReady
    (fun _ => h.fits.printZ h.valid.mask.toNice) (fun _ => h.KRead)
  space x hx hm y hy := by
    have e := h.pantry.epoch
    have z := e.mk_mem.mp (h.pantry.dom.symm ▸ hx)
    have mem : (x.1, x.2 + y) ∈ w.S := h.pantry.dom ▸
      (e.mk_mem.mpr ⟨z.1, e.move z.2 (e.widest z.1 hy)⟩)
    rw [h.KRead hx, h.KRead mem]
    exact h.permit.space hx (h.maskOn hx hm) y hy
  time x hx hm a ha := by
    obtain ⟨r, t, hr, ht, le⟩ := h.permit.time hx (h.maskOn hx hm) a ha
    have ray := h.pantry.epoch.ok.time_ray (h.pantry.dom.symm ▸ hx) ha
    have mem {ξ} (hz : ξ ∈ MovingDomain.slit) : (x.1 + ξ * a, x.2) ∈ w.S := by
      rw [← h.pantry.dom]
      rcases x with ⟨_, _⟩
      simpa using! ray.stays ξ hz
    exact ⟨r, t, hr.congr (fun _ hz => h.KRead (mem hz)), ht.congr (fun _ hz => by
      simp only [h.KRead (mem hz)]), le⟩

theorem shield : Shield.Result (w.printZ s.mask) (s.cup F).K l c :=
  Shield.result h.pantry h.guards

theorem projector : DifferentialLayer.MPred ((b.staff w).stack.pref i.castSucc) (s.cup F).P :=
  h.shield.pref h.score (h.valid.mask.pref h.fits) h.KPref

theorem projectorPay : (l.stock.test 0 0).mat3.B (s.cup F).P c :=
  h.shield.price fun j k => h.prior (h.projector j k)

theorem priced : (s.cup F).Priced l.stock p c := by
  have kit := h.pantry.kit
  have pri a d (ad : 0 ≤ a + d) :
      (l.stock.test a d).Cost (l.stock.test a d) A.prim c := by
    intro f t hf
    exact (kit.prim a d ad hf).mono (add_le_add_right h.pos.le t)
  refine ⟨kit.stockOK, h.pos, h.le, h.kPay, h.rPay, h.fee, h.projectorPay,
    .inr ⟨l.stock, c, le_rfl, ⟨kit.stockOK, h.pos, h.fee.1, h.projectorPay, h.smallPay, pri⟩,
      ?_, ?_⟩, ?_, pri, ?_, fun _ _ => kit.da _ _ _ h.daPay⟩
  · exact fun _ _ hf => hf.mono (le_add_of_nonneg_right h.pos.le)
  · exact fun _ _ hf => hf.mono (le_add_of_nonneg_right h.pos.le)
  · exact fun a d _ t hf => (kit.avg a d _ hf).mono (add_le_add_right h.pos.le t)
  · exact fun a d _ t hf => (kit.anti a d _ hf).mono
      (add_le_add_right (h.pos.le.trans h.le) t)

end

/-! ### The cup is good -/

theorem wave {x} (hx : x ∈ w.S) {η} (he : b.Here i η) :
    ∑ j ∈ (b.staff w).angles i, η j • w.pathV x.2 ((b.staff w).wave j) x.1 =
      b.ell i.castSucc • ∑ j, η j • b.grad j x.2.1 := by
  rw [Finset.smul_sum, Score.angles, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split
  next e =>
    rw [smul_comm (b.ell _) (η j)]
    congr 1
    rw [← e]
    exact h.fits.wave_one j hx
  next e => rw [he j e, zero_smul, smul_zero]

theorem smallRead {x} (hx : x ∈ w.S) :
    w.pathM x.2 (s.cup F).small x.1 = s.small x.2 :=
  Matrix.ext fun j k => h.fits.printZ (h.valid.small j k).toNice hx

variable [PantryAPI]

theorem good : (s.cup F).Good (b.staff w) i where
  tick := h.valid.slot
  k := h.kPref
  fixed := funext fun j => h.fits.static (h.valid.k j).toNice
  r j := (h.valid.r j).pref h.fits
  F := h.pref
  P := h.projector
  small j k := (h.valid.small j k).pref h.fits
  here := by
    intro z hz ha
    have hx {t} (ht : t ∈ w.U) : (t, z) ∈ w.S := ⟨ht, hz, trivial⟩
    have hz' : z ∈ b.S := ⟨by rwa [← h.W], trivial⟩
    have on := h.valid.shield hz' ha
    obtain ⟨η, he, tick, gate, wave⟩ := h.valid.mode hz' ha
    have read {t} (ht : t ∈ w.U) : w.pathV z (s.cup F).k t = s.k z := h.valid.kRead h.fits F (hx ht)
    constructor
    · exact ⟨η, tick, gate, fun _ ht => (h.wave (hx ht) he).trans (wave.trans (read ht).symm)⟩
    · intro t ht
      rw [read ht, show w.pathV z (s.cup F).r t = _ from
        funext fun j => h.fits.printZ (h.valid.r j).toNice (hx ht)]
      exact h.valid.dual hz' ha
    · intro t ht
      rewrite [show (s.cup F).F = F from rfl] -- align det
      have e := h.det _ (hx ht)
      dsimp only at e
      exact e
    · intro t ht
      refine (h.shield.eval _ (hx ht)).trans ?_
      rw [Shield.value, h.fits.printZ h.valid.mask.toNice (hx ht), on, one_smul]
      rfl
    · intro t ht v₁ v₂
      rw [read ht, World.path_beta, h.smallRead (hx ht)]
      exact h.permit.tangent (hx ht) ha

theorem issue {t : Terms J} {a} (hp : tax p ≤ t.p i) (hq : tax c ≤ t.q) (hc : tax c ≤ a) :
    (s.jar F).Issue b l t i a :=
  ⟨h.toHeading, h.valid.voice, h.good, h.tame, _, _, hp, hq, hc, h.priced, h.cheap⟩

end Licensed
end Booth
end

/-!
## Parades through an issued cut

Once steps have issued through a cut, any legal setting
gives a procession to that cut. For settings that may not
have moved an earlier weak slot we also recover a Walk.
-/

namespace Chamber

variable {c : Chamber w J} {l : Pantry w} {t : Terms J} {n : Node J}
variable {T : Pt I → AsymptoticMatrix3} {e a : ℝ} {x : Rack I J}

structure Escort (c : Chamber w J) (b : Banner I J) (l : Pantry w) (t : Terms J)
    (T : Pt I → AsymptoticMatrix3) (e a : ℝ) (n : Node J) (x : Rack I J) : Prop where
  heading : b.Heading l
  valid (i : Slot J) : c.start ≤ i.castSucc → i.succ ≤ n → (c.booth i).Valid b i
  credit : c.Credit b l T e
  ready : c.isle.Ready b l t a n
  legal : c.isle.Legal b n x

variable [PantryAPI]

namespace Escort

variable (h : c.Escort b l t T e a n x)
include h

variable {r : Node J}

theorem pref (hr : c.start ≤ r) (rn : r ≤ n) :
    DifferentialLayer.DPred ((b.staff w).stack.pref r) (c.frame x r) :=
  let q := h.credit.pref
  let a := (Isle.tide_facts (h.ready.mono rn)).pref (h.legal.mono rn)
  ⟨fun j k => Score.pref_add (Score.pref_mono (q.1 j k) hr) (a.1 j k),
    fun j k => Score.pref_add (Score.pref_mono (q.2 j k) hr) (a.2 j k)⟩

section
variable (lo : c.start ≤ i.castSucc) (hi : i.succ ≤ n)
include lo hi

theorem play : (c.isle.jar i).Play b l t i a (x i) :=
  (h.ready i lo hi).issue.play (h.legal i lo hi)

theorem suits : (c.isle.jar i).cup.Suits (b.staff w) i (c.frame x i.castSucc) :=
  have le := Fin.castSucc_lt_succ.le.trans hi
  Isle.AtSlot.suits ⟨h.ready.mono hi, lo⟩ (h.legal.mono le) (h.pref lo le) (fun _ _ _ _ => rfl)

theorem nReady : DifferentialLayer.VPred l.Ready (c.nField x i) := by
  have kit := h.heading.pantry.kit
  have p := h.play lo hi
  rw [nField, ← p.slot.dv]
  have cost := Real.add_one_le_exp ‖w.da (c.isle.jar i).cup.tick‖
  exact fun j => kit.paid (kit.da _ _ _ ((le_add_of_nonneg_right one_pos.le).trans cost)
    (p.v_bound j))

section

variable {z : Venue I} (hz : z.1 ∈ w.W)
include hz

theorem tread :
    (c.isle.jar i).cup.Tread (b.staff w) i ((c.isle.jar i).m (x i))
      (c.frame x i.castSucc) (c.frame x i.succ) z :=
  let p := h.play lo hi
  ⟨h.heading.world, hz, h.suits lo hi, c.isle.ref_succ x lo, p.stroke hz, p.quiet hz,
    fun ha _ ht => (p.slot.dormant hz ha ht).2.1⟩

theorem child : EqOn (c.path x i.succ z) ((c.swipe x i z).child w.start) w.U :=
  (h.tread lo hi hz).child

variable (hf : Follows (c.frame x i.castSucc) T)
include hf

theorem good : (c.swipe x i z).Good w.U :=
  (h.tread lo hi hz).good fun s hs => hf.det (s, z) ⟨hs, hz, trivial⟩

theorem ratePost (s) (hs : s ∈ w.U) :
    dirDerivWithin w.U 1 (c.path x i.succ z) s =
      c.speed x i.succ z s + T (s, z) * c.path x i.succ z s := by
  have m : c.speed x i.succ z s = (c.swipe x i z).rate w.start (c.speed x i.castSucc z) s :=
    (h.tread lo hi hz).rate hs
  rw [m, h.child lo hi hz hs]
  refine (cds_congr (h.child lo hi hz) hs [1]).trans ?_
  refine ((h.good lo hi hz hf).dirDerivWithin_child h.heading.world.start hs).trans ?_
  exact rate_rel (hf.speed (s, z) ⟨hs, hz, trivial⟩)

theorem stride : c.Advance b x i z (c.swipe x i z) := by
  have mem {s} (hs : s ∈ w.U) : (s, z) ∈ w.S := ⟨hs, hz, trivial⟩
  have here := mem h.heading.world.start
  have play := h.tread lo hi hz
  have iss := (h.ready i lo hi).issue
  have v := h.valid _ lo hi
  have legal := h.legal _ lo hi
  have derivative {p} (hp : p ∈ w.S) := v.derivative _ hp iss legal
  refine ⟨rfl, v.kRead h.heading.fits _ here, h.good lo hi hz hf, ?_, h.child lo hi hz, ?_,
    play.solver, play.rate,
    Jar.Issue.unit_turn (j := (c.isle.jar i)) legal _ (h.heading.fits.mem here)⟩
  · exact transport_test play.tangent rfl (eqOn_refl ..) (eqOn_refl ..)
      fun _ hs => (derivative (mem hs)).symm
  · exact fun ha => ⟨play.silent ha, (derivative here).symm.trans
      (play.muted ha h.heading.world.start)⟩

end

theorem followsPost (hf : Follows (c.frame x i.castSucc) T) : Follows (c.frame x i.succ) T where
  symm := hf.symm
  speed p hp := h.ratePost lo hi hp.2.1 hf _ hp.1
  det := by
    rintro ⟨s, z⟩ ⟨hs, hz, -⟩
    change (c.path x i.succ z s).det = 1
    rw [h.child lo hi hz hs]
    exact (h.good lo hi hz hf).child_det h.heading.world.start hs

end

end Escort

omit [Scale] [PantryAPI] in
theorem bandInduction {P : Node J → Prop} {p r : Node J}
    (base : P p)
    (step : ∀ i : Slot J, p ≤ i.castSucc → i.succ ≤ n → P i.castSucc → P i.succ)
    (lo : p ≤ r) (hi : r ≤ n) : P r := by
  induction r using Fin.induction with
  | zero => exact (le_antisymm lo (Fin.zero_le _)) ▸ base
  | succ i ih =>
    rcases lo.eq_or_lt with e | lt
    · exact e ▸ base
    · have le : p ≤ i.castSucc := Nat.le_of_lt_succ lt
      exact step i le hi (ih le (Fin.castSucc_lt_succ.le.trans hi))

theorem Escort.procession (h : c.Escort b l t T e a n x) :
    c.Procession b l T x n := by
  have follows r (lo : c.start ≤ r) (hi : r ≤ n) : Follows (c.frame x r) T := by
    refine bandInduction (P := fun r => Follows (c.frame x r) T)
      ?_ (fun _ => h.followsPost) lo hi
    rw [show c.frame x c.start = c.base from c.isle.ref_start x]
    exact h.credit.follows
  exact ⟨h.legal, follows, fun _ lo hi => h.nReady lo hi,
    fun _ lo hi _ hz => h.stride lo hi hz
      (follows _ lo (Fin.castSucc_lt_succ.le.trans hi))⟩

end Chamber

namespace Chamber

variable {c : Chamber w J} {l : Pantry w} {n : Node J}
variable {T : Pt I → AsymptoticMatrix3} {x : Rack I J}

theorem restFrame
    (strong : ∀ i : Slot J, c.start ≤ i.castSucc → i.succ ≤ n →
      (c.booth i).reed.weak → x i = 0) :
    c.rest n = c.frame x n := by
  induction n using Fin.induction with
  | zero =>
    rw [rest, frame, Isle.ref, c.isle.tide_of_le x (Fin.zero_le _), add_zero]
    rfl
  | succ i ih =>
    have pre := ih fun k lo hi => strong k lo (hi.trans Fin.castSucc_lt_succ.le)
    have record : c.rest i.succ =
        if c.start ≤ i.castSucc then c.rest i.castSucc + (c.isle.jar i).offset 0
        else c.rest i.castSucc := by simp only [isle, rest, Fin.induction_succ]
    rw [record, pre]
    split
    next lo =>
      rw [frame, frame, c.isle.ref_succ x lo]
      by_cases h : (c.isle.jar i).reed.weak
      · rw [strong i lo le_rfl h]
      · symm
        rw [Jar.offset, Jar.m_strong h]; rfl
    next h =>
      have le : i.succ ≤ c.isle.start := Nat.succ_le_of_lt (lt_of_not_ge h)
      simp only [frame, Isle.ref, c.isle.tide_of_le x le,
        c.isle.tide_of_le x (Fin.castSucc_lt_succ.le.trans le)]

theorem restFrame_zero : c.rest n = c.frame 0 n :=
  restFrame fun _ _ _ _ => rfl

theorem Procession.walk (h : c.Procession b l T x n)
    (strong : ∀ i : Slot J, c.start ≤ i.castSucc → i.succ < n →
      (c.booth i).reed.weak → x i = 0) :
    c.Walk b l T x n := by
  have rest (i : Slot J) (hi : i.succ ≤ n) : c.rest i.castSucc = c.frame x i.castSucc :=
    restFrame fun _ lo e => strong _ lo ((e.trans_lt Fin.castSucc_lt_succ).trans_le hi)
  exact ⟨h, fun i _ => rest i⟩

end Chamber

/-! ## Ascending by issuance -/

namespace Chamber

variable {s : Booth I} {l : Pantry w}

open Real in
theorem raise_price {p c h P C H} (a : s.Price b p c h) (hp : p ≤ P)
    (hc : c ≤ C) (hh : H ≤ h) : s.Price b P C H :=
  { a with
    da := a.da.trans (exp_le_exp.mpr hp)
    k hz := (a.k hz).trans (exp_le_exp.mpr hp)
    r hz := (a.r hz).trans (exp_le_exp.mpr hp)
    loud hz := (a.loud hz).trans (exp_le_exp.mpr hc)
    chirp hz := (a.chirp hz).trans (exp_le_exp.mpr hc)
    small hz := (a.small hz).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hh (by norm_num))) }

theorem raise_permit {F p q} (a : s.Permit b i l F p) (pq : p ≤ q) :
    s.Permit b i l F q :=
  { a with
    time hp hz x hx :=
      let ⟨_, _, h₁, h₂, h⟩ := a.time hp hz x hx
      ⟨_, _, h₁, h₂, h.trans (Real.exp_le_exp.mpr pq)⟩ }

variable {t : Terms J}

theorem raise_issue {j : Jar w} {p q} (a : j.Issue b l t i p) (pq : p ≤ q) :
    j.Issue b l t i q :=
  { a with
    bill :=
      let ⟨_, _, h₁, h₂, h, h₃⟩ := a.bill
      ⟨_, _, h₁, h₂, h.trans pq, h₃⟩ }

variable {c : Chamber w J} {e a : ℝ} {n : Node J} {T : Pt I → AsymptoticMatrix3}

def fare (e : ℝ) (r : Node J) := 1000000 ^ (r : ℕ) * e

omit [Scale] in
theorem tax_fare : tax (fare e i.castSucc) = fare e i.succ := by
  simp [fare, tax, pow_succ', mul_assoc]

namespace Quote
variable (q : c.Quote b l t e a n)
include q

theorem tariff (r) : e ≤ fare e (J := J) r :=
  le_mul_of_one_le_left q.pos.le (one_le_pow₀ (by norm_num))

theorem fare_inc {r s : Node J} (le : r ≤ s) : fare e r ≤ fare e s :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) le) q.pos.le

theorem fare_le (r : Node J) : fare e r ≤ a :=
  (q.fare_inc (Fin.le_last r)).trans q.tax

theorem buy (lo : c.start ≤ i.castSucc) (hi : i.succ ≤ n) : NonlinearStack.tax e ≤ t.p i :=
  calc
    _ ≤ NonlinearStack.tax (fare e i.castSucc) :=
      mul_le_mul_of_nonneg_left (q.tariff _) (by norm_num)
    _ = _ := tax_fare
    _ ≤ _ := (q.fare_le _).trans (q.p i lo hi)

theorem pass (k : c.Ticket b e a n) : c.Pass b t e a n where
  valid := k.valid
  price i lo hi := ⟨e, q.buy lo hi, k.price i lo hi⟩
  shore := k.shore
  apart _ _ hi _ _ _ j lo lt weak :=
    have e := k.terminal j lo ((Fin.succ_lt_succ_iff.mpr lt).trans_le hi)
    (Bool.false_ne_true (e.symm.trans weak)).elim
end Quote

structure Base (c : Chamber w J) (b : Banner I J) (l : Pantry w) (t : Terms J)
    (T : Pt I → AsymptoticMatrix3) (e a : ℝ) (n : Node J) : Prop where
  quote : c.Quote b l t e a n
  pass : c.Pass b t e a n
  credit : c.Credit b l T e
  offers : c.Offers b l T e n

namespace Base
variable (h : c.Base b l t T e a n)
include h
variable {r : Node J}

theorem escort (rn : r ≤ n) (ready : c.isle.Ready b l t a r)
    {x} (hx : c.isle.Legal b r x) :
    c.Escort b l t T e a r x :=
  ⟨h.quote.heading, fun i lo hi => h.pass.valid i lo (hi.trans rn), h.credit, ready, hx⟩

theorem standing (rn : r ≤ n) (ready : c.isle.Ready b l t a r) :
    c.Escort b l t T e a r 0 :=
  h.escort rn ready fun _ _ _ => Banner.Legal.zero

variable [PantryAPI]

theorem walk (rn : r ≤ n) (ready : c.isle.Ready b l t a r) :
    c.Walk b l T 0 r :=
  (h.standing rn ready).procession.walk fun _ _ _ _ => rfl

theorem issuance (lo : c.start ≤ i.castSucc) (hi : i.succ ≤ n)
    (ready : c.isle.Ready b l t a i.castSucc)
    (fee : l.stock.F.B (c.frame 0 i.castSucc) (fare e i.castSucc)) :
    (c.isle.jar i).Issue b l t i (fare e i.succ) := by
  change ((c.booth i).jar (c.rest i.castSucc)).Issue _ _ _ _ _
  rw [restFrame_zero]
  have le := h.quote.tariff i.castSucc
  have upper := h.quote.fare_le i.succ
  have rn := Fin.castSucc_lt_succ.le.trans hi
  obtain ⟨p, tp, price⟩ := h.pass.price i lo hi
  have pay := raise_price price (le_max_left p (fare e i.castSucc)) le (h.quote.fare_le i.castSucc)
  have walk := h.walk rn ready
  have slot := Booth.Licensed.mk h.quote.heading h.quote.q0 (h.quote.tame _ hi)
    (h.pass.valid i lo hi) pay (raise_permit (h.offers i lo hi walk) le)
    ((h.standing rn ready).pref lo le_rfl) (walk.follows _ lo le_rfl).det
    fee (h.quote.pos.trans_le le) (le_max_right ..)
  apply slot.issue
  · rcases max_choice p (fare e i.castSucc) with hp | hf
    · rwa [hp]
    · rw [hf, tax_fare]
      exact upper.trans (h.quote.p i lo hi)
  · rw [tax_fare]; exact upper.trans h.quote.q
  · exact tax_fare.le

theorem climb (lo : c.start ≤ r) (hi : r ≤ n) :
    c.isle.Ready b l t a r ∧ l.stock.F.B (c.frame 0 r) (fare e r) := by
  refine bandInduction (P := fun r =>
    c.isle.Ready b l t a r ∧ l.stock.F.B (c.frame 0 r) (fare e r)) ?_ ?_ lo hi
  · rw [show c.frame 0 c.start = c.base from c.isle.ref_start 0]
    exact ⟨Isle.ready_start, h.credit.price.mono (h.quote.tariff _)⟩
  rintro i lo hi ⟨ready, fee⟩
  have iss := h.issuance lo hi ready fee
  constructor
  · apply ready.step
    have mem {z : Venue I} (hz : z.1 ∈ w.W) : z ∈ b.S :=
      ⟨by rwa [← h.quote.heading.W], trivial⟩
    exact ⟨raise_issue iss (h.quote.fare_le _), restFrame_zero,
      fun hz => h.pass.shore i lo hi _ (mem hz),
      fun hz => h.pass.apart i lo hi _ (mem hz)⟩
  · rw [frame, c.isle.ref_succ 0 lo]
    exact (fee.mono (h.quote.fare_inc Fin.castSucc_lt_succ.le)).add
      (iss.play Banner.Legal.zero).F_bound

theorem ready : c.isle.Ready b l t a n := by
  rcases le_total c.start n with hn | hn
  · exact (h.climb hn le_rfl).1
  · exact Isle.ready_of_le hn

end Base
end Chamber
end PressureFeedback.NonlinearStack

namespace PressureFeedback.NonlinearStack.Chamber

variable [PantryAPI]

public theorem starts : Theory where
  showpiece q k credit offers := by
    have h := Base.mk q (q.pass k) credit offers
    exact ⟨h.ready, fun hx => (h.escort le_rfl h.ready hx).procession.walk
      fun i lo hi weak =>
        (Bool.false_ne_true ((k.terminal i lo hi).symm.trans weak)).elim⟩
  parade q pass credit offers :=
    let h := Base.mk q pass credit offers
    ⟨h.ready, h.walk le_rfl h.ready, fun _ hx => (h.escort le_rfl h.ready hx).procession⟩

end PressureFeedback.NonlinearStack.Chamber

end

end OAI.MathematicalPhysics.NavierStokes
