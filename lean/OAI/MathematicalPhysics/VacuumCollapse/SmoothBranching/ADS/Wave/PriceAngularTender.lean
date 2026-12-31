module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.AngularFam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Cellar.Variation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Latitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.LatticeFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ToneCusp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.MemDensPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Angular donor shifts

Reflecting proof (ADS `iprice`).

* A homogeneity variation through single-cell solutions. Changes mass
  and external field but not frequencies.
* Donor shifts from the KT solution with probe controls.
  Homogeneity minus a response (to cancel the variation of the
  common field) gives a donor for radiation in ordinary cells.
* Sharp estimates for radiation and torque. For these we use the
  more specific criteria on the probes and KT responses to single
  excitations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

-- Internal development at fixed theory assumptions.

set_option linter.unusedSectionVars false

section
namespace Cellar
open ZoomCalc SingleTheory Mem

variable [Request] [Design] [Block] [Loom] [FitTheory] [SingleTheory]
variable [Through] [ThroughTheory] [KmanTheory]
variable [Degree.PairTheory] [ArcTheory] [ElemTheory]

variable {C : Canopy} {e : Bool} {p : ℝ} {x : Bud} {a : K}

/-! ## Amplitude scaling -/

def amplify (t : K) (x : Bud) : Bud :=
  ⟨x.lam, t^2 * x.b, t^2 • x.w, t^2 • x.W, t^2 • x.nu, t • x.X⟩

namespace Clear
variable (hx : Clear x)
include hx

theorem amplify_ρ (t) : (amplify t x).ρ = t^2 • x.ρ :=
  congrArg Trio.first (moments.smul t _ hx.plain)

theorem amplify_σ (t) : (amplify t x).σ = t^2 • x.σ :=
  moments.mass_smul t _ hx.plain

theorem amplify_pot (t) : (amplify t x).pot = t^2 • x.pot := by
  have h : SmoothZ x.ρ Set.univ := hx.good.first.reg.smoothZ
  rw [pot_eq, pot_eq, amplify_ρ hx, (Through.smooth_val.good 0).smul h, smul_sub, smul_sub]
  rfl

theorem amplify_G (t) : (amplify t x).G = t^3 • x.G := by
  have g := Trio.good_scalar hx.pot
  rw [G_eq, G_eq, amplify_pot hx, scalar_smul]
  unfold amplify
  rw [afG.smul, bends.smul_right t ((trios.solid top_pos).smul g _) hx.plain,
    bends.smul_left _ g hx.plain, (tunes.maneuver _ _).smul t hx.plain,
    tunes.smul _ _ _ hx.plain, smul_smul, smul_smul, ← pow_succ', ← smul_add, ← smul_sub]

end Clear

/-! ## Dilation plus amplification -/

def growth (x : Bud) (a : K) : Bud :=
  ⟨x.lam, a * (x.b - x.σ * a.log), x.w, a • x.W, x.nu, a.sqrt • x.X.dil a⟩

theorem growth_one (x) : growth x 1 = x := by
  rw [growth, K.log_one, mul_zero, sub_zero, one_mul, one_smul, moves.dil_one,
    K.sqrt_one, one_smul]

/-- Tangent. -/
def hom (x : Bud) : Bud :=
  ⟨0, x.b - x.σ, 0, x.W, 0, x.X.rDil + x.X⟩

theorem Mild.pos (ha : Mild a) : 0 < a := by
  have d := (ha.hundred.high (by norm_num : (0:ℝ) < 100)).abs_lt_mon
  rw [mon_zero] at d
  simpa only [neg_add_cancel] using lt_sub_iff_add_lt.mp (abs_lt.mp d).1

theorem growth_as {a} (ha : Mild a) (x) :
    growth x a = amplify a.sqrt (x.dil a) := by
  have e := ha.pos
  rw [growth, amplify, Bud.dil, K.sq_sqrt e.le, smul_inv_smul₀ e.ne', smul_inv_smul₀ e.ne']

namespace House
variable (h : House C e p) (hx : x.Fits C e p)
include h hx

theorem growth_out (ha : Mild a) (hg : x.G = 0) :
    (growth x a).G = 0 ∧ (growth x a).ρ = a • x.ρ ∧ (growth x a).σ = a • x.σ := by
  have c := h.clear hx
  have d := h.clear (h.dil hx ha)
  have z : Sheaf.dil a 0 = 0 := by
    funext v n
    simp only [Sheaf.dil, Pack.rdil, Pi.smul_apply, Pi.zero_apply, smul_zero]
  have e : (x.dil a).ρ = x.ρ := congrArg Trio.first (c.dil_fields ha)
  have f : (x.dil a).σ = x.σ := moments.mass_dil ha.hundred _ c.plain
  rw [growth_as ha, d.amplify_ρ, d.amplify_G, d.amplify_σ, K.sq_sqrt ha.pos.le,
    c.dil_G ha, hg, z, smul_zero, smul_zero, e, f]
  exact ⟨rfl,rfl,rfl⟩

theorem growth_trail {a : K → K} (ha : ∀ t ∈ delta, Mild (a t)) (aa : Arc a) :
    Trail C e p (fun t => growth x (a t)) := by
  have cx := h.clear hx
  have pa t ht := (ha t ht).exact.price
  have s := (ha _ zero_mem_delta).exact
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact ⟨hx.lam, hx.W.smul _, ((moves.dil (ha _ ht).hundred).fits h hx.X).smul _⟩
  · have d t ht := (pa t ht).sub s.price
    exact Bud.arc_iff.mpr ⟨.const _, aa.mul ((Arc.const _).sub
      ((Arc.const _).mul (aa.log s.low d))), .const _, aa.gsmul (.const _), .const _,
      (aa.sqrt s.low d).gsmul
        (moves.dil_arc (fun t ht => (ha t ht).hundred) (fun _ _ => cx.plain) aa (.const _))⟩
  · obtain ⟨q,hq,hb⟩ := h.in_ball hx
    let r := 10*q-c 25
    have le : r ≤ q := by unfold r; price [hq]
    have px := (h.ball.mp hb).2
    have m := (cost cx hq px).mass
    obtain ⟨l,b,w,W,n,Y⟩ := Bud.price_iff.mp (px.mono le)
    refine ⟨r, fun t ht => ⟨l, ?_,w,?_,n,?_⟩⟩
    · exact ((pa t ht).mul (b.sub ((m.mul (Price.log _)).mono (by unfold r; price [])))).mono (by price [])
    · exact ((pa t ht).smul W).mono (by price [])
    · exact ((pa t ht).sqrt.smul (moves.dil_price (ha t ht).hundred cx.plain Y)).mono (by price [])

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]

theorem growth_chain {V : Wallet E} {f : Bud → E} (hf : Method h V f) :
    HasDifZ (fun a => f (growth x a)) 1 1 (difZ f x (difZ (growth x) 1 1)) := by
  have d {t} (ht : t ∈ delta) : Mild (1 + t • mon 1000 • (1:K)) := by
    simp only [Mild, Bud.Mild, add_sub_cancel_left, smul_eq_mul, mul_one]
    simpa only [zero_add] using (mem_delta.mp ht).price.mul (.mon 1000)
  have g := h.growth_trail hx (fun _ ht => d ht) (.gline ..)
  obtain ⟨_,hq,hb⟩ := g.wallet h
  have u := (hf.on hq).chain_line (g := growth x) (mon_pos _).ne' g.arc
    (fun _ ht => h.ball.mpr (hb _ ht))
  rwa [growth_one] at u

theorem growth_has : HasDifZ (growth x) 1 1 (difZ (growth x) 1 1) := by
  have i : Method h h.wallet (fun y => y) :=
    method_of (fun hq hy py => ⟨hy,py.mono (by price [hq])⟩) (fun _ a _ => a)
  have u := h.growth_chain hx i
  rwa [HasDifZ.id.difZ] at u

theorem growth_dif : difZ (growth x) 1 1 = hom x := by
  have d := h.growth_has hx
  have i : HasDifZ (fun t : K => t) 1 1 1 := .id
  apply Bud.ext
  · exact (Bud.eye_lam.hasDifZ d).uniq (.const _)
  · have g := i.mul ((HasDifZ.const x.b).sub ((i.log one_ne_zero).const_smul x.σ))
    simp only [smul_eq_mul, K.log_one, mul_zero, sub_zero, one_mul, div_one, mul_one,
      ← add_sub_assoc, add_zero] at g
    exact (Bud.eye_b.hasDifZ d).uniq g
  · exact (Bud.eye_w.hasDifZ d).uniq (.const _)
  · funext n
    have g := i.mul (.const (x.W n))
    rw [one_mul, one_mul, add_zero] at g
    exact ((Bud.eye_W.hasDifZ d).apply n).uniq g
  · exact (Bud.eye_nu.hasDifZ d).uniq (.const _)
  · have dy := moves.dil_dif (h.clear hx).plain
    funext v z
    have g := (i.sqrt zero_lt_one).smul ((dy.apply v).apply z)
    simp only [K.sqrt_one, mul_one, one_smul, moves.dil_one, Pi.add_apply, Pi.smul_apply] at g
    rw [add_left_comm, ← add_smul, add_halves, one_smul] at g
    exact (((Bud.eye_X.hasDifZ d).apply v).apply z).uniq g

theorem hom_fits : (hom x).Fits C e p :=
  ⟨.zero, hx.W, (moves.rDil.fits h hx.X).add hx.X⟩

theorem hom_out (hg : x.G = 0) : difZ Bud.G x (hom x) = 0 ∧
    difZ Bud.ρ x (hom x) = x.ρ ∧ difZ Bud.σ x (hom x) = x.σ := by
  have ha : ∀ᶠ a in nhdsZ (1:K), Mild a := ⟨1000, fun _ g => (mem_disc.mp g).price⟩
  have i (z : K) : HasDifZ (fun a => a*z) 1 1 z := by
    simpa using (show HasDifZ (fun a => a) (1:K) 1 1 from .id).mul (.const z)
  rw [← h.growth_dif hx]
  refine ⟨(h.growth_chain hx h.mG).uniq ?_, funext fun n => ?_,
    (h.growth_chain hx h.mσ).uniq ?_⟩
  · exact (HasDifZ.const 0).congr (ha.mono fun a g => (h.growth_out hx g hg).1.symm)
  · exact ((h.growth_chain hx h.mρ).apply n).uniq
      ((i _).congr (ha.mono fun a g => congrFun (h.growth_out hx g hg).2.1.symm n))
  · exact (i _).congr (ha.mono fun a g => (h.growth_out hx g hg).2.2.symm)

end House

theorem Clear.price_hom (hx : Clear x) (px : Price (-c 24) x) :
    Price (-c 26) (hom x) :=
  have ⟨_,b,_,W,_,X⟩ := Bud.price_iff.mp (px.mono (by price []))
  ⟨.zero,b.sub ((cost hx (by price []) px).mass.mono (by price [])),.zero,W,.zero,
    ((moves.rDil_price hx.plain px.2.2.2.2.2).mono (by price [])).add X⟩

theorem joint_hom {A R : Type} [Reps A R] {U : Set A} {x : A → Bud}
    (hx : ∀ t ∈ U, Clear (x t)) (lx : Bud.Joint x U) :
    Bud.Joint (fun t => hom (x t)) U :=
  ⟨.const _,lx.b.sub (joint hx lx).mass,.const _,lx.W,.const _,
    (moves.rDil_joint (fun t h => (hx t h).plain) lx.X).addJ lx.X⟩

end Cellar
end

section
namespace Pr.Tender
open ZoomCalc Mem Screen Angle WGeo Donors Console

variable [Request] [Design] [Block] [Loom] [Through] [Tide]
variable [FitTheory] [CellarTheory] [HighCellarTheory] [WardLaw] [FloodLaw]

/-! ## Receipts

We build KT pairs (a tangent with multipliers, and a control).
Relative to solving the KT system with probe payments, we relieve
some rows. But critically we have no variations in the frequencies
and no geometric forces. The external field may also vary.
-/

abbrev Payment := Aux × Knobs

structure Receipt (r : Console) (z : Payment) (m lam b : K) (W : KS2 → K) : Prop where
  price : Price (-c 57) z
  fits : z.1.Fits r.s.can false auxTop
  lam : z.1.y.lam = lam
  b : z.1.y.b = b
  w : z.1.y.w = 0
  W : z.1.y.W = W
  mass : r.s.dσ z.1.y = m
  score : Console.score z.1 = 0
  packet : (r.send z).y.X = 0

namespace Receipt

variable {r : Console} {z z' : Payment} {m lam b m' lam' b' : K} {W W'}
variable (h : Receipt r z m lam b W)
include h

theorem paid : r.Paid z (r.send z) := ⟨rfl,h.score⟩

theorem cell (hw : W = 0) : r.face.cell (shift z) b = 0 := by
  rw [← h.b, cell_shift r h.score h.w (h.W.trans hw), h.packet]

theorem weight : r.face.σ (shift z) = m := (σ_shift ..).trans h.mass

variable (hr : r.OK auxTop)
include hr

theorem add (g : Receipt r z' m' lam' b' W') :
    Receipt r (z+z') (m+m') (lam+lam') (b+b') (W+W') := by
  have p := h.paid.add g.paid hr (Bool.false_le _) h.fits g.fits
  exact ⟨h.price.add g.price, h.fits.add g.fits,
    congrArg₂ (· + ·) h.lam g.lam,
    congrArg₂ (· + ·) h.b g.b,
    (congrArg₂ (· + ·) h.w g.w).trans (zero_add _),
    congrArg₂ (· + ·) h.W g.W,
    (hr.var.dσ_add h.fits g.fits).trans (congrArg₂ _ h.mass g.mass),
    p.score_zero, by
      rw [p.equation]
      exact (congrArg₂ (· + ·) h.packet g.packet).trans (zero_add _)⟩

theorem smul {a : K} (ha : Price 0 a) :
    Receipt r (a • z) (a • m) (a • lam) (a • b) (a • W) := by
  have p := h.paid.smul hr (Bool.false_le _) h.fits a
  exact ⟨(ha.smul h.price).mono (zero_add _).ge, h.fits.smul a,
    congrArg (a • ·) h.lam, congrArg (a • ·) h.b,
    (congrArg (a • ·) h.w).trans (smul_zero a), congrArg (a • ·) h.W,
    (hr.var.dσ_smul h.fits a).trans (congrArg _ h.mass),
    p.score_zero, by
      rw [p.equation]
      exact (congrArg (a • ·) h.packet).trans (smul_zero a)⟩

/-- Remove the phase payments by phase testing. -/
theorem equation : r.s.dG z.1.y + press z.2 r.face.chord = 0 := by
  have hp : r.s.dG z.1.y + press z.2 r.face.chord + (∑ i, z.1.phase i • r.s.phCol i) = 0 := by
    have e := h.packet
    change r.s.dG z.1.y + r.s.cols z.1 + press _ _ = 0 at e
    simp only [Stem.cols, ((score_zero _).mp h.score).2, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero, zero_add] at e
    rw [add_right_comm]; exact e
  suffices (∑ i, z.1.phase i • r.s.phCol i) = 0 by rwa [this, add_zero] at hp
  classical
  have tests := WardLaw.tests hr.perfect.toReady (Bool.false_le _)
  have echoes := WardLaw.echoes hr.perfect.toReady (Bool.false_le _) hr.perfect.solved
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : r.s.Active i
  swap
  · rw [Stem.phCol, ite_eq_right hi, smul_zero]
  have t (j) : phaseTap r.s.lam (r.s.phCol j) r.s.X i = if j = i then 1 else 0 := by
    by_cases hj : r.s.Active j
    · exact tests.phCol_phase hj _
    rw [Stem.phCol, ite_eq_right hj, phaseTap_bilinear.zero_left, ite_eq_right (show j ≠ i from
      fun w => hj (w.symm ▸ hi))]
  have u (k) : phaseTap r.s.lam (r.face.chord k) r.s.X i = 0 :=
    FloodLaw.tap (hr.test k) hr.plain _ _
  have h₁ := congrArg (phaseTap r.s.lam · r.s.X i) hp
  simp only [press, phaseTap_bilinear.add_left, echoes.phase h.fits,
    phaseTap_bilinear.sum_left, phaseTap_bilinear.smul_left, t, u,
    mul_zero, Finset.sum_const_zero, zero_add, phaseTap_bilinear.zero_left,
    mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h₁
  rw [h₁, zero_smul]

theorem torque (j) :
    budPair r.s.lam (r.s.dG z.1.y) (r.s.X.rTurn (lat j)) = -r.face.axis (shift z) j := by
  rw [eq_neg_of_add_eq_zero_left (h.equation hr), budPair_bilinear.neg_left]
  simp only [Panel.axis, press, budPair_bilinear.sum_left, budPair_bilinear.smul_left,
    Finset.sum_apply]
  rfl

end Receipt

/-! ## Inputs

Request scalar level, external field, activation, or torque.
-/

structure Order (s : Stem) (u : Aux) : Prop where
  price : Price (-c 26) u
  fits : u.Fits s.can false auxTop

structure Address (s : Stem) (d : Word) : Prop where
  supported (i) : ¬s.Active i → d i = 0
  none : d 0 = 0

theorem Address.zero (s) : Address s 0 :=
  ⟨fun _ _ => rfl, rfl⟩

namespace Order
variable {r : Console} {lam b : K} {W : KS2 → K} {d : Word}

/-- The KT targets with addressed energies yield receipts. -/
theorem receipt (hu : Order r.s (target 0 lam b W d)) (hd : Address r.s d)
    (hr : r.OK auxTop) (g : r.Reach) {m}
    (hm : (∑ i, d i) + lam * r.s.ears 0 = m) :
    Receipt r (r.augment (target 0 lam b W d)) m lam b W := by
  classical
  have sb := supported_target (x := 0) (lam := lam) (b := b) (W := W) hd.supported (r := r)
  have p := hr.paid g (Bool.false_le _) hu.fits sb
  have f := hr.fits_aug (Bool.false_le _) hu.fits
  refine ⟨(hr.price_aug g (Bool.false_le _) hu.fits sb hu.price).mono (by price []),
    f,p.lam,p.b,p.w,p.W,?_,p.score_zero,by rw [p.equation]; rfl⟩
  refine (σ_shift r.face _).symm.trans ((p.mass hr (Bool.false_le _) f).trans ?_)
  rw [← hm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Clr)), hd.none, zero_add]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ =>
    by split; rfl; exact (hd.supported i ‹_›).symm)

end Order

variable (x : Dye)

def hushOrder : Aux := target 0 0 1 0 0

def shoveOrder : Aux := target 0 0 0 0 (Tune.shove x.deltaEar).ears

def launchOrder : Aux := target 0 1 0 0 (reserve (-1))

def fieldOrder : Aux :=
  target 0 0 (x.stem.b - x.stem.σ) x.stem.W 0

def tangent : Payment :=
  (⟨Cellar.hom x.stem.toBud,0,0⟩,0)

variable (χ : Key → Signal)

def hush := (pod x χ).augment hushOrder

def shove := (pod x χ).augment (shoveOrder x)

def launch := (pod x χ).augment launchOrder

def field := (pod x χ).augment (fieldOrder x)

/-- Main ordinary donor: from scaling, cancel the external
field and level changes. -/
def core := x.stem.σ⁻¹ • (tangent x - field x χ)

variable [Book] [Prime]

structure Station (p : Port) (σ : K) : Prop where
  port : p.Admits
  pond : σ ∈ pond
  run : x.Run Prime.stem.W p σ 0
  cosine : x.c = p.c
  ok : (pod x χ).OK auxTop
  reach : (pod x χ).Reach

variable [SingleTheory] [ThroughTheory] [KmanTheory]
variable [Degree.PairTheory] [ArcTheory] [ElemTheory]

variable {x χ} {p : Port} {σ : K}

namespace Station

variable (h : Station x χ p σ)
include h

theorem perfect : x.stem.Perfect false auxTop := h.ok.perfect

theorem house : Cellar.House x.stem.can false auxTop :=
  h.perfect.deck.housed le_rfl

theorem clear : Cellar.Clear x.stem.toBud := h.house.clear h.perfect.fits

theorem price : Price (-c 24) x.stem.toBud :=
  h.perfect.price.1

omit h in
theorem exact_two : ExactPrice 0 (2 : K) :=
  ⟨.ofNat 2, Low.of_abs_le ExactPrice.one.low (by norm_num)⟩

theorem exact_pond : ExactPrice 0 σ :=
  ⟨(Price.ofNat 2).of_abs_le (abs_le.mpr ⟨(le_trans (by norm_num) h.pond.1),
      h.pond.2.trans (by norm_num)⟩),
    (exact_two.inv.low.mono (by norm_num)).of_abs_le
      ((le_trans (by norm_num) h.pond.1).trans (le_abs_self σ))⟩

theorem mass : ExactPrice 0 x.stem.σ :=
  h.run.mass.symm ▸ h.exact_pond

theorem active : x.stem.Active 1 := h.perfect.pin_one.1

theorem impact : x.stem.can.impact 1 = x.stem.can.flag 1 := by
  have g := h.run.flag h.active
  rw [Canopy.impact, h.run.b, Pi.one_apply, one_mul]
  split
  · exact (neg_eq_iff_eq_neg.mpr (by rw [abs_of_neg ‹_›] at g; exact g.symm))
  · exact (abs_of_nonneg (le_of_not_gt ‹_›)).symm.trans g |>.symm

theorem impact_exact : ExactPrice 0 (x.stem.can.impact 1) := by
  rw [Canopy.impact, h.run.b, Pi.one_apply, one_mul]
  split
  · exact ExactPrice.one.neg
  · exact ExactPrice.one

theorem deltaEar : Price (-10) x.deltaEar := by
  rw [Dye.deltaEar, mul_inv, mul_inv]
  exact ((exact_two.inv.price.mul h.run.beta_inv).mul h.impact_exact.inv.price).mono (by norm_num)

omit h in
theorem single_price {a : K} {q} (ha : Price q a) (j : Clr) :
    Price q (Pi.single j a : Word) := by
  intro i
  rw [Pi.single_apply]
  split
  · exact ha
  · exact .zero

theorem hush_order : Order x.stem hushOrder :=
  ⟨price_target .zero .zero (.mono .one (by price [])) .zero .zero,
    fits_target .zero .zero .zero⟩

theorem hush_rcpt : Receipt (pod x χ) (hush x χ) 0 0 1 0 :=
  h.hush_order.receipt (.zero _) h.ok h.reach (by simp)

theorem field_order : Order x.stem (fieldOrder x) :=
  ⟨price_target .zero .zero ((h.price.2.1.mono (by price [] )).sub
    (h.mass.price.mono (by price []))) (h.price.2.2.2.1.mono (by price [])) .zero,
    fits_target .zero .zero h.perfect.fits.W⟩

theorem field_rcpt :
    Receipt (pod x χ) (field x χ) 0 0 (x.stem.b - x.stem.σ) x.stem.W :=
  h.field_order.receipt (.zero _) h.ok h.reach (by simp)

theorem launch_order (hs : p.ts ≠ 0) : Order x.stem launchOrder :=
  ⟨price_target .zero (.mono .one (by price [])) .zero .zero
    (price_reserve (.neg (.mono .one (by price [])))),
    fits_target .zero (fun _ => ⟨h.run.sat.mpr hs, h.perfect.full⟩) .zero⟩

theorem shove_order : Order x.stem (shoveOrder x) :=
  have d := h.deltaEar.mono (by price [])
  ⟨price_target .zero .zero .zero .zero ((single_price d 1).sub (single_price d 2)),
    fits_target .zero .zero .zero⟩

omit h in
private theorem one : (0 : Clr) ≠ 1 := by
  apply ne_of_apply_ne Fin.val
  simp [Nat.mod_eq_of_lt ((by decide : 1 < 8).trans_le Loom.nclr_ge)]

omit h in
private theorem two : (0 : Clr) ≠ 2 := by
  apply ne_of_apply_ne Fin.val
  simp [Nat.mod_eq_of_lt ((by decide : 2 < 8).trans_le Loom.nclr_ge)]

theorem shove_address (ha : x.stem.Active 2) :
    Address x.stem (Tune.shove x.deltaEar).ears where
  supported i hi := by
    rw [Tune.ears, Pi.sub_apply, Pi.single_eq_of_ne
      (show i ≠ 1 from fun w => hi (w.symm ▸ h.active)),
      Pi.single_eq_of_ne (show i ≠ 2 from fun w => hi (w.symm ▸ ha)), sub_zero]
  none := by rw [Tune.ears, Pi.sub_apply, Pi.single_eq_of_ne one, Pi.single_eq_of_ne two, sub_zero]

theorem shove_rcpt (ha : x.stem.Active 2) :
    Receipt (pod x χ) (shove x χ) 0 0 0 0 :=
  h.shove_order.receipt (h.shove_address ha) h.ok h.reach
    (by simp [Tune.ears, Finset.sum_sub_distrib, Pi.single_apply])

theorem launch_rcpt (hs : p.ts ≠ 0) :
    Receipt (pod x χ) (launch x χ) 0 1 0 0 :=
  (h.launch_order hs).receipt ⟨h.ok.reserve _, Pi.single_eq_of_ne one _⟩ h.ok h.reach (by
    have e : (pod x χ).s.ears 0 = 1 := h.run.ears_sat hs
    simp [e, reserve, Pi.single_apply])

theorem tangent_rcpt : Receipt (pod x χ) (tangent x)
    x.stem.σ 0 (x.stem.b - x.stem.σ) x.stem.W := by
  obtain ⟨g,_,m⟩ := h.house.hom_out h.perfect.fits h.perfect.solved
  refine ⟨⟨⟨(h.clear.price_hom h.price).mono (by price []),.zero,.zero⟩,.zero⟩,
    h.house.hom_fits h.perfect.fits,rfl,rfl,rfl,rfl,m,(score_zero _).mpr ⟨rfl,rfl⟩,?_⟩
  change x.stem.dG (Cellar.hom _) + x.stem.cols (tangent x).1 + press 0 _ = 0
  simp [Stem.dG, g, Stem.cols, tangent, press]

theorem core_rcpt : Receipt (pod x χ) (core x χ) 1 0 0 0 := by
  have i := h.mass.inv.price.mono (show (0:ℝ) ≤ -0 from by norm_num)
  simpa only [neg_one_smul, add_neg_cancel, neg_zero, add_zero, smul_zero,
    show x.stem.σ⁻¹ • x.stem.σ = 1 from inv_mul_cancel₀ h.mass.ne_zero,
    core, sub_eq_add_neg]
    using (h.tangent_rcpt.add h.ok (h.field_rcpt.smul h.ok Price.one.neg)).smul h.ok i

theorem core_axis :
    (pod x χ).face.axis (shift (core x χ)) =
      x.stem.σ⁻¹ • -(pod x χ).face.axis (shift (field x χ)) := by
  unfold Panel.axis
  change press (x.stem.σ⁻¹ • (0 - _)) _ = _
  rw [press_smul, zero_sub, ← neg_one_smul K, press_smul, neg_one_smul]
  rfl

theorem core_ρ :
    x.stem.dρ (core x χ).1.y =
      x.stem.σ⁻¹ • (x.stem.ρ - x.stem.dρ (field x χ).1.y) := by
  have f := h.field_rcpt.fits
  have d := h.tangent_rcpt.fits.sub f
  have a : x.stem.dρ (tangent x).1.y = x.stem.ρ :=
    (h.house.hom_out h.perfect.fits h.perfect.solved).2.1
  have v := HighCellarTheory.variations h.perfect.toReady le_rfl
  refine (v.dρ_smul d _).trans (congrArg _ (eq_sub_iff_add_eq.mpr ?_))
  rw [← v.dρ_add d f]
  exact (congrArg x.stem.dρ (sub_add_cancel ..)).trans a

end Station

/-! ## Using the palette -/

theorem low_ell (hp : p.Admits) : Low auxTop p.ell := by
  refine Low.mono ?_ (show (1+a₁/8) ≤ auxTop from by price [])
  simpa only [inv_inv, neg_neg] using hp.ell_inv.inv (inv_ne_zero hp.ell_pos.ne')

variable [Chime] [Palette] [PaletteOK] [PaletteAngle] [ProbeTone] [Script] [Keys]

open Classical in
def donor (χ : Port → Key → Signal) : Donors where
  probe := χ
  main p σ :=
    if p.ts = 0 then shift (core (stopDye p σ) (χ p))
    else shift (launch (stopDye p σ) (χ p))
  scalar p σ := shift (hush (stopDye p σ) (χ p))
  kick p σ := shift (shove (stopDye p σ) (χ p))

variable {d : Port → Key → Signal}

theorem road_one : (1:K) ∈ road := by constructor <;> norm_num

theorem at_stop (hd : Suited d) (hp : p ∈ all) (hσ : σ ∈ pond) :
    Station (stopDye p σ) (d p) p σ where
  port := hp
  pond := hσ
  run := PaletteOK.run hp road_one hσ _
  cosine := PaletteOK.endpt hp hσ _
  ok := ⟨(PaletteOK.run hp road_one hσ _).perfect (low_ell hp) le_rfl,
    hd.broad hp _ (low_ell hp)⟩
  reach := hd.reach hp hσ

namespace Fleet

abbrev stop (a : Port × K) := stopDye a.1 a.2
abbrev station (d : Port → Key → Signal) (a) := pod (stop a) (d a.1)

variable (hd : Suited d)
variable {U : Set (Port × K)} (ha : U ⊆ all ×ˢ pond)
include ha

theorem domain (a) (h : a ∈ U) : a.1.Admits ∧ (1:K) ∈ road ∧ a.2 ∈ pond :=
  ⟨(ha h).1,road_one,(ha h).2⟩

theorem joint : Dye.Joint stop U :=
  PaletteOK.joint (domain ha) (.fst .id) (.const _) (.snd .id) (.const _)

include hd

theorem pt (a) (h : a ∈ U) : Station (stop a) (d a.1) a.1 a.2 :=
  at_stop hd (ha h).1 (ha h).2

theorem bundle : Bundle (station d) U where
  joint := ⟨(joint ha).stem,fun k => (hd.lifts k).comp
    (.pair (.fst (.fst .id)) (.snd .id)) fun _ h => ⟨(ha h).1,trivial⟩⟩
  ok a h := (pt hd ha a h).ok
  reach a h := (pt hd ha a h).reach
  back j p f :=
    PaletteOK.back_joint (domain ha) (.fst .id) (.const _) (.snd .id) (.const _) j p f false

theorem sat : Patch U (fun a => a.1.ts ≠ 0) :=
  ((bundle hd ha).switch_live (0,none)).congr fun a h => (pt hd ha a h).run.sat

theorem mass : LiftsOn (fun a => (stop a).stem.σ) U :=
  (LiftsOn.snd .id).congr fun a h => (pt hd ha a h).run.mass.symm

theorem deltaEar : LiftsOn (fun a => (stop a).deltaEar) U := by
  have i : LiftsOn (fun a => (stop a).stem.can.impact 1) U :=
    ((joint ha).stem.flag.apply _).congr (fun a h => (pt hd ha a h).impact.symm)
  exact (((LiftsOn.const 2).mul (joint ha).beta).mul i).inv fun a h =>
    mul_ne_zero (mul_ne_zero (by norm_num) (pt hd ha a h).run.beta_pos.ne')
      (pt hd ha a h).impact_exact.ne_zero

theorem aug {u : Port × K → Aux}
    (o : ∀ a ∈ U, Order (stop a).stem (u a)) (j : Aux.Joint u U) :
    Aux.Joint (fun a => ((station d a).augment (u a)).1) U ∧
    LiftsOn (fun a => ((station d a).augment (u a)).2) U :=
  (bundle hd ha).augment j (fun a h => (o a h).price) (fun a h => (o a h).fits)

theorem hush : Shift.Joint (fun a => (donor d).scalar a.1 a.2) U :=
  have ⟨j,l⟩ := aug hd ha (fun a h => (pt hd ha a h).hush_order)
    (joint_target .zeroJ (.const _) (.const _) (.const 0) (.const _))
  joint_shift j l

theorem shove : Shift.Joint (fun a => (donor d).kick a.1 a.2) U := by
  have s (i) : LiftsOn (fun a => (Pi.single i (stop a).deltaEar : Word)) U := by
    apply LiftsOn.pi; intro j
    by_cases h : j = i
    · exact (deltaEar hd ha).congr fun _ _ => by rw [h, Pi.single_eq_same]
    exact (LiftsOn.const 0).congr fun _ _ => by rw [Pi.single_eq_of_ne h]
  obtain ⟨j,l⟩ := aug hd ha (fun a h => (pt hd ha a h).shove_order)
    (joint_target .zeroJ (.const _) (.const _) (.const 0) ((s 1).sub (s 2)))
  exact joint_shift j l

theorem launch (g : ∀ a ∈ U, a.1.ts ≠ 0) :
    Shift.Joint (fun a => (donor d).main a.1 a.2) U :=
  have ⟨j,l⟩ := aug hd ha (fun a h => (pt hd ha a h).launch_order (g a h))
    (joint_target .zeroJ (.const _) (.const _) (.const 0) (.const _))
  (joint_shift j l).congr fun a h => (ite_eq_right (g a h)).symm

theorem core (g : ∀ a ∈ U, a.1.ts = 0) :
    Shift.Joint (fun a => (donor d).main a.1 a.2) U := by
  have b := (joint ha).stem.bud
  have m := mass hd ha
  have i := m.inv (fun a h => (pt hd ha a h).mass.ne_zero)
  have t : Aux.Joint (fun a => (tangent (stop a)).1) U :=
    ⟨Cellar.joint_hom (fun a h => (pt hd ha a h).clear) b,.const _,.const _⟩
  obtain ⟨j,l⟩ := aug hd ha (fun a h => (pt hd ha a h).field_order)
    (joint_target .zeroJ (.const _) (b.b.sub m) b.W (.const _))
  refine (joint_shift (z := fun a => Tender.core (stop a) (d a.1)) ?_ ?_).congr
    (fun a h => (ite_eq_left (g a h)).symm)
  · exact (t.sub j).smul i
  · exact i.smul ((LiftsOn.const 0).sub l)

theorem main : Shift.Joint (fun a => (donor d).main a.1 a.2) U :=
  have s := sat hd ha
  .glue₂ s.1 s.2 (fun _ _ => em _)
    (launch hd (fun _ h => ha h.1) (fun _ h => h.2))
    (core hd (fun _ h => ha h.1) (fun _ h => not_not.mp h.2))

end Fleet

/-! ## Sharper estimates at ordinary stops -/

open Ultra

/-- Hypotheses for sharp estimates: a ground and radiation,
tracking probes, and the exact characteristics of KT replies. -/
structure Equipped (x : Dye) (χ : Key → Signal) (p : Port) (σ : K)
    (r : ℝ) (B : KS2 → K) (R : Piper.Reed) : Prop extends Station x χ p σ where
  ground : Ground p.ell B
  color : Clean false p.ell p.vert B (x.colorRead σ)
  static : x.stem.Active 6
  track : Tracking x χ p r ProbeTone.table
  encore : x.Encore p σ r B R

def skyOrder (x : Dye) : Aux := target 0 0 x.stem.skyMean x.stem.W 0

def sky (x : Dye) (χ : Key → Signal) : Payment := (pod x χ).augment (skyOrder x)

def extra (x : Dye) := x.stem.b - x.stem.σ - x.stem.skyMean

def see (x : Dye) (a : Aux) : KS2 → K := x.stem.bodyRead (x.stem.dρ a.y)

def twirl (x : Dye) (a : Aux) : Fin 3 → K := x.beta • x.stem.dΩ a.y

def echo (x : Dye) (a : Aux) := (see x a, twirl x a)

namespace Equipped
variable [WhiskLaw] [IntegrationTheory] [GenericTheory] [KBridgeTheory] [Tone.Cusp]
variable {r : ℝ} {B : KS2 → K} {R : Piper.Reed}
variable (h : Equipped x χ p σ r B R)
include h

abbrev Fits (x : Dye) := Aux.Fits x.stem.can false auxTop

variable {u v : Aux}

theorem echo_add (hu : Fits x u) (hv : Fits x v) :
    echo x (u+v) = echo x u + echo x v := by
  have v₁ := HighCellarTheory.variations h.perfect.toReady le_rfl
  have v₂ := WhiskLaw.variation h.perfect.toReady le_rfl
  unfold echo see twirl
  rw [show (u+v).y = u.y+v.y from rfl, v₁.dρ_add hu hv, v₂.dΩ_add hu hv, smul_add]
  rfl

theorem echo_smul (hu : Fits x u) (a : K) :
    echo x (a • u) = a • echo x u := by
  have v₁ := HighCellarTheory.variations h.perfect.toReady le_rfl
  have v₂ := WhiskLaw.variation h.perfect.toReady le_rfl
  unfold echo see twirl
  rw [show (a • u).y = a • u.y from rfl, v₁.dρ_smul hu, v₂.dΩ_smul hu, smul_comm x.beta]
  rfl

theorem echo_aug (hu : Fits x u) :
    see x ((pod x χ).augment u).1 =
      see x ((pod x χ).back u) + press ((pod x χ).augment u).2 (see x ∘ (pod x χ).response) ∧
    twirl x ((pod x χ).augment u).1 =
      twirl x ((pod x χ).back u) + press ((pod x χ).augment u).2 (twirl x ∘ (pod x χ).response) := by
  let z := ((pod x χ).augment u).2
  let g := (pod x χ).response
  have f : Fits x (press z g) ∧ echo x (press z g) = press z (echo x ∘ g) := by
    unfold press
    induction (Finset.univ : Finset Key) using Finset.induction_on with
    | empty =>
        simpa using And.intro (show Fits x 0 from .zero) (h.echo_smul hu 0)
    | @insert k s hk ih =>
        have a := h.ok.fits_response le_rfl k
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        refine ⟨(a.smul _).add ih.1, (h.echo_add (a.smul _) ih.1).trans ?_⟩
        exact congrArg₂ (· + ·) (h.echo_smul a _) ih.2
  have a := h.echo_add ((h.ok.kit le_rfl).back hu) f.1
  rw [f.2] at a
  constructor
  · simpa only [Prod.fst_add, press, Prod.fst_sum, Prod.smul_fst] using! congrArg Prod.fst a
  · simpa only [Prod.snd_add, press, Prod.snd_sum, Prod.smul_snd] using! congrArg Prod.snd a

theorem kill (hu : Fits x u) (s : (pod x χ).Supported (score u)) :
    (pod x χ).Kill ((pod x χ).back u) ((pod x χ).augment u).2 :=
  have g := h.ok.supported_back le_rfl hu s
  ⟨h.ok.supported_ctrl h.reach g, h.ok.score_ctrl h.reach g⟩

omit h in
theorem lint_smul {ell a} {f} (hf : Lint ell f) (ha : Price 0 (a : K)) : Lint ell (a • f) := by
  simpa only [smul_zero, pastiche_zero] using (pastiche_zero.mpr hf).smul ha

theorem lint_zero : Lint p.ell 0 := by
  simpa only [zero_smul] using lint_smul (h.encore.hush h.track.static) Price.zero

variable {k : Key} {a : K}

omit h in
theorem response_eq (k : Key) :
    (pod x χ).response k =
      x.stem.reply false (tableTune ProbeTone.table k) (χ k) := by
  refine congrArg (x.stem.back false false) ?_
  rcases k with ⟨_,_|_⟩ <;> rfl

theorem probe_lint (hk : (pod x χ).Live k) (ha : High 0 a) :
    Lint p.ell (a • see x ((pod x χ).response k)) := by
  rw [response_eq]
  exact h.encore.probe (by rcases k with ⟨_,_|_⟩ <;> trivial) (h.track.play hk) ha

theorem probe_twirl (hk : (pod x χ).Live k) :
    High 0 (twirl x ((pod x χ).response k)) := by
  rw [response_eq]
  rcases k with ⟨i,_|j⟩ <;> {
    have g := h.encore.momentum (by trivial) (h.track.play hk)
    simp only [tableTune, sub_zero] at g
    exact g }

variable {y : Knobs}

theorem ripple_twirl (hs : (pod x χ).Supported y) (py : Price 0 y) :
    High 0 (press y (twirl x ∘ (pod x χ).response)) :=
  High.sum fun k _ => by
    by_cases hk : (pod x χ).Live k
    · simpa only [zero_add] using! (py k).smul_high (h.probe_twirl hk)
    rw [hs k hk, zero_smul]
    exact .zero

theorem ripple_lint (hs : (pod x χ).Supported y) (hy : High 0 y) :
    Lint p.ell (press y (see x ∘ (pod x χ).response)) := by
  unfold press
  induction (Finset.univ : Finset Key) using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact h.lint_zero
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk]
      by_cases g : (pod x χ).Live k
      · exact (h.probe_lint g (hy.apply k)).add ih
      rwa [hs k g, zero_smul, zero_add]

/-- If controls are particularly cheap the whole correction is lint,
and the angular momentum variation still accurate. -/
theorem easy (fu : Fits x u) (su : (pod x χ).Supported (score u))
    {m : Fin 3 → K}
    (lint : Lint p.ell (see x ((pod x χ).back u)))
    (mom : High 0 (twirl x ((pod x χ).back u) - m))
    (cheap : ∀ y, (pod x χ).Kill ((pod x χ).back u) y → High 0 y) :
    Lint p.ell (see x ((pod x χ).augment u).1) ∧
    High 0 (twirl x ((pod x χ).augment u).1 - m) := by
  obtain ⟨e,g⟩ := h.echo_aug fu
  have k := h.kill fu su
  rw [e,g,add_sub_right_comm]
  exact ⟨lint.add (h.ripple_lint k.1 (cheap _ k)), mom.add (h.ripple_twirl k.1 (cheap _ k).price)⟩

theorem two : x.stem.Active 2 := h.encore.active.2

theorem shove_basic (hp : p ∈ belt) :
    Lint p.ell (see x (shove x χ).1) ∧
    High 0 (twirl x (shove x χ).1 - x.stem.body 2) := by
  have a : (Tune.shove x.deltaEar).Allowed x p := ⟨hp.2.1,hp.2.2.2,hp.2.2.1,rfl⟩
  have pl : (Tune.shove x.deltaEar).Play x.stem.can r p.ell 0 :=
    ⟨⟨h.active,h.two⟩,by simp [Tune.vocal],by simp [Tune.vocal],by simp [Tune.vocal]⟩
  have e : (pod x χ).back (shoveOrder x) = x.stem.reply false (.shove x.deltaEar) 0 :=
    congrArg (x.stem.back false false) rfl
  refine h.easy h.shove_order.fits (supported_target (h.shove_address h.two).supported) ?_ ?_ ?_
  · rw [e]; exact h.encore.shove a
  · rw [e]; exact h.encore.momentum a pl
  · rw [e]; exact fun _ => h.track.shove a

/-- Prepay one static probe, so we start from the hush excitation. -/
theorem hush_basic :
    Lint p.ell (see x (hush x χ).1) ∧ High 0 (twirl x (hush x χ).1) := by
  let k : Key := (6,none)
  let a := (pod x χ).face.chord k
  let v := Tune.hush.kick x.stem (χ k)
  have eq : v = target (-a) 0 1 0 0 := rfl
  have fv : Fits x v :=
    fits_target (h.ok.fits_chord false k).neg .zero .zero
  have sv : (pod x χ).Supported (score v) :=
    supported_target (d := 0) (fun _ _ => rfl)
  let y : Knobs := Pi.single k 1
  have sy : (pod x χ).Supported y := fun _ hi =>
    Pi.single_eq_of_ne (by rintro rfl; exact hi h.static) _
  have e : v = hushOrder - inX (press y (pod x χ).face.chord) := by
    simp only [eq, press, y, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact Aux.ext (Bud.ext (sub_zero _).symm (sub_zero _).symm (sub_zero _).symm
      (sub_zero _).symm (sub_zero _).symm (zero_sub a).symm) (sub_zero _).symm (sub_zero _).symm
  have e' : ((pod x χ).augment v).1 = (hush x χ).1 := by
    rw [e,h.ok.aug_offset h.reach le_rfl h.hush_order.fits sy]
    exact sub_zero _
  rw [← e', ← sub_zero (twirl _ _)]
  exact h.easy fv sv (h.encore.hush h.track.static)
    (h.encore.momentum trivial h.track.static) (fun _ => h.track.hush)

omit h in
theorem haze_price (ha : a ≲ₖ[haze] 1) : Price 0 a := by
  rw [price_iff_kbound, mon_zero]
  exact ha.mono haze_le_thin

omit h in
theorem sky_price (hy : SkyBound y) : Price 0 y := by
  have e := ExactPrice.logSize.sqrt K.logSize_pos.le
  rintro ⟨i,_ | j⟩
  · have py := (haze_price (hy i).1).mul e.inv.price
    rw [mul_inv_cancel_right₀ e.ne_zero] at py
    exact py.mono (by norm_num)
  exact ((hy i).2 j).price

theorem inv_mass : σ⁻¹ ≲ₖ[haze] 1 := by
  have b : (2:K) ≲ₖ[haze] 1 := by simpa only [map_ofNat] using KBound.real (b := haze) 2
  have p : 0 < σ := lt_of_lt_of_le (by norm_num) h.pond.1
  refine KBound.trans (.of_le (inv_nonneg.mpr p.le) ?_) b
  exact (inv_le_comm₀ p (by norm_num)).mpr (le_trans (by norm_num) h.pond.1)

/-- Dyadic combination: for a single pulse adjustment we have the
required profile even if the adjustment is multiplied by a
standard integer. -/
theorem sky_clean (hs : (pod x χ).Supported y) (hy : SkyBound y) :
    Clean false p.ell p.vert B
      (x.roundRead σ + (-σ⁻¹) • press y (see x ∘ (pod x χ).response)) := by
  rw [press, Finset.smul_sum]
  apply h.encore.clean.shift
  intro k _ n
  by_cases hk : (pod x χ).Live k
  swap
  · rw [hs k hk, zero_smul, smul_zero, smul_zero, add_zero]
    exact h.encore.clean
  have c : (n : K) * (-σ⁻¹) ≲ₖ[haze] 1 :=
    KBound.mul_right (by simpa only [map_natCast] using KBound.real (b := haze) (n:ℝ)) h.inv_mass.neg
  rw [smul_smul (n:K), smul_smul]
  rcases k with ⟨i,_|j⟩
  · rw [Function.comp_apply, response_eq]
    refine h.encore.add_tap (h.track.play hk) ?_
    rw [mul_assoc _ (y _)]
    exact c.mul_left (hy i).1
  · exact h.encore.clean.lint (h.probe_lint hk
      (by simpa only [zero_add] using (haze_price c).mul_high ((hy i).2 j)))

theorem skyFits : Fits x (skyOrder x) := fits_target .zero .zero h.perfect.fits.W

def density (x : Dye) (a : Aux) :=
  x.stem.σ⁻¹ • (x.stem.bodyRead x.stem.ρ - see x a)

theorem sky_basic :
    Clean false p.ell p.vert B (density x (sky x χ).1) ∧
    High 0 (twirl x (sky x χ).1) := by
  have e : (pod x χ).back (skyOrder x) = x.stem.reply false .sky 0 :=
    congrArg (x.stem.back false false) rfl
  have g := h.kill h.skyFits (supported_target (d := 0) fun _ _ => rfl)
  rw [e] at g
  have b := h.track.sky g
  obtain ⟨i,j⟩ := h.echo_aug h.skyFits
  rw [sky, density, i,j,e]
  constructor
  · rw [h.run.mass, ← sub_sub, smul_sub, sub_eq_add_neg, ← neg_smul]
    exact h.sky_clean g.1 b
  · have pl : Tune.sky.Play x.stem.can r p.ell 0 :=
      ⟨trivial,by simp [Tune.vocal],by simp [Tune.vocal],by simp [Tune.vocal]⟩
    refine High.add ?_ (h.ripple_twirl g.1 (sky_price b))
    rw [← sub_zero (twirl _ _)]
    exact h.encore.momentum trivial pl

theorem split_field : field x χ = sky x χ + extra x • hush x χ := by
  have e : fieldOrder x = skyOrder x + extra x • hushOrder := by
    unfold fieldOrder skyOrder hushOrder Console.target
    refine Aux.ext (Bud.ext ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_
    all_goals simp [extra]
  rw [field, e, h.ok.aug_add le_rfl h.skyFits (h.hush_order.fits.smul _),
    h.ok.aug_smul le_rfl h.hush_order.fits]
  rfl

theorem price_W : Price 0 x.stem.W := h.run.field.symm ▸ Tone.Cusp.price

theorem dW (i) : Price 0 (kRderiv i x.stem.W) :=
  h.run.field.symm ▸ Tone.Cusp.price_kRderiv i

theorem price_sky : Price 0 x.stem.skyMean := by
  refine price_circleZ ?_ (fun _ _ => h.price_W _)
  refine h.perfect.fits.W.reg.liftsOn.comp ?_ (Set.mapsTo_univ ..)
  unfold Pack.lon
  have l : Lifts (Function.uncurry KS2.longitude) :=
    ⟨Function.uncurry S2.longitude, fun _ _ _ h => h.fst.longitude h.snd⟩
  have k : Lifts (Function.uncurry KS2.rotate) :=
    ⟨Function.uncurry S2.rotate, fun _ _ _ h => h.fst.ks2_rotate h.snd⟩
  exact k.comp₂_univ (.const _) (l.comp₂_univ .id (.const _))

theorem price_extra : Price 0 (extra x) := by
  have o : Price 0 x.offset :=
    (((Price.ofNat 100).mul ExactPrice.logSize.price).mono (by norm_num)).of_abs_le
      (le_trans h.run.offset (le_abs_self _))
  refine Price.sub (.sub ?_ h.mass.price) h.price_sky
  rw [Dye.offset] at o
  have g : Price 0 (gasH x.beta) := (Price.log _).sub (Price.real _)
  have d := g.sub (((Price.real Vv).mul ExactPrice.logSize.price).mono (by norm_num))
  simpa using o.sub ((h.mass.price.mul d).mono (by norm_num))

theorem field_basic :
    Clean false p.ell p.vert B (density x (field x χ).1) ∧
    High 0 (twirl x (field x χ).1) := by
  have fs := h.ok.fits_aug le_rfl h.skyFits
  have e : echo x (field x χ).1 =
      echo x (sky x χ).1 + extra x • echo x (hush x χ).1 := by
    rw [h.split_field, Prod.fst_add, Prod.smul_fst, sky,
      h.echo_add fs (h.hush_rcpt.fits.smul _), h.echo_smul h.hush_rcpt.fits]
  obtain ⟨i,j⟩ := Prod.mk.inj (show
    (see x (field x χ).1, twirl x (field x χ).1) =
      (see x (sky x χ).1 + extra x • see x (hush x χ).1,
       twirl x (sky x χ).1 + extra x • twirl x (hush x χ).1) from e)
  rw [density, i, j, ← sub_sub, smul_sub, sub_eq_add_neg, ← neg_smul]
  exact ⟨h.sky_basic.1.lint
    (lint_smul (lint_smul h.hush_basic.1 h.price_extra)
      (h.mass.inv.price.neg.mono (by norm_num))),
    h.sky_basic.2.add (by simpa using h.price_extra.smul_high h.hush_basic.2)⟩

theorem core_clean : Clean false p.ell p.vert B (see x (core x χ).1) := by
  rw [see, h.core_ρ]
  exact h.field_basic.1

/-! ## Torque

We only need L1 control for the density in the whisk identity.
-/

variable {f : KS2 → K}

theorem whisk_bound (hf : Lifts f) (j : Fin 2) :
    ∃ a, Price 0 a ∧ |whisk (lat j) x.stem.W f| ≤
      a * (∫ᶻ n, |x.stem.bodyRead f n| ∂kProb2) := by
  let G := kRderiv j.castSucc x.stem.W
  have hg : Lifts G :=
    (h.perfect.fits.W.reg.op (kRderiv _) h.house.pos.le).liftsOn
  have r : Lifts (x.stem.bodyRead f) := by
    have l : Lifts (Function.uncurry KS2.rotate) :=
      ⟨Function.uncurry S2.rotate, fun _ _ _ h => h.fst.ks2_rotate h.snd⟩
    exact hf.comp (l.comp₂_univ (.const _) .id) (Set.mapsTo_univ ..)
  have e : (∫ᶻ n, |x.stem.bodyRead f n| ∂kProb2) = ∫ᶻ n, |f n| ∂kProb2 := by
    rw [kProb_integral r.abs, kProb_integral hf.abs]
    exact congrArg _ (kArea2_rotate _ hf.abs)
  have c : CompactZ (Set.univ : Set KS2) :=
    MeasureZ.Finite.compact_set (μ := kProb2)
  obtain ⟨n,_,m⟩ := c.exists_isMaxOn ⟨KS2.longitude 0 0,trivial⟩ hg.abs
  simp only [whisk, lat, single_one_dotProduct, e]
  refine ⟨|G n|, (h.dW _ n).abs,
    (abs_integralZ_le_integralZ_abs (μ := kProb2) (hg.mul hf).integrableZ).trans ?_⟩
  rw [← integralZ_const_mul]
  refine integralZ_mono (hg.mul hf).abs.integrableZ
    (((LiftsOn.const _).mul hf.abs).integrableZ) (fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (m (Set.mem_univ i)) (abs_nonneg _)

theorem whisk_lint (hf : Lifts f) (g : Lint p.ell (x.stem.bodyRead f)) (j : Fin 2) :
    High 0 (whisk (lat j) x.stem.W f) := by
  obtain ⟨_,a,e⟩ := h.whisk_bound hf j
  simpa only [zero_add] using (a.mul_high (g.l1 h.port.ell_pos)).of_abs_le
    (e.trans (le_abs_self _))

theorem whisk_clean (hf : Lifts f)
    (g : Clean false p.ell p.vert B (x.stem.bodyRead f)) (j : Fin 2) :
    Price 0 (whisk (lat j) x.stem.W f) := by
  obtain ⟨_,a,e⟩ := h.whisk_bound hf j
  simpa only [zero_add] using (a.mul (g.l1 h.ground h.port.ell_pos)).of_abs_le
    (e.trans (le_abs_self _))

theorem dρ_lifts (a : Aux) (fa : Fits x a) : Lifts (x.stem.dρ a.y) :=
  ((HighCellarTheory.variations h.perfect.toReady le_rfl).dρ fa).reg.liftsOn

omit h in
theorem whisk_smul (a W f) (b : K) :
    whisk a W (b • f) = b * whisk a W f := by
  simp only [whisk, Pi.smul_apply, smul_eq_mul, mul_left_comm _ b, integralZ_const_mul]

omit h in
theorem whisk_sub (a W f g) :
    whisk a W (f-g) = whisk a W f - whisk a W g := by
  simp only [whisk, Pi.sub_apply, mul_sub, integralZ_sub]

theorem whisk_base (j) : Price 0 (whisk (lat j) x.stem.W x.stem.ρ) := by
  have l : Lifts x.stem.ρ := h.clear.good.first.reg.liftsOn
  have a := h.whisk_clean (f := σ⁻¹ • x.stem.ρ) ((LiftsOn.const σ⁻¹).smul l) h.color j
  rw [whisk_smul] at a
  simpa only [mul_inv_cancel_left₀ h.exact_pond.ne_zero, zero_add] using h.exact_pond.price.mul a

theorem whisk_field (j) :
    Price 0 (whisk (lat j) x.stem.W (x.stem.dρ (field x χ).1.y)) := by
  have a := h.whisk_clean (h.dρ_lifts _ h.core_rcpt.fits) h.core_clean j
  rw [h.core_ρ, whisk_smul, whisk_sub] at a
  simpa only [mul_inv_cancel_left₀ h.mass.ne_zero, sub_sub_cancel] using
    (h.whisk_base j).sub ((h.mass.price.mul a).mono (zero_add _).ge)

def spin (v : Fin 3 → K) : Axis := arr2 (v 1) (-v 0)

omit h in
theorem spin_eq (j : Fin 2) (v : Fin 3 → K) (b : K) :
    cross3 (lat j) (b • axisZ) ⬝ᵥ v = -spin (b • v) j := by
  fin_cases j <;> simp [lat, axisZ, spin, cross3, dotProduct, Fin.sum_univ_succ]

def ringAxis (x : Dye) (χ : Key → Signal) (z : Payment) :=
  (pod x χ).face.axis (shift z)

variable {z : Payment} {m l b : K} {W : KS2 → K}

theorem torque_eq (g : Receipt (pod x χ) z m l b W) (j) :
    ringAxis x χ z j = spin (twirl x z.1) j -
      whisk (lat j) x.stem.W (x.stem.dρ z.1.y) - whisk (lat j) W x.stem.ρ := by
  have i := WhiskLaw.lin h.perfect.toReady le_rfl g.fits h.perfect.solved g.w (lat j)
  rw [g.W,h.run.w,spin_eq] at i
  exact neg_injective ((g.torque h.ok j).symm.trans (i.trans (by unfold twirl; abel)))

variable {v : Fin 3 → K}

omit h in
theorem high_spin (g : High 0 v) (j : Fin 2) : High 0 (spin v j) := by
  fin_cases j
  · exact g.apply 1
  · exact (g.apply 0).neg

theorem core_torque : Price 0 (ringAxis x χ (core x χ)) := by
  have f : Price 0 (ringAxis x χ (field x χ)) := fun j => by
    rw [h.torque_eq h.field_rcpt j]
    exact (((high_spin h.field_basic.2 j).price).sub (h.whisk_field j)).sub (h.whisk_base j)
  rw [ringAxis,h.core_axis]
  exact (h.mass.inv.price.smul f.neg).mono (by norm_num)

omit h in
theorem whisk_zero (a ρ) : whisk a 0 ρ = 0 := by
  simp [whisk, kRderiv, dotProduct]

theorem hush_torque : Price 0 (ringAxis x χ (hush x χ)) := fun j => by
  rw [h.torque_eq h.hush_rcpt j, whisk_zero, sub_zero]
  exact ((high_spin h.hush_basic.2 j).sub
    (h.whisk_lint (h.dρ_lifts _ h.hush_rcpt.fits) h.hush_basic.1 j)).price

omit h in
theorem spin_sub (v w) (j) : spin (v-w) j = spin v j - spin w j := by
  fin_cases j <;> simp [spin,sub_eq_add_neg,add_comm]

theorem shove_torque_near (hp : p ∈ belt) (j) :
    High 0 (ringAxis x χ (shove x χ) j - spin (x.stem.body 2) j) := by
  have g := h.shove_rcpt h.two
  rw [h.torque_eq g j, whisk_zero, sub_zero, sub_right_comm, ← spin_sub]
  exact (high_spin (h.shove_basic hp).2 j).sub
    (h.whisk_lint (h.dρ_lifts _ g.fits) (h.shove_basic hp).1 j)

open scoped Matrix

theorem lever : x.stem.body 2 = x.stem.can.frm.rotate *ᵥ axisZ := by
  funext i
  simp only [Matrix.mulVec, axisZ, dotProduct_single_one, Stem.body]

theorem spin_price : Price 0 (spin (x.stem.body 2)) := by
  have g : Price 0 (x.stem.body 2) := by
    rw [h.lever]
    simpa only [zero_add, Cellar.axis, axisZ] using x.stem.can.frm.price_rotate.mulVec (Cellar.axis_price 2)
  intro j; fin_cases j
  · exact g 1
  · exact (g 0).neg

theorem spin_strength (hp : p ∈ belt) :
    let z := spin (x.stem.body 2)
    ExactPrice 0 (z 0 ^ 2 + z 1 ^ 2) := by
  have e : x.stem.body 2 ⬝ᵥ x.stem.body 2 = 1 := by
    rw [h.lever,KS3.rotate_dot,axisZ,single_one_dotProduct,Pi.single_eq_same]
  refine ⟨((h.spin_price 0).pow 2).mono (by norm_num) |>.add
      (((h.spin_price 1).pow 2).mono (by norm_num)), ?_⟩
  refine (Station.exact_two.inv.low.mono (by norm_num)).of_abs_le
    (le_trans ?_ (le_abs_self _))
  simp only [dotProduct, Fin.sum_univ_three, ← pow_two, show x.stem.body 2 2 = x.c from h.run.vertical 2,
    h.cosine] at e
  have i := pow_le_pow_left₀ ((show 0 ≤ (0.59:K) from by norm_num).trans hp.2.2.1.1)
    hp.2.2.1.2 2
  change _ ≤ x.stem.body 2 1 ^ 2 + (-x.stem.body 2 0) ^ 2
  rw [neg_sq, abs_of_pos (by norm_num : 0 < (2:K)⁻¹)]
  linarith only [e,i]

theorem shove_torque (hp : p ∈ belt) : Price 0 (ringAxis x χ (shove x χ)) :=
  fun j => by simpa using (h.shove_torque_near hp j).price.add (h.spin_price j)

theorem shove_strength (hp : p ∈ belt) :
    let z := ringAxis x χ (shove x χ)
    ExactPrice 0 (z 0 ^ 2 + z 1 ^ 2) := by
  intro z
  let v := spin (x.stem.body 2)
  have a j : High 0 (z j ^ 2 - v j ^ 2) := by
    rw [sq_sub_sq]
    simpa only [zero_add] using ((h.shove_torque hp j).add (h.spin_price j)).mul_high
      (h.shove_torque_near hp j)
  have b : High 0 ((z 0 ^ 2 + z 1 ^ 2) - (v 0 ^ 2 + v 1 ^ 2)) := by
    rw [← sub_add_sub_comm]
    exact (a 0).add (a 1)
  have c : ExactPrice 0 (v 0 ^ 2 + v 1 ^ 2) := h.spin_strength hp
  simpa using c.add b

end Equipped

/-! ## Donor assembly -/

theorem stocked (hd : Suited d) (hp : p ∈ ordinary) (hσ : σ ∈ pond) :
    ∃ r R, Equipped (stopDye p σ) (d p) p σ r (PaletteAngle.broad p.ell p.ts) R := by
  obtain ⟨r,hr⟩ := exists_exact (show p.Admits from hp.1).ell_pos.ne'
  obtain ⟨s,R,_,e⟩ := ProbeTone.get hp.1 road_one hσ hr 0
  exact ⟨_,_,at_stop hd hp.1 hσ,PaletteAngle.broad_good hp.1, PaletteAngle.color hp.1 hσ,
    s,hd.track hp hσ hr,e hp.2 rfl rfl⟩

open Equipped

theorem emission (p σ) (z : Payment) :
    (donor d).emission p σ (shift z) = see (stopDye p σ) z.1 :=
  funext fun _ => congrFun (ρ_shift ((donor d).atTip p σ) z) _

theorem Receipt.earns {m l b} {z : Payment}
    (g : Receipt (pod (stopDye p σ) (d p)) z m l b 0)
    (h : p.ts = 0 → Price 0 (ringAxis (stopDye p σ) (d p) z)) :
    (donor d).Earns p σ m l b (shift z) :=
  ⟨price_shift g.price, fits_shift g.fits, g.cell rfl, g.weight, g.lam, h⟩

theorem main_eq (hp : p ∈ ordinary) :
    (donor d).main p σ = shift (core (stopDye p σ) (d p)) :=
  ite_eq_left hp.2

variable [WhiskLaw] [IntegrationTheory] [GenericTheory] [KBridgeTheory] [Tone.Cusp]

theorem funded (hd : Suited d) : (donor d).OK where
  broad := hd.broad
  lifts := hd.lifts
  probe_at := hd.probe_at
  main_joint := Fleet.main hd Set.Subset.rfl
  scalar_joint := Fleet.hush hd (fun _ h => ⟨h.1.1,h.2⟩)
  kick_joint := Fleet.shove hd (fun _ h => ⟨h.1.1.1,h.2⟩)
  sat {p σ} hp hs hσ := by
    rw [show (donor d).main p σ = shift (launch (stopDye p σ) (d p)) from ite_eq_right hs]
    exact ((at_stop hd hp hσ).launch_rcpt hs).earns fun t => (hs t).elim
  mass hp hσ := by
    obtain ⟨_,_,h⟩ := stocked hd hp hσ
    rw [main_eq hp]
    exact h.core_rcpt.earns (fun _ => h.core_torque)
  clean hp := by
    refine ⟨_,PaletteAngle.broad_good hp.1, fun q hq e _ hσ => ?_⟩
    obtain ⟨_,_,h⟩ := stocked hd hq hσ
    rw [main_eq hq, emission, ← e, hp.2.trans hq.2.symm]
    exact h.core_clean
  level {p σ} hp hσ := by
    obtain ⟨_,_,h⟩ := stocked hd hp hσ
    rw [show (donor d).scalar p σ = shift (hush (stopDye p σ) (d p)) from rfl, emission]
    exact ⟨h.hush_rcpt.earns (fun _ => h.hush_torque),h.hush_basic.1⟩
  torque {p σ} hp hσ := by
    obtain ⟨_,_,h⟩ := stocked hd hp.1 hσ
    rw [show (donor d).kick p σ = shift (shove (stopDye p σ) (d p)) from rfl, emission]
    exact ⟨(h.shove_rcpt h.two).earns (fun _ => h.shove_torque hp),
      (h.shove_basic hp).1,h.shove_strength hp⟩

theorem make [TrackLaw] : DonorLaw :=
  have ⟨_,hd⟩ := TrackLaw.suited
  ⟨_,funded hd⟩

end Pr.Tender
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Tender.make

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
