module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Sale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Visage.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Stitch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice

/-!
# Simultaneous correction

Proof of `BrushTheory`. There are two kinds of demand: a physical
demand on spacetime, or an optical demand on an energy graph. This
file builds both and handles the width and divergence budgets. We
invoke the preparatory task-assignment theorem (`Pass.Theory`) and
the two different per-wing makers. On combining their output, we
really gain accuracy, thanks to the sharp leading-response analysis
in the credit and dictionary arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc
open scoped Matrix

open Credit
open Pass (Tray)
open Rotate (Iso RM)

lemma price_zero_range [Zoom] {x : K} (h : x ∈ Set.Icc 0 1) : Price 0 x :=
  Price.one.of_abs_le (by rw [abs_of_nonneg h.1, abs_one]; exact h.2)

lemma az_cov [Zoom] {t z : K} {P P' : KV 3}
    (h : (Iso.az t z).m *ᵥ ktx 0 P = ktx 0 P') (r : K) :
    (Iso.az t z).m *ᵥ ktx r P = ktx r P' := by
  have h0 : (Iso.az t z).m *ᵥ ktx r 0 = ktx r 0 := by
    rw [Iso.m_az, Iso.azMat_mulVec]
    ext i
    have h₁ : ktx r (0 : KV 3) 1 = 0 := ktx_succ r 0 (0 : Fin 3)
    have h₂ : ktx r (0 : KV 3) 2 = 0 := ktx_succ r 0 (1 : Fin 3)
    fin_cases i <;> simp [h₁, h₂]
  rw [show ktx r P = ktx r 0 + ktx 0 P by rw [← ktx_add, add_zero, zero_add],
    Matrix.mulVec_add, h0, h, ← ktx_add, add_zero, zero_add]

section

variable [Request] [Design] [Forecast] [Zoom]
variable {e : Venue} {r : Tray} {i : Fin e.y.steps} {d : ℝ}
          {a : K → Set K4} {T : Scene → K} {F G : Point → K} {H : Head}

lemma Setup.waste_price (p : Setup e r T F) (z) : Price 0 (r.waste z) :=
  price_zero_range (p.manifest.ok.range z)

lemma Setup.trim_price (p : Setup e r T F) (z) : Price 0 (T z) :=
  price_zero_range (p.range z)

lemma Setup.on_sky (p : Setup e r T F) {z} (hz : z ∈ r.query) : z ∈ sky :=
  (p.manifest.ok.query hz).1

lemma Gap.exact [Silo.Warden.LowTheory] {z} (h : Gap e F z) (ok : e.OK)
    (hz : z ∈ sky) : ExactPrice 0 (covector F z) :=
  exact_covector (ok.nom.healthy _ _) hz (by yearprice []) h

/-! ## Optical demand -/

/-- Requested change in Hamiltonian at the target energy. -/
def light (r : Tray) (T : Scene → K) (F G : Point → K) (H : Head) : Pass.Goal :=
  fun z => -(shutter 97 r.waste T G z) * (invoice H F z).re

namespace View

variable (o : View e r a T F G H d)

include o

lemma seen {z : Point} {k : K} (hk : k ≤ 98) (hz : z ∈ sky)
    (nz : shutter k r.waste T G z ≠ 0) :
    Gap e F z ∧ Price d (invoice H F z) := by
  obtain ⟨h₁, h₂, h₃⟩ := shutter_ne nz
  exact o.wedge z hz (by linarith) (by linarith) (by linarith)

lemma price {z : Point} (hz : z ∈ sky) :
    Price d (light r T F G H z) := by
  by_cases h0 : shutter 97 r.waste T G z = 0
  · rw [light, h0, neg_zero, zero_mul]; exact Price.zero
  simpa only [zero_add, light] using
    (price_shutter 97 r.waste T G z).neg.mul (o.seen (by norm_num) hz h0).2.re

lemma per [Silo.Warden.LowTheory] (ok : e.OK) (p : Setup e r T F)
    (turn : Head.Turns e H)
    {v v' t z} (j : e.group.Jump v v' t z) (x P P') (hP : P ∈ Tone.sphere)
    (hP' : P' ∈ Tone.sphere) (pair : (Iso.az t z).m *ᵥ ktx 0 P = ktx 0 P') :
    light r T F G H ((v', (Iso.az t z).pos x), P') =
    light r T F G H ((v, x), P) := by
  let z₀ := ((v, x), P)
  let z₁ := ((v', (Iso.az t z).pos x), P')
  have hs : shutter 97 r.waste T G z₁ = shutter 97 r.waste T G z₀ := by
    simp only [z₁, z₀, shutter, p.jumps j, p.manifest.ok.jumps j,
      o.mask.jumps j x P P' hP hP' pair]
  rw [light, light, hs]
  by_cases h : shutter 97 r.waste T G z₀ = 0
  · rw [h, neg_zero, zero_mul, zero_mul]
  have hz : (x, covector F z₀) ∈ zone :=
    (o.seen (by norm_num) hP h).1.exact ok hP
  have hc : (Iso.az t z).m *ᵥ covector F z₀ = covector F z₁ := by
    have hf : F z₁ = F z₀ := o.target.jumps j x P P' hP hP' pair
    rw [covector, covector, hf]
    exact az_cov pair _
  have hi : invoice H F z₁ = invoice H F z₀ := by
    rw [invoice, ← hc]
    exact turn.jump_ham j hz
  rw [hi]
end View

private lemma aperture_sharp
    (reg : Head.Sharp e (mark e a i.val) H) :
    Sharp e.nom (Pass.width e i 0.10) (angular e.y e.j i.val) (e.y.x * c 178)
      (fun z => (H.2 z.1 z.2).re) where
  lifts := reg.lifts.re
  probe {γ} hγ hz hq hv hx hm := by
    have cost : (mark e a i.val).width e.y ≤ Pass.width e i 0.10 := by
      change radial e.y e.j i.val + tiny e.y ≤ radial e.y e.j i.val + _
      exact add_le_add_right (by unfold tiny; yearprice []) _
    have cone : e.y.aim e.j 18000 ≤ e.y.x * c 178 := by yearprice []
    exact (reg.probe (γ := γ)
      ⟨hγ, fun ht => disc_anti cost (hv _ ht), fun ht => disc_anti cost (hx _ ht),
       fun ht => hm _ ht, fun ht => ⟨hz _ ht, (hq _ ht).mono cone⟩⟩).re

private lemma budget_dawn (e : Venue) : e.dawn ≤ e.y.aim e.j 1000 := by
  yearprice []

private lemma budget_mask (e : Venue) : 1e6 * e.y.B0 ≤ e.y.aim e.j 1000 := by
  yearprice [(e.y.width_bounds (Year.aimPage e.j) 0).1]

lemma View.aperture [ArcTheory] [ElemTheory] [Silo.Warden.LowTheory]
    (o : View e r a T F G H d) (p : Setup e r T F) (ok : e.OK)
    (reg : Head.Sharp e (mark e a i.val) H) :
    Aperture (Pass.width e i 0.10) (angular e.y e.j i.val) (light r T F G H) := by
  have hm := (e.y.width_pos (Year.aimPage e.j) 1000).le
  have hi : (i.val : ℝ) ≤ e.y.steps := Nat.cast_le.mpr i.isLt.le
  have ha : e.y.aim e.j 1000 ≤ angular e.y e.j i.val :=
    (e.y.width_mono _ (by decide)).trans (angular_lo ..)
  have hr : angular e.y e.j i.val + e.y.aim e.j 1000 ≤ Pass.width e i 0.10 := by
    unfold angular Pass.width radial
    yearprice []
  have hq : angular e.y e.j i.val < e.y.x * c 178 := by
    unfold angular
    yearprice [hi]
  have h := ha.trans ((le_add_of_nonneg_right hm).trans hr)
  have mask := (budget_mask e).trans h
  exact request_aperture hm ha hr hq ok.nom.healthy
    (ok.nom.width.mono' (budget_dawn _)) (aperture_sharp reg)
    (p.manifest.ok.uniform.mono' mask) (p.uniform.mono' mask) (o.mask.aperture.mono h ha)
    p.waste_price p.trim_price (fun z hz => price_zero_range (o.range z hz))
    (o.target.aperture.mono h ha) (fun _ hz nz => (o.seen le_rfl hz nz).1)

lemma View.fit [ArcTheory] [ElemTheory] [Silo.Warden.LowTheory]
    (o : View e r a T F G H d) (p : Setup e r T F) (ok : e.OK)
    (reg : Head.Sharp e (mark e a i.val) H) (turn : Head.Turns e H) :
    Pass.Goal.Fit r e i d (light r T F G H) where
  price _ _ hp := o.price hp
  jumps _ _ _ _ j := o.per ok p turn j
  lifts := (o.aperture p ok reg).lifts.mono (fun _ h => h.2)
  hol s P hp := (o.aperture p ok reg).hol (s, P) hp
  support s P _ ne := by
    rw [light] at ne
    have nz := neg_ne_zero.mp (left_ne_zero_of_mul ne)
    obtain ⟨hW, hT, -⟩ := shutter_ne nz
    dsimp only at hW hT
    exact ⟨p.need s (by linarith) (by linarith), by linarith⟩

lemma light_eq [Silo.Warden.LowTheory] (ok : e.OK) (p : Setup e r T F) (turn : Head.Turns e H)
    {z} (hz : z ∈ r.query) :
    (light r T F G H z : KC) = -(shutter 97 r.waste T G z • invoice H F z) := by
  have hi : (invoice H F z).im = 0 := turn.real_ham _ ((p.gap hz).exact ok (p.on_sky hz))
  exact KC.ext (by simp [light]) (by simp [hi])

/-! ## Physical demand -/

end

section
variable [Zoom]

def cut (r : Tray) (T : Scene → K) (z : Scene) : K :=
  -(gate 97 (r.waste z) * gate 97 (T z))

lemma cut_on {r : Tray} {T : Scene → K} {z : Scene}
    (h : cut r T z ≠ 0) : r.waste z < 0.99 ∧ T z < 0.99 := by
  rw [cut, neg_ne_zero, mul_ne_zero_iff] at h
  exact ⟨lt_of_not_ge fun hb => h.1 (gate_zero (by linarith)),
    lt_of_not_ge fun hb => h.2 (gate_zero (by linarith))⟩

lemma cut_price (r : Tray) (T : Scene → K) (z : Scene) : Price 0 (cut r T z) := by
  simpa only [zero_add, cut] using ((gate_price 97 (r.waste z)).mul (gate_price 97 (T z))).neg

/-- Density request. -/
def patch (r : Tray) (T : Scene → K) (H : Head) (z : Scene) : RM :=
  cut r T z • (H.1 z.1 z.2).map KC.re

private lemma lift_turn (u : Iso) (b : RM) :
    Film.lift (u.m * b * u.mᵀ) = u.mat (Film.lift b) := by
  change (Matrix.map _ (algebraMap K KC)) = _
  rw [Matrix.map_mul, Matrix.map_mul]
  rfl

end

section

variable [Request] [Design] [Forecast] [Zoom]
variable {e : Venue} {r : Tray} {T : Scene → K} {F : Point → K} {H : Head}

lemma patch_eq (turn : Head.Turns e H) (v x) :
    Film.lift (patch r T H (v, x)) = cut r T (v, x) • H.1 v x := by
  have h : Film.lift ((H.1 v x).map KC.re) = H.1 v x :=
    Matrix.ext fun i j => KC.ext (KC.ofK_re _) ((KC.ofK_im _).trans (turn.real_e v x i j).symm)
  rw [patch, map_smul, h]

lemma patch_per (turn : Head.Turns e H) (p : Setup e r T F) :
    Film.Turns e.group (Function.curry (patch r T H)) := by
  have inj : Function.Injective Film.lift := Matrix.map_injective KC.ofK_injective
  intro v v' t z hj x
  apply inj
  simp only [Function.curry, lift_turn, patch_eq turn, turn.jump_e hj,
    cut, p.jumps hj, p.manifest.ok.jumps hj]
  simp only [Iso.mat, Matrix.mul_smul, Matrix.smul_mul]

lemma patch_width [ElemTheory] {l : Lease}
    (p : Setup e r T F) (reg : Head.Sharp e l H)
    {w : ℝ} (hw : l.width e.y ≤ w) (hm : 1e6 * e.y.B0 ≤ w) :
    UniformZ w (patch r T H) := by
  have h : UniformZ w (cut r T) :=
    ((gate_uniform 97 (p.manifest.ok.uniform.mono' hm) p.waste_price).mul'
      (gate_uniform 97 (p.uniform.mono' hm) p.trim_price)).neg'
  exact h.ksmul (.matrix (fun i j => (reg.width.entry i j).re.mono' hw))

lemma div_cover [Pass.CoverTheory]
    (turn : Head.Turns e H) {w w' : ℝ}
    (hn : UniformZ w (Function.uncurry e.nom)) (h : UniformZ w' (patch r T H))
    {v x q} (hc : Price q (Raw.div (e.nom.cx v)
      (fun y => cut r T (v, y) • H.1 v y) x)) :
    Price q (Pass.Cover.div (Function.uncurry e.nom) (patch r T H) (v, x)) := by
  have he : (fun y => cut r T (v, y) • H.1 v y) = (fun y => (patch r T H (v, y)).map KC.ofK) :=
    funext fun y => (patch_eq turn v y).symm
  rw [he] at hc
  intro j
  rw [← KC.ofK_re (Pass.Cover.div _ _ _ j), ← Pass.CoverTheory.div_complex hn h]
  exact (hc j).re

private lemma to_patch [RawTheory] {p : Parcel} {w} {b : Film}
    (hb : p.SoundNow w b) (hw : 0 ≤ w) (v x) :
    Raw.Patch w (b.cx v) x := by
  have d : (-(b.cx v x).det).re = -(b v x).det := by
    have h : (b.cx v x).det = ((b v x).det : KC) :=
      ((algebraMap K KC).map_det _).symm
    simp only [h, KC.neg_re, KC.ofK_re]
  exact ⟨hw, (Film.uniform_cx hb.width v).hol x,
    fun y _ i j => ((hb.healthy v y).price i j).ofK.mono (neg_nonpos.mpr hw),
    fun y _ => (hb.healthy v y).symm.map _,
    d.symm ▸ neg_pos.mpr (hb.healthy v x).det_neg,
    d.symm ▸ (hb.healthy v x).det_low.neg.mono hw⟩

private lemma recovery_fee (ok : e.OK) (d : ℝ) :
    d + e.y.x * c 175 ≤ (d - e.y.x * c 160) + e.world.gain := by
  have hx : e.z.x = e.y.f := ok.long.2
  change _ ≤ _ + (e.z.x * e.z.menu.v 210)
  have hz : e.y.x ≤ e.z.x := by rw [hx]; yearprice []
  trans (d - e.y.x * c 160) + (e.y.x * c 178)
  · yearprice []
  gcongr <;> yearprice []

private lemma movement_fee (d : ℝ) {w : ℝ} (hw : w ≤ e.y.aim e.j 150001) :
    d + e.y.x * c 175 ≤ e.y.tol - 10000 * w + (d - e.y.x * c 160) := by
  have h₁ : e.y.x * c 175 + e.y.x * c 160 ≤ e.y.x * c 176 := by yearprice []
  have h₂ : e.y.x * c 176 + 10000 * (e.y.aim e.j 150001) ≤ e.y.tol := by yearprice []
  linarith only [h₁, h₂, hw]

namespace Body

variable [Pen.Press] [Pen.Chief] [FolioTheory] [RawTheory] [Silo.Warden.LowTheory]
variable {l : Lease} {g : Visitor e.toParcel} {s : OrderSheet e.y} {d : ℝ}

/-- Recovery. Here we use a Ward of the cumulative campaign, gaining
an amount that would not be available just by differentiating. Also,
since the actual and nominal metrics are close and narrow, the gain
transfers to a nominal divergence. -/
lemma div_nom (o : Body e r T s (e.earn g s) d) (cpg : e.Campaign g l s)
    (fg : g.FolioReady) {v x} (hx : r.waste (v, x) < 0.99) :
    Price (d + e.y.x * c 175) (Raw.div (e.nom.cx v) ((e.earn g s).1 v) x) := by
  obtain ⟨U, guard, covers, density⟩ := o.core v
  have h : Price (d + e.y.x * c 175) (Raw.div (s.bed.cx v) ((e.earn g s).1 v) x) :=
    (cpg.ward fg guard _ density x (covers x hx)).mono
      (le_min (by yearprice []) (recovery_fee cpg.ok d))
  have sbd := cpg.bed_sound
  have hw := (e.y.width_pos (Year.aimPage e.j) 150000).le.trans cpg.lease.S_lo
  have hw' : e.dawn ≤ l.S :=
    (budget_dawn e).trans ((e.y.width_mono _ (by decide)).trans cpg.lease.S_lo)
  refine Raw.price_div_move (p := e.y.tol)
    (to_patch (cpg.ok.nom.mono hw') hw v x) (to_patch sbd.toSoundNow hw v x)
    ?_ (density x (covers x hx)) h (movement_fee _ cpg.lease.S_hi)
  intro y _ i j
  have he := ((sbd.now v y).sub_symm i j).ofK
  rw [Matrix.sub_apply, KC.ofK_sub] at he
  exact he

variable [Theory] [ArcTheory] [ElemTheory] [Pass.CoverTheory]

lemma want (o : Body e r T s (e.earn g s) d) (p : Setup e r T F)
    {a} {i : Fin e.y.steps} (cpg : e.Campaign g (half e a i) s) (fg : g.FolioReady) :
    Pass.Want r e i d (patch r T (e.earn g s)) := by
  have hw : (half e a i).width e.y ≤ Pass.width e i 0.51 := by
    change _ + e.y.step / 2 + tiny e.y ≤ radial _ _ _ + _
    rw [add_assoc]
    exact add_le_add_right (by unfold tiny; yearprice []) _
  have hm : 1e6 * e.y.B0 ≤ Pass.width e i 0.51 := by
    exact (budget_mask e).trans ((e.y.width_mono _ (by decide)).trans
      (cpg.lease.S_lo.trans ((Lease.le_width _ _).trans hw)))
  have w := patch_width p cpg.sharp hw hm
  refine ⟨fun z => ((cpg.sharp.symm _ _).map KC.re).smul _, w, ?_,
    patch_per cpg.turns p, ?_, ?_⟩
  · intro z
    by_cases h : cut r T z = 0
    · rw [patch, h, zero_smul]; exact Price.zero
    obtain ⟨_, _, covers, density⟩ := o.core z.1
    intro i j
    have he := (density z.2 (covers _ (cut_on h).1) i j).re
    rw [patch, Matrix.smul_apply, Matrix.map_apply]
    simpa only [zero_add] using (cut_price _ _ _).smul he
  · intro z nz
    have h := cut_on (r := r) (T := T) (z := z)
      (fun hc => nz (by rw [patch, hc, zero_smul]))
    exact p.need z h.1 h.2
  · rintro ⟨v, x⟩ low
    have hx : r.waste (v, x) < 0.99 := low.trans (by norm_num)
    apply div_cover cpg.turns cpg.ok.nom.width w
    refine price_div_gate (k := 97) (p.manifest.ok.uniform.fix_fst v) (fun _ => p.waste_price _)
      (p.uniform.fix_fst v) (fun _ => p.trim_price _) (by linarith)
      ((cpg.sharp.width.fix_fst v).holAt x)
      (o.div_nom cpg fg hx) ?_
    intro lo hi
    exact (o.collar v x hx (by linarith) (by linarith)).mono (by yearprice [])

end Body

end

/-! ## Billing the leading responses

For either half-step, we can transfer the per-wing optical
guarantees *at nominal momenta* to effective ones on the target graph.
Rather than transferring each wing separately we first combine
them, then use the narrow regularity of the effective Hamiltonians
directly.
-/

section

variable [Request] [Design] [Forecast] [Zoom]
variable {e : Venue} {l : Lease} {i : Fin e.y.steps} {d : ℝ}
         {g : Visitor e.toParcel} {s : OrderSheet e.y}
         {k : Bool} {b : Bid e k} {r : Tray} {T : Scene → K} {F : Point → K}

private lemma refund_fee (hl : l.Good e.y e.j) (d : ℝ) (k : Bool) :
    0 ≤ l.width e.y ∧ l.width e.y < e.y.x * c 178 ∧
    d + e.y.x ≤ wageFloor e.y d k + e.y.x * c 178 - l.width e.y := by
  have w0 : 0 ≤ l.width e.y :=
    ((e.y.width_pos _ _).le.trans hl.S_lo).trans (l.le_width _)
  have w : l.width e.y ≤ e.y.x * c 160 :=
    hl.width_hi.trans (by yearprice [])
  refine ⟨w0, w.trans_lt (by yearprice []), ?_⟩
  have f : d - e.y.x * c 170 ≤ wageFloor e.y d k := by
    cases k <;> simp only [wageFloor, Bool.false_eq_true, ↓reduceIte] <;> yearprice []
  have cost : e.y.x * c 170 + e.y.x * c 160 + e.y.x ≤ e.y.x * c 178 := by yearprice []
  linarith only [w, f, cost]

private lemma award_fee (e : Venue) (d : ℝ) :
    d + e.y.x ≤ d + e.y.x * c 174 := by yearprice []

private lemma wing_fee (e : Venue) (d : ℝ) : d + e.y.x ≤ d + 2 * e.y.x :=
  add_le_add_right (by linarith only [e.y.pos]) _

variable [ArcTheory] [Silo.Warden.LowTheory]
         [Pen.Press] [Pen.Chief] [Theory] [CentsTheory]

lemma Tender.refund (tb : Tender r l i d b)
    (p : Setup e r T F)
    (cpg : e.Campaign g l s) (fresh : e.Fresh s i.val k) (hd : 52 * e.y.p e.j ≤ d) :
    (∀ z ∈ r.query, Price (d + e.y.x)
      (invoice (e.earn g (b.add i s)) F z - invoice (e.earn g s) F z -
        invoice (b.reward i) (energy e.nom) z)) ∧
    (∀ v x, Price (d + e.y.x)
      ((e.earn g (b.add i s)).1 v x - (e.earn g s).1 v x - (b.reward i).1 v x)) := by
  have award := CentsTheory.award cpg fresh hd tb.funded
  have main := award.main.mono (award_fee e d)
  have afterC := cpg.add hd tb.funded
  obtain ⟨nonneg, cheap, fee⟩ := refund_fee cpg.lease d k
  refine ⟨fun z hz => ?_, fun v x => main.fst v x⟩
  have movement :=
    price_transfer (L := Function.uncurry (b.change g s i).2)
      (fun _ h => award.change.snd _ _ h)
      (fun _ h => (afterC.sharp.hol h).sub (cpg.sharp.hol h))
      nonneg cheap (p.on_sky hz) (cpg.ok.nom.healthy _ _) (p.gap hz)
  have nominal : ExactPrice 0 (covector (energy e.nom) z) := p.manifest.ok.ray_exact hz
  exact (movement.mono fee).sub_trans (main.snd _ _ nominal)

end

/-! ## Collating bids -/

section

variable [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] [Zoom]
variable [RawTheory] [Pass.Theory]

variable {e : Venue} {r : Tray} {i : Fin e.y.steps} {d : ℝ} {a : K → Set K4}

/-- Combining the bids for optical work, with reward at the nominal shell. -/
lemma buy_light [Visage.Theory] (ok : e.OK)
    (lease : (half e a i).Good e.y e.j)
    (m : Pass.Manifest r e) (safe : ∀ v x, (v, x) ∈ r.safe → x ∈ a v)
    (hd : 52 * e.y.p e.j ≤ d) {D : Pass.Goal} (want : D.Fit r e i d) :
    ∃ b : Bid e true, Tender r (half e a i) i d b ∧
      ∀ z ∈ r.query, Price (d + e.y.x) (invoice (b.reward i) (energy e.nom) z - D z) := by
  obtain ⟨_, task, _, work, total⟩ := Pass.Theory.brush ok m want
  choose kit h using fun w =>
    Visage.Theory.warm ok m.ok (work w).1 hd lease safe (work w).2
  refine ⟨⟨kit, 0⟩, ⟨⟨fun w => (h w).issued, Soft.zero, fun _ => rfl⟩,
    fun v => ⟨fun w => (h w).screened v, fun _ _ => rfl⟩,
    fun v x _ w => e.idles_brush w v x _⟩, ?_⟩
  rintro ⟨⟨v, x⟩, P⟩ hz
  simp only [Bid.reward, e.linear_zero, add_zero, invoice, Prod.snd_sum, Finset.sum_apply]
  rw [← total _ _ _ (m.ok.query hz).1, KC.ofK_sum, ← Finset.sum_sub_distrib]
  exact Price.sum (fun w _ => ((h w).optical _ _ _ hz).mono (wing_fee ..))

/-- Combining the physical bids. The bed contribution uses additivity
of the linear response. -/
lemma buy_patch [StitchTheory] (a : K → Set K4) (ok : e.OK)
    (manifest : Pass.Manifest r e) (hd : 52 * e.y.p e.j ≤ d)
    {S : Scene → RM} (want : Pass.Want r e i d S) :
    ∃ b : Bid e false, Tender r (mark e a (i.val + 1)) i d b ∧
      (∀ z ∈ r.query, Price (d + e.y.x) (invoice (b.reward i) (energy e.nom) z)) ∧
      ∀ v x, r.waste (v, x) ≤ 0.05 →
        Price (d + e.y.x) ((b.reward i).1 v x - Film.lift (S (v, x))) := by
  obtain ⟨_, task, work, total⟩ := Pass.Theory.paint ok manifest want
  choose kit m h using fun w =>
    StitchTheory.sell manifest.ok ok hd (work w).1 (work w).2
  let b : Bid e false := ⟨kit, ∑ w, m w⟩
  have reward : b.reward i =
      ∑ w, (e.wingHead i false w (kit w) + e.linear (m w)) := by
    simp only [b, Bid.reward, e.linear_sum (fun w _ => (h w).soft), Finset.sum_add_distrib]
  refine ⟨b, ?_, ?_, ?_⟩
  · have hw : (Stitch.payday e i).Widens (mark e a (i.val + 1)) :=
      ⟨le_rfl, le_rfl, le_rfl, fun _ => Set.empty_subset _⟩
    exact
      ⟨⟨fun w => (h w).issued.widen hw, Soft.sum (fun w _ => (h w).soft), by simp⟩,
       fun v => ⟨fun w => (h w).screened v, fun x hx => by
         simp only [b, Finset.sum_apply]
         exact Finset.sum_eq_zero fun w _ => not_ne_iff.mp fun nz => hx ((h w).safe nz)⟩,
       fun _ _ hx w => (h w).idles hx⟩
  · intro z hz
    simp only [reward, invoice, Prod.snd_sum, Finset.sum_apply]
    exact Price.sum (fun w _ => ((h w).optic hz).mono (wing_fee ..))
  · intro v x hx
    simp only [reward, Prod.fst_sum, Finset.sum_apply]
    rw [← total, map_sum, ← Finset.sum_sub_distrib]
    exact Price.sum (fun w _ => ((h w).physical (hx.trans (by norm_num))).mono (wing_fee ..))

end

/-! ## Gains -/

public section

theorem brushTheory
    [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]
    [ArcTheory] [ElemTheory] [Silo.Warden.LowTheory] [RawTheory]
    [Pass.CoverTheory] [Pass.Theory] [Theory] [CentsTheory] [FolioTheory]
    [Visage.Theory] [StitchTheory] :
    BrushTheory where
  brush := by
    intro _ e r T F G a d i g s p cpg fresh hd o
    have want := o.fit p cpg.ok cpg.sharp cpg.turns
    have campaign := cpg.widen (widens_brush e a i) (good_brush i cpg.lease)
    obtain ⟨b, tb, matchLight⟩ := buy_light cpg.ok campaign.lease p.manifest o.safe hd want
    refine ⟨b, tb, fun z hz => ?_⟩
    have h := ((tb.refund p campaign fresh hd).1 z hz).sub_trans (matchLight z hz)
    rwa [light_eq cpg.ok p cpg.turns hz, sub_neg_eq_add] at h
  paint := by
    intro _ e r T F a d i g s p cpg fresh hd fg o
    have want := o.want p cpg fg
    obtain ⟨b, tb, neutral, matchDensity⟩ := buy_patch a cpg.ok p.manifest hd want
    have campaign := cpg.widen (widens_paint e a i) (good_paint cpg.lease)
    obtain ⟨op, phys⟩ := tb.refund p campaign fresh hd
    refine ⟨b, tb, fun z hz => ?_, fun v x hx => ?_⟩
    · simpa only [sub_add_cancel] using (op z hz).add (neutral z hz)
    · have h := (phys v x).sub_trans (matchDensity v x hx)
      have on : gate 97 (r.waste (v, x)) = 1 := gate_one (by linarith only [hx])
      rwa [patch_eq cpg.turns, cut, on, one_mul, neg_smul, sub_neg_eq_add] at h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Sync.brushTheory

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync
