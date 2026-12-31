module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop.Admission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.NSP
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Listening at high frequency

For the long-time comparison it suffices to listen at a packet,
even on a slice. We show that in such tests:

* The low-frequency displacement from an earlier time is negligible.
* Listening to an impulse propagated in the wide chart is equivalent
  to listening via the sketch with substituted data, using the grid.
* Even without a comparison symbol, high, late, or locally inactive
  tests of this type are negligible.

For these conclusions we use stationary tests through a chain,
finding a walk if there is a nonnegligible response. We also
give the calculus for composing the signed propagation
through Duhamel on a step and for accumulating the errors despite
the long times.

We apply this to the exact solve on the chamber, via a spatially
windowed solution and comparison source. At the end of the playthrough
we compare the packet listening test on the terminal slice to two
"scores": listening to the comparison source via the sketch, at both
signs, summed over slices on all steps of the grid. Slices can
also be scored as zero under the frequency and position criteria.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Bichar EAlg Param Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Filter Set MeasureTheory Hinge
open Micro (cis)
open scoped ContDiff Topology

attribute [local instance] WKB.makeMaster makeLatency makeGait makeTempo

local notation "sm" => Budget.level YY

/-! ## Terminal test -/

def hearDot : Ten ℂ →L[ℝ] Ten ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))

lemma sp_grad_slice {g : V 4 → ℝ} {t : ℝ} {x : V 3}
    (h : DifferentiableAt ℝ g (tx t x)) :
    ‖sp (grad g (tx t x))‖ ≤ ‖fderiv ℝ (fun y => g (tx t y)) x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  change ‖pd i.succ g (tx t x)‖ ≤ _
  rw [← pd_tx_right h i]
  exact ((fderiv ℝ _ _).le_opNorm _).trans (by rw [Pi.norm_single, norm_one, mul_one])

section
variable [Scale] {σ r t : Hy ℝ} {A : Hy Beam} {X : Hy CFld}

lemma foot [TestAPI] (h : BoxTest σ A X) : Ev (Foot 0 X) :=
  filter_all _ => ⟨(¡h.smooth).of_le (by simp), ¡h.hasCompactSupport⟩

variable [Fact Scale.Ok]

lemma typed_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Hy (V 4 → E)} {x : Hy (V 3)} {p d : Hy ℝ}
    (h : Typed p d g (tx t x)) : Typed p d (fun y => g (tx t y)) x := by
  apply h.comp_centered (f := fun y => tx t y)
  simp only [← tx_sub, sub_self]
  exact (Typed.zero.prodMk Typed.id_sub).map (txCLE 3).toContinuousLinearMap

variable [TestAPI]

lemma focused_star (h : Focused σ r A X) : Focused σ r A.neg (star X) :=
  ⟨h.std,h.pos,h.lt,h.freq.neg,h.test.conj⟩

lemma focusedHigh_star (h : FocusedHigh σ r A X) : FocusedHigh σ r A.neg (star X) :=
  ⟨focused_star h.toFocused, h.high, by
    change Freq (sp (-A.k)) r
    simp only [sp_neg]
    exact h.spatial.neg⟩

lemma box_grad_freq (h : FocusedHigh σ r A X)
    {γ : Hy Bend} (hg : Lim ‖γ‖) {x : Hy (V 3)} (hx : Mic σ A.x (tx t x)) :
    Freq (sp (grad (boxPhase γ A) (tx t x))) r := by
  apply h.spatial.perturb_of_bound scaleOk (h.freq.std.map₂ h.std (· - ·))
    (h.pos.mono fun a => sub_lt_self _ a)
  simp only [← sp_sub, neg_sub]
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sp_le _)))
    (grad_boxPhase hg h.freq hx)

/-- Against either sign, the low remainder at the terminal slice is invisible. -/
lemma terminal (h : FocusedHigh σ r A X) (hr : Ev (floorRate < r))
    {f : Hy VecFld} (hf : Low floorRate f) : ‖testSlice X t f‖ ≺[powb] 1 := by
  intro nz
  have u := focusedHigh_star h
  obtain ⟨γ,hg,m,hm,he⟩ := u.test
  let φ : Hy (V 3 → ℝ) := fun x => boxPhase γ A.neg (tx t x)
  let a : Hy (V 3 → ℂ) := fun x => m (tx t x) ⬝ᵥ f x
  have loud : 1 ≲[powb] ‖∫ x, cis (φ x) • a x‖ := by
    refine nz.trans (.of_ev_eq ?_)
    filter_upwards [foot h.test, hf.continuous, he] with _ ht hf he
    rw [ht.testSlice_eq t hf]
    have he' (x) : star (sliceAt X t x) = cis (φ x) • m (tx t x) := he _
    simp only [he', smul_dotProduct]
    rfl
  let p : Hy ℝ := max (max σ floorRate) (r/2)
  have sp' : Std YY p := h.std.map₂ h.freq.std fun s r => max (max s floorRate) (r/2)
  have pσ : Ev (σ ≤ p) := .of_forall (le_max_of_le_left (le_max_left ..))
  have pr : Ev (p < r) := by
    filter_upwards [h.lt, h.high, hr] with _ hs g l
    have : 0 < r := floor_pos.trans l
    exact max_lt (max_lt (hs.elim (·.trans_le g) id) l) (half_lt_self this)
  obtain ⟨d,sd,hd⟩ := hf
  have mic (x : Hy (V 3)) (hx : Ev (a x ≠ 0)) : Mic σ A.neg.x (tx t x) :=
    hm.supp _ (hx.mono fun e z => e (by simp only [a,z,zero_dotProduct]))
  have bound (x : Hy (V 3)) (hx : Ev (a x ≠ 0)) : ‖x - sp A.neg.x‖ ≲[powb] 1 := by
    simpa only [sp_tx] using ((mic x hx).sp.tiny.bound.mono level_le_powb)
  have mic' (x : Hy (V 3)) (hx : Ev (x ∈ tsupport a)) : Mic σ A.neg.x (tx t x) := by
    by_contra h
    refine ev_not.mp (?_ : Ev (x ∉ tsupport a)) hx
    simp only [notMem_tsupport_iff_eventuallyEq]
    refine Mic.eventuallyEq (p := σ) (fun y hy => ?_)
    by_contra e
    exact h ((mic y (ev_not.mpr e)).trans (Mic.tx (.refl _) hy.symm))
  have hinge (x : Hy (V 3)) (hx : Ev (x ∈ tsupport a)) :
      NSPHinge p φ x ∧ Typed p d a x := by
    constructor
    · refine .of_typed scaleOk
        (typed_slice (boxPhase_typed hg u.freq (mic' x hx).zero))
        (filter_all _ => (¡h.pos).le.trans ¡pσ) ?_
      simp only [neg_neg, sub_zero]
      exact .of_forall ((div_le_iff₀' (by norm_num : (0:ℝ)<2)).mp (le_max_right ..))
    · exact ((typed_slice ((hm.small _).mono_p pσ)).bilinear hearDot
        ((hd x).mono_p (.of_forall (le_max_of_le_left (le_max_right ..))))).congr_cost
        (.of_forall (zero_add _))
  obtain ⟨x,hx,bx⟩ := exists_stationary scaleOk sd _ bound hinge loud
  have D := boxPhase_typed hg u.freq (mic x hx).zero
  have ratio := (box_grad_freq u hg (mic x hx)).same_norm scaleOk
    (hr.mono (floor_pos.trans ·))
  apply (scaleOk.rpow_lt_rpow (sp'.map _) (h.freq.std.map _)).mpr
    (pr.mono fun g => neg_lt_neg g)
  refine ratio.2.trans (.trans (.of_le (.of_forall (norm_nonneg _)) ?_) bx)
  exact ((D.jet (.const 1)).cd).mono fun e => sp_grad_slice (e.differentiableAt (by simp))

end

/-! ## Noise calculus and listening -/

def Same [Scale] (x y : Hy ℂ) : Prop := ‖x - y‖ ≺[powb] 1

namespace Same
variable [Scale] {x y z w : Hy ℂ}

lemma symm (h : Same x y) : Same y x := h.norm_gap_symm

lemma trans (h : Same x y) (g : Same y z) : Same x z := h.norm_gap_trans g

lemma of_eq (h : Ev (x = y)) : Same x y := by
  have e : Ev (‖x-y‖ = 0) := h.mono fun e => by rw [e,sub_self,norm_zero]
  unfold Same
  ugrow [e]

lemma norm (h : Same x 0) : ‖x‖ ≺[powb] 1 := by simpa only [Same, sub_zero] using h

lemma zero (h : ‖x‖ ≺[powb] 1) : Same x 0 := by simpa only [Same, sub_zero] using h

lemma add (h : Same x y) (g : Same z w) : Same (x+z) (y+w) := by
  simp only [Same, add_sub_add_comm]
  exact Budget.StrictBound.norm_add h g

protected lemma star (h : Same x y) : Same (star x) (star y) := by
  simp only [Same, ← star_sub, norm_star]
  exact h

end Same

/-- One chain heard on output slice. -/
def ear (X : CFld) (F : Sym) (M : Masks) (G : Grid) (imp : Bool) : VecFld →ₗ[ℂ] ℂ :=
  (testSlice X G.stop).comp (F.chain M imp G).send

section
variable [Scale]

def Ceiling (p : Hy ℝ) : Prop := Std YY p ∧ Ev (0 < p ∧ p ≤ 1.1)

/-- Actual input `f` and replacement `g`. -/
structure Feed (q : Hy Roll) (p : Hy ℝ) (f g : Hy VecFld) : Prop where
  ceiling : Ceiling p
  data : Audible f
  low : Low p g
  eq {x : Hy (V 3)} : Inside q.r1 x → Ev (f x = g x)

structure Listener (q : Hy Roll) (r : Hy ℝ) (X : Hy CFld) : Prop where
  focused : ∃ (σ : Hy ℝ) (A : Hy Beam), FocusedHigh σ r A X ∧ Inside q.r1 (sp A.x)
  high : Ev (floorRate < r)

variable [TestAPI] {q : Hy Roll} {r : Hy ℝ} {X : Hy CFld}

lemma Listener.inside (h : Listener q r X) {t : Hy ℝ} {x : Hy (V 3)}
    (hx : Ev (X (tx t x) ≠ 0)) : Inside q.r1 x := by
  obtain ⟨σ,A,u,e⟩ := h.focused
  apply e.nearby
  simpa only [sp_tx] using (u.test.supp hx).sp.symm.tiny

lemma Listener.foot (h : Listener q r X) : Ev (Foot 0 X) :=
  let ⟨_,_,u,_⟩ := h.focused
  Shop.foot u.test

protected lemma Listener.star [Fact Scale.Ok] (h : Listener q r X) :
    Listener q r (star X) :=
  let ⟨_,_,u,e⟩ := h.focused
  ⟨⟨_,_,focusedHigh_star u,e⟩,h.high⟩

end

/-! ## Charge mask and transfer -/

section
variable [Scale]

def iron : Hy Masks := fun _ _ _ _ => Roll.shutter
def Roll.tape : Hy (Roll → Grid → Masks) := fun q G => iron.charges G q.aperture

omit [Scale] in
lemma ivory_le {e : Hy ℝ} (p : Ev (0 < e)) : Ev (ivory.p ≤ 0.41*e) :=
  p.mono fun ep => mul_nonneg (by norm_num) ep.le

lemma allow_tape [Fact Scale.Ok] [EngineTheory] {C : Hy Studio} {q : Hy Roll} {G : Hy Grid}
    (h : Filtered q.aperture) : Allows C (q.tape G) G := by
  have mask : Band.Mask C (fun _ _ x _ => q.aperture x) := by
    refine ⟨fun _ _ _ _ x _ _ => h.fade.mono fun e => fade_abs (e x), ?_⟩
    intro K e s t x k u
    have d := (Typed.id_sub (x := (s,t,x,k)) (p := ivory.p)).snd.snd.fst
    have v := Typed.comp_centered (x := (s,t,x,k)) (f := fun z => z.2.2.1)
      (h.hue (c := ivory) _).typed d
    exact v.mono_p (ivory_le u.rng.epos)
  apply AllowsAt.charges _ scaleOk _ mask
  intro i _
  refine ⟨fun _ _ _ _ _ _ _ => .of_forall (fade_abs (iris_mem _ _ _)), ?_⟩
  intro K e s t x k u
  have d := (Typed.id_sub (x := (s,t,x,k)) (p := ivory.p)).snd.snd.snd
  have v := Typed.comp_centered (x := (s,t,x,k)) (f := fun z => z.2.2.2)
    (iris_cost (K := K) (a := 1.6) (c := ivory) (u.norm.mono level_le_sub)).typed d
  exact v.mono_p (ivory_le u.rng.epos)

variable [Attic] [Clock] [Drum]

lemma tape_wave [UIdx] (q : Roll) (i : ℕ) (imp : Bool) (s t : ℝ) (x y : V 3) :
    q.narrow.wave 1 imp s t x y = q.wide.wave (iron i) imp s t x y := by
  funext k
  simp only [Sym.wave, Roll.narrow, Pi.one_apply, iron, one_smul]
  have add (s t : ℝ) : cis (s+t) = cis s * cis t := by
    rw [Micro.cis, Complex.ofReal_add, mul_add, Complex.exp_add]; rfl
  rw [smul_comm (Roll.shutter k), smul_smul, ← add]
  rw [show WKB.tone refC s t x k - y ⬝ᵥ k +
    (q.wide.S s t x k - WKB.tone refC s t x k) = q.wide.S s t x k - y ⬝ᵥ k by abel]

lemma tape_kernel [UIdx] (q : Roll) (e : ∀ x, q.narrow.χ x = q.aperture x * q.wide.χ x)
    (i : ℕ) (imp : Bool) (s t : ℝ) (x y : V 3) :
    q.narrow.kernel 1 imp s t x y =
      q.aperture x • q.aperture y • q.wide.kernel (iron i) imp s t x y := by
  rw [Sym.kernel, Sym.kernel, e, e, tape_wave q i, smul_smul, smul_smul]
  congr 1
  ring

variable [Green] {q : Hy Roll} {X : Hy CFld} {r : Hy ℝ}

lemma Negative.tape_cut [VaultOK] (h : Negative q) :
    Ev (∀ x, q.narrow.χ x = q.aperture x * q.wide.χ x) := by
  filter_upwards [h.cut,h.prism.cut] with _ a b
  intro x
  rw [show q.narrow.χ = q.aperture by unfold Roll.narrow; rfl]
  by_cases z : q.aperture x = 0
  · rw [z, zero_mul]
  rw [(b x).1 ((norm_le_rad _).trans (((a x).1 z).2.le.trans (by norm_num [Rcpu]))), mul_one]

lemma Negative.aperture_eq (h : Negative q) {x : Hy (V 3)} (hx : Inside q.r1 x) :
    Ev (q.aperture x = 1) :=
  filter_all _ => ((¡h.cut) x).2 (¡hx.lt).le

lemma transfer [TestAPI] [VaultOK] (h : Negative q) (u : Listener q r X)
    (G : Hy Grid) (imp : Hy Bool) (g : Hy VecFld) :
    Ev (ear X q.narrow 1 G imp g =
      ear X q.wide (q.tape G) G imp (fun y => q.aperture y • g y)) := by
  simp only [ear, LinearMap.comp_apply, testSlice_apply, sliceAt]
  refine (ev_forall.mpr fun x => ?_).mono (fun e => intV_congr e)
  by_cases hx : Ev (X (tx G.stop x) ≠ 0)
  · filter_upwards [h.tape_cut, h.aperture_eq (u.inside hx)] with _ he e
    rw [Sym.send_transfer _ q.wide 1 iron _ _ q.aperture
      (fun i _ => tape_kernel q he i _ _ _), e, one_smul]
    rfl
  · filter_upwards [not_not.mp (mt ev_not.mpr hx)] with _ z
    rw [z,star_zero,zero_dotProduct,zero_dotProduct]

end

/-! ## Listening via passage -/

section
variable [Scale] {p r : Hy ℝ} {f g : Hy VecFld}

lemma noise_sub (u : Audible f) (v : Audible g) : Audible (f - g) where
  continuous := filter_all _ => (¡u.continuous).sub ¡v.continuous
  moderate x hx := (u.moderate x hx).norm_sub (v.moderate x hx)

lemma Ceiling.check (c : Ceiling p) (u : Low p f) (h : LowCheck f r) :
    Ev (r ≤ p) :=
  let ⟨_,sd,v⟩ := u
  h _ _ c.1 sd (c.2.mono (·.1)) (fun _ _ => v _)

variable [Attic] [Clock] [Drum] [Green]
  {q : Hy Roll} {G : Hy Grid} {X : Hy CFld} {imp : Hy Bool} {M : Hy Masks}

lemma Feed.tinted (v : Feed q p f g) (h : Negative q) :
    Feed q p f (fun y => q.aperture y • g y) where
  ceiling := v.ceiling
  data := v.data
  low :=
    letI := h.ok.fact
    have a : Low p q.aperture := ⟨_, .const 0, fun x =>
      (h.filtered.hue (c := ivory) _).typed.mono_p (v.ceiling.2.mono (·.1.le))⟩
    a.smul v.low
  eq hx := by
    filter_upwards [v.eq hx, h.aperture_eq hx] with _ e n
    rw [n,e,one_smul]

variable [TestAPI] [EngineTheory] [VaultOK] [ClockOK] [DrumOK] [CbLow] [ActualLease]
  (h : Negative q) (u : Listener q r X) (good : Grid.Good G q.big)
include h u good

lemma heard (mask : Allows q.big M G) (v : Audible f)
    (nz : 1 ≲[powb] ‖ear X q.wide M G imp f‖) :
    ∃ (w : Hy Walk) (a : Hy ℝ),
      Passage q.big q.g q.wide G w q.r1 a r ∧ Ev (WalkOK q.g q.wide M imp G w) ∧
      LowCheck f a ∧ ∃ y : Hy (V 3), Inside q.r1 y ∧ Ev (f y ≠ 0) := by
  obtain ⟨_,_,hx,_⟩ := u.focused
  obtain ⟨_,y,w,a,hy,c,d,r₁,floor,r₂,_⟩ := h.engine_wide.trace_slice good mask hx v nz
  have walk := d.mono (·.walk)
  have pass : Passage q.big q.g q.wide G w q.r1 a r :=
    ⟨h.admit_wide good walk (u.inside (t := G.stop) <|
      filter_all _ => by rw [(¡d).last]; exact ¡hy),r₁,r₂⟩
  have n : Ev (‖f y‖ ≠ 0) := by ugrow [c]
  exact ⟨w,a,pass,walk,floor,y,pass.first_inside (d.mono (·.first)),
    n.mono fun h => norm_ne_zero_iff.mp h⟩

lemma feed_sync (v : Feed q p f g) (imp : Hy Bool) :
    Same (ear X q.wide 1 G imp f) (ear X q.wide 1 G imp g) := by
  let := h.ok.fact
  simp only [Same, ← map_sub]
  intro nz
  obtain ⟨_,_,_,_,_,y,e,n⟩ :=
    heard h u good AllowsAt.one (noise_sub v.data v.low.audible) nz
  exact ev_not.mp n ((v.eq e).mono (sub_eq_zero.mpr ·))

variable [Built] [Geo.TravelAPI]

/-- When output frequency or delay disallows a response, or the replacement
input is zero. -/
def Silent (r p s t : Hy ℝ) (g : Hy VecFld) : Prop :=
  Ev (r ≤ p) → Ev (t-s < (wait - 1)*L) → Ev (g = 0)

lemma feed_silent (v : Feed q p f g) (si : Silent r p G.start G.stop g) (imp : Hy Bool) :
    Same (ear X q.wide 1 G imp f) 0 := by
  let := h.ok.fact
  refine (feed_sync h u good v imp).trans (.zero ?_)
  intro nz
  obtain ⟨_,_,j,_,c,y,_,n⟩ := heard h u good AllowsAt.one v.low.audible nz
  have e := v.ceiling.check v.low c
  have z := si (filter_all _ => (¡j.dec).trans ¡e)
    (j.brief (filter_all _ => (¡e).trans (¡v.ceiling.2).2))
  exact ev_not.mp n (z.mono fun z => congrFun z y)

lemma hears_low (v : Low floorRate f) (imp : Hy Bool) :
    Same (ear X q.wide 1 G imp f) 0 :=
  letI := h.ok.fact
  feed_silent h u good
    ⟨⟨.const _, .of_forall ⟨floor_pos,floor_lt.le.trans (by norm_num)⟩⟩,
      v.audible,v, fun _ => .of_forall rfl⟩
    (fun e => (ev_not.mp (u.high.mono (not_le.mpr ·)) e).elim)
    imp

lemma mask_sync (c : Ceiling p) (v : Low p g) (imp : Hy Bool) :
    Same (ear X q.wide 1 G imp g) (ear X q.wide (q.tape G) G imp g) := by
  let := h.ok.fact
  intro nz
  obtain ⟨i,hi,d⟩ := BySite.pop good.lt (good.length_sub h.engine_wide.valid)
    (fun M => ear X q.wide M G imp g) (.of_forall (Sym.testSlice_site ..)) 1 (q.tape G)
  obtain ⟨w,a,j,walk,low,_⟩ := heard h u good
    (AllowsAt.one.halfDiff h.ok (allow_tape h.filtered) hi)
    v.audible (nz.trans (d.mono sub_le_powb))
  obtain ⟨_,r₀,le⟩ := j.step hi
  have ap := h.aperture_eq (j.inside_arrival hi)
  have ce := c.check v low
  have sh : Ev (Roll.shutter (w i).2 = 1) :=
    iris_one r₀.freq (.const _) (filter_all _ =>
      lt_of_le_of_lt ((¡le).trans ((¡ce).trans (¡c.2).2)) (by norm_num))
  suffices Ev False from (this.exists.choose_spec)
  filter_upwards [hi,walk,ap,sh] with _ hi walk ap sh
  apply (walk.gate i hi).mask
  simp only [Masks.halfDiff,Masks.put_eq, Roll.tape, Masks.charges]
  split <;> simp [iron,ap,sh]

lemma feed_sketch (v : Feed q p f g) (imp : Hy Bool) :
    Same (ear X q.wide 1 G imp f) (ear X q.narrow 1 G imp g) :=
  (feed_sync h u good (v.tinted h) imp).trans
    ((mask_sync h u good v.ceiling (v.tinted h).low imp).trans
      (Same.of_eq (transfer h u G imp g)).symm)

end

/-! ## Passing an integral through listening -/

section
open SpK

variable {a b : ℝ} {v : ℝ → VecFld} {X : CFld}

def Slid (a b : ℝ) (v : ℝ → VecFld) : Prop :=
  ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)

/-- Commute a slab integral with a functional or kernel row. -/
lemma Slid.row {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [FiniteDimensional ℂ E] (h : Slid a b v) (hab : a ≤ b)
    {k : V 3 → Ten ℂ →L[ℝ] E} (hk : Continuous k)
    {S : Set (V 3)} (hc : IsCompact S) (z : ∀ x ∉ S, ∀ u, k x u = 0) :
    intV (fun x => k x (∫ t in a..b, v t x)) = ∫ t in a..b, intV (fun x => k x (v t x)) ∧
      IntervalIntegrable (fun t => intV (fun x => k x (v t x))) volume a b := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let w (t : ℝ) (x : V 3) := k x (v t x)
  have joint : Integrable (Function.uncurry w) ((volume.restrict (Icc a b)).prod volume) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (V 3))), Measure.prod_restrict]
    have c := (hk.comp continuous_snd).continuousOn.clm_apply h
    exact ((c.mono (prod_mono_right (subset_univ _))).integrableOn_compact
      (isCompact_Icc.prod hc)).of_forall_sdiff_eq_zero (measurableSet_Icc.prod .univ)
        (fun p hp => z p.2 (fun he => hp.2 ⟨hp.1.1,he⟩) _)
  have ae : (fun t => ∫ x, w t x) =ᵐ[volume.restrict (Icc a b)] fun t => intV (w t) :=
    joint.prod_right_ae.mono fun _ i => (intV_eq i).symm
  constructor
  · have e (x) : k x (∫ t in Icc a b, v t x) = ∫ t in Icc a b, w t x :=
      ((k x).integral_comp_comm
        ((h.comp (continuousOn_id.prodMk continuousOn_const)
          (fun _ ht => ⟨ht,trivial⟩)).integrableOn_compact isCompact_Icc)).symm
    simp only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, e]
    exact (intV_eq joint.integral_prod_right).trans
      ((integral_integral_swap joint).symm.trans (integral_congr_ae ae))
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact joint.integral_prod_left.congr ae

lemma Slid.test (h : Slid a b v) (hab : a ≤ b) (hx : Foot 0 X) (s : ℝ) :
    testSlice X s (fun x => ∫ t in a..b, v t x) = ∫ t in a..b, testSlice X s (v t) ∧
      IntervalIntegrable (fun t => testSlice X s (v t)) volume a b :=
  h.row hab (hearDot.continuous.comp (hx.slice s).star) hx.compact_sp
    (fun x h u => by
      change star (sliceAt X s x) ⬝ᵥ u = 0
      rw [Foot.slice_zero h s, star_zero, zero_dotProduct])

variable {K : SpK}

lemma Slid.swap (h : Slid a b v) (hab : a ≤ b) (hk : K.Nice) :
    K.send (fun x => ∫ t in a..b, v t x) = fun x => ∫ t in a..b, K.send (v t) x := by
  funext x
  exact (h.row hab (play.flip.continuous.comp (hk.ct continuous_const continuous_id))
    compact_disk (fun y hy u => by
      change K x y *ᵥ u = 0
      rw [hk.right hy, Matrix.zero_mulVec])).1

lemma Slid.send (h : Slid a b v) (hk : K.Nice) : Slid a b (fun t => K.send (v t)) := by
  have i : ContinuousOn
      (fun z : (ℝ × V 3) × V 3 => K z.1.2 z.2 *ᵥ v z.1.1 z.2)
      ((Icc a b ×ˢ univ) ×ˢ univ) :=
    (play.flip.continuous.comp (hk.ct continuous_fst.snd continuous_snd)).continuousOn.clm_apply
      (h.comp (continuousOn_fst.fst.prodMk continuousOn_snd) (fun _ e => ⟨e.1.1,e.2⟩))
  have j : ContinuousOn (fun z : ℝ × V 3 => ∫ y, K z.2 y *ᵥ v z.1 y) (Icc a b ×ˢ univ) :=
    continuousOn_integral_of_compact_support compact_disk i (fun z y _ hy => by
      rw [hk.right hy, Matrix.zero_mulVec])
  refine j.congr (fun z hz => hk.send_eq ?_ z.2)
  exact h.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hz.1,trivial⟩)

end

/-! ## Duhamel on a step -/

/-- Listening to data at a join. Chain through the remaining steps;
avoids producing intermediate displacements by repeated integrals. -/
def tail (X : CFld) (F : Sym) (G : Grid) (i : ℕ) : VecFld →ₗ[ℂ] ℂ :=
  if i = G.hi then testSlice X G.stop else ear X F 1 (G.sub i G.hi) false

/-- Grid suffix starting partway through a step. -/
def during (G : Grid) (i : ℕ) (s : ℝ) : Grid :=
  (G.sub i G.hi).ends s G.stop

/-- Response to source from within the step. -/
def response (X : CFld) (F : Sym) (G : Grid) (i : ℕ) (f : CFld) (s : ℝ) : ℂ :=
  ear X F 1 (during G i s) true (sliceAt f s)

section
variable {C : Studio} {G : Grid} {i j : ℕ} {s : ℝ}

def RegularOne (C : Studio) (F : Sym) : Prop :=
  ∀ s t, C.Slot s t → F.Regular 0 1 s t

lemma RegularOne.nice {F : Sym} (h : RegularOne C F) (hg : G.Fits C) (imp : Bool) :
    F.Nice 1 imp G :=
  fun i hi => (h _ _ (hg.2 i hi)).nice _

def gap (G : Grid) (i : ℕ) := Icc (G.time i) (G.time (i+1))

structure Cue (C : Studio) (G : Grid) (i : ℕ) : Prop where
  fits : G.Fits C
  mem : i ∈ G.steps

lemma during_start : (during G i s).start = s := Grid.ends_start ..

lemma during_time (e : i < j) : (during G i s).time j = G.time j := by
  rw [during,Grid.ends_time,Grid.sub_lo,Grid.sub_hi,Grid.sub_time,ite_eq_right e.ne']
  split
  · subst j; rfl
  · rfl

namespace Cue
variable (h : Cue C G i)
include h

lemma lo : G.lo ≤ i := (G.mem_steps.mp h.mem).1

lemma hi : i < G.hi := (G.mem_steps.mp h.mem).2

lemma piece : G.Piece i G.hi := ⟨h.lo,h.hi,le_rfl⟩

lemma slot : C.Slot (G.time i) (G.time (i+1)) := h.fits.2 i h.mem

lemma le : G.time i ≤ G.time (i+1) := h.slot.2.1

lemma left : G.time i ∈ gap G i := ⟨le_rfl,h.le⟩

lemma right : G.time (i+1) ∈ gap G i := ⟨h.le,le_rfl⟩

lemma subset : gap G i ⊆ Icc G.start G.stop :=
  Icc_subset_Icc (h.fits.mono le_rfl h.lo h.hi.le)
    (h.fits.mono (h.lo.trans (Nat.le_succ i)) h.hi le_rfl)

lemma stop : (during G i s).stop = G.stop := during_time h.hi

lemma late (hs : s ∈ gap G i) : C.Slot s (G.time (i+1)) :=
  ⟨h.slot.1.trans hs.1, hs.2, h.slot.2.2.1,
    (sub_le_sub_left hs.1 _).trans h.slot.2.2.2⟩

lemma shorten (hs : s ∈ gap G i) : (during G i s).Fits C := by
  refine ⟨h.hi, fun j hj => ?_⟩
  have e : i ≤ j := ((during G i s).mem_steps.mp hj).1
  rw [during_time (Nat.lt_succ_of_le e)]
  rcases e.eq_or_lt with rfl|e
  · change C.Slot (during G i s).start _
    rw [during_start]
    exact h.late hs
  · rw [during_time e]
    exact (h.fits.sub h.piece).2 _ hj

lemma suffix (lt : i+1 < G.hi) : (G.sub (i+1) G.hi).Fits C :=
  h.fits.sub ⟨h.lo.trans (Nat.le_succ i),lt,le_rfl⟩

variable {X : CFld} {F : Sym} (reg : RegularOne C F)
include reg

lemma swap {v : ℝ → VecFld} (hv : Slid (G.time i) (G.time (i+1)) v)
    (hx : Foot 0 X) :
    tail X F G (i+1) (fun x => ∫ s in G.time i..G.time (i+1), v s x) =
      ∫ s in G.time i..G.time (i+1), tail X F G (i+1) (v s) ∧
    IntervalIntegrable (fun s => tail X F G (i+1) (v s)) volume
      (G.time i) (G.time (i+1)) := by
  rcases (show i+1 ≤ G.hi from h.hi).eq_or_lt with e | e
  · simp only [tail, ite_eq_left e]
    exact hv.test h.le hx _
  · have hk := (reg.nice (h.suffix e) false).chain
    simp only [tail, ite_eq_right e.ne, ear, LinearMap.comp_apply]
    rw [hv.swap h.le hk]
    exact (hv.send hk).test h.le hx _

omit h reg in
lemma suffix_same :
    F.chain 1 false ((during G i s).sub (i+1) G.hi) =
      F.chain 1 false (G.sub (i+1) G.hi) := by
  apply SpK.stack_congr
  intro j hj
  have e : i < j := (Finset.mem_Ico.mp hj).1
  simp only [Sym.step, Grid.pulse_false, Grid.sub_time, during_time e,
    during_time (e.trans (Nat.lt_succ_self _))]

lemma join (hs : s ∈ gap G i) (imp : Bool) {v : VecFld} (hv : Continuous v) :
    tail X F G (i+1) ((F.kernel 1 imp s (G.time (i+1))).send v) =
      ear X F 1 (during G i s) imp v := by
  simp only [ear, LinearMap.comp_apply, h.stop]
  rcases (show i+1 ≤ G.hi from h.hi).eq_or_lt with e | e
  · rw [tail, ite_eq_left e, F.chain_one _ _ _ e.symm, during_start, h.stop,e]
    rfl
  · have hk := (reg.nice (h.suffix e) false).chain
    rw [tail, ite_eq_right e.ne, (reg.nice (h.shorten hs) imp).first e, during_start]
    have al : (during G i s).lo = i := rfl
    have ah : (during G i s).hi = G.hi := rfl
    rw [al,ah,suffix_same,during_time (Nat.lt_succ_self _)]
    exact congrArg (testSlice X G.stop)
      (hk.send_comp ((reg _ _ (h.late hs)).nice imp) hv).symm

lemma data {v : VecFld} (hv : Continuous v) :
    tail X F G (i+1) ((F.kernel 1 false (G.time i) (G.time (i+1))).send v) =
      tail X F G i v := by
  have eq : during G i (G.time i) = G.sub i G.hi := Grid.ends_orig _
  rw [h.join reg h.left _ hv, eq, tail, ite_eq_right h.hi.ne]

lemma source (hx : Foot 0 X) (f : CFld)
    (hv : Slid (G.time i) (G.time (i+1)) (fun s =>
      (F.kernel 1 true s (G.time (i+1))).send (sliceAt f s)))
    (hf : ∀ s ∈ gap G i, Continuous (sliceAt f s)) :
    tail X F G (i+1) (pump F (G.time i) (G.time (i+1)) f) =
      ∫ s in G.time i..G.time (i+1), response X F G i f s ∧
    IntervalIntegrable (response X F G i f) volume (G.time i) (G.time (i+1)) := by
  obtain ⟨e,j⟩ := h.swap reg hv hx
  have eq : EqOn (fun s => tail X F G (i+1)
      ((F.kernel 1 true s (G.time (i+1))).send (sliceAt f s)))
      (response X F G i f) (uIcc (G.time i) (G.time (i+1))) := by
    rw [uIcc_of_le h.le]
    exact fun s hs => h.join reg hs true (hf s hs)
  exact ⟨e.trans (intervalIntegral.integral_congr eq),
    IntervalIntegrable.congr (eq.mono Ioc_subset_Icc_self) j⟩

end Cue
end

/-! ## Accumulating noise -/

namespace Same
variable [Scale]

lemma uniform {E : Type} [Nonempty E] (p : Hy (E → Prop)) {f g : Hy (E → ℂ)}
    (h : ∀ x : Hy E, Ev (p x) → Same (f x) (g x)) :
    ∃ c : Hy ℝ, c ≺[powb] 1 ∧ Ev (∀ x, p x → ‖f x - g x‖ ≤ c) := by
  obtain ⟨c,d,_,e⟩ := powb.uniform_little p (fun x => ‖f x - g x‖) (fun _ => 1)
    (fun x hx => (h x hx).little)
  simp only [abs_norm, abs_one, mul_one] at e
  exact ⟨c,d,e⟩

lemma sum {s : Hy (Finset ℕ)} {f g : Hy (ℕ → ℂ)} (card : ↑s.card ≲[powb] 1)
    (h : ∀ i : Hy ℕ, Ev (i ∈ s) → Same (f i) (g i)) :
    Same (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  obtain ⟨c,d,e⟩ := uniform _ h
  simp only [Same, ← Finset.sum_sub_distrib]
  refine Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _))
    (e.mono fun e => norm_sum_le_of_le _ e)) ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  ugrow [card,d]

lemma integral {a b : Hy ℝ} (le : Ev (a ≤ b)) (len : b-a ≲[powb] 1)
    {f g : Hy (ℝ → ℂ)} (i : Ev (IntervalIntegrable f volume a b))
    (j : Ev (IntervalIntegrable g volume a b))
    (h : ∀ x : Hy ℝ, Ev (x ∈ Ioc a b) → Same (f x) (g x)) :
    Same (∫ x in a..b, f x) (∫ x in a..b, g x) := by
  obtain ⟨c,d,e⟩ := uniform _ h
  suffices v : Ev (‖(∫ x in a..b, f x) - (∫ x in a..b, g x)‖ ≤ c*|b-a|) from
    Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) v) (by ugrow [len,d])
  filter_upwards [le,i,j,e] with _ le i j e
  rw [← intervalIntegral.integral_sub i j]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le le]
  exact e

lemma telescope {G : Hy Grid} (lt : Ev (G.lo < G.hi))
    (len : ↑(G.hi-G.lo) ≲[powb] 1)
    (v : Hy (ℕ → ℂ)) (z : Ev (v G.lo = 0)) {g : Hy (ℝ → ℂ)}
    (h : ∀ i : Hy ℕ, Ev (i ∈ G.steps) →
      Ev (IntervalIntegrable g volume (G.time i) (G.time (i+1))) ∧
      Same (v (i+1) - v i) (∫ s in G.time i..G.time (i+1), g s)) :
    Same (v G.hi) (∫ s in G.start..G.stop, g s) := by
  have card : ↑G.steps.card ≲[powb] 1 := by simpa only [Grid.steps,Nat.card_Ico]
  refine (of_eq ?_).trans ((sum (f := fun i => v (i+1)-v i)
    (g := fun i => ∫ s in G.time i..G.time (i+1), g s)
    card (fun i hi => (h i hi).2)).trans (of_eq ?_))
  · filter_upwards [lt,z] with _ l z
    rw [Grid.steps,Finset.sum_Ico_sub v l.le,z,sub_zero]
  · have e : Ev (∀ i ∈ G.steps, IntervalIntegrable g volume (G.time i) (G.time (i+1))) :=
      ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).1
    exact filter_all _ => intervalIntegral.sum_integral_adjacent_intervals_Ico (¡lt).le
      (fun i hi => (¡e) i (G.mem_steps.mpr hi))

end Same

/-! ## Playthrough -/

lemma star_test {X : CFld} (hx : Foot 0 X) (hx' : Foot 0 (star X))
    {f : VecFld} (hf : Continuous f) (t : ℝ) :
    testSlice X t (star f) = star (testSlice (star X) t f) := by
  rw [hx.testSlice_eq t (f := star f) hf.star, hx'.testSlice_eq t hf]
  refine Eq.trans ?_ integral_conj
  exact integral_congr_ae (.of_forall fun x => by simp [sliceAt,dotProduct])

section
variable [Scale] [Attic] [Clock] [Drum] [Built]
  {q : Hy Roll} {G : Hy Grid} {p r : Hy ℝ} {X f g : Hy CFld}

structure Score (q : Hy Roll) (p r : Hy ℝ) (G : Hy Grid) (X g : Hy CFld)
    (R : Hy (ℝ → ℂ)) : Prop where
  integrable : Ev (IntervalIntegrable R volume G.start G.stop)
  track {i : Hy ℕ} {s : Hy ℝ} :
    Ev (i ∈ G.steps) → Ev (s ∈ Ioc (G.time i) (G.time (i+1))) →
      Ev (R s = response X q.narrow G i g s) ∨
        Ev (R s = 0) ∧ Silent r p s G.stop (sliceAt g s)

/-- Actual forcing and stand-in on the grid. -/
def Playback (q : Hy Roll) (p : Hy ℝ) (G : Hy Grid) (f g : Hy CFld) : Prop :=
  ∀ s : Hy ℝ, Ev (s ∈ Icc G.start G.stop) → Feed q p (sliceAt f s) (sliceAt g s)

omit [Attic] [Clock] [Drum] [Built] in
protected lemma Playback.star [Fact Scale.Ok] (v : Playback q p G f g) :
    Playback q p G (star f) (star g) := by
  intro s hs
  have a := v s hs
  exact ⟨a.ceiling,
    ⟨a.data.continuous.mono (·.star),fun y hy => by
      change ‖star (sliceAt f s y)‖ ≲[powb] 1
      simp only [norm_star]
      exact a.data.moderate y hy⟩,a.low.star,
    fun hx => (a.eq hx).mono (congrArg star)⟩

variable [Green] [TestAPI] [EngineTheory] [VaultOK] [ClockOK] [DrumOK] [CbLow] [ActualLease]
  [Geo.TravelAPI]

namespace Negative
variable (h : Negative q) (good : Grid.Good G q.small) (u : Listener q r X)
include h good u

omit h u [Scale] [Clock] [Drum] [Built] [Green] [TestAPI] [EngineTheory] [ClockOK]
  [DrumOK] [CbLow] [ActualLease] [Geo.TravelAPI] in
lemma bigger : Grid.Good G q.big where
  sparse := good.sparse
  fits := filter_all _ => ⟨(¡good.fits).1,
    fun i hi => (¡Roll.include_slot) _ _ ((¡good.fits).2 i hi)⟩

lemma tail_low {i : Hy ℕ} (hi : Ev (i ∈ Icc G.lo G.hi)) {w : Hy VecFld}
    (lw : Low floorRate w) :
    Same (tail X q.wide G i w) 0 := by
  let := h.ok.fact
  by_cases e : Ev (i = G.hi)
  · obtain ⟨_,_,hx,_⟩ := u.focused
    exact (Same.of_eq (e.mono fun e => by rw [tail,ite_eq_left e])).trans
      (.zero (terminal hx u.high lw))
  · have pp : Ev (G.Piece i G.hi) :=
      filter_all _ => ⟨(¡hi).1,(¡hi).2.lt_of_ne ¡(ev_not.mpr e),le_rfl⟩
    refine (Same.of_eq ?_).trans (hears_low h u ((bigger good).sub pp) lw false)
    filter_upwards [ev_not.mpr e] with _ e
    rw [tail,ite_eq_right e]

variable {R : Hy (ℝ → ℂ)} (play : Playback q p G f g)

include play in
lemma on_score (sc : Score q p r G X g R)
    {i : Hy ℕ} {s : Hy ℝ} (hi : Ev (i ∈ G.steps))
    (hs : Ev (s ∈ Ioc (G.time i) (G.time (i+1)))) :
    Same (response X q.wide G i f s) (R s) := by
  have c : Ev (Cue q.big G i) :=
    filter_all _ => ⟨¡(bigger good).fits,¡hi⟩
  have v := play s (filter_all _ => (¡c).subset (Ioc_subset_Icc_self ¡hs))
  have d : Grid.Good (during G i s) q.big :=
    ((bigger good).sub (c.mono (·.piece))).sparse.good_ends
      (filter_all _ => (¡c).shorten (Ioc_subset_Icc_self ¡hs))
  rcases sc.track hi hs with a | ⟨a,b⟩
  · exact (feed_sketch h u d v true).trans (Same.of_eq a).symm
  · refine (feed_silent h u d v ?_ true).trans (Same.of_eq a).symm
    intro le len
    exact b le (filter_all _ => by simpa only [(¡c).stop,during_start] using ¡len)

include play in
lemma run_step {v : Hy (ℝ → VecFld)}
    (leaf : Leaf q.wide q.P q.big.step q.l q.r f v)
    {i : Hy ℕ} (hi : Ev (i ∈ G.steps)) :
    Ev (IntervalIntegrable (response X q.wide G i f) volume (G.time i) (G.time (i+1))) ∧
    Same (tail X q.wide G (i+1) (v (G.time (i+1))) - tail X q.wide G i (v (G.time i)))
      (∫ s in G.time i..G.time (i+1), response X q.wide G i f s) := by
  have reg : Ev (RegularOne q.big q.wide) :=
    h.engine_wide.regular (Band.MaskAt.one (p := 0)) (.const 0)
  have c : Ev (Cue q.big G i) :=
    filter_all _ => ⟨¡(bigger good).fits,¡hi⟩
  have slot := good.slot hi
  have ct := (leaf.low (slot.mono fun ⟨a,b,d,_⟩ => ⟨a,b.trans d⟩)).continuous
  have sz : Ev (q.l ≤ G.time i ∧ G.time i ≤ G.time (i+1) ∧ G.time (i+1) ≤ q.r ∧
      2 * (G.time (i+1)-G.time i) ≤ q.big.step) :=
    slot.mono fun ⟨a,b,d,k⟩ => ⟨a,b,d,mul_le_mul_of_nonneg_left k (by norm_num)⟩
  have cf : Ev (∀ s ∈ gap G i, Continuous (sliceAt f s)) :=
    ev_forall.mpr fun s => ev_imp.mpr fun hs =>
      (play s (filter_all _ => (¡c).subset ¡hs)).data.continuous
  have src := filter_all _ => (¡c).source ¡reg ¡u.foot f ¡(leaf.integrand sz) ¡cf
  have quiet := (h.tail_low good u
    (c.mono fun e => ⟨e.lo.trans (Nat.le_succ i),e.hi⟩)
    (leaf.advance sz)).norm
  refine ⟨filter_all _ => (¡src).2, Budget.Bound.trans_strict (.of_ev_eq ?_) quiet⟩
  filter_upwards [c,reg,ct,src] with _ e d t b
  simp only [map_sub,b.1,e.data d t]

include play in
lemma branch {v : Hy (ℝ → VecFld)}
    (leaf : Leaf q.wide q.P q.big.step q.l q.r f v)
    (init : Ev (v G.start = 0))
    (sc : Score q p r G X g R) :
    Same (testSlice X G.stop (v G.stop)) (∫ s in G.start..G.stop, R s) := by
  let t : Hy (ℕ → ℂ) := fun i => tail X q.wide G i (v (G.time i))
  have e : Ev (testSlice X G.stop (v G.stop) = t G.hi) :=
    .of_forall (by simp [t,tail,Grid.stop])
  have z : Ev (t G.lo = 0) :=
    init.mono fun e => by unfold Grid.start at e; simp [t,e]
  refine (Same.of_eq e).trans (.telescope good.lt
    ((good.length_sub h.valid).mono sub_le_powb) t z ?_)
  intro i hi
  have slot := good.slot hi
  have le := slot.mono (·.2.1)
  have len := (h.valid.short slot).mono level_le_powb
  have a := h.run_step good u play leaf hi
  have b : Ev (IntervalIntegrable R volume (G.time i) (G.time (i+1))) := by
    filter_upwards [good.fits,hi,sc.integrable,le] with _ g ii r l
    refine r.mono_set ?_
    rw [uIcc_of_le l, uIcc_of_le g.start_le_stop]
    exact Cue.subset ⟨g,ii⟩
  exact ⟨b,a.2.trans (.integral le len a.1 b (fun _ hs => h.on_score good u play sc hi hs))⟩

/-- Listen at the final slice. Starting with zero data the test is,
up to noise, the two scores integrated through the grid-time interval. -/
lemma playthrough [Theory] {U : Hy CFld} {S : Hy (ℝ → ℂ)}
    (scene : Scene q.big q.P q.l q.r U)
    (live : Playback q p G (slate q.c U) g)
    (init : Ev (sliceAt U G.start = 0 ∧ velocity U G.start = 0))
    (pos : Score q p r G X g R)
    (neg : Score q p r G (star X) (star g) S) :
    Same (testSlice X G.stop (sliceAt U G.stop))
      ((∫ s in G.start..G.stop, R s) + star (∫ s in G.start..G.stop, S s)) := by
  let := h.ok.fact
  obtain ⟨v,w,d⟩ := h.prism.split scene
  have z := d.vanishes (good.fits.mono fun g => g.time_mem le_rfl g.1.le) init
  have vp := h.branch good u live d.first (z.mono (·.1)) pos
  have wn := h.branch good u.star live.star d.second (z.mono (·.2)) neg
  refine Same.trans ?_ (vp.add wn.star)
  have right : Ev (G.stop ∈ Icc q.l q.r) :=
    good.fits.mono fun g => g.time_mem g.1.le le_rfl
  obtain ⟨_,_,hx,_⟩ := u.focused
  refine Budget.Bound.trans_strict (.of_ev_eq ?_)
    (terminal (t := G.stop) hx u.high (d.low right))
  filter_upwards [u.foot,u.star.foot,(d.second.low right).continuous] with _ a b c
  simp only [map_sub,star_test a b c,sub_add_eq_sub_sub]

end Negative
end

open WJ

/-! ## Chamber localization -/

def complexify : LC SymIx ℝ →L[ℝ] LC SymIx ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := LC.toComplex
    map_add' _ _ := Prod.ext rfl (Prod.ext
      (funext fun _ => Matrix.ext fun _ _ => Complex.ofReal_add ..)
      (Matrix.ext fun _ _ => Complex.ofReal_add ..))
    map_smul' _ _ := Prod.ext rfl (Prod.ext
      (funext fun _ => Matrix.ext fun _ _ => map_smul Complex.ofRealCLM _ _)
      (Matrix.ext fun _ _ => map_smul Complex.ofRealCLM _ _))
  }

lemma vel_zero {f : CFld} {t : ℝ} {x : V 3}
    (d : DifferentiableAt ℝ f (tx t x)) (h : ∀ᶠ s in 𝓝 t, s ≤ t → f (tx s x) = 0) :
    velocity f t x = 0 :=
  ((hasDerivAt_tx_left d).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)).symm.trans
    (((hasDerivWithinAt_const t (Iic t) 0).congr_of_eventuallyEq_of_mem
      (eventually_nhdsWithin_iff.mpr h) self_mem_Iic).derivWithin (uniqueDiffWithinAt_Iic t))

def drape (q : Roll) (f : CFld) : CFld :=
  fun z => q.aperture (sp z) • f z

section
variable [Scale] [Attic] [Clock] [Drum] [Green]
  {q : Hy Roll} {p d s t : Hy ℝ} {f : Hy CFld} {z : Hy (V 4)}

namespace Negative
variable (h : Negative q)
include h

local notation "time" => Halo q.l q.r

lemma aperture_inner (hx : Ev (q.aperture (sp z) ≠ 0)) : Inner z :=
  ⟨_, h.border.std2, filter_all _ =>
    ⟨(¡h.border.range).2.2, (((¡h.cut) _).1 ¡hx).1⟩⟩

lemma drape_cost (pos : Ev (0 ≤ p)) (c : Cost q.l q.r p d f)
    (ht : time (z 0)) : Typed p d (drape q f) z := by
  let := h.ok.fact
  by_cases i : Inner z
  · have a := (h.filtered.hue (c := ivory) (sp z)).typed.mono_p pos
    have k : Typed p p (fun y => sp y - sp z) z := by
      simp only [← sp_sub]
      exact Typed.id_sub.map (spCLM 3)
    exact ((a.comp_centered k).smul (c ⟨i,ht⟩)).congr_cost (.of_forall (zero_add _))
  · refine Typed.zero.congr (Mic.eventuallyEq (p := 0) fun y m => ?_)
    have : Ev (q.aperture (sp y) = 0) := by
      by_contra e
      exact i ((h.aperture_inner (ev_not.mpr e)).mic m.symm.sp)
    exact this.mono fun e => by simp [drape,e]

lemma drape_eq (hx : Inside q.r1 (sp z)) : Ev (drape q f z = f z) :=
  (h.aperture_eq hx).mono fun e => by simp [drape,e]

end Negative

def Roll.output : Hy (Roll → CFld → CFld) := fun q f => w q.n q.l f
def Roll.localize : Hy (Roll → CFld → CFld) := fun q f => drape q (q.output f)

/-- Chamber input. -/
structure Song (q : Hy Roll) (p : Hy ℝ) (f : Hy CFld) : Prop where
  neg : Negative q
  src : Src q.l q.r f
  range : Ev (1 ≤ p ∧ p ≤ 1.1)
  std : Std YY p
  cost : ∃ d : Hy ℝ, Std YY d ∧ Cost q.l q.r p d f

/-- Possible stand-in source for the signed chain. -/
def Alt (q : Hy Roll) (p : Hy ℝ) (f g : Hy CFld) : Prop :=
  ∀ t : Hy ℝ, Ev (t ∈ Icc q.l q.r) →
    Low p (sliceAt g t) ∧ ∀ x : Hy (V 3), Inside q.r1 x → Ev (f (tx t x) = g (tx t x))

/-- No input yet through t on a suitable disk. -/
def Hush (q : Hy Roll) (f : Hy CFld) (t : Hy ℝ) : Prop :=
  ∀ z : Hy (V 4), Ev (z 0 ∈ Icc q.l t ∧ rad (sp z) ≤ q.r2) → Ev (f z = 0)

namespace Song
variable (h : Song q p f)
include h

lemma ceiling : Ceiling p :=
  ⟨h.std,h.range.mono fun ⟨a,b⟩ => ⟨zero_lt_one.trans_le a,b⟩⟩

lemma coarse : ∃ d : Hy ℝ, Std YY d ∧ Cost q.l q.r q.P d (q.output f) :=
  let ⟨_,sd,c⟩ := h.cost
  h.neg.coarse h.src c h.std h.range sd

lemma alt_drape : Alt q p f (drape q f) := by
  let := h.neg.ok.fact
  obtain ⟨_,sd,c⟩ := h.cost
  intro t ht
  refine ⟨⟨_,sd, fun x => typed_slice (h.neg.drape_cost
    (h.ceiling.2.mono (·.1.le)) c (by simpa using Halo.of_mem ht))⟩, fun x i => ?_⟩
  exact (h.neg.drape_eq (f := f) (z := tx t x) (by simpa)).mono Eq.symm

lemma hall (ht : Ev (t ∈ Icc q.l q.r)) (a : Ev (z 0 ∈ Icc q.l t ∧ rad (sp z) ≤ q.r2)) :
    InHall q.l q.r z :=
  ⟨⟨_, h.neg.border.std2, filter_all _ => ⟨(¡h.neg.border.range).2.2,(¡a).2⟩⟩,
   .of_mem (filter_all _ => ⟨(¡a).1.1,(¡a).1.2.trans (¡ht).2⟩)⟩

lemma hush : Hush q f q.l :=
  fun _ a =>
    have b := h.src (h.hall (h.neg.showing.le.mono (fun le => ⟨le_rfl,le⟩)) a)
    filter_all _ => (¡b).2 (¡a).1.2

variable [VaultOK]

lemma scene : Scene q.big q.P q.l q.r (q.localize f) where
  inside := by
    filter_upwards [step_le_one] with _ e
    change q.l-1 < q.l ∧ q.r + 2*step < q.r+3
    constructor <;> linarith only [e]
  supp := by
    filter_upwards [h.neg.cut] with _ c
    intro z hz
    have a : q.aperture (sp z) = 0 := by
      by_contra g
      exact (hz.trans_le (norm_le_rad _)).not_ge
        (((c _).1 g).2.le.trans (by norm_num [Rcpu]))
    simp only [Roll.localize,drape,a,zero_smul]
  cost :=
    let ⟨_,sd,c⟩ := h.coarse
    ⟨_,sd, fun _ e => h.neg.drape_cost
      (h.neg.floor.mono (le_trans (by norm_num))) c (.of_mem e)⟩

lemma audible (ht : Ev (t ∈ Icc q.l q.r)) :
    Audible (sliceAt (slate q.c (q.localize f)) t) := by
  let := h.neg.ok.fact
  obtain ⟨_,sd,v⟩ := h.scene.cost
  have le : Ev (b0 ≤ q.P) := h.neg.floor.mono
    (le_trans ((b0_lt_floor.trans floor_lt).le.trans (by norm_num)))
  have pos : Ev (0 ≤ q.P) := h.neg.floor.mono (le_trans (by norm_num))
  apply Low.audible (p := q.P)
  refine ⟨_,sd.map₂ h.neg.std (fun d p => 0 + (d-2*p)), fun x => typed_slice ?_⟩
  have qa : Ev ((tx t x) 0 ∈ Icc q.l q.r) := by simpa
  have qb : Ev ((tx t x) 0 ∈ Icc q.big.lo q.big.hi) :=
    qa.mono fun ⟨a,b⟩ => ⟨(sub_le_self _ zero_le_one).trans a,b.trans
      (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3))⟩
  exact (((h.neg.prism.glass.typed qb).mono_p le).map complexify).bilinear
    (LC.residL _ _) ((v _ qa).j2 pos)

variable [Act1]

omit [VaultOK] in
lemma source (hz : Inside q.r1 (sp z)) (t : Halo q.l q.r (z 0)) :
    Ev (slate q.c (q.localize f) z = f z) := by
  let := h.neg.ok.fact
  have i : Inner z := ⟨_,h.neg.border.std1,
    filter_all _ => ⟨(¡h.neg.border.range).2.1.trans (¡h.neg.border.range).2.2,(¡hz.lt).le⟩⟩
  have c : Ev (q.c z = lc q.n z) :=
    filter_all _ => (¡(clip_patch_eq q.n h.neg.hem.outer)) z
      (((¡hz.lt).trans (¡h.neg.border.range).2.1).trans ¡h.neg.hem.gap).le
  have g : Ev (q.localize f =ᶠ[𝓝 z] q.output f) :=
    Mic.eventuallyEq (p := 0) fun _ m => h.neg.drape_eq (hz.nearby m.symm.sp.tiny)
  filter_upwards [c,g,linWave_w h.neg.showing h.src ⟨i,t⟩] with _ a b e
  rw [slate,a,j2_congr b]
  exact e

variable [ClockOK]

omit [VaultOK] in
lemma localized_zero (ht : Ev (t ∈ Icc q.l q.r)) (k : Hush q f t)
    (hz : Halo q.l q.r (z 0)) (le : Ev (z 0 ≤ t)) :
    Ev (q.localize f z = 0) := by
  by_cases e : Ev (q.aperture (sp z) = 0)
  · exact e.mono fun e => by simp [Roll.localize,drape,e]
  suffices v : Ev (q.output f z = 0) from v.mono fun a => by simp [Roll.localize,drape,a]
  by_cases l : Ev (z 0 ≤ q.l)
  · have i := h.neg.aperture_inner (ev_not.mpr e)
    exact filter_all _ => (¡(src_w h.neg.showing h.src ⟨i,hz⟩)).2 ¡l
  have m := h.neg.showing.narrow h.neg.showing.halo_left (.of_mem ht) (ht.mono (·.1))
  have a : Ev (z 0 ∈ Icc q.l t ∧ rad (sp z) ≤ q.r2) :=
    filter_all _ => ⟨⟨(not_le.mp ¡(ev_not.mpr l)).le,¡le⟩, (((¡h.neg.cut) _).1 ¡(ev_not.mpr e)).1⟩
  have v : Ev (q.output f z = w q.n q.l 0 z) := by
    refine eq_w m ((src_w h.neg.showing h.src).narrow h.neg.showing.halo_left (.of_mem ht))
      Src.zero h.neg.border.std2
      (h.neg.border.range.mono fun ⟨a,b,c⟩ => ⟨(a.trans b).le,c⟩) ?_ z a
    intro y b
    exact filter_all _ => (¡(linWave_w h.neg.showing h.src (h.hall ht b))).trans ¡(k y b)
  simpa using v

lemma initial (ht : Ev (t ∈ Icc q.l q.r)) (k : Hush q f t) :
    Ev (sliceAt (q.localize f) t = 0 ∧ velocity (q.localize f) t = 0) := by
  let := h.neg.ok.fact
  obtain ⟨_,_,v⟩ := h.scene.cost
  simp only [funext_iff (α := V 3),Pi.zero_apply,sliceAt]
  refine ev_and.mpr ⟨ev_forall.mpr fun x => h.localized_zero ht k
    (.of_mem (by simpa)) (.of_forall (by simp)), ev_forall.mpr fun x => ?_⟩
  have e : Ev (∀ᶠ s in 𝓝 t, s ≤ t → q.localize f (tx s x) = 0) :=
    Mic.eventually (p := 0) fun s m => ev_imp.mpr fun le =>
      h.localized_zero ht k (by simpa using (Halo.of_mem ht).move (t' := s) (by ugrow [m.tiny])) (by simpa)
  exact filter_all _ => vel_zero
    ((¡(((v (tx t x) (by simpa)).jet (.const 1)).cd)).differentiableAt (by simp)) ¡e

variable [TestAPI] [EngineTheory] [DrumOK] [CbLow] [ActualLease]
  [Theory] [Built] [Geo.TravelAPI]
  {G : Hy Grid} {g X : Hy CFld} {r : Hy ℝ} {R S : Hy (ℝ → ℂ)}

/-- Listening to the actual wave on the chamber. -/
lemma hear (good : Grid.Good G q.small) (k : Hush q f G.start) (u : Listener q r X)
    (g' : Alt q p f g) (pos : Score q p r G X g R)
    (neg : Score q p r G (star X) (star g) S) :
    Same (testSlice X G.stop (sliceAt (q.output f) G.stop))
      ((∫ s in G.start..G.stop, R s) + star (∫ s in G.start..G.stop, S s)) := by
  have a : Playback q p G (slate q.c (q.localize f)) g := by
    intro t ht
    have e : Ev (t ∈ Icc q.l q.r) := filter_all _ =>
      ⟨(¡good.fits).lo_le.trans (¡ht).1,(¡ht).2.trans (¡good.fits).le_hi⟩
    obtain ⟨v,c⟩ := g' t e
    refine ⟨h.ceiling,h.audible e,v,?_⟩
    intro x i
    have b := h.source (z := tx t x) (by simpa) (.of_mem (by simpa))
    exact filter_all _ => (¡b).trans ¡(c x i)
  refine (Same.of_eq ?_).trans (h.neg.playthrough good u h.scene a
    (h.initial (good.fits.mono fun g => g.time_mem le_rfl g.1.le) k) pos neg)
  simp only [testSlice_apply,sliceAt]
  refine (ev_forall.mpr fun x => ?_).mono fun e => intV_congr e
  by_cases hx : Ev (X (tx G.stop x) = 0)
  · exact hx.mono fun e => by rw [e,star_zero,zero_dotProduct,zero_dotProduct]
  · have b := u.inside (ev_not.mpr hx)
    have c := h.neg.drape_eq (f := q.output f) (z := tx G.stop x) (by simpa)
    exact c.mono fun e => congrArg _ e.symm

end Song
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop
