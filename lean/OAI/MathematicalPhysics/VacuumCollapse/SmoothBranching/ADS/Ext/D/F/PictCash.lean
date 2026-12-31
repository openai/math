module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Invoice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Closing the ledger

Both uses of the slate earn on a door. We need a gain *at divergence*,
also before we know the full price that we'll get. Transfer from actual
residuals, using a comparison to the desired residual (at a slightly
higher price) and smallness of the actual metric correction. Finally,
in rescue, we replace the slate with direct booking to get to full strength.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

namespace Pict.House

open EE.Spot

/-! ## Moving the divergence estimate -/

variable [Zoom]

section

variable {w p l : ℝ} {G H U V : MF} {x : K4}

private theorem gamma_const (C : KM) :
    Raw.gamma (fun _ => C) x = 0 := by
  have d : dm (fun _ : K4 => C) x = 0 := by
    funext i
    ext j k : 1
    exact difZ_const ..
  funext i j k
  simp [Raw.gamma, christ, d, EE.christ]

theorem patch_gamma [RawTheory] (g : Raw.Patch w G x) :
    Price (-w - 10000*w) (Raw.gamma G x) := by
  have m : x ∈ disc w x := mem_disc_self ..
  have u : Raw.Patch w (fun _ => G x) x :=
    ⟨g.nonneg, .const _, fun _ _ => g.price x m, fun _ _ => g.symm x m, g.pos, g.low⟩
  have h := Raw.gamma_sub g u (g.price.sub u.price)
  rw [gamma_const, sub_zero] at h
  exact h

theorem patch_div [RawTheory] [ArcTheory]
    (g : Raw.Patch w G x) (h : Raw.Patch w H x)
    (step : Raw.PriceOn (disc w x) l (G-H))
    (u : UniformZ w U) (v : UniformZ w V)
    (gap : Raw.PriceOn (disc w x) (p+l) (U-V)) (price : Price p (V x)) :
    Price (p+l-10001*w) (Raw.div G U x - Raw.div H V x) := by
  have m : x ∈ disc w x := mem_disc_self ..
  intro i
  have connection (a b) : Price (p+l-10001*w)
      (Raw.gamma G x i a b * U x a b - Raw.gamma H x i a b * V x a b) := by
    have pg := (patch_gamma g) i a b
    have pf := (Raw.gamma_sub g h step) i a b
    rw [← sub_add_sub_cancel _ (Raw.gamma G x i a b * V x a b) _, ← mul_sub, ← sub_mul]
    exact ((pg.mul ((gap x m).entry a b)).mono (by linarith only)).add
      ((pf.mul (price.entry a b)).mono (by linarith only [g.nonneg]))
  simp only [Pi.sub_apply, Raw.div, divDen, EE.divDen]
  rw [add_sub_add_comm]
  refine Price.add ?_ ?_
  · rw [← Finset.sum_sub_distrib]
    refine Price.sum (fun a _ => ?_)
    have u' := (uniform_matrix.mp u a i).hol x
    have v' := (uniform_matrix.mp v a i).hol x
    have e := (HasDifZ.sub
        ((show HolAt _ _ from ⟨_,u'⟩).hasDifZ (Pi.single a 1))
        ((show HolAt _ _ from ⟨_,v'⟩).hasDifZ _)).difZ
    have r := (u'.sub v').price_difZ_disc (fun y d => (gap y d).entry a i) m
      (show Price 0 (Pi.single a 1 : K4) from by
        intro j
        rw [Pi.single_apply]
        split
        · exact Price.one
        · exact Price.zero)
    rw [e] at r
    exact r.mono (by linarith only [g.nonneg])
  · rw [← Finset.sum_sub_distrib]
    refine Price.sum (fun a _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Price.sum (fun b _ => connection a b)

end

namespace Lawful

variable [Request] [Design] [Forecast] {b : House} (v : b.Lawful)
  {τ : Type} [Finite τ]
include v

theorem tax_pos : 0 < b.tax := v.tax_bounds.1

theorem tax_u : 10000000000 * b.tax ≤ b.u :=
  v.tax_cheap.trans (Studio.cheap_p _ _)

theorem tax_P : 10000000000 * b.tax ≤ b.z.year.P 31 :=
  v.tax_u.trans ((show b.u ≤ 100*b.u from by linarith only [show 0 < b.u from b.p_pos]).trans
    b.p_le_P)

theorem venue_switch (a) (i) :
    (b.studio a).venue i = b.active.venue i := by
  cases a
  · rfl
  · exact congrFun v.valid.venue i

variable [RawTheory] [Logic.Theory] [ArcTheory]

/-- Move gain to a residual. -/
theorem gain_key (a) {σ} [Finite σ] (t : (b.studio a).Take σ)
    (fine : t.Fine) (warm : t.Warm b.z.year) (symm : (b.studio a).Symm t.g)
    (k : Key τ)
    (step : Price b.ticket (t.g0 - b.active.venue (sky k)))
    {U} (wide : doorWide b.z.year U)
    {hi} (win : (b.studio a).Window b.z.year 0 t.sky t.f U hi)
    {R} (width : UniformZ b.active.w R) {p} (le : p + 200*b.tax ≤ hi)
    (price : Raw.PriceOn U p R)
    (gap : Raw.PriceOn U (p + 200*b.tax) (R - t.F)) :
    Raw.PriceOn U (p + 100*b.tax) (Raw.div (b.active.venue (sky k)) R) := by
  have eq : (b.studio a).w = b.active.w := v.w_eq a .fan
  have ttl : Raw.PriceOn U p t.F := by
    have e := price.sub (gap.mono (by linarith only [v.tax_pos]))
    rwa [sub_sub_cancel] at e
  have j := (win.recover t rfl rfl fine symm warm p ttl).1
  have m := v.mint a
  have w : UniformZ b.active.w t.F := by
    rw [← eq]
    exact UniformZ.sum (fun _ hd => (m.upright fine).eff (MI.mem_cap.mp hd))
  intro X hx
  have inDisc : disc b.active.w X ⊆ U := by
    refine (disc_anti ?_).trans (wide X hx)
    exact v.width.ge.trans (v.w .fan)
  have tp : Raw.Patch b.active.w t.g0 X := by
    rw [← eq]
    exact m.patch fine warm symm X
  have d := patch_div (v.venue_patch k X) tp
    (fun _ _ => (step.sub_symm _).mono (by linarith only [v.tax_bounds]))
    width w (gap.subset inDisc) (ttl X hx)
  have e : p + 100*b.tax ≤ min hi (p + Studio.gain b.z.year 0) :=
    le_min (by linarith only [le,v.tax_pos])
      (by unfold Studio.gain; linarith only [v.tax_cheap, v.tax_pos])
  have q := (d.mono (by linarith only [v.tax_bounds])).add ((j X hx).mono e)
  rwa [sub_add_cancel] at q

end Lawful

namespace Call

variable [Request] [Design] [Forecast] [RawTheory] [Logic.Theory]
variable {b : House} {τ : Type} [Finite τ] {a : Act}
  {g : Line τ} {f : Wire b.active τ}
variable (c : b.Call g f)
include c

theorem actual (v : b.Lawful) {l} (hi : l ≤ 1) (k)
    {X} (hx : X ∈ b.roi) :
    Price (b.tier l X) (b.sur g f k X - (b.one g f k).F X) := by
  refine Price.sub_symm ?_
  by_cases h : b.inAp X
  · have p := v.valid.active.price_drop v.valid.active.fancy (c.fine k) (c.bid k)
    exact (p X).mono (b.tier_in hi h)
  · have e := v.valid.exact_outer (c.fine k) (c.symm k) (c.warm k) (c.voice.tent k)
      ⟨Dial.door_anti v.goal_at.1 hx, h⟩
    change Price _ (_ - (b.one g f k).F1 X)
    rw [show (b.one g f k).F X = _ from e, sub_self]
    exact Price.zero

variable [ArcTheory]

theorem cash (v : b.Lawful) (step : Price b.ticket (g - venue b.active))
    {R : Line τ} (width : Width b.active.w R)
    {l l'} (lo : 0 ≤ l) (hi : l' ≤ 1) (e : l + 0.01 ≤ l')
    (gap : ∀ k X, X ∈ b.roi → Price (b.tier l' X) (R k X - b.sur g f k X)) :
    b.Cash a l l' g f R := by
  have pay k X (hx : X ∈ b.roi) :=
    (gap k X hx).sub_trans (c.actual v hi k hx)
  have gst k : Price b.ticket ((b.one g f k).g0 - b.active.venue (sky k)) := by
    rw [v.one_g]; exact step k
  have lo' : 0 ≤ l' := by linarith only [lo,e]
  have e₁ := mul_le_mul_of_nonneg_right e b.p_pos.le
  have e₂ := mul_le_mul_of_nonneg_right e b.P_pos.le
  have hi₁ := mul_le_mul_of_nonneg_right hi b.p_pos.le
  have hi₂ := mul_le_mul_of_nonneg_right hi b.P_pos.le
  refine ⟨gap, fun k p le pr => ?_, fun k p le pr => ?_⟩
  · rw [v.venue_switch]
    have wide := v.valid.door_wide v.goal_at.1
    have up : p+200*b.tax ≤ (55+l')*b.z.year.p 0 := by
      change p ≤ (55+l)*b.z.year.p 0 at le
      have : 10000000000*b.tax ≤ b.z.year.p 0 := v.tax_u
      linarith only [this,le,e₁,v.tax_pos]
    exact v.gain_key .fan (b.one _ _ _) (c.fine k) (c.warm k) (c.symm k) k (gst k) wide
      (v.valid.window _ _ _ (Dial.door_anti v.goal_at.1) wide)
      (width.freeze k) (up.trans (by linarith only [hi₁,b.p_pos])) pr
      (fun X hx => (pay k X hx).mono (up.trans (b.le_tier lo' hi X)))
  · rw [v.venue_switch]
    have wide := v.valid.outer_wide v.goal_at.1
    have sub : b.outside ⊆ b.outer b.start :=
      fun _ h => ⟨Dial.door_anti v.goal_at.1 h.1,h.2⟩
    have up : p+200*b.tax ≤ (8+2*l')*b.z.year.P 31 := by
      linarith only [v.tax_P,le,e₂,v.tax_pos]
    exact v.gain_key .fan (b.one _ _ _) (c.fine k) (c.warm k) (c.symm k) k (gst k) wide
      (v.valid.outer_window _ _ _ sub wide)
      (width.freeze k) (up.trans (by linarith only [hi₂,b.P_pos])) pr
      (fun X hx => (pay k X hx.1).mono (by rw [Purse.tier, ite_eq_right hx.2]; exact up))

end Call

/-! ## Carrying the old debt -/

namespace Lawful

variable [Request] [Design] [Forecast]
variable {b : House} (v : b.Lawful)
include v

theorem half_width (a) :
    b.At (0.5 * (b.frame a).width) ∧ b.front a ≤ 0.5 * (b.frame a).width := by
  have ge : b.c.emit.width ≤ (b.frame a).width := by
    cases a
    · exact b.c.emit.width_le
    · exact le_rfl
  have p := (b.frame a).width_pos
  have w : (b.frame a).width ≤ 1e-10 * b.c.d.Ldiam := (b.frame a).width_le
  have g : b.goal ≤ 0.5 * (b.frame a).width := by linarith only [ge,p,v.goal_small]
  refine ⟨⟨v.goal_at.1.trans_right g,.of_le ?_⟩,?_⟩
  · rw [Purse.wall,v.dial]
    linarith only [w,p]
  · cases a
    · rw [front,v.dial]
      change _ ≤ 0.5 * (1e-10 * b.c.d.Ldiam)
      linarith only [b.c.L_pos]
    · exact g

variable {τ : Type} {a : Act} {g : Line τ}

omit v in
theorem clean_back (k) :
    (b.door (0.5 * (b.frame a).width)).EqOn (b.clean a g k) (g k) := by
  intro X hx
  have pos := (b.frame a).width_pos
  have e : 0 < b.h.level X := hx.1.pos (by linarith only [pos])
  have bound : 0.5*(b.frame a).width ≤ 2 * b.h.level X := hx.1.two_mul e.le
  have t : (b.frame a).trim X = 1 := by
    by_contra n
    have hi : b.h.level X < 0.09*(b.frame a).width := ((b.frame a).trimX_range n).2
    linarith only [bound,hi,pos]
  rw [clean,t,one_smul,add_sub_cancel]

variable [Finite τ] [RawTheory] [Logic.Theory] [HullTheory] [ElemTheory]

theorem stub_sur (e : b.Entry a g) (k)
    {X} (hx : X ∈ b.roi) :
    Price (b.tier (b.entry a) X) (stub (b.frame a) (b.sur (b.clean a g) 0) k X) := by
  rw [stub]
  by_cases t : (b.frame a).hook X = 1
  · rw [t,sub_self,zero_smul]
    exact Price.zero
  have pos : 0 < b.h.level X := hx.1.pos v.goal_pos
  have hi : 0.51*(b.frame a).width < b.h.level X := by
    by_contra! n
    apply t
    exact (b.frame a).hookX_one
      (show -2.1e-6*b.c.d.Ldiam ≤ b.h.level X from by linarith only [pos,b.c.L_pos]) n
  have hm : X ∈ b.door (0.5 * (b.frame a).width) :=
    ⟨.of_le (show _ ≤ b.h.level X from by linarith only [hi,(b.frame a).width_pos]),hx.2⟩
  obtain ⟨mid,le⟩ := v.half_width a
  have c := v.call (v.clean_bed e.toBed) Voice.zero
  rw [c.same (v.call e.toBed Voice.zero) v (v.valid.locality mid) (clean_back k)
    (fun _ _ _ => rfl) hm]
  have p : Price 0 ((b.frame a).hook X) := (b.frame a).hookX_price _
  simpa only [zero_add] using (Price.one.sub p).smul
    (e.pays k X (Dial.door_anti (.of_le le) hm))

theorem debt_cash [ArcTheory] {g₀} {f : Wire b.active τ} (e : b.Entry .emit g₀)
    (bg : b.Bed .emit g) (vc : b.Voice f) :
    b.Cash .emit 0.47 0.57 g f (b.debt g₀ g f) := by
  have c := v.call bg vc
  refine c.cash v bg.price ?_ (by norm_num) (by norm_num) (by norm_num) (fun k X hx => ?_)
  · have w := (v.call (v.clean_bed e.toBed) Voice.zero).sur_width v
    exact (c.sur_width v).sub (w.stub ((v.hook_width .emit).mono (v.w_eq .emit .fan).le))
  · rw [debt, Pi.sub_apply, Pi.sub_apply, sub_right_comm, sub_self, zero_sub]
    exact (v.stub_sur e k hx).neg.mono (b.tier_mono (by rw [entry]; norm_num) _)

end Lawful

/-! ## Spending a slate -/

variable [Request] [Design] [Forecast] (b : House)

/-- Room for converting studio format. -/
def pool : Act → ℝ
  | .fan => 100 * b.z.year.P 31
  | .emit => 53 * b.u

omit [Zoom] in
private theorem P_cap (z : Year) (j : Year.Rank) : 100*z.P j ≤ z.cap := by
  eprice [z.pos, j.isLt]

theorem pool_cap (a) : b.pool a ≤ b.z.year.cap := by
  refine le_trans ?_ (P_cap b.z.year 31)
  cases a with
  | fan => exact le_rfl
  | emit =>
    change 53*b.z.year.p 0 ≤ _
    linarith only [b.p_le_P,b.p_pos]

namespace Lawful

variable {b} (v : b.Lawful)
variable [RawTheory] [Logic.Theory]
include v

theorem switch (a) {σ τ : Type} [Finite σ] [Finite τ] {g : Line τ}
    (bg : b.Bed a g) (k)
    (t : (b.studio a).Take σ)
    (fine : t.Fine) (symm : (b.studio a).Symm t.g) (warm : t.Warm b.z.year)
    (sky_eq : t.sky = sky k) (g_eq : t.g0 = g k) (zero : t.f = 0) :
    Price (b.pool a) (t.F - b.sur g 0 k) := by
  have c := v.call bg Voice.zero
  cases a
  · rw [sur, Pi.zero_apply, v.valid.active.single_F1_zero (c.fine k)]
    exact v.valid.reheat _ _ _ (c.fine k) (bg.hot k) (bg.symm k) fine symm warm sky_eq g_eq zero
  · exact (v.valid.gap (sky k) (g k) 0 30 t (by norm_num) le_rfl (c.fine k) (bg.hot k)
      (fun _ => Price.zero) (bg.symm k) fine symm warm sky_eq g_eq).mono
        (show 53*b.z.year.p 0 ≤ _ from by linarith only [b.p_pos])

variable {a} {σ τ : Type} [Finite σ] [Finite τ]
variable [ElemTheory] [ArcTheory] [Studio.BonusTheory] [HullTheory]

section
variable {g : Line τ} {q : b.ListSlate a σ τ}
    (pl : b.Plan a g q) {h} (i : q.Increment h)
include pl i

theorem get : b.Receipt a g q h :=
  v.receipt pl i (v.invoice pl.ready)

theorem change_take (k) :
    Price (b.pool a) ((q.take h k).F - b.sur (q.g h) 0 k) :=
  let c := v.cast pl.ready
  v.switch a (v.get pl i).bed k _ (c.fine i k) (c.take_symm i k)
    ((v.get pl i).warm k) rfl rfl rfl

theorem balance_sur (k X) :
    Price (b.pool a) (q.R h k X -
      (b.sur (q.g h) 0 k X - stub (b.frame a) (b.sur (b.clean a g) 0) k X)) := by
  refine ((v.balance pl i k X).mono (b.pool_cap a)).sub_trans ?_
  rw [stub, sub_sub_sub_comm, ← smul_sub]
  refine (v.change_take pl i k X).sub ?_
  have z := v.change_take pl (v.cast pl.ready).start k
  rw [q.g_eval, pl.base_sum, Panel.eval_zero, add_zero] at z
  have p : Price 0 ((b.frame a).hook X) := (b.frame a).hookX_price _
  simpa only [zero_add, Pi.sub_apply] using (Price.one.sub p).smul (z X)

theorem balance_roi (k) {X} (hx : X ∈ b.roi) {p}
    (le : p ≤ b.pool a) (le' : p ≤ b.tier (b.entry a) X) :
    Price p (q.R h k X - b.sur (q.g h) 0 k X) := by
  have w := (v.balance_sur pl i k X).mono le
  rw [sub_sub_eq_add_sub, add_sub_right_comm] at w
  have e := w.sub ((v.stub_sur pl.entry k hx).mono le')
  rwa [add_sub_cancel_right] at e

end

theorem fan {g : Line τ} {q : b.ListSlate .fan σ τ}
    (pl : b.Plan .fan g q) {h} (i : q.Increment h) :
    b.Cash .fan 0.58 0.64 (q.g h) 0 (q.R h) := by
  have r := v.get pl i
  refine (v.call r.bed Voice.zero).cash v r.bed.price r.shape.width
    (by norm_num) (by norm_num) (by norm_num)
    (fun k X hx => v.balance_roi pl i k hx ?_
      (b.tier_mono (by rw [entry]; norm_num) X))
  exact (b.tier_le (by norm_num) (by norm_num) X).trans
    (by rw [pool]; linarith only [b.P_pos])

theorem emit {g : Line τ} {q : b.ListSlate .emit σ τ}
    (pl : b.Plan .emit g q) {h} (i : q.Increment h) :
    b.BlankCash g q h := by
  have c := v.cast pl.ready
  have r := v.get pl i
  have pos : 0 < b.u := b.p_pos
  have pool : 52*b.u ≤ b.pool .emit := by rw [pool]; linarith only [pos]
  have gap k X (hx : X ∈ b.roi) :
      Price (52*b.u) (q.R h k X - (q.take h k).F X) := by
    have e := (v.change_take pl i k X).mono pool
    refine (v.balance_roi pl i k hx pool ?_).sub_trans (Price.sub_symm e)
    rw [entry]
    refine le_trans ?_ (b.le_tier (by norm_num) (by norm_num) X)
    unfold House.u
    linarith only [b.p_pos]
  refine ⟨gap, ?_, fun k X => (v.balance_sur pl i k X).sub_symm⟩
  intro k p le price
  have up : p + 200*b.tax ≤ 52*b.u := by linarith only [le,v.tax_u,v.tax_pos]
  have wide := v.valid.door_wide v.goal_at.1
  rw [v.venue_switch]
  exact v.gain_key .emit (q.take h k)
    (c.fine i k) (r.warm k) (c.take_symm i k)
    k (r.bed.price k) wide
    (v.valid.blank_window _ _ _ (Dial.door_anti v.goal_at.1) wide)
    ((r.shape.width.freeze k).mono (v.w_eq .emit .fan).le)
    (up.trans (show _ ≤ 110*b.u by linarith only [pos])) price
    (fun X hx => (gap k X hx).mono up)

/-- Account available on any lawful house. -/
theorem account : b.Account where
  toLawful := v
  clean := v.clean_bed
  set := v.set_bed
  slate := {
    cast := v.cast
    invoice := fun ready => v.invoice ready
    receipt := fun pl i => v.get pl i
    fan_cash := fun pl i => v.fan pl i
    blank_cash := fun pl i => v.emit pl i }
  rescue := {
    shape := v.debt_shape
    cash := v.debt_cash
    delta := fun bg bg' vc p => v.delta bg bg' vc p
    tape := fun bg vc => (v.call bg vc).tape v }

end Lawful

end Pict.House

theorem makeLedger [Request] [Design] [Forecast] [RawTheory] [Logic.Theory]
    [ArcTheory] [ElemTheory] [Studio.BonusTheory] [HullTheory] : Pict.Ledger where
  account v := v.account

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.makeLedger

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
