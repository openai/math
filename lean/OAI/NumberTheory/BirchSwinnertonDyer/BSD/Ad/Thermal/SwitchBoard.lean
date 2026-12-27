module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Flurry.Flurry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Fuse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Template
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Bridge

/-!
# The switch generator bounds displacement volume
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.Thermal

open H H.Row
variable (a : Ambient) (k : ℝ) {A B : Slot}

namespace SwitchBoard

open scoped Classical

abbrev tagged (B : Slot) := B * Shape.const Bool

def key (B : Slot) (b : Bool) : Op (tagged B) B :=
  fun _ => Matrix.of fun x y => if (x.1,x.2) = (y,b) then 1 else 0

theorem key_iso (b) : (key B b).adj ◆ key B b = 1 := by
  ext i x y
  change (Matrix.conjTranspose (key B b i) * key B b i) x y = (1 : Matrix _ _ ℂ) x y
  rw [Matrix.mul_apply]
  let t : tagged B i := (y,b)
  rw [Fintype.sum_eq_single t]
  · simp [t,key,Matrix.one_apply,eq_comm]
  · simp [key]; exact fun _ n e => (n e).elim

def board (M : Op (A*B) (A*B)) : Op (A*B) (A * tagged B) :=
  fun i => Relay.switch (X:=A i) (O:=B i) (M i)

theorem act (M : Op (A*B) (A*B)) (b) :
    board M ◆ ((1 : Op A A) ⍟ key B b) = cond b M 1 := by
  funext i
  have e : ((1 : Op A A) ⍟ key B b) i = Relay.showBit (X:=A i) (O:=B i) b := by
    ext ⟨x,w,d⟩ ⟨y,t⟩
    simp [Relay.showBit,key,Matrix.one_apply]
    grind
  rw [Mat.mm_apply,e,board,Relay.switch_show]
  cases b
  · ext; simp [Matrix.one_apply]
  · rfl

@[instance_reducible] def fanGen (A B : Slot) : a.env.Gen (A * B) :=
  (a.qGen A k).ten (a.env.base B)

@[instance_reducible] def switchGen (M : Op (A*B) (A*B)) : a.env.Gen (A * B) where
  col := A * tagged B
  lay := (fanGen a k A (tagged B)).lay
  row := board M
  full := ⟨_,act M false⟩

theorem sends (M : Op (A*B) (A*B)) (b) :
    ((a.env.gen (fanGen a k A B)).push (cond b M 1)) ≤
      a.env.gen (switchGen a k M) := by
  rw [a.env.sends]
  refine ⟨(1 : Op A A) ⍟ key B b, a.env.law.layers.kron
    (a.env.law.layers.one _) (a.env.law.root_link (.iso (key_iso b))),?_⟩
  change cond b M 1 ◆ ((1 : Op A A) ⍟ (1 : Op B B)) = board M ◆ ((1 : Op A A) ⍟ key B b)
  rw [act]
  simp

def yield (M : Op (A*B) (A*B)) (i : ℕ) : ℝ :=
  (a.P i).vol (Relay.rack (A i) (B i) (a.lam i * k)) (Relay.switch (M i))

theorem yield_eq (M : Op (A*B) (A*B)) :
    a.per (switchGen a k M) = yield a k M := by
  funext i
  change (a.P i).vol ((Rack.leg (coord 0 (a.lam i * k)) (A i)).prod
    (Rack.leg (coord 0 0) (B i × Bool))) (Relay.switch (M i)) = _
  rw [coord_zero]
  rfl

private theorem bound_aux {e : Env} [Live A] (g : Gate e A A) (x : Program e A)
    (hx : x.Admitted) (G : e.Gen A) (p : x.extend g.mat x ≤ e.gen G) :
    e.cash (H2.vol ((Cloud.ofProg x).act g.change ⊔ Cloud.ofProg x)) ≤ e.value A.own G := by
  rw [← Cloud.extend_act g.ready, ← Cloud.ofProg_extend hx hx g.ready.admits,
    Cloud.vol_ofProg (hx.extend hx g.ready.admits), ← Program.v_gen _ (e.fits_own _)]
  exact Program.v_mono (hx.extend hx g.ready.admits).pp (.gen _ (e.fits_own _)) p

variable [Live A] [Live B]

theorem bound (g : Gate a.env (A*B) (A*B)) (rated : a.Rated A) :
    let x : Core a.env (A*B) := a.q A k ⊗ₛ (0 : Core a.env B)
    a.cash (H2.vol (x.val.act g.change ⊔ x.val)) ≤ a.ζ (yield a k g.mat) := by
  have q := a.admitted_qGen rated k
  have b : (a.env.gen (a.env.base B)).Admitted := .zero
  dsimp only
  rw [Core.val_ten, Core.val_zero, ← a.ofProg_qGen rated,
    ← Cloud.ofProg_zero, ← Cloud.ofProg_ten q Program.Admitted.zero]
  rw [show (0 : Program a.env B) = a.env.gen (a.env.base B) by rfl]
  rw [← yield_eq, ← a.value_eq]
  refine bound_aux g _ (q.ten b) _ ?_
  rw [Program.ten_gen]
  refine sup_le (sends a k g.mat true) ?_
  simpa [fanGen] using sends a k g.mat false

end SwitchBoard
end BSD.Ad.Thermal

namespace BSD.Ad.Thermal

open H Flat Real _root_.Filter Filter Topology

structure Storm where
  S : World
  a : ℝ
  dry : 0 ≤ a
  g : Gate S.e (tray S) (tray S)
  cloudy : g.HasPattern (Block.join S.e.lam Hot Bit) (fun _ => flash (exp (-a*S.k)))

namespace Storm
variable (w : Storm)

def k : ℝ := w.S.k
theorem kpos : 0 < w.k := w.S.k_pos
theorem klarge : 1 ≤ w.k := by unfold k; exact_mod_cast w.S.hk

def h := w.k * exp (-w.a/16)

theorem hpos : 0 < w.h := mul_pos w.kpos (exp_pos _)

@[instance_reducible] def kit (i : ℕ) (l : 4*(w.S.e.lam i * w.k) ≤ w.h) : Foundry where
  lam := w.S.e.lam i
  P := w.S.a.P i
  H := w.S.a.H.pullCoeff (algebraMap ℚ _)
  ht := by
    rw [TF.Triv,TF.pullCoeff_logVal,w.S.a.triv]
    ext; simp [LogVal.trivial]
  hr x y := by rw [TF.pullCoeff_dist,w.S.a.realizes]
  inherits := by
    rw [Subsingleton.elim (algebraMap ℚ ℂ) ((w.S.a.σ i).comp (algebraMap ℚ _))]
    exact (w.S.a.fits i).inherits.pullCoeff _
  h := w.h
  y := w.S.e.lam i * w.k
  ypos := mul_pos (w.S.e.pos _) w.kpos
  long := l
  t := w.a * w.k / 2
  mild := by have := w.dry; have := w.kpos; positivity
  q := 0

theorem center (z) : (flash z).center = flash z := by
  simp [MatU.center,flash,MatU.dilation]

def bill (lam n : ℝ) :=
  256 * w.h * (lam^2 * n) + w.h/2 * log 2 + lam * log (n+2) +
    (lam * √n) * (4*exp (-(w.a*w.k/2)))

open scoped Classical in
theorem pay (i : ℕ) (l : 4*(w.S.e.lam i * w.k) ≤ w.h)
    [Nonempty (w.S.e.Copy i)] :
    SwitchBoard.yield w.S.a w.k w.g.mat i ≤ w.bill (w.S.e.lam i) (Fintype.card (w.S.e.Copy i)) := by
  let W := w.kit i l
  refine (Flurry.switch_bound W (w.S.a.fits i).sharp (X:=w.S.fullReg Hot i)
    (O:=w.S.fullReg Bit i) (J:=w.S.e.Copy i) (Equiv.refl _) (Equiv.refl _) (w.g.mat i) ?_).trans ?_
  · intro x y
    rw [w.cloudy.entry,center,show -(2*W.t) = -w.a * (w.S.k : ℝ) by dsimp [W,kit,k]; ring]
    rfl
  · have e : 128*W.y^2/W.h * exp (-W.p/(2*W.y)) =
        128*w.h*W.lam^2 := by
      rw [show -W.p/(2*W.y) = (-w.a/16)+(-w.a/16) by
        have := w.kpos; have := w.S.e.pos i
        dsimp only [Foundry.p,W,kit]; field_simp; ring,
        exp_add]
      have := w.kpos
      dsimp only [W,kit,h]
      field_simp
    rw [e]
    dsimp only [bill,W,kit]
    exact le_of_eq (by ring)

def total := 256*w.h + w.h/2 * log 2 + 4*exp (-(w.a*w.k/2))

theorem tendsto_bill (p : Place) :
    Tendsto (fun i => w.bill (p.lam i) (Fintype.card (p.Copy i))) p.u (𝓝 w.total) := by
  let n (i : ℕ) : ℝ := Fintype.card (p.Copy i)
  have sq (m : ℕ → ℝ) (t : Tendsto (fun i => p.lam i ^ 2 * m i) p.u (𝓝 1)) :
      Tendsto (fun i => p.lam i * √(m i)) p.u (𝓝 1) := by
    simpa only [sqrt_mul (sq_nonneg _),sqrt_sq (p.pos _).le,sqrt_one] using t.sqrt
  have t : Tendsto (fun i => p.lam i * log (n i + 2)) p.u (𝓝 0) := by
    have u : Tendsto (fun i => n i+2) p.u atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp p.tendsto_card_copy)
    have l := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp u)
    simp only [Function.comp_def, ← sqrt_eq_rpow] at l
    have j := (sq (fun i => n i + 2) (by
      simpa [mul_add,n] using p.tendsto_scale_card_copy.add ((p.tendsto.pow 2).mul_const 2))).mul l
    rw [mul_zero] at j
    refine j.congr (fun i => ?_)
    dsimp only [n]
    field_simp
  simpa [total,bill,n] using
    (((p.tendsto_scale_card_copy.const_mul _).add_const _).add t).add
      ((sq n p.tendsto_scale_card_copy).mul_const _)

theorem bound :
    H2.vol (((snow w.S).val.act w.g.change) ⊔ (snow w.S).val) ≤ 262 * w.h := by
  apply le_trans (b:=w.total)
  · apply w.S.a.cash_mono.le_iff_le.mp
    apply (SwitchBoard.bound w.S.a w.k w.g (w.S.a.rated_reg _)).trans
    rw [← w.S.a.ζ_cash.mpr (w.tendsto_bill w.S.a.toPlace)]
    apply w.S.a.ζ_mono
    have e : ∀ᶠ i in w.S.e.u, 4 * (w.S.e.lam i * w.k) ≤ w.h :=
      ((w.S.e.tendsto.mul_const w.k).const_mul 4).eventually (ge_mem_nhds (by simpa using w.hpos))
    filter_upwards [e,w.S.e.tendsto_card_copy.eventually (eventually_gt_atTop 0)] with i ei hi
    have : Nonempty (w.S.e.Copy i) := Fintype.card_pos_iff.mp hi
    exact w.pay i ei
  · have e : exp (-(w.a*w.k/2)) ≤ w.h := by
      unfold h
      apply le_trans _ (le_mul_of_one_le_left (exp_pos _).le w.klarge)
      rw [exp_le_exp]
      nlinarith [w.dry,w.klarge]
    unfold total
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), w.hpos]

end Storm
end BSD.Ad.Thermal

end OAI.NumberTheory.BirchSwinnertonDyer
