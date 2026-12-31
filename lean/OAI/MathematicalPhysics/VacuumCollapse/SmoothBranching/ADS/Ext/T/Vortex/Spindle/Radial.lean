module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle.Transfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The radial solution

Starting from the real limiting state with its bordered inverse, we
solve in the price completion by varying the radius, thus obtaining
the full (unbordered) radial equations exactly.

For landmarks and the comparison to ADS `ttorus`'s profile inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KArith

section
open ZoomCalc

attribute [local instance] Radii.seedSpec

variable [Request] [Design] [Block]

/-- Transverse width and its price. -/
def t : K := τZ ^ 2
def w : ℝ := 2 * τVal

theorem ltag : ℓVal = -3 * τVal := by unfold ℓVal τVal; karith
theorem tau_pos : 0 < τVal := by karith [Round.ℓVal_neg, ltag]
theorem wpos : 0 < w := by unfold w; karith [tau_pos]
theorem tau_w : τVal ≤ w := by unfold w; karith [tau_pos]

theorem tpos : 0 < t := pow_pos (mon_pos _) _
theorem tn : t ≠ 0 := tpos.ne'
theorem tprice : ExactPrice w t := by simpa [t, w] using (ExactPrice.mon τVal).pow 2

variable {σ : Strip}

/-- Selecting leading system or full system. -/
def ht (b : Bool) : K := cond b t 0

theorem ht_duet : Duet coin σ.fixed w 0 (fun b _ => ht b) where
  play
    | false => .zero
    | true => .scalar (tprice.price.mono wpos.le)
  delta _ := by simpa [ht] using tprice.price

/-! ## Exponentials of small arguments -/

/-- First divided difference of exp along x ↦ t*r*x. -/
def drop1 (b : Bool) (r : K) : Profile :=
  cond b (fun x => ((t*r*x).exp - 1)/t) (C r * X)

def fan (b : Bool) (r : K) : Profile := C 1 + C (ht b) * drop1 b r

theorem fan_true (r x) : fan true r x = (t*r*x).exp := by
  change 1 + t*(_/t) = _
  rw [mul_div_cancel₀ _ tn, add_sub_cancel]

section
variable [ArcTheory] [ElemTheory]

theorem exp_diff {a : K} {p} (hp : 0 < p) (ha : Price p a) :
    Price (2*p) (a.exp - 1 - a) := by
  simpa [ (hasDifZ_exp .zero a).difZ ] using
    (hol_exp .zero).price_taylor₂Z
      (fun _ hx => (Shadows.zero.on_disc hx).exp.price) (ha.high hp) ha

theorem drop_close {r x : K} (hr : Price 0 r) (hx : Price 0 x) :
    Price w (drop1 true r x - r*x) := by
  have h : Price w (t*r*x) := by simpa using (tprice.price.mul hr).mul hx
  have := (exp_diff wpos h).div tprice.low
  rw [two_mul, add_sub_cancel_right, sub_div, mul_assoc, mul_div_cancel_left₀ _ tn, ← mul_assoc] at this
  exact this

omit [ArcTheory] [ElemTheory] in
theorem tiny {r x : K} (hr : Price 0 r) (hx : Price 0 x) : High 0 (t*r*x) :=
  Price.high (by simpa using (tprice.price.mul hr).mul hx) wpos

theorem Pass.subtractExp {r} (h : Pass coin σ.fixed 0 r) :
    Tint σ.fixed w 0 (fun b a => drop1 b (r a)) := by
  refine ⟨?_, fun hi hx => ?_⟩
  · rintro (_|_)
    · exact (h.twice.wrap.mul xcoat).lower (by simp)
    refine ⟨fun hi hx => ?_, fun hi hx => ?_, fun hi => ?_, fun ok => ?_, fun hi hj hk z w => ?_⟩
    · simp only [drop1, Bool.cond_true, div_eq_mul_inv]
      apply Hol.mul _ (.const _)
      apply Hol.sub _ (.const _)
      exact (hol_exp .zero).comp ((Hol.const _).mul .id) (fun _ hy => by
        simpa [disc] using tiny (h.price hi) ((face_disc hy).mpr hx))
    · have v := (drop_close (h.price hi) hx).mono wpos.le
      have u := (h.price hi).mul hx
      rw [add_zero] at u
      simpa using v.add u
    · simp only [drop1, Bool.cond_true, div_eq_mul_inv]
      apply LiftsOn.mul _ (.const _)
      exact (((LiftsOn.const _).mul .id).exp
        (fun _ hx => (tiny (h.price hi) hx).expOK)).sub (.const _)
    · simp only [drop1, Bool.cond_true, div_eq_mul_inv]
      apply LiftsOn.mul _ (.const _)
      exact (((((LiftsOn.const _).mul ((LiftsOn.comp (h.read ok) LiftsOn.id.fst
        (fun _ hz => hz.1)))).mul LiftsOn.id.snd).exp
          (fun _ hz => (tiny (h.price hz.1) hz.2).expOK))).sub (.const _)
    · obtain ⟨u, v⟩ := h.fixed hi hj hk z
      rcases w with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> simp [u, v]
  · rw [zero_add]; exact drop_close (h.price hi) hx

theorem Pass.exponent {r} (h : Pass coin σ.fixed 0 r) :
    Tint σ.fixed w 0 (fun b a => fan b (r a)) :=
  ((Pass.scalar Price.one).duet w).wrap.add (ht_duet.wrap.mul h.subtractExp)

end

theorem Duet.static {c : K} (hc : Price 0 c) :
    Duet coin σ.fixed w 0 (fun _ _ => c) :=
  (Pass.scalar hc).duet _

theorem Duet.inv {f} (h : Duet coin σ.fixed w 0 f)
    (hl : ∀ b i, i ∈ σ.onPts → Low 0 (f b i)) :
    Duet coin σ.fixed w 0 (fun b i => (f b i)⁻¹) := by
  refine ⟨fun b => ((h.play b).inv (hl b)).lower (by simp), fun hi => ?_⟩
  rw [inv_sub_inv (hl true _ hi).ne_zero (hl false _ hi).ne_zero]
  simpa using (h.delta hi).sub_symm.div ((hl true _ hi).mul (hl false _ hi))

theorem two_price : ExactPrice 0 (2 : K) := by
  simpa only [map_ofNat] using (Shadows.real _).exactPrice (by norm_num : (2 : ℝ) ≠ 0)

theorem half_price : Price 0 (2 : K)⁻¹ := by simpa using two_price.low.inv

theorem k_price {k : ℕ} (hk : 1 ≤ k) : ExactPrice 0 (k : K) := by
  simpa using (Shadows.real _).exactPrice (show (k : ℝ) ≠ 0 from
    (Nat.cast_pos.mpr hk).ne')

variable [Ridge] [Radii.Seed]

theorem α_price (i) : ExactPrice 0 (α i) :=
  (Shadows.real _).exactPrice (Radii.Spec.a_pos _).ne'

def Q (b : Bool) (i : Hand) := cond b (Round.kap i / ℓZ) (ν i)

theorem Q_price (b) (i) : ExactPrice 0 (Q b i) := by
  cases b
  · exact (Shadows.real _).exactPrice (Radii.Spec.q_pos _).ne'
  · exact (Round.kap_sh _).exactPrice (Radii.Spec.q_pos _).ne'

theorem Q_duet (i) : Duet coin σ.fixed w 0 (fun b _ => Q b i) := by
  refine ⟨fun _ => .scalar (Q_price _ _).price, fun _ => ?_⟩
  have h := (Round.kap_error i).div (ExactPrice.mon ℓVal).low
  rw [sub_div, mul_div_cancel_left₀ _ (mon_pos _).ne'] at h
  exact h.mono (by unfold w; karith [tau_pos, ltag])

def coef (b : Bool) (i : Hand) (k : ℕ) := (2 * ((k:K)*Q b i)^2)⁻¹

theorem coef_duet (i) {k} (hk : 1 ≤ k) :
    Duet coin σ.fixed w 0 (fun b _ => coef b i k) := by
  simp only [coef, sq]
  have h := (Duet.static (k_price hk).price).mul (Q_duet (σ := σ) i)
  apply ((Duet.static two_price.price).mul (h.twice.mul h)).inv
  intro b _ _
  have l := (k_price hk).low.mul (Q_price b i).low
  simpa using two_price.low.mul (l.mul l)

/-! ## Radial equations

State z = (f, e, prefactor). We tune a single prefactor on the
kinetic and centrifugal terms; this corresponds to setting the center
for the transverse coordinate. -/

def P (b : Bool) : Profile := fan b (-2)

def second (b : Bool) (u : Profile) : Profile :=
  D (D u) - C (2*ht b) * D u + C (ht b * ht b) * u

def cent (b : Bool) (i : Hand) : Profile :=
  C (2⁻¹ * α i) * drop1 b (-2)

def B (b : Bool) (i : Hand) (k : ℕ) (u : Profile) : Profile :=
  -(C (coef b i k) * P b * second b u) + cent b i * u

def W (z : Source) (i : Hand) : Profile :=
  wall (z.1 i.rev * z.1 i.rev)

def A (b : Bool) (z : Source) (i : Hand) (k : ℕ) (u : Profile) : Profile :=
  C z.2.2 * B b i k u + (W z i - C (z.2.1 i)) * u

def residual (b : Bool) (z : Source) : Target :=
  (fun i => A b z i 1 (z.1 i),
   fun i => tot (z.1 i * z.1 i) - 1)

/-- Two-point derivative (secant). -/
def secant (b : Bool) (z y u : Source) : Target :=
  (fun i =>
    A b z i 1 (u.1 i) +
    (wall ((z.1 i.rev + y.1 i.rev) * u.1 i.rev) - C (u.2.1 i)) * y.1 i +
    C u.2.2 * B b i 1 (y.1 i),
   fun i => tot ((z.1 i + y.1 i) * u.1 i))

def initial : Source := (φ, energy, 1)

theorem B_f (i k u) : B false i k u = bare i k u := by
  have s : coef false i k = kinetic i k := rfl
  funext x
  simp [B, bare, s, P, fan, ht, second, cent, drop1]
  karith

theorem A_f (i k u) : A false initial i k u = bend i k u := by
  rw [A, B_f]
  change C 1 * _ + _ = _
  rw [Cmul, one_smul]
  rfl

theorem secant_f (u) : secant false initial initial u = bridge u := by
  unfold secant bridge
  simp only [A_f, B_f]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [initial, add_mul, wall_add, tot_add]
  · rw [Cmul 2, two_smul]
  · rw [two_mul]

variable [TransferTheory] [RenderIntegrationTheory]

theorem residual_f : residual false initial = 0 := by
  unfold residual
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [A_f]; exact bend_φ i
  · simp [initial, φ_mass]

-- Remaining radial lemmas are used as a package with the same instances.

set_option linter.unusedSectionVars false

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [FilterTheory] [ElemTheory]

theorem B_sub (b i k) {u v} (h : Fleet u) (j : Fleet v) :
    B b i k (u-v) = B b i k u - B b i k v := by
  unfold B second
  rw [h.D_sub j, h.deriv.D_sub j.deriv]
  ring

theorem residual_gap (b) {z y} (h : source.nice z) (j : source.nice y) :
    residual b z - residual b y = secant b z y (z-y) := by
  have aux i : (z.1 i + y.1 i)*(z.1 i - y.1 i) = z.1 i * z.1 i - y.1 i * y.1 i := by ring
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [residual, secant, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, aux]
  · rw [wall_sub]
    unfold A W
    rw [B_sub _ _ _ (h.1 i) (j.1 i)]
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, C_apply]
    ring
  · rw [tot_sub]
    abel

variable {p : ℝ}

theorem P_tint : Tint σ.fixed w 0 (fun b _ => P b) :=
  (Pass.scalar two_price.price.neg).exponent

theorem cent_tint (i) : Tint σ.fixed w 0 (fun b _ => cent b i) :=
  ((Duet.static half_price).mul (.static (α_price i).price)).wrap.mul
    (Pass.scalar two_price.price.neg).subtractExp

theorem Duet.bareOp (i) {k} (hk : 1 ≤ k) {u} (h : Duet cloth σ w p u) :
    Duet cloth σ w p (fun b a => B b i k (u b a)) := by
  have e : Duet cloth σ w p (fun b a => second b (u b a)) :=
    (h.deriv.deriv.sub (((Duet.static two_price.price).mul ht_duet).wrap.paint h.deriv)).add
      ((ht_duet.mul ht_duet).wrap.paint h)
  exact (((coef_duet i hk).wrap.mul P_tint).paint e).neg.add ((cent_tint i).paint h)

variable {z y : Bool → K → Source}

theorem Duet.wellTint (h : Duet source σ.fixed w 0 z) (i) :
    Tint σ.fixed w 0 (fun b a => W (z b a) i) :=
  let g := h.fst.slot i.rev
  (g.twice.peel.paint g).wallTint

theorem Duet.op (h : Duet source σ.fixed w 0 z)
    (i) {k} (hk : 1 ≤ k) {u} (j : Duet cloth σ w p u) :
    Duet cloth σ w p (fun b a => A b (z b a) i k (u b a)) :=
  (h.snd.snd.wrap.paint (j.bareOp i hk)).add
    (((h.wellTint i).sub (h.snd.fst.slot i).wrap).paint j)

theorem Duet.residuals (h : Duet source σ.fixed w 0 z) :
    Duet target σ.fixed w 0 (fun b a => residual b (z b a)) :=
  .pair (.pi (fun i => h.twice.op i le_rfl (h.fst.slot i)))
    (.pi (fun i =>
      let g := h.fst.slot i
      (g.twice.peel.paint g).total.sub (.static .one)))

theorem Duet.secants (h : Duet source σ.fixed w 0 z) (j : Duet source σ.fixed w 0 y)
    {u} (hu : Duet source σ w p u) :
    Duet target σ w p (fun b a => secant b (z b a) (y b a) (u b a)) :=
  let m := fun i => ((h.fst.slot i).add (j.fst.slot i)).peel.paint (hu.fst.slot i)
  .pair (.pi (fun i =>
    ((h.op i le_rfl (hu.fst.slot i)).add
      (((m i.rev).wallTint.sub (hu.snd.fst.slot i).wrap).stain (j.fst.slot i))).add
      (hu.snd.snd.wrap.stain ((j.fst.slot i).bareOp i le_rfl))))
    (.pi (fun i => (m i).total))

theorem φ_pass (i) : Pass cloth σ.fixed 0 (fun _ => φ i) :=
  .hold (φ_fleet i) (φ_price i)

theorem initial_pass : Pass source σ.fixed 0 (fun _ => initial) :=
  .pair (.pi φ_pass) (.pair (.pi fun _ => .scalar (.real _)) (.scalar .one))

/-! ## Solving -/

@[no_expose] def liftPair := Classical.choose pair_source

theorem liftPair_solves {x} (hx : target.nice x) : pairGoal x (liftPair x) :=
  pair_source.choose_spec.1 _ hx

theorem Pass.liftPairPass {x} (hx : Pass target σ p x) :
    Pass source σ p (fun a => liftPair (x a)) :=
  pair_source.choose_spec.2 hx

theorem liftPair_sub {x y} (hx : target.nice x) (hy : target.nice y) :
    liftPair (x-y) = liftPair x - liftPair y := by
  have g : Gain target source solo 0 (fun _ => liftPair) :=
    fun {_ _ _ _} _ e => e.liftPairPass.lower (by simp)
  simpa [sub_eq_add_neg] using g.line (m := ()) trivial hx hy 1 (-1)

/-- Trial state, as a function of the parameter on the target side. -/
private def trial (b : Bool) (x : Target) := cond b (initial + liftPair x) initial

private theorem Pass.trialDuet {x} (hx : Pass target σ.fixed w x) :
    Duet source σ.fixed w 0 (fun b a => trial b (x a)) := by
  refine ⟨?_, fun hi => ?_⟩
  · rintro (_|_)
    · exact initial_pass
    · exact initial_pass.add (hx.liftPairPass.lower wpos.le)
  · simpa [trial] using hx.liftPairPass.price hi

private def hop (x : Target) : Target := x - residual true (trial true x)

private theorem hop_pass {x} (hx : Pass target σ.fixed w x) :
    Pass target σ.fixed w (fun a => hop (x a)) :=
  hx.sub ((hx.trialDuet.residuals.gap.lower (by simp)).congr (fun a _ => by
    simp only [trial, Bool.cond_false, residual_f, sub_zero]))

def tip : Strip := ⟨Set.univ, False, fun _ _ _ => False, fun _ _ => False⟩
theorem tip_zero : (0:K) ∈ tip.onPts := trivial

private theorem hop_lip {x y} (hx : target.nice x) (px : Price w x)
    (hy : target.nice y) (py : Price w y) (hp : Price p (x-y)) :
    Price (p+w) (hop x - hop y) := by
  have h₁ := (Pass.hold (s := tip) hx px).trialDuet
  have h₂ := (Pass.hold (s := tip) hy py).trialDuet
  have h₃ := (Pass.hold (s := tip) (target.sub hx hy) hp).liftPairPass.duet w
  have e := (h₁.twice.secants h₂.twice h₃).delta tip_zero
  have e₀ : secant false (trial false x) (trial false y) (liftPair (x-y)) = x-y :=
    (secant_f _).trans (liftPair_solves (target.sub hx hy)).1
  rw [e₀] at e
  rw [hop, hop, sub_sub_sub_comm,
    residual_gap _ ((h₁.play true).nice tip_zero) ((h₂.play true).nice tip_zero),
    show trial true x - trial true y = liftPair (x-y) from by
      simp [trial, liftPair_sub hx hy]]
  exact e.sub_symm

private theorem solved :
    ∃ z, source.nice z ∧ Price 0 z ∧ Price w (z-initial) ∧ residual true z = 0 := by
  obtain ⟨h, r⟩ := pointFix_spec (s := tip.fixed) (F := fun _ => hop) wpos
    (fun _ => hop_pass) (fun _ _ _ _ hx px hy py _ => hop_lip hx px hy py)
  have j := h.trialDuet.play true
  refine ⟨_, j.nice tip_zero, j.price tip_zero, ?_, ?_⟩
  · exact (h.trialDuet.delta tip_zero).mono (by simp)
  · simpa [hop] using r _ tip_zero

@[no_expose] def full : Source := solved.choose
def state (b : Bool) : Source := cond b full initial

theorem state_duet : Duet source σ.fixed w 0 (fun b _ => state b) where
  play
    | false => initial_pass
    | true => .hold solved.choose_spec.1 solved.choose_spec.2.1
  delta _ := solved.choose_spec.2.2.1.mono (by simp)

theorem residual_full : residual true full = 0 := solved.choose_spec.2.2.2

/-! ## Names for components and operators at the solved state -/

def β (b : Bool) : K := (state b).2.2
def level (b : Bool) (i : Hand) : K := (state b).2.1 i
def F (b : Bool) (i : Hand) : Profile := (state b).1 i

def L (b : Bool) (i : Hand) (k : ℕ) (u : Profile) := A b (state b) i k u
def M (b : Bool) := C (β b) * P b
def well (b : Bool) (i : Hand) := W (state b) i
def density (b : Bool) (i : Hand) := F b i * F b i

theorem β_duet : Duet coin σ.fixed w 0 (fun b _ => β b) := state_duet.snd.snd

theorem level_duet (i) : Duet coin σ.fixed w 0 (fun b _ => level b i) :=
  state_duet.snd.fst.slot i

theorem F_duet (i) : Duet cloth σ.fixed w 0 (fun b _ => F b i) :=
  state_duet.fst.slot i

theorem Duet.act {u} (h : Duet cloth σ w p u) (i) {k} (hk : 1 ≤ k) :
    Duet cloth σ w p (fun b a => L b i k (u b a)) :=
  state_duet.op i hk h

theorem M_tint : Tint σ.fixed w 0 (fun b _ => M b) := β_duet.wrap.mul P_tint

theorem density_duet (i) : Duet cloth σ.fixed w 0 (fun b _ => density b i) :=
  (F_duet i).peel.paint (F_duet i)

@[simp] theorem β_f : β false = 1 := rfl
@[simp] theorem F_f (i) : F false i = φ i := rfl
@[simp] theorem L_f (i k u) : L false i k u = bend i k u := A_f ..

theorem L_eq (b i k u) :
    L b i k u = C (β b) * B b i k u + (well b i - C (level b i)) * u := rfl

theorem state_eq (b i) : L b i 1 (F b i) = 0 := by
  cases b
  · rw [L_f, F_f, bend_φ]
  · exact congrFun (congrArg Prod.fst residual_full) i

theorem mass (b i) : tot (density b i) = 1 := by
  cases b
  · exact φ_mass i
  · exact sub_eq_zero.mp (congrFun (congrArg Prod.snd residual_full) i)

theorem F_fleet (b i) : Fleet (F b i) :=
  ((F_duet (σ := tip) i).play b).rapid tip_zero

theorem F_price (b i) : Price 0 (F b i) :=
  ((F_duet (σ := tip) i).play b).price tip_zero

theorem density_fleet (b i) : Fleet (density b i) := (F_fleet _ _).mul (F_fleet _ _)

theorem β_close : Price w (β true - 1) :=
  ((β_duet (σ := tip)).delta tip_zero).mono (by simp)

theorem β_sh : Shadows (β true) 1 := by
  simpa using (β_close.high wpos).shadows.add Shadows.one

theorem β_price : ExactPrice 0 (β true) := β_sh.exactPrice one_ne_zero
theorem β_pos : 0 < β true := β_sh.pos zero_lt_one

theorem L_gain (b i) {k} (hk : 1 ≤ k) : Gain cloth cloth solo 0 (fun _ => L b i k) := by
  intro s m p f _ h
  exact (((h.duet w).act i hk).play b).lower (by simp)

theorem L_fleet (b i) {k} (hk : 1 ≤ k) {u} (h : Fleet u) : Fleet (L b i k u) := by
  obtain ⟨_, hp⟩ := h.finite
  exact ((L_gain b i hk).point (m := ()) trivial h hp).1

theorem L_add (b i) {k} (hk : 1 ≤ k) {u v} (h : Fleet u) (j : Fleet v) :
    L b i k (u+v) = L b i k u + L b i k v := by
  simpa using (L_gain b i hk).line (m := ()) trivial h j 1 1

theorem L_sub (b i) {k} (hk : 1 ≤ k) {u v} (h : Fleet u) (j : Fleet v) :
    L b i k (u-v) = L b i k u - L b i k v := by
  simpa [sub_eq_add_neg] using (L_gain b i hk).line (m := ()) trivial h j 1 (-1)

theorem L_scale (b i) {k} (hk : 1 ≤ k) {u} (h : Fleet u) (a) :
    L b i k (C a * u) = C a * L b i k u := by
  rw [Cmul, Cmul]
  simpa using (L_gain b i hk).line (m := ()) trivial h h a 0

/-! ## Two commutators used in the inversion -/

theorem D_weight {u} (h : Fleet u) : D (X*u) = u + X*D u := by
  funext x
  have g := (show HasDifZ X x 1 1 from .id).mul (h.has x)
  rw [one_mul] at g
  exact D_eq_of_has g

theorem D_add {u v} (h : Fleet u) (j : Fleet v) : D (u+v) = D u + D v :=
  funext fun x => D_eq_of_has ((h.has x).add (j.has x))

theorem L_weight (b i k) {u} (h : Fleet u) :
    L b i k (X * u) = X * L b i k u -
      C (2*coef b i k) * M b * (D u - C (ht b) * u) := by
  rw [L_eq, L_eq]
  unfold B second M
  rw [D_weight h, D_add h h.deriv.weight, D_weight h.deriv]
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, C_apply]
  karith

/-- Short notation for slopes. -/
def Slope (x : K) (f : Profile) (y : K) := HasDifZ f x 1 y

namespace Slope
variable {x y z : K} {f g : Profile}

theorem const (c) : Slope x (C c) 0 := HasDifZ.const _

theorem mul (h : Slope x f y) (j : Slope x g z) : Slope x (f*g) (y*g x + f x*z) :=
  HasDifZ.mul h j

theorem scale (h : Slope x f y) (c) : Slope x (C c * f) (c*y) := HasDifZ.const_smul h c

theorem add (h : Slope x f y) (j : Slope x g z) : Slope x (f+g) (y+z) :=
  HasDifZ.add h j

theorem sub (h : Slope x f y) (j : Slope x g z) : Slope x (f-g) (y-z) :=
  HasDifZ.sub h j

theorem neg (h : Slope x f y) : Slope x (-f) (-y) := HasDifZ.neg h

theorem value (h : Slope x f y) (e : y = z) : Slope x f z := e ▸ h

theorem eq (h : Slope x f y) : D f x = y := D_eq_of_has h
end Slope

theorem Fleet.slope {u} (h : Fleet u) (x) : Slope x u (D u x) := h.has x

@[simp] theorem ht_t : ht true = t := rfl

theorem fan_slope {r x} (hx : ExpOK (t*r*x)) :
    Slope x (fan true r) (fan true r x * (t*r)) := by
  rw [funext (fan_true r)]
  have h : Slope x (C (t*r)*X) (t*r*1) :=
    (show Slope x X 1 from HasDifZ.id).scale _
  rw [mul_one] at h
  exact HasDifZ.exp h hx

theorem cent_id (i x) : cent true i x = α i / (2*t) * (P true x - 1) := by
  rw [cent, P, fan_true]
  simp [drop1]
  ring

theorem cent_slope (i) {x} (hx : ExpOK (t*(-2)*x)) :
    Slope x (cent true i) (-α i * P true x) := by
  have h : Slope x (P true) (P true x * (t*(-2))) := fan_slope hx
  rw [funext (cent_id i)]
  exact (((h.sub (.const 1)).scale (α i / (2*t)))).value (by field_simp [tn]; ring)

theorem second_slope (b) {u} (h : Fleet u) (x) :
    Slope x (second b u) (second b (D u) x) :=
  ((h.deriv.deriv.slope x).sub ((h.deriv.slope x).scale (2 * ht b))).add
    ((h.slope x).scale (ht b * ht b))

theorem B_slope (i k) {u} (h : Fleet u) {x} (hx : Price 0 x) :
    Slope x (B true i k u)
      (B true i k (D u) x - 2*t*B true i k u x - α i * u x) := by
  have ok := (tiny two_price.price.neg hx).expOK
  have g : Slope x (P true) (P true x * (t*(-2))) := fan_slope ok
  refine ((((g.scale (coef true i k)).mul (second_slope true h x)).neg).add
    ((cent_slope i ok).mul (h.slope x))).value ?_
  have e : 2*t*cent true i x = α i * (P true x - 1) := by rw [cent_id]; field_simp [tn]
  simp only [B, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, C_apply]
  linear_combination u x * e

theorem well_slope (b i x) :
    Slope x (well b i) (past (density b i.rev) x) :=
  (density_fleet _ _).wall_has x

theorem L_DF (i) :
    L true i 1 (D (F true i)) =
    C (2*t*β true) * B true i 1 (F true i) +
    (C (β true * α i) - past (density true i.rev)) * F true i := by
  have h := F_fleet true i
  funext x
  by_cases hx : Price 0 x
  · have e :
        Slope x (L true i 1 (F true i)) _ :=
      ((B_slope i 1 h hx).scale (β true)).add
        (((well_slope true i x).sub (.const (level true i))).mul (h.slope x))
    rw [state_eq] at e
    have g := e.eq
    rw [show D 0 x = 0 from (Slope.const 0).eq] at g
    rw [L_eq]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, C_apply] at g ⊢
    karith [g]
  · have bare : Fleet (B true i 1 (F true i)) :=
      (((F_duet (σ := tip) i).bareOp i le_rfl).play true).rapid tip_zero
    simp [(L_fleet true i le_rfl h.deriv).far hx, bare.far hx, h.far hx]

theorem density_D (b i) :
    D (density b i) = C 2 * (F b i * D (F b i)) := by
  funext x
  have h := (F_fleet b i).slope x
  rw [density, (h.mul h).eq]
  simp; karith

end

/-!
# The scalar and radial inverses
-/

open ZoomCalc

/-! ## Perturbation helper -/

section

variable [Zoom] {X Y H : Type}
  [AddCommGroup X] [Prices X] [Module K X]
  [AddCommGroup Y] [Prices Y] [Module K Y]
  {R : Screen X} {S : Screen Y} {B : Channel H}

structure Steady (R : Screen X) (S : Screen Y) (B : Channel H)
    (op : H → X → Y) (r : H → Y → X) : Prop where
  solves {m} : B.ok m → ∀ y, S.nice y → op m (r m y) = y
  pass {σ : Strip} {m p f} : B.test σ.fixed m → Pass S σ p f → Pass R σ p (fun a => r (m a) (f a))

def adjust (op : H → X → Y) (r : H → Y → X) (m : H) (y : Y) : X :=
  r m (neumann (fun z => z - op m (r m z)) y)

theorem Steady.adjusted [PriceGroup Y] [PriceSMul K Y] [PriceComplete Y]
    {op : Bool → H → X → Y} {r} (h : Steady R S B (op false) r)
    {d} (hd : 0 < d)
    (g : ∀ {σ : Strip} {m p f}, B.test σ.fixed m → Pass R σ p f →
      Duet S σ d p (fun b a => op b (m a) (f a))) :
    Steady R S B (op true) (adjust (op true) r) := by
  have step : Gain S S B d (fun m z => z - op true m (r m z)) := by
    intro σ m p f hm hf
    refine (g hm (h.pass hm hf)).gap.neg.congr (fun a ha => ?_)
    rw [neg_sub, h.solves (B.allows hm _ ha) _ (hf.nice ha)]
  refine ⟨fun hm y hy => ?_, fun hm hf => h.pass hm (neumann_spec hd step hm hf).1⟩
  obtain ⟨_, py⟩ := S.finite hy
  let σ : Strip := ⟨Set.univ, False, fun _ _ _ => False, fun _ _ => False⟩
  have e := (neumann_spec hd step (m := fun _ => _) (B.holds σ.fixed hm) (.hold hy py)).2
    0 (Set.mem_univ _)
  rw [← add_sub_assoc, add_sub_right_comm, add_eq_right, sub_eq_zero] at e
  exact e.symm

theorem Steady.nice {op r} (h : Steady R S B op r) {m} (hm : B.ok m) {y} (hy : S.nice y) :
    R.nice (r m y) := by
  obtain ⟨_, py⟩ := S.finite hy
  let σ : Strip := ⟨Set.univ, False, fun _ _ _ => False, fun _ _ => False⟩
  exact (h.pass (B.holds σ.fixed hm) (.hold hy py)).nice (x := 0) (Set.mem_univ _)

end

attribute [local instance] Radii.seedSpec

variable [Request] [Design] [Block] [Ridge] [Radii.Seed]
variable [TransferTheory] [RenderIntegrationTheory]
  [ArcTheory] [GenericTheory] [IntegrationTheory] [FilterTheory] [ElemTheory]

-- We use these theories as a package throughout the solver.

set_option linter.unusedSectionVars false

variable {σ : Strip} {p : ℝ}

/-! ## Radial pair (zero angular mode)

This section works on real amplitude variations. The imaginary
equation is scalar. -/

def augmented (b : Bool) := secant b (state b) (state b)

@[no_expose] def axialPlus : Target → Source :=
  adjust (fun (_ : Unit) => augmented true) (fun _ => liftPair) ()

theorem augmented_duet {f} (h : Pass source σ p f) :
    Duet target σ w p (fun b a => augmented b (f a)) :=
  state_duet.secants state_duet (h.duet _)

theorem axialPlus_steady :
    Steady source target solo (fun _ => augmented true) (fun _ => axialPlus) := by
  have h : Steady source target solo (fun _ => augmented false) (fun _ => liftPair) :=
    ⟨fun _ y hy => (secant_f _).trans (liftPair_solves hy).1,
      fun _ e => e.liftPairPass⟩
  exact h.adjusted (op := fun b _ => augmented b) wpos (fun _ => augmented_duet)

/-- The translation column lies in the kernel if we also include
a variation of the prefactor. -/
def translate : Source :=
  (fun i => D (F true i), fun i => β true * α i - 1, -(2*t*β true))

theorem translate_pass : Pass source σ.fixed 0 (fun _ => translate) := by
  refine .pair (.pi (fun i => ((F_duet i).play true).deriv))
    (.pair (.pi fun i => .scalar ?_) (.scalar ?_))
  · apply Price.sub _ .one
    simpa using β_price.price.mul (α_price i).price
  · exact ((two_price.price.mul tprice.price).mul β_price.price).neg.mono (by karith [wpos])

theorem augmented_translate : augmented true translate = 0 := by
  have g i : ((state true).1 i + (state true).1 i) * D (F true i) = D (density true i) := by
    rw [add_mul, density_D, Cmul, two_smul]
    rfl
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [augmented, secant, translate, g]
  · change L true i _ _ + _ * F true i + _ * B _ _ _ (F true i) = 0
    rw [L_DF, (density_fleet _ _).wall_D, future, mass]
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply, C_apply, Pi.zero_apply]
    karith
  · exact (density_fleet _ _).tot_D

def repaired (y : Target) : Source :=
  let u := axialPlus y
  u + ((2*t*β true)⁻¹ * u.2.2) • translate

theorem repaired_pass {f} (h : Pass target σ p f) :
    Pass source σ (p-w) (fun a => repaired (f a)) := by
  have hp := axialPlus_steady.pass (m := fun _ => ()) trivial h
  have v : Price (-w) (2*t*β true)⁻¹ := by
    simpa using ((two_price.low.mul tprice.low).mul β_price.low).inv
  have c := (Pass.scalar v).mul hp.snd.snd
  have e := translate_pass (σ := σ)
  apply (hp.lower (by karith [wpos])).add
  apply Pass.pair
  · exact .pi fun i => (c.wrap.stain (e.fst.slot i)).lower (by karith)
  · apply Pass.pair
    · apply Pass.pi
      intro i
      exact ((((e.snd.fst.slot i).mul c).lower (by karith))).congr (fun _ _ => mul_comm ..)
    · exact ((e.snd.snd.mul c).lower (by karith)).congr (fun _ _ => mul_comm ..)

theorem repaired_solves {y} (hy : target.nice y) :
    augmented true (repaired y) = y ∧ (repaired y).2.2 = 0 := by
  constructor
  · have g : Gain source target solo 0 (fun _ => augmented true) := by
      intro σ m p f _ h
      exact ((augmented_duet h).play true).lower (by simp)
    have e := g.line (m := ()) trivial
      (axialPlus_steady.nice (m := ()) trivial hy)
      ((translate_pass (σ := tip)).nice tip_zero) 1 ((2*t*β true)⁻¹ * (axialPlus y).2.2)
    rw [one_smul, one_smul, augmented_translate, smul_zero, add_zero] at e
    exact e.trans (axialPlus_steady.solves (m := ()) trivial y hy)
  · have : β true ≠ 0 := β_pos.ne'
    simp [repaired, translate]
    field_simp [tn]
    ring

def axis (y : Target) : Target := ((repaired y).1, (repaired y).2.1)

theorem axis_pass {f} (h : Pass target σ p f) :
    Pass target σ (p-w) (fun a => axis (f a)) :=
  (repaired_pass h).fst.pair (repaired_pass h).snd.fst

theorem axis_solves {y} (hy : target.nice y) (i) :
    let u := axis y
    L true i 1 (u.1 i) +
      (wall (C 2 * (F true i.rev * u.1 i.rev)) - C (u.2 i)) * F true i = y.1 i ∧
    tot (C 2 * (F true i * u.1 i)) = y.2 i := by
  obtain ⟨e, g⟩ := repaired_solves hy
  simp only [augmented, secant, g, Cmul, zero_smul, add_zero, add_mul] at e
  simp only [Cmul, two_smul]
  exact ⟨congrFun (congrArg Prod.fst e) i, congrFun (congrArg Prod.snd e) i⟩

/-! ## Offset in the meridional frequency -/

def v : ℝ := 3 * τVal
theorem vpos : 0 < v := by unfold v; karith [tau_pos]
theorem vtag : ℓVal = -v := by unfold v; karith [ltag]
theorem vw : v - w = τVal := by unfold v w; karith

def step (i : Hand) (k : ℕ) (m : K) : K := ((k:K) * Round.wind i)⁻¹ * m
def oddPart (i : Hand) (k : ℕ) (m : K) : K := α i * step i k m
def evenPart (i : Hand) (k : ℕ) (m : K) : K :=
  (2⁻¹ * step i k m) * oddPart i k m
def shift (i : Hand) (k : ℕ) (m : K) : K := oddPart i k m + evenPart i k m

@[simp] theorem shift_zero (i k) : shift i k 0 = 0 := by simp [shift, oddPart, evenPart, step]

theorem wind_price (i) : ExactPrice (-v) (Round.wind i) := vtag ▸ Round.wind_exact _

theorem step_base (i) {k : ℕ} (hk : 1 ≤ k) :
    ExactPrice v ((k:K) * Round.wind i)⁻¹ := by
  simpa using ((k_price hk).mul (wind_price i)).inv

variable {freq : K → K}

theorem Pass.offset (h : Pass coin σ.fixed 0 freq) (i) {k} (hk : 1 ≤ k) :
    Pass coin σ.fixed v (fun a => step i k (freq a)) :=
  ((Pass.scalar (step_base i hk).price).mul h).lower (by simp)

theorem Pass.pitch (h : Pass coin σ.fixed 0 freq) (i) {k} (hk : 1 ≤ k) :
    Pass coin σ.fixed v (fun a => oddPart i k (freq a)) :=
  ((Pass.scalar (α_price i).price).mul (h.offset i hk)).lower (by simp)

theorem Pass.evenPitch (h : Pass coin σ.fixed 0 freq) (i) {k} (hk : 1 ≤ k) :
    Pass coin σ.fixed (v+v) (fun a => evenPart i k (freq a)) :=
  (((Pass.scalar half_price).mul (h.twice.offset i hk)).mul (h.pitch i hk)).lower (by simp)

theorem Pass.shifted (h : Pass coin σ.fixed 0 freq) (i) {k} (hk : 1 ≤ k) :
    Pass coin σ.fixed v (fun a => shift i k (freq a)) :=
  (h.pitch i hk).add ((h.evenPitch i hk).lower (by karith [vpos]))

theorem odd_low (i) {k m} (hk : 1 ≤ k) (hm : Low 0 m) :
    Low v (oddPart i k m) := by
  simpa [oddPart, step] using (α_price i).low.mul ((step_base i hk).low.mul hm)

theorem shift_low (i) {k m} (hk : 1 ≤ k) (hm : ExactPrice 0 m) :
    Low v (shift i k m) :=
  (odd_low i hk hm.low).add
    ((((Pass.scalar (s := tip) hm.price).evenPitch i hk).price tip_zero).high (by karith [vpos]))

/-- Modes in the subpower band. -/
def belt (motive : K → Prop := fun _ => True) : Channel K where
  ok m := Price 0 m ∧ motive m
  test σ f := Pass coin σ 0 f ∧ ∀ a ∈ σ.onPts, motive (f a)
  allows h a ha := ⟨h.1.price ha, h.2 a ha⟩
  holds _ _ h := ⟨.scalar h.1, fun _ _ => h.2⟩

theorem Pass.begin {d : ℝ} (hd : 0 ≤ d) (h : Pass coin σ d freq) :
    Duet coin σ d 0 (fun b a => cond b (freq a) 0) where
  play
    | false => .zero
    | true => h.lower hd
  delta hi := by simpa using h.price hi

/-! ## Scalar inversion -/

@[no_expose] def groundSolve (i : Hand) (k : ℕ) (hk : 1 ≤ k) : Profile → Profile :=
  (scalar_source i k hk).choose

theorem ground_solves (i k hk) {u} (hu : Fleet u) :
    scalarGoal i k u (groundSolve i k hk u) :=
  (scalar_source i k hk).choose_spec.1 _ hu

theorem Pass.ground {u} (hu : Pass cloth σ p u) (i k hk) :
    Pass cloth σ p (fun a => groundSolve i k hk (u a)) :=
  (scalar_source i k hk).choose_spec.2 hu

theorem M_f : M false = 1 := by
  funext x
  simp [M, P, fan, ht]

namespace Scalar

/-- Border column at k=1. Use the metric factor off resonance. -/
def col (b resonant : Bool) (i : Hand) (k : ℕ) : Profile :=
  if k = 1 then cond resonant (F b i) (M b * F b i) else 0

def small (b : Bool) (i : Hand) (k : ℕ) (m : K) :=
  cond b (t⁻¹ * shift i k m) 0

def op (resonant : Bool) (i : Hand) (k : ℕ) (b : Bool) (m : K)
    (z : Profile × K) : Profile :=
  L b i k z.1 + C (small b i k m) * (M b * z.1) + C z.2 * col b resonant i k

def lift (i : Hand) (k : ℕ) (hk : 1 ≤ k) (_ : K) (u : Profile) :=
  (groundSolve i k hk u, tot (φ i * u))

@[no_expose] def solve (r : Bool) (i : Hand) (k : ℕ) (hk : 1 ≤ k) :=
  adjust (op r i k true) (lift i k hk)

theorem col_duet (r i k) : Duet cloth σ.fixed w 0 (fun b _ => col b r i k) := by
  by_cases h : k = 1
  · simp only [col, ite_eq_left h]
    cases r
    · exact M_tint.paint (F_duet i)
    · exact F_duet i
  · simp only [col, ite_eq_right h]
    exact .zero

theorem steady₀ (r i k hk) :
    Steady (cloth.prod coin) cloth belt (op r i k false) (lift i k hk) where
  solves _ y hy := by
    simp only [op, lift, L_f, small, Bool.cond_false, Cmul, zero_smul, add_zero]
    rw [show bend i k _ = _ from ground_solves i k hk hy]
    simp [col, F_f, M_f, Cmul]
  pass _ h :=
    (h.ground i k hk).pair (((φ_pass i).peel.paint h).total.lower (by simp))

theorem steady (r i k hk) :
    Steady (cloth.prod coin) cloth belt (op r i k true) (solve r i k hk) := by
  apply (steady₀ r i k hk).adjusted tau_pos
  intro σ m p f hm hf
  have s : Duet coin σ.fixed τVal 0 (fun b a => small b i k (m a)) :=
    Pass.begin tau_pos.le (((Pass.scalar tprice.low.inv).mul (hm.1.shifted i hk)).lower
      (by karith [vw]))
  have h := hf.fst.duet w
  exact (((h.act i hk).widen tau_w).add (s.wrap.paint ((M_tint.paint h).widen tau_w))).add
    (((hf.snd.duet w).wrap.stain (col_duet r i k)).widen tau_w)
end Scalar

/-- Physical scalar operator on a frequency offset. -/
def spin (i : Hand) (k : ℕ) (m : K) (u : Profile) :=
  C t * L true i k u + C (shift i k m) * (M true * u)

/-- Dispatch zero-frequency and sideband separately. -/
def side (r : Bool) (m : K) := cond r (m = 0) (Low 0 m)

/-- Scalar solver. -/
def unspin (r : Bool) (i : Hand) (k : ℕ) (hk : 1 ≤ k) (m : K) (u : Profile) : Profile :=
  let z := Scalar.solve r i k hk m u
  C t⁻¹ * z.1 +
    cond r 0 (if k = 1 then C ((shift i k m)⁻¹ * z.2) * F true i else 0)

theorem unspin_gain (r i k hk) :
    Gain cloth cloth (belt (side r)) (-v) (unspin r i k hk) := by
  intro σ m p f hm hf
  have h := (Scalar.steady r i k hk).pass (m := m) ⟨hm.1, fun _ _ => trivial⟩ hf
  apply (((Pass.scalar tprice.low.inv).wrap.paint h.fst).lower (by karith [vw, tau_pos])).add
  cases r
  · have d := (hm.1.shifted i hk).inv (fun a ha => shift_low i hk ⟨hm.1.price ha, hm.2 a ha⟩)
    by_cases e : k = 1
    · simp only [ite_eq_left e]
      exact ((d.mul h.snd).wrap.stain ((F_duet i).play true)).lower (by karith)
    · simp only [ite_eq_right e]
      exact .zero
  · exact .zero

theorem Fleet.scaled {u} (h : Fleet u) (a) : Fleet (C a * u) := h.scale a

theorem spin_add (i) {k} (hk : 1 ≤ k) (m) {u y} (hu : Fleet u) (hy : Fleet y) :
    spin i k m (u+y) = spin i k m u + spin i k m y := by
  unfold spin
  rw [L_add _ _ hk hu hy]
  ring

private theorem core_spin (r i k) (hk : 1 ≤ k) (m) (z : Profile × K) (h : Fleet z.1) :
    spin i k m (C t⁻¹ * z.1) =
      Scalar.op r i k true m z - C z.2 * Scalar.col true r i k := by
  rw [spin, L_scale _ _ hk h, Scalar.op, add_sub_cancel_right]
  funext x
  simp only [Pi.add_apply, Pi.mul_apply, C_apply, Scalar.small, Bool.cond_true]
  rw [mul_inv_cancel_left₀ tn]
  karith

theorem unspin_solves (r i k hk) {m} (hm : (belt (side r)).ok m) {u} (hu : Fleet u) :
    ∃ c, spin i k m (unspin r i k hk m u) =
      u + (if r ∧ k = 1 then C c * F true i else 0) := by
  set z := Scalar.solve r i k hk m u
  have pm : (belt).ok m := ⟨hm.1, trivial⟩
  have hz : Fleet z.1 := ((Scalar.steady r i k hk).nice pm hu).1
  have e := core_spin r i k hk m z hz
  rw [(Scalar.steady r i k hk).solves pm _ hu] at e
  refine ⟨-z.2, ?_⟩
  change spin i k m (C t⁻¹ * z.1 + cond r _ (if k = 1 then C (_ * z.2) * _ else 0)) = _
  by_cases g : k = 1
  swap
  · simpa [g, Scalar.col] using e
  subst k
  cases r
  · simp
    rw [spin_add i hk m (hz.scaled _) ((F_fleet _ _).scaled _), e,
        spin, L_scale true i hk (F_fleet _ _), state_eq]
    have ns := (shift_low i hk ⟨hm.1, hm.2⟩).ne_zero
    funext x
    simp [Scalar.col]
    field_simp
    karith
  · rw [Bool.cond_true, add_zero, e]
    simp [Scalar.col, Cmul, sub_eq_add_neg]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle
