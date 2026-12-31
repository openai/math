module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderMeasure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWindow

/-!
# Pocketing the residual

The glider solve may send its residual density into an angular
aperture, leaving the reading unchanged (ADS demit). We localize
the observation form in the pen coordinates. The ground meter
estimate ensures the normalization is well-defined, with controlled
loss; and in the relevant core the angular shift of charts stays
well within the aperture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay ZoomCalc.ZMove
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J Set

namespace Glider

/-- Two-sided cutoff. -/
def veil (x : K) := K.smoothTransition (1 - x) * K.smoothTransition (1 + x)

/-- Bump at zero, period one. -/
def wick (r : ℝ) (x : K) :=
  let z := KC.wave x - 1
  veil (mon (-r) * z.re) * veil (mon (-r) * z.im)

/-- Insert in angle, centered and normalized to mean one. -/
def insert (r : ℝ) (a s : K) :=
  wick r ((s-a)/(2*K.pi)) / integralZ unitZ (wick r)

omit [Request] [Design] [Forecast]

lemma veil_one {x : K} (g : High 0 x) : veil x = 1 := by
  have t (y) (p : High 0 y) : K.smoothTransition (1-y) = 1 :=
    K.smoothTransition.one_of_small (by simpa)
  rw [veil, t x g, ← sub_neg_eq_add, t _ g.neg, one_mul]

lemma veil_price {x : K} {r} (g : veil (mon (-r) * x) ≠ 0) : Price r x := by
  have q {x} (t : veil x ≠ 0) : Price 0 x := by
    unfold veil at t
    apply Price.of_mon
    rw [mon_zero]
    by_contra! n

    apply t
    rcases lt_abs.mp n with a|a
    · rw [K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr a.le), zero_mul]
    · rw [K.smoothTransition.zero_of_nonpos (show 1+x ≤ 0 by linarith), mul_zero]
  simpa using (Planted.scale_iff (.mon (-r)) 0 x).mp (q g)

variable {r : ℝ}

lemma wick_one {x} (p : Price (2*r) x) (t : 0 < r) : wick r x = 1 := by
  have z : Price (2*r) (KC.wave x - 1) := by
    simpa using Price.wave_sub (show Price _ (x-0) by simpa using p)
  unfold wick; dsimp only
  rw [veil_one (((Price.mon _).mul z.re).high (by linarith)),
    veil_one (((Price.mon _).mul z.im).high (by linarith)), one_mul]

lemma wick_inside {x} (n : wick r x ≠ 0) : ∃ m, IntK m ∧ Price r (x-m) := by
  unfold wick at n; dsimp only at n
  have z : Price r (KC.wave x - 1) :=
    ⟨veil_price (left_ne_zero_of_mul n), veil_price (right_ne_zero_of_mul n)⟩
  obtain ⟨m, g, e⟩ := IntK.exists_nearest x
  have b := KC.wave_lower e
  rw [KC.wave_sub_int _ g] at b
  exact ⟨m, g, (price_norm_iff.mpr z).of_abs_le (b.trans (le_abs_self _))⟩

lemma wick_deck {m} (g : IntK m) (x) : wick r (x+m) = wick r x := by
  unfold wick
  rw [KC.wave_add_int _ g]

lemma wick_nonneg (x) : 0 ≤ wick r x :=
  let v y : 0 ≤ veil y := mul_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _)
  mul_nonneg (v _) (v _)

lemma wick_price (x) : Price 0 (wick r x) :=
  let m {x y : K} (a : Price 0 x) (b : Price 0 y) : Price 0 (x*y) :=
    (a.mul b).mono (add_zero _).ge
  let v y : Price 0 (veil y) := m (.smoothTransition _) (.smoothTransition _)
  m (v _) (v _)

lemma lift_wick : Lifts (wick r) := by unfold wick veil; zmove

lemma wick_arc [ElemTheory] (p : 0 ≤ r) {x : K → K} (a : Arc x)
    (q : ∀ t ∈ delta, Price r (x t - x 0)) : Arc fun t => wick r (x t) := by
  have c {y : K → K} (g : Arc y) (d : ∀ t ∈ delta, Price r (y t - y 0)) :
      Arc fun t => veil (mon (-r) * y t) := by
    have v := (Arc.const (mon (-r))).mul g
    refine (((Arc.const 1).sub v).smoothTransition (fun t m => ?_)).mul
      (((Arc.const 1).add v).smoothTransition (fun t m => ?_))
    · rw [sub_sub_sub_cancel_left, ← mul_sub]
      simpa using (Price.mon (-r)).mul (d t m).sub_symm
    · simpa [mul_sub] using (Price.mon (-r)).mul (d t m)
  have z := (a.wave (fun t m => (q t m).mono p)).sub (.const 1)
  have d t (m : t ∈ delta) : Price r ((KC.wave (x t)-1) - (KC.wave (x 0)-1)) := by
    simpa using (q t m).wave_sub
  exact (c z.re (fun t m => by rw [← KC.sub_re]; exact (d t m).re)).mul
    (c z.im (fun t m => by rw [← KC.sub_im]; exact (d t m).im))

local notation "τ" => 2 * K.pi
lemma turn_price : ExactPrice 0 (τ) := by
  simpa [map_ofNat] using (ExactPrice.real two_ne_zero).mul .pi_const

lemma insert_deck (a) {v} (g : Turn v) (x) : insert r a (x+v) = insert r a x := by
  unfold insert
  rw [add_sub_right_comm, add_div, wick_deck g]

lemma insert_inside {a s} (n : insert r a s ≠ 0) :
    ∃ v, Turn v ∧ Price r (s - (a + v)) := by
  obtain ⟨m,t,g⟩ := wick_inside (r := r) (x := (s-a)/τ) (fun z => n (by rw [insert,z,zero_div]))
  have p := g.mul turn_price.price
  rw [sub_mul, div_mul_cancel₀ _ turn_price.ne_zero, sub_sub, add_zero] at p
  exact ⟨_, by rw [Turn, mul_div_cancel_right₀ _ turn_price.ne_zero]; exact t, p⟩

lemma insert_uniform [ElemTheory] (t : 0 ≤ r) (a) : UniformZ r (insert r a) := by
  constructor
  · unfold insert
    simp only [div_eq_mul_inv]
    exact .mul (.post (.mul (.sub .id (.const a)) (.const _)) lift_wick) (.const _)
  · intro x f g q
    unfold insert
    simp only [div_eq_mul_inv]
    refine (wick_arc t ((g.sub (.const a)).mul (.const _)) (fun y m => ?_)).mul (.const _)
    rw [← sub_mul, sub_sub_sub_cancel_right]
    have p := (mem_disc.mp (q m)).sub (mem_disc.mp (q zero_mem_delta))
    rw [sub_sub_sub_cancel_right] at p
    simpa using p.price.mul turn_price.inv.price

variable [GenericTheory] [IntegrationTheory]

lemma wick_mean (t : 0 < r) :
    mon (2*r) ≤ integralZ unitZ (wick r) := by
  have p := (mon_pos (2*r)).le
  have s : mon (2*r) ≤ 1 :=
    (le_abs_self _).trans (Planted.smaller ((Price.mon _).high (by linarith)) .one zero_lt_one).le
  have a : integralZ (boxZ 0 (mon (2*r))) (wick r) = mon (2*r) := by
    rw [integralZ_congr (g := fun _ => 1) (fun x m => wick_one ?_ t), integralZ_const,
      boxZ_mass_k, sub_zero, smul_eq_mul, mul_one]
    rw [boxZ_set_k, uIcc_of_le p] at m
    exact (Price.mon _).of_le m.1 m.2
  change _ ≤ integralZ (boxZ 0 1) (wick r)
  rw [← boxZ_add_k (b := mon (2*r)) (lift_wick.restrict _), a]
  have : (boxZ (mon (2*r)) 1).Pos := boxZ_pos_of_le (fun _ => s)
  exact le_add_of_nonneg_right
    (integralZ_nonneg (lift_wick.integrableZ _) (fun _ _ => wick_nonneg _))

lemma insert_nonneg (t : 0 < r) (a s) : 0 ≤ insert r a s :=
  div_nonneg (wick_nonneg _) ((mon_pos _).le.trans (wick_mean t))

lemma insert_price (t : 0 < r) (a) : Price (-(2*r)) (insert r a) := by
  have l := (ExactPrice.mon _).low.of_abs_le
    ((abs_of_pos (mon_pos _)).le.trans ((wick_mean t).trans (le_abs_self _)))
  refine price_pi_iff.mpr (fun s => ?_)
  rw [insert, div_eq_mul_inv]
  exact ((wick_price _).mul l.inv).mono (zero_add _).ge

lemma insert_mean (t : 0 < r) (a) : (∫ᶻ x, insert r a (τ*x) ∂unitZ) = 1 := by
  have e (x) : (τ*x - a)/τ = x + (-a)/τ := by
    rw [sub_div, mul_div_cancel_left₀ _ turn_price.ne_zero, neg_div, sub_eq_add_neg]
  simp only [insert, e]
  simp only [div_eq_mul_inv, integralZ_mul_const]
  rw [unitZ_translate _ (fun x _ m => wick_deck (m ()) x) lift_wick,
    mul_inv_cancel₀ ((mon_pos _).trans_le (wick_mean t)).ne']

end Glider

def Chance.seal (c : Chance) := Glider.insert c.dfee (c.b.center 0)

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

include h

omit h in
lemma charge_pos : 0 < γ := by xpay budget []

local notation "ε" => geo k.c.y

lemma seal_location {u} (p : Price 0 (k.across i (u 2)))
    (n : k.c.seal (k.see i u 3) ≠ 0) : k.c.d.Ap k.c.b 510 (u 3) := by
  obtain ⟨v, t, g⟩ := insert_inside n
  have q := h.see_angle i (h.zone_of i (p.mono (by xpay budget []))) p
  have y := (((q.mono (by xpay budget [])).add g).mul h.regular.a.val)
  rw [sub_add_sub_cancel, sub_mul, div_mul_cancel₀ _ h.ann.ne_zero,
    mul_comm _ k.c.b.a] at y
  have d : k.c.d.Δ = mon γ := by
    change mon (k.c.f * (1 / _)) = _
    rw [mul_one_div]
  refine .inr ⟨0, v, t, fun r _ => ?_⟩
  rw [Dial.edge, d]
  rw [← sub_le_iff_le_add, le_sub_iff_add_le, le_div_iff₀ zero_lt_two]
  have z := pos_mul h.regular.a h.regular.door
  refine (le_abs_self _).trans (((High.abs_lt ?_ (low_pos z)).trans_eq (abs_of_pos z.pos)).le)
  exact (((y.abs.sub (((Price.real r).mul (Price.mon γ)).mono (by xpay budget []))).add
    (((Price.ofNat 510).mul (Price.mon γ)).mono (by xpay budget []))).mul (Price.ofNat 2)).high
      (by xpay budget [])

end Glider.Planted

namespace Glider
omit [Request] [Design] [Forecast]

/-- Extend the solver linearly (the equations themselves only
promised for legitimate inputs). -/
def linear (G : Rest) (l : Label) (Y : MF) : MF × KC →ₗ[KC] MF × KC :=
  Classical.epsilon (fun f => ∀ b a u s, G.Clean l Y b a u s → f (b,a) = (u,s))

omit [Zoom] in
private lemma interpolate {E F K : Type} [Field K] [AddCommGroup E] [AddCommGroup F]
    [Module K E] [Module K F] {R : E → F → Prop} {g : E → F}
    (eqn : ∀ {x y}, R x y → g x = y)
    (add : ∀ {x y u v}, R x y → R u v → R (x+u) (y+v))
    (smul : ∀ {x y}, R x y → ∀ c : K, R (c • x) (c • y)) :
    ∃ f : E →ₗ[K] F, ∀ x y, R x y → f x = y := by
  by_cases ex : ∃ x y, R x y
  swap
  · exact ⟨0, fun x y h => (ex ⟨x,y,h⟩).elim⟩
  let V : Submodule K E :=
    { carrier := {x | ∃ y, R x y}
      add_mem' := by rintro x u ⟨y,h⟩ ⟨v,e⟩; exact ⟨_, add h e⟩
      smul_mem' := by rintro c x ⟨y,h⟩; exact ⟨_, smul h c⟩
      zero_mem' := by obtain ⟨_,_,h⟩ := ex; exact ⟨0, by simpa using smul h 0⟩ }
  have h (x : V) : R x.val (g x) := by obtain ⟨_,e⟩ := x.property; rwa [eqn e]
  let f : V →ₗ[K] F :=
    { toFun := fun x => g x
      map_add' := fun x y => eqn (add (h x) (h y))
      map_smul' := fun c x => eqn (smul (h x) c) }
  obtain ⟨z, ez⟩ := f.exists_extend
  exact ⟨z, fun x y e =>
    (LinearMap.congr_fun ez ⟨x,_,e⟩).trans (eqn e)⟩

lemma linear_eq [ProfileTheory] {G : Rest} (v : G.Valid) {l : Label} {Y b a u s}
    (h : G.Clean l Y b a u s) : linear G l Y (b,a) = (u,s) := by
  obtain ⟨f,e⟩ := interpolate (E := MF × KC) (F := MF × KC)
    (R := fun x y => G.Clean l Y x.1 x.2 y.1 y.2)
    (g := fun x => G.answer Y x.1 x.2) (fun t => v.field.answer_of_clean t)
    (fun t z => v.field.clean_add t z) (fun t (c : KC) => v.field.clean_smul t c)
  exact Classical.epsilon_spec (p := fun f : MF × KC →ₗ[KC] MF × KC =>
    ∀ b a u s, G.Clean l Y b a u s → f (b,a) = (u,s))
    ⟨f, fun b a u s => e (b,a) (u,s)⟩ b a u s h

lemma first_valid (l) : (firstVoice l).Valid l := by
  refine ⟨?_, IntK.zero, le_rfl, ?_⟩
  · change pinSpin l = _ ∨ pinSpin l = _
    unfold pinSpin; split <;> simp
  · change IntK (l.ell - l.ell)
    rw [sub_self]; exact .zero

end Glider

namespace Kiosk
open Glider
variable (k : Kiosk) (i : k.Stop) (Λ : K) (l : Label)

/-- Candidate ground resonance, even outside broad-band
arithmetic validity. -/
abbrev Ground := Emission.Ground k.c.ω (k.base i) (firstNote l)

def token := (k.base i).dual (firstNote l)

def chord := Emission.column (k.base i) (k.pen i Λ) (firstNote l)

def ohm := (k.pen i Λ).impedance (k.token i l)

variable (keep : Bool)

/-- Observation form, also the density for the residual if not
in rescue mode. -/
def stamp : MF := if keep then k.token i l else 0

def target (rescue : Bool) : MF :=
  if keep && rescue then pocketSource (k.chord i Λ l) (k.token i l) k.c.seal
  else k.stamp i l keep

/-- Initial secular reading. -/
def bell : MF × KC →ₗ[KC] KC :=
  (LinearMap.snd ..).comp (linear (k.pen i Λ) l (k.stamp i l keep))

/-- Demand adjusted to leave the residual at the target. -/
def adjust (rescue : Bool) : MF × KC →ₗ[KC] MF :=
  LinearMap.fst .. + (k.bell i Λ l keep).smulRight
    (k.stamp i l keep - k.target i Λ l keep rescue)

/-- Solve, possibly with rescue. -/
def play (rescue : Bool) : MF × KC →ₗ[KC] MF :=
  (LinearMap.fst ..).comp ((linear (k.pen i Λ) l (k.stamp i l keep)).comp
    ((k.adjust i Λ l keep rescue).prod (LinearMap.snd ..)))

structure Slot (P : ℝ) : Prop where
  tight : Tight k l
  pitch : Price 0 l.b
  proper : Proper k P
  ground : keep = true → k.Ground i l
  pass : (k.pen i Λ).Pass l (k.stamp i l keep) (Band k P l) (20*k.c.ω)

end Kiosk

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

variable [ElemTheory] [ArcTheory] [ModeTheory]
variable {Λ : K} (paid : k.Paid Λ) {l : Label}
include h paid

local notation "Y" => k.token i l
local notation "X" => k.chord i Λ l
local notation "Z" => k.ohm i Λ l
local notation "G" => k.pen i Λ
local notation "r" => k.c.haloRate

lemma glow : Emission.Glow ω (2*r) (k.base i) G :=
  (h.mode i Λ paid).glow (by xpay budget []) (by xpay budget [])

lemma broad : Emission.Broad ω (2*r) (k.base i) G :=
  (h.mode i Λ paid).broad (by xpay budget []) (by xpay budget [])

lemma pass_glow (g : k.Ground i l) : (G).Pass l Y (Band k 0 l) (20*ω) := by
  unfold Band radial
  rw [add_zero]
  exact (h.glow i paid).pass (first_valid _) g

lemma slot_glow (p : Tight k l) (g : k.Ground i l) : k.Slot i Λ l true 0 :=
  ⟨p, g.transverse, .inr rfl, fun _ => g, h.pass_glow i paid g⟩

lemma slot_touched (p : Tight k l) (t : Touched k i l) : k.Slot i Λ l true r := by
  refine ⟨p, t.ground.transverse, .inl rfl, fun _ => t.ground, ?_⟩
  unfold Band radial
  rw [← two_mul]
  exact (h.broad i paid).retained (first_valid _) t.ground
    (fun _ m e a => t.gap m e (a.mono (by xpay budget [])))

lemma slot_untouched (p : Tight k l) (b : Price (ω * 0.38) l.b)
    (t : Untouched k i l) : k.Slot i Λ l false r := by
  have v := b.mono (show 0 ≤ _ by xpay budget [])
  refine ⟨p, v, .inl rfl, by simp, ?_⟩
  unfold Band radial
  rw [← two_mul]
  rcases t with m | ⟨t, d⟩
  · exact (h.broad i paid).vacant p.q v
      (fun j g a => m j g (a.mono (by xpay budget [])))
  exact (h.broad i paid).freed (first_valid _) t.ground
    (fun _ m e a => t.gap m e (a.mono (by xpay budget [])))
    (b.mono (by xpay budget [])) d

variable {i}

section
variable (g : k.Ground i l)
include g

lemma laws : Emission.GroundLaws ω (k.base i) G (firstNote l) :=
  (h.mode i Λ paid).ground g

lemma clean : (G).Clean l Y 0 1 X Z := by
  have c := (h.pass_glow i paid g).solves Window.zero .zero
    (a := 1) (fun n => absurd n (h.laws paid g).pin_ne)
  rwa [show ((G).answer Y 0 1).2 = Z from (h.laws paid g).impedance_sec] at c

lemma chord_glow : Band k 0 l X :=
  (h.pass_glow i paid g).maps Window.zero .zero (fun n => absurd n (h.laws paid g).pin_ne)

lemma listens : listen X Y = 1 := by
  rw [← conj_listen, (h.clean paid g).obs, map_one]

omit h paid g [ArcTheory] [ModeTheory] in
lemma seal_reg : UniformZ γ k.c.seal := insert_uniform charge_pos.le _

lemma padded_band : Band k 0 l (fun x => k.c.seal (x 3) • Y x) := by
  refine (h.pass_glow i paid g).slot.still_smul ?_ ?_ ?_
  · exact ⟨γ, ⟨(LiftsOn.id.apply _).post seal_reg.lifts,
      fun u _ a m => seal_reg.hol (u 3) (a.apply 3) (fun _ t => (mem_disc.mp (m t)).apply _)⟩⟩
  · intro u y z m hm
    exact insert_deck _ (show Turn (2*K.pi*m) by
      rw [Turn, mul_div_cancel_left₀ _ turn_price.ne_zero]; exact hm) _
  · intro x s f a m
    exact seal_reg.hol s a.snd (fun _ t => disc_anti (by xpay budget []) (m t).2)

variable [IntegrationTheory] [GenericTheory] [PlaneTheory]

lemma denom : ExactPrice 0 (pocketDen X Y k.c.seal) := by
  refine exactPrice_pocketDen (h.clean paid g).profile (h.clean paid g).slot
    («r» := (k.base i).clockRate) ?_
    (fun s => ((h.laws paid g).meter s).high (by xpay budget []))
    seal_reg.lifts (insert_nonneg charge_pos _) (insert_mean charge_pos _)
  intro s
  have b := h.bounds i
  rw [Plane.clockRate, one_div]
  exact (b.Φ.mul ((b.ρ_unit s).pow 2)).inv.exactPrice

end

variable {P : ℝ} {keep : Bool} (s : k.Slot i Λ l keep P) (j : Bool)
include s

local notation "U" => k.stamp i l keep
local notation "T" => k.target i Λ l keep
local notation "D" => k.adjust i Λ l keep
local notation "B" => k.bell i Λ l keep
local notation "F" => k.play i Λ l keep

lemma stamp_zero : U = 0 ↔ keep = false := by
  cases keep
  · simp [stamp]
  · exact ⟨fun n => absurd n (h.laws paid (s.ground rfl)).pin_ne, by simp⟩

omit h paid [ElemTheory] [ArcTheory] [ModeTheory] in
lemma target_light : J.Light (T j) := by
  cases keep
  · exact s.pass.slot_light
  cases j
  · exact s.pass.slot_light
  · exact (s.pass.slot_light.smul (fun x => k.c.seal (x 3))).smul
      (fun _ => (pocketDen X Y k.c.seal)⁻¹)

lemma target_glow : Band k 0 l (T j) := by
  cases keep
  · exact Window.zero
  cases j
  · exact (h.pass_glow i paid (s.ground rfl)).slot
  · exact (h.padded_band paid (s.ground rfl)).const_smul _

lemma target_band : Band k P l (T j) :=
  (h.target_glow paid s j).mono
    (add_le_add (rates_bound s.proper).1 (rates_bound s.proper).1) le_rfl

lemma price_stamp : Price 0 U := by
  cases keep
  · exact Price.zero
  · exact (h.laws paid (s.ground rfl)).pin_price

lemma rescue_location {z} (n : k.landing i l true (T true) z ≠ 0) :
    k.c.d.Ap k.c.b 510 z.2 := by
  have g := h.target_glow paid s true
  have p := h.landing_core i true (.inr rfl) s.tight g n
  rw [neg_zero] at p
  let u := section4 z.1 z.2
  have a : Price γ (u 2) :=
    (h.across_near i (p.mono (by xpay budget []))).mono (by xpay budget [])
  change k.landing i l true (T true) (u 2, u 3) ≠ 0 at n
  rw [h.landing_at i true g.flo a, shed] at n
  have ne : T true (k.see i u) ≠ 0 := fun t => n (by rw [t, smul_zero, map_zero])
  cases keep
  · exact (ne rfl).elim
  · exact h.seal_location i (u := u) p (fun t => ne (by
      show pocketSource X Y k.c.seal _ = 0
      simp [pocketSource, t]))

variable {b : MF} {a : KC}

omit h paid s [ElemTheory] [ArcTheory] [ModeTheory] in
lemma adjusted : D j (b,a) = b + B (b,a) • (U - T j) := rfl

lemma adjusted_band (t : Band k P l b) : Band k P l (D j (b,a)) :=
  t.add ((s.pass.slot.sub (h.target_band paid s j)).const_smul _)

omit h paid [ElemTheory] [ArcTheory] [ModeTheory] in
lemma adjusted_sym (t : SymF b) : SymF (D j (b,a)) :=
  t.add ((s.pass.slot_light.sym.sub (target_light s j).sym).const_smul _)

section
variable [IntegrationTheory] [GenericTheory] [PlaneTheory]

lemma price_target : Price (-ω) (T j) := by
  cases keep
  · exact Price.zero
  cases j
  · exact (h.price_stamp paid s).mono (by xpay budget [])
  · exact (price_pocketSource (h.denom paid (s.ground rfl)).low (insert_price charge_pos _)
      (h.price_stamp paid s)).mono (by xpay budget [])

lemma same_reading : listen X (D j (b,a)) = listen X b := by
  have eq : listen X (T j) = listen X U := by
    cases keep
    · rfl
    cases j
    · rfl
    · exact (listen_pocketSource (h.denom paid (s.ground rfl)).ne_zero).trans
        (h.listens paid (s.ground rfl)).symm
  rw [adjusted j, listen_add_right, listen_smul_right, listen_sub_right, eq, sub_self,
    mul_zero, add_zero]

end

section
variable [ProfileTheory]
variable (t : Band k P l b) (m : SymF b) (v : keep = false → a = 0)
include t m v

lemma bell_eq : B (b,a) = ((G).answer U b a).2 :=
  congrArg Prod.snd (linear_eq (h.pen_valid _ paid) (s.pass.solves t m
    (fun e => v ((h.stamp_zero paid s).mp e))))

lemma play_eq : F j (b,a) = ((G).answer U (D j (b,a)) a).1 :=
  congrArg Prod.fst (linear_eq (h.pen_valid _ paid) (s.pass.solves
    (h.adjusted_band paid s j t) (adjusted_sym s j m)
    (fun e => v ((h.stamp_zero paid s).mp e))))

lemma bell_unkept (n : keep = false) : B (b,a) = 0 := by
  rw [h.bell_eq paid s t m v]
  exact (s.pass.solves t m (fun _ => v n)).noSlot ((h.stamp_zero paid s).mpr n)

lemma bell_kept (n : keep = true) :
    B (b,a) = listen X b + Z * a := by
  rw [h.bell_eq paid s t m v]
  have f := s.pass.solves t m (fun e => v ((h.stamp_zero paid s).mp e))
  subst keep
  exact (h.pen_valid _ paid).field.sec_solution f.toSolution
    (h.clean paid (s.ground rfl)).toSolution

lemma price_bell {q} (x : Price q b) (y : Price q a) : Price (q-20*ω) (B (b,a)) := by
  rw [h.bell_eq paid s t m v]
  exact (s.pass.price t m (fun e => v ((h.stamp_zero paid s).mp e)) x y).snd

lemma play_band : Band k P l (F j (b,a)) := by
  rw [h.play_eq paid s j t m v]
  exact s.pass.maps (h.adjusted_band paid s j t) (adjusted_sym s j m)
    (fun e => v ((h.stamp_zero paid s).mp e))

variable [IntegrationTheory] [GenericTheory] [PlaneTheory]

lemma performance : (G).Clean l U (D j (b,a)) a (F j (b,a)) (B (b,a)) := by
  have d := h.adjusted_band (a := a) paid s j t
  have e := adjusted_sym (a := a) s j m
  have q : B (b,a) = B (D j (b,a),a) := by
    cases keep
    · rw [h.bell_unkept paid s t m v rfl, h.bell_unkept paid s d e v rfl]
    · rw [h.bell_kept paid s t m v rfl, h.bell_kept paid s d e v rfl, h.same_reading paid s j]
  rw [q, h.bell_eq paid s d e v, h.play_eq paid s j t m v]
  exact s.pass.solves d e (fun g => v ((h.stamp_zero paid s).mp g))

lemma play_equation :
    keepOff 1 ((G).L (F j (b,a)) + b) = B (b,a) • T j := by
  have f := (h.performance paid s j t m v).eqn
  rw [adjusted, ← add_assoc, keepOff_add,
    ((s.pass.slot_light.sub (target_light s j)).const_smul _).keepOff,
    smul_sub, add_sub_assoc'] at f
  exact add_right_cancel ((sub_eq_iff_eq_add.mp f).trans (add_comm ..))

lemma price_play {q} (x : Price q b) (y : Price q a) : Price (q-41*ω) (F j (b,a)) := by
  have p := (((h.price_stamp paid s).mono (by xpay budget [])).sub (h.price_target paid s j))
  have loss : q-20*ω+ -ω ≤ q := by
    have z : 0 ≤ ω := by xpay budget []
    linarith only [z]
  have d := (x.mono loss).add ((h.price_bell paid s t m v x y).smul p)
  rw [h.play_eq paid s j t m v]

  exact (s.pass.price (h.adjusted_band paid s j t) (adjusted_sym s j m)
    (fun e => v ((h.stamp_zero paid s).mp e)) d (y.mono loss)).fst.mono (by apply le_of_eq; ring)

end

section
omit h paid s [ElemTheory] [ArcTheory] [ModeTheory] [Request] [Design] [Forecast]

lemma source_bar (w y : MF) (χ : K → K) :
    pocketSource (bar w) (bar y) χ = bar (pocketSource w y χ) := by
  have t : (fun u => χ (u 3) • bar y u) = bar (fun u => χ (u 3) • y u) := funext fun u =>
    congrFun (bar_smul_K (χ (u 3)) y).symm u
  rw [pocketSource, pocketSource, pocketDen, pocketDen, t, listen_bar_bar, bar_smul, map_inv₀]

lemma first_opp (n : l.q ≠ 0) : firstNote (-l) = (firstNote l).opp := by
  have t : pinSpin (-l) = -pinSpin l := by
    unfold pinSpin
    rw [show (-l).q = -l.q from rfl]
    rcases n.lt_or_gt with g | g <;> simp [g, g.not_gt]
  unfold firstNote firstVoice
  rw [t]
  rfl

end

omit paid [ElemTheory] [ArcTheory] in
lemma stamp_bar : k.stamp i (-l) keep = bar U := by
  cases keep
  · exact bar_zero.symm
  have g := s.ground rfl
  change (k.base i).dual (firstNote (-l)) = _
  rw [first_opp s.tight.q.ne_zero]
  exact ((ModeTheory.spectral (h.base_valid i)).wave g.charge.ne_zero g.valid).opp_dual

lemma target_star : k.target i Λ (-l) keep j = star (T j) := by
  rw [← conj_eq_star (target_light s j).sym]
  cases keep
  · exact h.stamp_bar s
  cases j
  · exact h.stamp_bar s
  have c : k.chord i Λ (-l) = bar X := by
    rw [chord, first_opp s.tight.q.ne_zero]
    exact (h.laws paid (s.ground rfl)).opp
  show pocketSource (k.chord i Λ (-l)) (k.stamp i (-l) true) _ = _
  rw [c, h.stamp_bar s, source_bar]
  rfl

variable [ProfileTheory]

lemma linear_star (t : Band k P l b) (m : SymF b) (v : keep = false → a = 0) :
    linear G (-l) (k.stamp i (-l) keep) (star b, star a) = star (linear G l U (b,a)) := by
  have c := s.pass.solves t m (fun e => v ((h.stamp_zero paid s).mp e))
  have valid := h.pen_valid i paid
  rw [linear_eq valid c, h.stamp_bar s, ← conj_eq_star m]
  have e := linear_eq valid (valid.field.clean_bar c)
  rw [conj_eq_star c.light.sym] at e
  exact e

lemma bell_star (t : Band k P l b) (m : SymF b) (v : keep = false → a = 0) :
    k.bell i Λ (-l) keep (star b, star a) = star (B (b,a)) :=
  congrArg Prod.snd (h.linear_star paid s t m v)

lemma play_star (t : Band k P l b) (m : SymF b) (v : keep = false → a = 0) :
    k.play i Λ (-l) keep j (star b, star a) = star (F j (b,a)) := by
  have e : k.adjust i Λ (-l) keep j (star b, star a) = star (D j (b,a)) := by
    rw [adjusted, adjusted, h.bell_star paid s t m v, h.target_star paid s j, h.stamp_bar s,
      conj_eq_star s.pass.slot_light.sym, star_add, star_smul, star_sub]
  change (linear G (-l) (k.stamp i (-l) keep)
    (k.adjust i Λ (-l) keep j (star b, star a), star a)).1 = _
  rw [e]
  exact congrArg Prod.fst (h.linear_star paid s
    (h.adjusted_band paid s j t) (adjusted_sym s j m) v)

omit h paid s [ElemTheory] [ArcTheory] [ModeTheory] [ProfileTheory] in
lemma target_false : T false = U := by cases keep <;> rfl

lemma play_initial (t : Band k P l b) (m : SymF b) (v : keep = false → a = 0) :
    F false (b,a) = ((G).answer U b a).1 := by
  rw [h.play_eq paid s false t m v, adjusted, target_false, sub_self, smul_zero, add_zero]

end Glider.Planted

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

/-! ### Passive parameters

Apply the field toolkit's liftability law at the varying backgrounds.
Assume joint liftability of the stamp (so, at retained notes, of the
dual), to be addressed separately.
-/

variable [ElemTheory] [ArcTheory] {Λ : K} (paid : k.Paid Λ)
include h paid

lemma uniform_pen : UniformZ (Emission.geometry ω) (k.pen i Λ).g := by
  have u := (h.pilot i Λ paid).uniform
  have e := dil_reg ((Price.mon (ω*0.5)).mono (by xpay budget [])) univ
  have g : Adapted (Emission.geometry ω) univ (k.field i Λ).g :=
    ⟨u.lifts, fun x _ => u.hol x⟩
  have z := g.comp_shift e (mapsTo_univ ..) (by xpay budget [])
  rw [zero_add] at z
  refine ⟨?_, fun x f a m => ?_⟩
  · have t := ((LiftsOn.const i).pair (.id (U := univ))).post (h.lift_pen Λ)
    exact t
  · have b := z.hol x trivial a m
    simp only [pen, Rest.pen, dilate]
    zmove [b]

omit h paid [ArcTheory] in
lemma boxed {l keep P} (s : k.Slot i Λ l keep P) :
    Rest.Boxed ((-radial P - 0)/2) (2*k.c.haloRate) (Band k P l) :=
  Window.boxed (by
    unfold radial
    rw [two_mul]
    exact add_le_add (rates_bound s.proper).2 (rates_bound s.proper).2)
    le_rfl (s.pitch.mono (by xpay budget []))
    (s.tight.q.price.mono (by xpay budget [])) s.tight.q.low

variable [ModeTheory] [ProfileTheory] {U V : Type} [Reps U V]
    {s : Set U} {i : U → k.Stop} {l : U → Label} {P : ℝ} {keep : Bool}

section
variable (ss : ∀ u ∈ s, k.Slot (i u) Λ (l u) keep P)
    (li : LiftsOn i s) (ll : LiftsOn l s)
    (ls : LiftsOn (fun z => k.stamp (i z.1) (l z.1) keep z.2) (s ×ˢ univ))

include ss li ll ls

section
variable {f : U → MF} {a : U → KC} (t : ∀ u ∈ s, Band k P (l u) (f u))
    (m : ∀ u ∈ s, SymF (f u)) (v : ∀ u ∈ s, keep = false → a u = 0)
    (lf : LiftsOn (Function.uncurry f) (s ×ˢ univ)) (la : LiftsOn a s)
include t m v lf la

lemma lift_answer :
    let ans u := (k.pen (i u) Λ).answer (k.stamp (i u) (l u) keep) (f u) (a u)
    LiftsOn (fun z => (ans z.1).1 z.2) (s ×ˢ univ) ∧ LiftsOn (fun u => (ans u).2) s := by
  refine Rest.liftsOn_answer (fun u _ => h.pen_valid (i u) paid)
    (fun u _ => h.uniform_pen (i u) paid) ?_ ?_
    (fun u w => boxed _ (ss u w)) (fun u w => (ss u w).pass) ll ls lf la t m
    (fun u w e => v u w ((h.stamp_zero paid (ss u w)).mp e))
  · have q : LiftsOn (fun z => (i z.1, z.2)) (s ×ˢ (univ : Set K4)) :=
      (li.comp (.fst .id) (fun _ e => e.1)).pair (.snd .id)
    exact q.post (h.lift_pen Λ)
  · simp only [pen, Rest.pen, field]
    exact .const _

lemma lift_bell : LiftsOn (fun u => k.bell (i u) Λ (l u) keep (f u,a u)) s :=
  (h.lift_answer paid ss li ll ls t m v lf la).2.congr
    (fun _ z => (h.bell_eq paid (ss _ z) (t _ z) (m _ z) (v _ z)).symm)

end

variable [IntegrationTheory] [GenericTheory] [PlaneTheory]

lemma lift_target (j) :
    LiftsOn (fun z => k.target (i z.1) Λ (l z.1) keep j z.2) (s ×ˢ univ) := by
  cases keep
  · exact ls
  cases j
  · exact ls
  let f u : MF := fun x => k.c.seal (x 3) • k.stamp (i u) (l u) true x
  have lf : LiftsOn (Function.uncurry f) (s ×ˢ univ) :=
    ((LiftsOn.id.snd.apply 3).post seal_reg.lifts).smul ls
  have t u (e : u ∈ s) : Band k P (l u) (f u) :=
    (h.padded_band paid ((ss u e).ground rfl)).mono
      (add_le_add (rates_bound (ss u e).proper).1 (rates_bound (ss u e).proper).1) le_rfl
  have m u (e : u ∈ s) : SymF (f u) := (ss u e).pass.slot_light.sym.smul _
  have d : LiftsOn (fun u => pocketDen (k.chord (i u) Λ (l u)) (k.token (i u) (l u)) k.c.seal) s :=
    (h.lift_bell paid ss li ll ls t m (a := fun _ => 0) (by simp) lf (.const _)).congr (fun u e =>
      (h.bell_kept paid (ss u e) (t u e) (m u e) (a := 0) (by simp) rfl).trans
        (by rw [mul_zero, add_zero]; rfl))
  have v := d.inv (fun u e => (h.denom paid ((ss u e).ground rfl)).ne_zero)
  exact (v.comp (.fst .id) (fun _ e => e.1)).smul lf

lemma lift_play (j) {f : U → MF} {a : U → KC}
    (t : ∀ u ∈ s, Band k P (l u) (f u))
    (m : ∀ u ∈ s, SymF (f u)) (v : ∀ u ∈ s, keep = false → a u = 0)
    (lf : LiftsOn (Function.uncurry f) (s ×ˢ univ)) (la : LiftsOn a s) :
    LiftsOn (fun z => k.play (i z.1) Λ (l z.1) keep j (f z.1,a z.1) z.2) (s ×ˢ univ) := by
  let g u := k.adjust (i u) Λ (l u) keep j (f u,a u)
  have b := h.lift_bell paid ss li ll ls t m v lf la
  have lg : LiftsOn (Function.uncurry g) (s ×ˢ univ) :=
    lf.add ((b.comp (.fst .id) (fun _ e => e.1)).smul
      (ls.sub (h.lift_target paid ss li ll ls j)))
  exact (h.lift_answer paid ss li ll ls (fun u e => h.adjusted_band paid (ss u e) j (t u e))
    (fun u e => adjusted_sym (ss u e) j (m u e)) v lg la).1.congr
      (fun z e => congrFun (h.play_eq paid (ss _ e.1) j (t _ e.1) (m _ e.1) (v _ e.1)).symm z.2)

end

end Glider.Planted

/-! ## The pocket solve

A convenient summary prepared for solving the harmonic glider
equations in the presence of a slow variable.
-/

namespace Kiosk

open Glider
variable (k : Kiosk) (i : k.Stop) (Λ : K) (l : Label) (keep j : Bool)

def ring : Cloth × KC →ₗ[KC] KC :=
  (k.bell i Λ l keep).comp ((k.toPen i l).prodMap LinearMap.id)

def castNet : Cloth × KC →ₗ[KC] Cloth :=
  (k.landing i l false).comp
    ((k.play i Λ l keep j).comp ((k.toPen i l).prodMap LinearMap.id))

def mark := k.landing i l true (k.target i Λ l keep j)

/-- Column. -/
def leader := k.landing i l false (k.chord i Λ l)

local notation "ω" => k.c.ω

/-- Response. -/
structure Reply (P : ℝ) (b : Cloth) (a : KC) : Prop where
  draped : Draped k i P (k.castNet i Λ l keep j (b,a))
  light (z) : Light (k.castNet i Λ l keep j (b,a) z)
  none : keep = false → k.ring i Λ l keep (b,a) = 0
  price {q} : Price q b → Price q a →
    Price (q-60*ω) (k.castNet i Λ l keep j (b,a)) ∧
    Price (q-60*ω) (k.ring i Λ l keep (b,a))
  conj :
    k.castNet i Λ (-l) keep j (star b, star a) = star (k.castNet i Λ l keep j (b,a)) ∧
    k.ring i Λ (-l) keep (star b, star a) = star (k.ring i Λ l keep (b,a))
  equation {u} : k.c.Halo (k.xSlot i) (u 2) →
    lightTest ((k.studio Λ).L (k.singing i l (k.castNet i Λ l keep j (b,a))) u +
      k.singing i l b u) =
        lightTest (k.singing i l (k.ring i Λ l keep (b,a) • k.mark i Λ l keep j) u)

/-- Mark alone (unit of ringing). -/
structure Sign (P : ℝ) : Prop where
  draped : Draped k i P (k.mark i Λ l keep j)
  price : Price (-12*ω) (k.mark i Λ l keep j)
  rescue : j = true → ∀ z, k.mark i Λ l keep j z ≠ 0 → k.c.d.Ap k.c.b 510 z.2
  conj : k.mark i Λ (-l) keep j = star (k.mark i Λ l keep j)
  none : keep = false → k.mark i Λ l keep j = 0

/-- Yard pairing. -/
def yard (b : Cloth) :=
  ∫ᶻ y in (0 : K)..k.c.circuit, ∫ᶻ x in (-1 : K)..1,
    contract (star (k.leader i Λ l (x,y))) (b (x,y))

/-- Retained slot information. -/
structure Held (P : ℝ) : Prop where
  column : k.castNet i Λ l true false (0,1) = k.leader i Λ l
  scalar : k.ring i Λ l true (0,1) = k.ohm i Λ l
  yard : k.yard i Λ l (k.mark i Λ l true false) = k.c.circuit * k.mass i
  read {b} : Draped k i P b →
    k.yard i Λ l b = k.c.circuit * (k.mass i * k.ring i Λ l true (b,0))

end Kiosk

namespace Glider

variable (k : Kiosk) (Λ : K)

def Seals : Prop :=
  LiftsOn (fun z : (k.Stop × Label) × K4 => k.token z.1.1 z.1.2 z.2)
    ({p | k.Ground p.1 p.2} ×ˢ univ)

abbrev SlotArc : Prop :=
  ∀ {i} {l : K → Label} {b : K → Cloth} {a : K → KC} {q},
    (∀ t ∈ delta, Trial k i (l t)) →
    (∀ t ∈ delta, Draped k i 0 (b t)) →
    (∀ t ∈ delta, Price q (b t) ∧ Price q (a t)) →
    Arc l → (∀ z, Arc (fun t => b t z)) → Arc a →
      (∀ z, Arc (fun t => k.castNet i Λ (l t) true false (b t, a t) z)) ∧
      Arc (fun t => k.ring i Λ (l t) true (b t, a t)) ∧
      (∀ z, Arc (fun t => k.mark i Λ (l t) true false z))

abbrev SlotLift : Prop :=
  ∀ {U V : Type} [Reps U V] {s : Set U} {i : U → k.Stop} {l : U → Label}
      {keep P} {b : U → Cloth} {a : U → KC},
    (∀ u ∈ s, k.Slot (i u) Λ (l u) keep P) → ∀ j,
    (∀ u ∈ s, Draped k (i u) P (b u)) →
    (∀ u ∈ s, keep = false → a u = 0) →
    LiftsOn i s → LiftsOn l s →
    LiftsOn (Function.uncurry b) (s ×ˢ univ) → LiftsOn a s →
      LiftsOn (fun z => k.castNet (i z.1) Λ (l z.1) keep j (b z.1,a z.1) z.2) (s ×ˢ univ) ∧
      LiftsOn (fun u => k.ring (i u) Λ (l u) keep (b u,a u)) s ∧
      LiftsOn (fun z => k.mark (i z.1) Λ (l z.1) keep j z.2) (s ×ˢ univ)

/-- Station calculus. -/
structure Arsenal : Prop where
  touched {i l} : Tight k l → Touched k i l → k.Slot i Λ l true k.c.haloRate
  untouched {i l} : Tight k l → Price (k.c.ω * 0.38) l.b →
    Untouched k i l → k.Slot i Λ l false k.c.haloRate
  glow {i l} : Tight k l → k.Ground i l → k.Slot i Λ l true 0
  trial {i l} : Trial k i l → k.Slot i Λ l true 0
  reply {i l keep P} : k.Slot i Λ l keep P → ∀ j, ∀ {b a},
    Draped k i P b → (keep = false → a = 0) → k.Reply i Λ l keep j P b a
  sign {i l keep P} : k.Slot i Λ l keep P → ∀ j, k.Sign i Λ l keep j P
  held {i l P} : k.Slot i Λ l true P → k.Held i Λ l P
  approximate {i l} : Trial k i l →
    let r := k.ohm i Λ l - 2 * l.q * (k.base i).Λ (firstNote l)
    Price (k.c.ω * 0.48) r ∧ (Price (k.c.ω * 0.38) l.b → Price (k.c.ω * 0.86) r)
  arc : SlotArc k Λ
  lift : SlotLift k Λ

end Glider

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

variable [ElemTheory] [ArcTheory] [ModeTheory]
variable {Λ : K} (paid : k.Paid Λ) {i} {l : Label} {keep : Bool} (j : Bool) {P : ℝ}
include h paid

lemma slot_trial (w : Trial k i l) : k.Slot i Λ l true 0 :=
  h.slot_glow _ paid ⟨w.ground.charge, w.key.mono (by xpay budget [])⟩ w.ground

variable [ProfileTheory] [PlaneTheory] [TransferTheory] [FilterTheory]
variable [IntegrationTheory] [GenericTheory]

omit [ProfileTheory] in
lemma sign (s : k.Slot i Λ l keep P) : k.Sign i Λ l keep j P where
  draped := h.landing_draped _ _ s.proper s.tight (h.target_band paid s j) (target_light s j).sym
  price := (h.price_land _ (h.price_target paid s j) _ _).mono (by xpay budget [])
  rescue := by
    rintro rfl z n
    exact h.rescue_location paid s n
  conj := by
    rw [mark, h.target_star paid s j, star_landing]; rfl
  none := by
    rintro rfl
    exact map_zero _

section
omit h [ElemTheory] [ArcTheory] [ModeTheory] paid [ProfileTheory] [PlaneTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]

lemma ring_val (b a) : k.ring i Λ l keep (b,a) = k.bell i Λ l keep (k.toPen i l b,a) := rfl

lemma castNet_val (b a) :
    k.castNet i Λ l keep j (b,a) =
      k.landing i l false (k.play i Λ l keep j (k.toPen i l b,a)) := rfl

end

lemma reply [EE.Theory] [Cal.ZoomTheory] (s : k.Slot i Λ l keep P) {b a}
    (t : Draped k i P b) (v : keep = false → a = 0) : k.Reply i Λ l keep j P b a := by
  have g := h.pen_band _ s.proper t s.tight
  have m := pen_symm _ t l
  have f := h.play_band paid s j g m v
  have d := (h.performance paid s j g m v).light
  refine ⟨?_, ?_, h.bell_unkept paid s g m v, ?_, ?_, ?_⟩
  · exact h.landing_draped i false s.proper s.tight f d.sym
  · exact fun z => h.landing_light _ d z l
  · intro q x y
    have n : 0 < ω := by xpay budget []
    have p := h.price_pen i x l
    have z : Price (q-8*ω) a := y.mono (by linarith only [n])
    exact ⟨(h.price_land _ (h.price_play paid s j g m v p z) l false).mono (by linarith only [n]),
      (h.price_bell paid s g m v p z).mono (by linarith only [n])⟩
  · rw [castNet_val, castNet_val, ring_val, ring_val, star_pen, h.play_star paid s j g m v,
      h.bell_star paid s g m v, star_landing]
    exact ⟨rfl,rfl⟩
  · intro u p
    rw [mark, ring_val, ← map_smul]
    refine h.station_equation _ paid p f.toProfile d.sym
      (((h.target_band paid s j).const_smul _).flo) ?_
    rw [((target_light s j).const_smul _).keepOff]
    exact h.play_equation paid s j g m v

lemma held (s : k.Slot i Λ l true P) : k.Held i Λ l P := by
  have g := s.ground rfl
  have c := h.chord_glow paid g
  have m := (h.clean paid g).light.sym
  constructor
  · rw [castNet_val, map_zero, h.play_initial paid s Window.zero .zero (by simp)]
    rfl
  · rw [ring_val, map_zero, h.bell_kept paid s Window.zero .zero (by simp) rfl,
        listen_zero_right, mul_one, zero_add]
  · have t : Profile l (k.token i l) := (h.clean paid g).slot
    refine (h.yard s.tight c (fun u p => ?_) m t (h.sign paid false s).draped.lift).trans ?_
    · exact h.singing_landing i p t.flo true
    · rw [h.listens paid g, mul_one]
  · intro b e
    have z := h.pen_band _ s.proper e s.tight
    rw [ring_val, h.bell_kept paid s z (pen_symm _ e l) (by simp) rfl, mul_zero, add_zero]
    exact h.yard s.tight c (fun u p => (h.singing_source i p _ _).symm) m z.toProfile e.lift

lemma slot_lift (seals : Seals k) : SlotLift k Λ := by
  intro U V _ s i l keep P b a ss j d v li ll lb la
  let f u := k.toPen (i u) (l u) (b u)
  have ls : LiftsOn (fun z => k.stamp (i z.1) (l z.1) keep z.2) (s ×ˢ univ) := by
    cases keep
    · exact LiftsOn.const (0 : KM)
    · have lt := (li.pair ll).comp
        (LiftsOn.id (U := s ×ˢ (univ : Set K4))).fst (fun _ e => e.1)
      exact seals.comp (lt.pair (.snd .id)) (fun _ e => ⟨(ss _ e.1).ground rfl, trivial⟩)
  have t u (e : u ∈ s) : Band k P (l u) (f u) :=
    h.pen_band _ (ss _ e).proper (d _ e) (ss _ e).tight
  have m u (e : u ∈ s) : SymF (f u) := pen_symm _ (d _ e) _
  have lf : LiftsOn (Function.uncurry f) (s ×ˢ univ) := h.lift_toPen li ll lb
  simp only [castNet_val, ring_val, mark]
  exact ⟨h.lift_landing false (f := fun u => k.play (i u) Λ (l u) keep j (f u,a u))
      li ll (h.lift_play paid ss li ll ls j t m v lf la),
    h.lift_bell paid ss li ll ls t m v lf la,
    h.lift_landing true (f := fun u => k.target (i u) Λ (l u) keep j) li ll
      (h.lift_target paid ss li ll ls j)⟩

omit [IntegrationTheory] [GenericTheory] in
lemma slot_arc : SlotArc k Λ := by
  intro i l b a q w d p al ab aa
  let f t := k.toPen i (l t) (b t)
  let n t := firstNote (l t)
  have gr t (e : t ∈ delta) := (w t e).ground
  have sp t (e : t ∈ delta) : (n t).spin = 1 := ite_eq_left (w t e).positive
  have ss t (e : t ∈ delta) := h.slot_trial paid (w t e)
  have an : Arc n :=
    (al.fst.pair ((Arc.const 1).pair ((Arc.const 0).pair al.snd))).congr (fun t e =>
      Prod.ext rfl (Prod.ext (sp t e).symm rfl))
  have fb t (e : t ∈ delta) : Band k 0 (l t) (f t) :=
    h.pen_band i (.inr rfl) (d t e) (ss t e).tight
  have fm t (e : t ∈ delta) : SymF (f t) := pen_symm _ (d _ e) _
  have s t e := (sp t e).trans (sp _ zero_mem_delta).symm
  have Glow := h.glow i paid
  have window t e : Window 0 (2*k.c.haloRate) (n t).lab (f t) :=
    (fb t e).mono (add_zero _).le le_rfl
  have low : q-8*ω ≤ q := sub_le_self _ (by xpay budget [])
  obtain ⟨ax,as⟩ := Glow.arc gr s an (fun t e => ⟨window t e,fm t e⟩)
    (pen_strip i l ab) aa ⟨_, fun t e => ⟨h.price_pen i (p t e).1 _, ((p t e).2.mono low)⟩⟩
  simp only [castNet_val, ring_val, mark, target_false]
  refine ⟨fun z => ?_, as.congr (fun t e => (h.bell_eq paid (ss t e) (fb t e) (fm t e)
    (a := a t) (by simp)).symm), ?_⟩
  · refine (landing_strip i false l ?_ ax z).congr (fun t e => ?_)
    · intro t e
      have v : k.stamp i (l t) true = 0 → a t = 0 := fun n =>
        absurd n (h.laws paid (gr t e)).pin_ne
      exact ((ss t e).pass.maps (fb t e) (fm t e) v).flo
    · rw [h.play_initial paid (ss t e) (fb t e) (fm t e) (by simp)]
      rfl
  · exact landing_strip i true l (fun t e => (ss t e).pass.slot.flo) (Glow.arc_pin (n := n) gr s an)

theorem arsenal [EE.Theory] [Cal.ZoomTheory] (seals : Seals k) : Arsenal k Λ where
  touched p t := h.slot_touched _ paid p t
  untouched p b t := h.slot_untouched _ paid p b t
  glow p g := h.slot_glow _ paid p g
  trial w := h.slot_trial paid w
  reply s j _ _ e g := h.reply paid j s e g
  sign s j := h.sign paid j s
  held s := h.held paid s
  approximate w := by
    have f := h.laws paid w.ground
    refine ⟨?_, fun b => ?_⟩
    · exact (f.impedance_close (v := 0) le_rfl (by xpay budget []) w.ground.transverse).mono
        (by xpay budget [])
    · exact (f.impedance_close (by xpay budget []) (by xpay budget []) b).mono (by xpay budget [])
  arc := h.slot_arc paid
  lift := h.slot_lift paid seals

end Glider.Planted

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
