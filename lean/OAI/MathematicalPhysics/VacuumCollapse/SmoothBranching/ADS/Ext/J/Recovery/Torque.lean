module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery.Shelves
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Torque calculation and closing the price bootstrap

Low recovery. After the slot and trace preliminaries (`Shelves`),
we bring together the charge arguments and conclude recovery,
modulo support and pin facts handled in the final file.
Major steps:
* torque in the word system;
* reading the variations;
* comparing the translation variations.
See `Lens` at the end for the closure.

# Torque in the word system

ADS jbelt, root-coefficient argument. It's a short linear-algebra
computation but we need estimates: the identities passed to us from
the spacetime balances are approximate.

At each allowed slow beat:

* Ward identities for complementary rotations, plus Ward equations
  off DC, make the **complementary projection** of odd payments small.
  We crucially use this particular projection twice (it is idempotent
  and occurs in the imposed Ward equations); no orthogonality is needed.
* By the lock equations, payments are thus recovered up to the two
  root coefficients.
* The time and axial tests pay for the remaining two coefficients.
  For time we use the charge including the DC effect of the drift;
  its tiny correction does not spoil the determinant bound.
* Use the even equations, then divide out primary amplitudes.

See `Quiet` for inputs and `Quiet.slots` for conclusion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped XPay

section
open ZoomCalc Pod
open scoped Matrix ZoomCalc.Tablet FastAdd

variable [Request] [Design] [Forecast] [Zoom]
variable {s : Stage} {c : Chamber} {b : Book} {G : Rest} {n : ℕ} {σ : Type} [Finite σ]

/-! ## Test charges -/

namespace Press

abbrev load (s : Stage) := s.ny (s.v 230.466)

structure WeightOK (s : Stage) (b : Book) (l : b.Wave → K) : Prop where
  lifts : Lifts l
  price (i) : Price (-(load s)) (l i)

theorem weight_rot {l} (h : Rot s b l) : WeightOK s b l :=
  ⟨h.lifts, h.price⟩

variable (z : Press s c b G n σ)

def axis (_z : Press s c b G n σ) (i) := (b.lab s i).q

def time (i) := (b.lab s i).b + s.α * s.ct * (z.v.entry i 0).re

theorem axis_word (w : Word b.Wave) :
    w.dot z.axis = (s.frame.lab (b.charge w)).q := by
  let f : Freq →+ K :=
    { toFun := fun a => (s.frame.lab a).q
      map_zero' := mul_zero _
      map_add' := fun a b => congrArg (fun l => l.1.2) (s.frame.lab_add a b) }
  exact (w.map_dot f b.freq).symm

theorem time_word (w : Word b.Wave) :
    w.dot z.time = (s.frame.lab (b.charge w)).b + s.α * s.ct * z.v.dc w := by
  let f : Freq →+ K :=
    { toFun := fun a => (s.frame.lab a).b
      map_zero' := by change _ * (_ * 0 + _ * 0) = 0; simp only [mul_zero, add_zero]
      map_add' := fun a b => congrArg (fun l => l.1.1) (s.frame.lab_add a b) }
  let g : KC →+ K :=
    { toFun := fun a => s.α * s.ct * a.re
      map_zero' := by rw [KC.zero_re, mul_zero]
      map_add' := by intros; rw [KC.add_re, mul_add] }
  change w.dot ((fun i => f (b.freq i)) + fun i => g (z.v.entry i 0)) = _
  rw [Word.dot_add, ← w.map_dot f, ← w.map_dot g (fun i => z.v.entry i 0)]
  rfl

theorem axis_rot : Rot s b z.axis where
  ann m hm := by
    rw [axis_word, z.hb.charge_of_clear hm]
    exact mul_zero _
  lifts := z.laws.lifts_lab.fst.snd
  price i := (z.laws.price_q i).mono (by xpay s.weight_pos [])

theorem net : Book.Net.Algebra s z.k := z.laws.net z.hk

theorem N_rot (i) : Rot s b (z.k.N i) where
  ann _ := z.net.clear_N i
  lifts := ((LiftsOn.const i).pair .id).post z.net.lifts_N
  price j := (z.net.price_N i j).mono (by xpay s.weight_pos [])

theorem slope_price (hs : s.Valid) : Price (s.fy 0.1) (s.α*s.ct) :=
  ((Price.mon _).mul hs.frame.drift.ct_price).mono (by xpay s.weight_pos [])

theorem time_weight : WeightOK s b z.time where
  lifts := z.laws.lifts_lab.fst.fst.add ((LiftsOn.const _).mul
    (((LiftsOn.id.pair (.const 0)).post z.valid.lifts).re))
  price i := ((z.laws.price_b i).mono (by xpay s.weight_pos [])).add
    (((slope_price z.hs).mul (z.valid.mean i).re).mono (by xpay s.weight_pos []))

theorem det : Low (s.fy 100)
    (z.k.time.dot z.time * z.k.space.dot z.axis - z.k.time.dot z.axis * z.k.space.dot z.time) := by
  let d w := s.α * s.ct * z.v.dc w
  let q w := (s.frame.lab (b.charge w)).q
  have gain w u : High (s.fy 100) (d w * q u) :=
    (((slope_price z.hs).mul (z.valid.price_dc w)).mul (z.laws.price_charge_q u)).high
      (by xpay s.weight_pos [])
  refine Eq.mpr (congrArg _ ?_) (z.hk.root_low.add ((gain z.k.time z.k.space).sub
    (gain z.k.space z.k.time)))
  simp only [axis_word, time_word, Book.Net.rootDet, q, d]
  ring

theorem WeightOK.dot {l} (h : WeightOK s b l) (w : Word b.Wave) :
    Price (-(load s)) (w.dot l) := by
  refine Price.sum fun i _ => ?_
  dsimp only
  rw [zsmul_eq_mul]
  exact ((Price.intCast _).mul (h.price i)).mono (zero_add _).ge

def signed (l : b.Wave → K) (a : Atom b) : K := ((a.1 : ℤ) : K) * l a.2

omit [Request] [Design] [Forecast] in
theorem signed_dot (l : b.Wave → K) (a : Atom b) :
    signed l a = (Ink.word {a}).dot l := by
  rw [signed, Ink.word_singleton, Word.single_dot, zsmul_eq_mul]

theorem WeightOK.price_signed {l} (h : WeightOK s b l) (a) : Price (-(load s)) (signed l a) :=
  signed_dot l a ▸ h.dot _

theorem WeightOK.lifts_signed {l} (h : WeightOK s b l) : Lifts (signed l) :=
  (LiftsOn.id.fst.standard (fun u : ℤˣ => ((u : ℤ) : K))).mul (LiftsOn.id.snd.post h.lifts)

theorem CalmBeat.gain (hs : s.Valid) {k} (hk : CalmBeat s k) :
    Price (s.fy (s.v 232)) (s.sound k) :=
  (hs.price_sound_slow hk.slow hk.tick.2).mono (by xpay s.weight_pos [])

/-! ## Inputs -/

def signal (l : b.Wave → K) (k : Beat) : KC :=
  ∫ᶻ a, signed l a • z.cash a k ∂tabZ (Atom b)

/-- Inputs to the net calculation, for the next price step. -/
structure Quiet (p : ℝ) : Prop where
  level : z.Level p
  cap : p ≤ 40.6*c.p
  axis {k} : CalmBeat s k → Price (p + s.fy (s.v 231.14)) (z.signal z.axis k)
  time {k} : CalmBeat s k → Price (p + s.fy (s.v 231.14)) (z.signal z.time k)
  ward {k} : CalmBeat s k → ∀ i, Price (p + s.fy (s.v 231.14))
    (z.signal (z.k.N i) k + s.sound k • (bill z.T n).ww k (z.k.N i))

/-! ## Pairing a real row with a column -/

section
omit [Request] [Design] [Forecast]
variable {A B R S : Type} [Reps A R] [Reps B S] [Tabular A] [Tabular B]

def tallyK (f : A → K) (v : A → KC) : KC :=
  ∫ᶻ i, f i • v i ∂tabZ A

theorem tallyK_sub (f : A → K) (v w : A → KC) :
    tallyK f (v-w) = tallyK f v - tallyK f w := by
  simp only [tallyK, Pi.sub_apply, smul_sub, integralZ_sub]

variable [GenericTheory]

theorem tallyK_price {f : A → K} {v : A → KC} {p q r}
    (h : Price p (tabCard A)) (hf : Lifts f) (hv : Lifts v)
    (hp : ∀ i, Price q (f i)) (hv' : ∀ i, Price r (v i)) :
    Price (p+(q+r)) (tallyK f v) :=
  price_tabInt h (hf.smul hv) (fun i => (hp i).smul (hv' i))

omit [Tabular B] in
theorem lifts_tallyK {f : B → A → K} {v : A → KC}
    (hf : Lifts (Function.uncurry f)) (hv : Lifts v) :
    Lifts (fun j => tallyK (f j) v) :=
  LiftsOn.tabInt (hf.smul (LiftsOn.id.snd.post hv))

theorem tallyK_assoc {f : A → K} {g : A → B → K} {v : B → KC}
    (hf : Lifts f) (hg : Lifts (Function.uncurry g)) (hv : Lifts v) :
    tallyK f (fun i => tallyK (g i) v) =
      tallyK (fun j => ∫ᶻ i, f i * g i j ∂tabZ A) v := by
  simp only [tallyK, ← integralZ_smul, ← integralZ_smul_const, ← mul_smul]
  exact tabInt_swap (((LiftsOn.id.fst.post hf).mul hg).smul (LiftsOn.id.snd.post hv))

theorem tallyK_root (f : A → K) (t z : Word A) (x y : KC) :
    tallyK f (fun i => t.vec i • x + z.vec i • y) = t.dot f • x + z.dot f • y := by
  have dt (w : Word A) : (∫ᶻ i, f i * w.vec i ∂tabZ A) = w.dot f :=
    (tabInt_congr fun i => mul_comm (f i) (w.vec i)).trans (tabInt_word w f)
  simp only [tallyK, smul_add, ← mul_smul, integralZ_add, integralZ_smul_const, dt]

end

/-! ## Ward and translation charges tested on odd payments -/

def odd (k : Beat) (i : b.Wave) : KC :=
  (bill z.T n).pay k (1,i) - (bill z.T n).pay k (-1,i)

omit [Request] [Design] [Forecast] in
theorem price_of_gap {p : ℝ} {x y : KC} (h : Price p (x-y)) (g : Price p y) : Price p x := by
  simpa only [sub_add_cancel] using h.add g

variable [GenericTheory] {p : ℝ} {k : Beat}

omit [Request] [Design] [Forecast] in
theorem units (f : ℤˣ → KC) :
    integralZ (tabZ ℤˣ) f = f 1 + f (-1) := by
  have u : Finset.univ = ({1,-1} : Finset ℤˣ) := by
    ext x
    simp [Int.units_eq_one_or x]
  rw [tabInt_fintype, u, Finset.sum_pair (by decide)]

theorem lifts_odd (hk : CalmBeat s k) : Lifts (z.odd k) :=
  (((LiftsOn.const 1).pair .id).post (z.lifts_pay hk)).sub
    (((LiftsOn.const (-1)).pair .id).post (z.lifts_pay hk))

theorem odd_signed (hk : CalmBeat s k) {l} (h : WeightOK s b l) :
    tallyK (signed l) ((bill z.T n).pay k) = tallyK l (z.odd k) := by
  rw [tallyK, tabInt_prod (h.lifts_signed.smul (z.lifts_pay hk)), units, ← integralZ_add]
  refine tabInt_congr fun i => ?_
  simp only [signed, odd, Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one,
    neg_mul, one_mul, neg_smul, smul_add, smul_neg, sub_eq_add_neg]

omit [Request] [Design] [Forecast] [Zoom] [GenericTheory] in
theorem budget_two {a b c d : ℝ} (h : d ≤ a+b+c) : p+d ≤ a+(b+(p+c)) := by
  linarith only [h]

namespace Quiet
variable {z} (h : z.Quiet p)
include h

omit [GenericTheory] in
theorem room : p + s.fy (s.v 232) ≤ 100*c.p := by
  linarith only [h.cap, z.room, show 0 ≤ s.fy (s.v 232) by xpay s.weight_pos []]

theorem odd_signal (hk : CalmBeat s k) {l} (hl : WeightOK s b l) :
    Price (p+s.fy (s.v 231.14)) (tallyK l (z.odd k) - z.signal l k) := by
  rw [← z.odd_signed hk hl]
  change Price _ (_ - tallyK (signed l) (fun a => z.cash a k))
  rw [← tallyK_sub]
  exact (tallyK_price (atoms_card z.hb) hl.lifts_signed
    ((z.lifts_pay hk).sub ((LiftsOn.id.pair (.const k)).post z.lifts_cash))
    hl.price_signed (fun a => h.level.pay h.cap a hk)).mono (budget_two (by xpay s.weight_pos []))

theorem odd_ward (hk : CalmBeat s k) (i) : Price (p+s.fy (s.v 231.14))
    (tallyK (z.k.N i) (z.odd k) + s.sound k • (bill z.T n).ww k (z.k.N i)) := by
  simpa only [← add_assoc, sub_add_cancel] using
    (h.odd_signal hk (weight_rot (z.N_rot i))).add (h.ward hk i)

/-- Complementary projection is small by Ward. -/
theorem complement (hk : CalmBeat s k) (i) :
    Price (p+s.fy (s.v 231.13)) (tallyK (z.k.N i) (z.odd k)) := by
  let f j := tallyK (z.k.N j) (z.odd k)
  let W j := (bill z.T n).ww k (z.k.N j)
  have ok := weight_rot (z.N_rot i)

  -- Idempotence
  have idem : tallyK (z.k.N i) f = f i := by
    unfold f
    rw [tallyK_assoc ok.lifts z.net.lifts_N (z.lifts_odd hk)]
    simp only [z.net.idem_N]

  -- Project once more and use the imposed equation
  let g j := f j + s.sound k • W j
  have proj : tallyK (z.k.N i) g = f i + s.sound k • tallyK (z.k.N i) W := by
    rw [← idem]
    simp only [g, tallyK, smul_add, integralZ_add, smul_comm _ (s.sound k), integralZ_smul]
  have hg : Lifts g :=
    (lifts_tallyK z.net.lifts_N (z.lifts_odd hk)).add
      ((LiftsOn.const _).smul (z.ww _ z.net.lifts_N z.N_rot k))
  have both : Price (p+s.fy (s.v 231.13)) (tallyK (z.k.N i) g) :=
    (tallyK_price z.hb.wave_card ok.lifts hg ok.price (h.odd_ward hk)).mono
      (budget_two (by xpay s.weight_pos []))
  rw [proj] at both
  have tgt : Price (p+s.fy (s.v 231.13)) (s.sound k • tallyK (z.k.N i) W) := by
    by_cases e : k = 0
    · subst k; rw [Stage.sound_zero, zero_smul]; exact .zero
    · refine ((hk.gain z.hs).smul (z.gear.ward k i hk.slow e)).mono ?_
      calc
        _ ≤ p+s.fy (s.v 232) := add_le_add_right (by xpay s.weight_pos []) _
        _ ≤ _ := h.room.trans (le_add_of_nonneg_left (by xpay s.weight_pos []))
  simpa only [add_sub_cancel_right] using both.sub tgt

end Quiet

/-! ## Root reduction -/

/-- Coefficients of projected odd payments. -/
def coord (k : Beat) (u) := tallyK (z.k.dual u) (z.odd k)

abbrev x (k) := z.coord k (.inr false)
abbrev y (k) := z.coord k (.inr true)

def ports (k : Beat) (i) := z.k.time.vec i • z.x k + z.k.space.vec i • z.y k

def locks (k : Beat) (i) :=
  ∫ᶻ j, (b.lock j).vec i • z.coord k (.inl j) ∂tabZ b.Lock

theorem lifts_coord (hk : CalmBeat s k) : Lifts (z.coord k) :=
  lifts_tallyK z.hk.lifts_dual (z.lifts_odd hk)

omit [GenericTheory] in
theorem lifts_basis (i) : Lifts (fun u => (z.k.basis u).vec i) :=
  (z.net.lifts_basis.word_apply (.const i)).standard (fun n : ℤ => (n : K))

omit [GenericTheory] in
theorem lifts_ports (k) : Lifts (z.ports k) :=
  let vec (w : Word b.Wave) : Lifts w.vec :=
    ((LiftsOn.const w).word_apply .id).standard (fun n : ℤ => (n : K))
  ((vec z.k.time).smul (.const _)).add ((vec z.k.space).smul (.const _))

theorem parts (hk : CalmBeat s k) (i) :
    z.odd k i - z.ports k i = tallyK (z.k.N i) (z.odd k) + z.locks k i := by
  have proj : tallyK (z.k.proj i) (z.odd k) = z.locks k i + z.ports k i := by
    refine (tallyK_assoc (z.lifts_basis i) z.hk.lifts_dual (z.lifts_odd hk)).symm.trans ?_
    refine (tabInt_sum ((z.lifts_basis i).smul (z.lifts_coord hk))).trans ?_
    rw [tabInt_bool]
    exact congrArg (_ + ·) (add_comm ..)
  have diff : tallyK (z.k.N i) (z.odd k) = z.odd k i - tallyK (z.k.proj i) (z.odd k) := by
    simp only [tallyK, Book.Net.N, sub_smul, integralZ_sub]
    rw [tabInt_single i]
    · rw [ite_eq_left rfl, one_smul]
    · intro j h; rw [ite_eq_right (Ne.symm h), zero_smul]
  rw [diff, proj, add_comm (z.locks k i), ← sub_sub, sub_add_cancel]

namespace Quiet
variable {z} (h : z.Quiet p)
include h

theorem reduction (hk : CalmBeat s k) (i) :
    Price (p+s.fy (s.v 231.13)) (z.odd k i - z.ports k i) := by
  rw [z.parts hk]
  refine (h.complement hk i).add ?_
  have q := tallyK_price z.hb.lock_card
    (LiftsOn.id.inl.post (z.lifts_basis i))
    (LiftsOn.id.inl.post (z.lifts_coord hk))
    (fun _ => Price.intCast _)
    (fun j => (z.gear.lock k j).mono h.room)
  exact q.mono (budget_two (by xpay s.weight_pos []))

theorem lockout (hk : CalmBeat s k) {l} (hl : WeightOK s b l)
    (quiet : Price (p+s.fy (s.v 231.14)) (z.signal l k)) :
    Price (p+s.fy (s.v 231.12)) (z.k.time.dot l • z.x k + z.k.space.dot l • z.y k) := by
  rw [← tallyK_root]
  change Price _ (tallyK l (z.ports k))
  have tm : Price (p+s.fy (s.v 231.12)) (tallyK l (z.odd k)) :=
    (price_of_gap (h.odd_signal hk hl) quiet).mono
      (add_le_add_right (by xpay s.weight_pos []) _)
  have err : Price (p+s.fy (s.v 231.12)) (tallyK l (z.odd k) - tallyK l (z.ports k)) := by
    rw [← tallyK_sub]
    exact (tallyK_price z.hb.wave_card hl.lifts ((z.lifts_odd hk).sub (z.lifts_ports k))
      hl.price (h.reduction hk)).mono (budget_two (by xpay s.weight_pos []))
  simpa only [sub_sub_cancel] using tm.sub err

end Quiet

/-! ## Both roots, hence all payments -/

omit [Request] [Design] [Forecast] [GenericTheory] in
theorem cramer {a b c d : K} {x y : KC} {p u v}
    (ha : Price u a) (hb : Price u b) (hc : Price u c) (hd : Price u d)
    (low : Low v (a*d-c*b))
    (h : Price p (a • x + b • y)) (g : Price p (c • x + d • y)) :
    Price (-v+(u+p)) x ∧ Price (-v+(u+p)) y := by
  have x' := (hd.smul h).sub (hb.smul g)
  have y' := (ha.smul g).sub (hc.smul h)
  have first : d • (a • x + b • y) - b • (c • x + d • y) =
      (a*d-c*b) • x := by module
  have second : a • (c • x + d • y) - c • (a • x + b • y) =
      (a*d-c*b) • y := by module
  rw [first] at x'
  rw [second] at y'
  simpa only [inv_smul_smul₀ low.ne_zero] using And.intro (low.inv.smul x') (low.inv.smul y')

namespace Quiet
open scoped DPrice
variable {z} (h : z.Quiet p)
include h

theorem roots (hk : CalmBeat s k) :
    Price (p+s.fy (s.v 231.11)) (z.x k) ∧ Price (p+s.fy (s.v 231.11)) (z.y k) := by
  have a := z.time_weight
  have d := weight_rot z.axis_rot
  obtain ⟨hx,hy⟩ := cramer (a.dot _) (a.dot _) (d.dot _) (d.dot _) z.det
    (h.lockout hk a (h.time hk)) (h.lockout hk d (h.axis hk))
  exact ⟨hx.mono (budget_two (by xpay s.weight_pos [])), hy.mono (budget_two (by xpay s.weight_pos []))⟩

theorem odd_paid (hk : CalmBeat s k) (i) : Price (p+s.fy (s.v 231.11)) (z.odd k i) := by
  refine price_of_gap ((h.reduction hk i).mono (add_le_add_right (by xpay s.weight_pos []) _)) ?_
  obtain ⟨hx,hy⟩ := h.roots hk
  rw [ports, ← zero_add (p+_)]
  exact (Price.smul (.intCast _) hx).add (Price.smul (.intCast _) hy)

theorem paid (hk : CalmBeat s k) (a) : Price (p+s.fy (s.v 231.11)) ((bill z.T n).pay k a) := by
  obtain ⟨u,i⟩ := a
  let x := (bill z.T n).pay k (1,i)
  let y := (bill z.T n).pay k (-1,i)
  have w : Price (p+s.fy (s.v 231.11)) (x+y) :=
    (z.gear.even k i).mono ((add_le_add_right (by xpay s.weight_pos []) _).trans h.room)
  have d : Price (p+s.fy (s.v 231.11)) (x-y) := h.odd_paid hk i
  have two : Low 0 (2 : KC) := by dprice []
  rw [← sub_zero (p+_)]
  rcases Int.units_eq_one_or u with rfl|rfl
  · rw [show (bill z.T n).pay k (1,i) = ((x+y)+(x-y))/2 by change x = _; ring]
    exact (w.add d).div two
  · rw [show (bill z.T n).pay k (-1,i) = ((x+y)-(x-y))/2 by change y = _; ring]
    exact (w.sub d).div two

/-- Gain on every slot. -/
theorem slots (a k) : Price (p+s.fy (s.v 231.10)) (z.due a k) := by
  by_cases e : z.due a k = 0
  · rw [e]; exact .zero
  have hk := z.due_calm e
  have v := (h.paid hk a).sub ((h.level.pay h.cap a hk).mono
    (add_le_add_right (by xpay s.weight_pos []) _))
  rw [sub_sub_cancel, cash] at v
  have g := v.div (z.report.low a)
  rw [mul_div_cancel_left₀ _ (z.report.low a).ne_zero, add_sub_assoc] at g
  exact g.mono (add_le_add_right (by xpay s.weight_pos []) _)

end Quiet
end Press
end

/-!
# Reading the variations

ADS jbelt Ward identity, at a low beat test. We use the localized
version. Axial averaging kills the hard terms in the divergence,
then exact-box toric averaging kills all other beats.
For a matched beat, integration by parts reads exactly
`i sound(beat) × Ward moment` with no error.

Here we take as input the gain on the untested balance (already in
axial average), and conclude the corresponding Ward identity
with a gain. It's important to have this identity at the axial mean
as well as for all complementary projections.

Then we analyze a common form of variation covering the rotations
and the hard part of actual translation. In pairing against the
residual, we reduce to a pairing against the slot pages:

* thanks to support of the hard variations, we can work away
  from the middle, where splicing mismatch does not affect us;
* soft terms against variations give exactly zero by axial orthogonality;
* in the hard terms, only tangential components contribute,
  i.e. only the slot readings remain.

Then the pairing comes down to reading at the corresponding pins,
to get the desired charge on primary payments.

Here we set out what we need (`Press.Focus`) in order to use this:
a translation/marking comparison, and an exact reading formula on
pins. Given these, we conclude the charge estimates required
for the root argument — also employing the flux/leak estimates
for the time and axial markings.
-/

section
open ZoomCalc Pod
open scoped Matrix ZoomCalc.Tablet FastAdd

variable [Request] [Design] [Forecast] [Zoom]
variable {s : Stage} {c : Chamber} {b : Book} {G : Rest} {n : ℕ} {σ : Type} [Finite σ]

/-! ## Differentiating totals -/

section
omit [Request] [Design] [Forecast]
variable {A R V R' : Type} [Reps A R] [Reps V R'] [AddCommGroup V] [Module K V]
variable [Prices V] [Arcs V] [Cart V] [AddCommGroup R'] [Module ℝ R'] [RepsCart V R']
variable {p : ℝ} {μ : MeasureZ A}

theorem D_integral [IntegrationTheory] [μ.Finite] {f : A → K4 → V}
    (lf : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ))
    (h : ∀ a ∈ μ.set, UniformZ p (f a)) (X i) :
    Cal.D i (fun x => ∫ᶻ a, f a x ∂μ) X = ∫ᶻ a, Cal.D i (f a) X ∂μ :=
  (hasDifZ_integralZ_finite_hol (f := fun x a => f a x)
    (fun a ha => (h a ha).hol X)
    (fun y _ => lf.comp (f := fun a => (a,y)) (.pair .id (.const y)) fun _ ha => ⟨ha,trivial⟩)
    (.disc ..) _).difZ

theorem D_family [TransferTheory] [FilterTheory] {f : A → K4 → V} {u : Set A}
    (lf : LiftsOn (Function.uncurry f) (u ×ˢ Set.univ))
    (h : ∀ a ∈ u, UniformZ p (f a)) (i) :
    LiftsOn (fun x => Cal.D i (f x.1) x.2) (u ×ˢ Set.univ) :=
  LiftsOn.difZ_family (U := u ×ˢ Set.univ) (a := Prod.snd) (r := p) (f := fun z => f z.1)
    (by
      exact lf.comp (f := fun z : (A×K4)×K4 => (z.1.1,z.2)) (.pair (.fst (.fst .id)) (.snd .id))
        (fun _ hz => ⟨hz.1.1,trivial⟩))
    (fun z hz => (h z.1 hz.1).hol z.2) (.snd .id) (.const _)

variable {f : A → K4 → Fin 4 → KC}

theorem div_integral [IntegrationTheory] [μ.Finite]
    (lf : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ))
    (h : ∀ a ∈ μ.set, UniformZ p (f a)) (X) :
    div (fun x => ∫ᶻ a, f a x ∂μ) X = ∫ᶻ a, div (f a) X ∂μ := by
  simp only [div, integralZ_apply]
  rw [integralZ_sum _ _ (fun i a => Cal.D i (fun x => f a x i) X)]
  exact Finset.sum_congr rfl fun i _ =>
    D_integral (f := fun a x => f a x i) (lf.apply i) (fun a ha => (h a ha).apply i) X i

theorem div_family [TransferTheory] [FilterTheory] {u : Set A}
    (lf : LiftsOn (Function.uncurry f) (u ×ˢ Set.univ))
    (h : ∀ a ∈ u, UniformZ p (f a)) :
    LiftsOn (fun x => div (f x.1) x.2) (u ×ˢ Set.univ) :=
  .sum fun i _ => D_family (f := fun a x => f a x i)
    (lf.apply i) (fun a ha => (h a ha).apply i) i

end

/-! ## Toric helpers -/

theorem mesh_sub (hs : s.Valid) {q} (h : s.OnMesh q) (k) :
    s.OnMesh (q - solo s k) :=
  ⟨by rw [Prod.fst_sub, sub_div]; exact h.1.sub (hs.sound_mesh k),
    by rw [Prod.snd_sub]; simpa only [solo, sub_zero] using h.2⟩

theorem solo_inj (hs : s.Valid) {i j} (hi : Soft.Tick s i) (hj : Soft.Tick s j)
    (h : solo s i = solo s j) : i = j :=
  hs.eq_of_sound (hi.mono (by xpay s.weight_pos [])) (hj.mono (by xpay s.weight_pos []))
    (congrArg Prod.fst h)

theorem wing_width [ElemTheory] (s : Stage) (e) :
    UniformZ (s.fy (s.v 202)) (fun X : K4 => wing s e (X 2)) :=
  (uniform_wing s e).comp (f := fun X : K4 => X 2) (UniformZ.id.apply 2)
    (fun _ _ hx => (High.apply hx 2).mono (by xpay s.weight_pos []))

omit [Request] [Design] [Forecast] in
theorem flo_radial {A : Type} [SMul KC A] [SMul K A] [SMulCommClass K KC A]
    {l : Label} {f : K4 → A} (hf : Flo l f) (w : K → K) :
    Flo l (fun X => w (X 2) • f X) := by
  intro X y u k hk
  have coord : (X + shift4 y u k) 2 = X 2 := add_zero _
  dsimp only
  rw [coord, hf X y u k hk, smul_comm]

namespace Press

/-! ## Current reading -/

variable (z : Press s c b G n σ)

include z in
theorem mesh (m i) : s.OnMesh (freq s b m i) :=
  z.laws.charge_sound_mesh m.word i

variable {l : b.Wave → K}

abbrev breezeTerm (l : b.Wave → K) :=
  term s z.v (breeze s z.T l)

theorem breezeTerm_lifts (hl : Rot s b l) (e) :
    LiftsOn (Function.uncurry (z.breezeTerm l e)) ((rolls s b σ n).set ×ˢ Set.univ) :=
  ((LiftsOn.id.fst.fst.snd.pair LiftsOn.id.snd).post (lifts_plume z.motion)).smul
    (((LiftsOn.id.snd.apply 2).post (lifts_wing s e)).smul ((z.story.current hl).read e
      (LiftsOn.id.fst.fst.fst) LiftsOn.id.fst.fst.snd LiftsOn.id.fst.snd LiftsOn.id.snd
      (fun _ hx => hx.1.1.1)))

variable [ElemTheory]

theorem breezeTerm_width (hl : Rot s b l) (e) (x : Slip b σ) (hd : x.1.1.size ≤ n) :
    UniformZ (s.fy (s.v 202)) (z.breezeTerm l e x) :=
  (uniform_plume z.hs z.motion (by xpay s.weight_pos []) x.1.2).smul
    ((wing_width s e).smul ((z.story.current hl).width _ _ hd _ _))

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory]
variable {k : Beat}

open Classical in
theorem breezeTerm_test (hl : Rot s b l) (hk : CalmBeat s k)
    (e) (d : Degree σ) (hd : d.size ≤ n) (m i) :
    test s k (div (z.breezeTerm l e ((d,m),i))) =
      if b.Clear m ∧ k = i + b.cue m then
        KC.I * (s.sound k : KC) * moment s k (breeze s z.T l e d m i)
      else 0 := by
  let V := breeze s z.T l e d m i
  let W := z.breezeTerm l e ((d,m),i)
  change test s k (div W) = if _ then _ * moment s k V else _
  have reg : Reg W := .of_uniform (z.breezeTerm_width hl e _ hd)
  have cane := (z.story.current hl).cane e d hd m i
  have flo : Flo (s.frame.lab (freq s b m i)) V := flo_radial cane.flo _
  have WV (hm : b.Clear m) : W = V := funext fun X => by
    change plume s z.v m X • V X = _
    rw [plume_clear z.valid hm, one_smul]
  split
  · next h =>
      rw [freq_clear z.hb h.1, ← h.2] at flo
      rw [WV h.1] at reg ⊢
      exact test_div_match reg flo fun _ ne => z.chart.wing_strip (left_ne_zero_of_smul ne)
  rename_i ne
  by_cases g : z.T.theta l e d m i = 0
  · have zero : div W = fun _ => 0 := by
      funext X
      simp [div, W, breezeTerm, term, breeze, g, Cal.D]
    rw [zero, test_zero]
  obtain ⟨card,tick⟩ := (z.story.current hl).fits e d hd m i g
  by_cases hm : b.Clear m
  · rw [WV hm] at reg ⊢
    refine test_div_miss z.hs reg (mesh_sub z.hs (z.mesh ..) _) ?_ flo
    rw [freq_clear z.hb hm]
    exact fun eq => ne ⟨hm, solo_inj z.hs hk.tick (tick.add (tick_cue z.hb m)) eq.symm⟩
  · exact test_div_axis z.hs k reg (z.mesh m i).2
      (hard_of_sector z.hb (card.trans (hd.trans z.store.le)) (cane.sector g) hm i)
      ((Axle.of_flo flo).weight (plume_shift s z.v m))

theorem breeze_read (hl : Rot s b l) (hk : CalmBeat s k)
    (d : Degree σ) (hd : d.size ≤ n) (m) :
    (∫ᶻ i, ∑ e, test s k (div (z.breezeTerm l e ((d,m),i))) ∂s.beats) =
      KC.I * (s.sound k : KC) * z.T.ww d m (k-b.cue m) l := by
  classical
  rw [s.counts_beats.single (a := k-b.cue m)]
  · simp only [z.breezeTerm_test hl hk _ _ hd, (z.story.cell d hd m _).ww hl, sub_add_cancel,
      hk.slow, and_true]
    split
    · simp only [Finset.mul_sum]
    · simp only [Finset.sum_const_zero, mul_zero]
  · exact (full (hk.tick.sub (tick_cue z.hb m))).mem_beats le_rfl
  · intro i _ hi
    exact Finset.sum_eq_zero fun e _ => (z.breezeTerm_test hl hk _ _ hd ..).trans
      (ite_eq_right fun h => hi (eq_sub_iff_add_eq.mpr h.2.symm))

abbrev current (l : b.Wave → K) (e) := send s n z.v (breeze s z.T l e)

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem div_current (hl : Rot s b l) (e) :
    div (z.current l e) = fun X =>
      ∫ᶻ x, div (z.breezeTerm l e x) X ∂rolls s b σ n := by
  rw [current, funext (send_term _ e)]
  exact funext (div_integral (z.breezeTerm_lifts hl e)
    (fun x h => z.breezeTerm_width hl e x h.1.1))

omit [IntegrationTheory] [GenericTheory] [ArcTheory] in
theorem div_breeze_lifts (hl : Rot s b l) (e) :
    LiftsOn (fun x => div (z.breezeTerm l e x.1) x.2) ((rolls s b σ n).set ×ˢ Set.univ) :=
  div_family (z.breezeTerm_lifts hl e) (fun x h => z.breezeTerm_width hl e x h.1.1)

omit [ArcTheory] in
theorem div_current_lifts (hl : Rot s b l) (e) :
    Lifts (div (z.current l e)) := by
  rw [z.div_current hl]
  exact .integralZ_finite ((z.div_breeze_lifts hl e).comp (f := Prod.swap)
    (.pair (.snd .id) (.fst .id)) fun _ h => ⟨h.2,trivial⟩)

/-- Divergence test reads current moments at all slow beats. -/
theorem current_test (hl : Rot s b l) (hk : CalmBeat s k) :
    ∑ e, test s k (div (z.current l e)) =
      KC.I * (s.sound k : KC) * (bill z.T n).ww k l := by
  have eq e : test s k (div (z.current l e)) =
      ∫ᶻ x, test s k (div (z.breezeTerm l e x)) ∂rolls s b σ n := by
    rw [z.div_current hl]
    exact test_integral k ((z.div_breeze_lifts hl e).mono fun _ h => ⟨h.1,trivial⟩)
  simp only [eq]
  rw [← integralZ_sum, rolls, integralZ_prod, Bill.ww, bill_rack, ← integralZ_const_mul_c]
  exact integralZ_congr fun x hx => z.breeze_read hl hk x.1 hx.1 x.2

end Press

/-! ## Testing a field against a field -/

section
omit [Request] [Design] [Forecast]

variable (a b c : KM)

theorem pair_comm : EE.pair a b = EE.pair b a :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem pair_sub : EE.pair (a-b) c = EE.pair a c - EE.pair b c := by
  simp only [EE.pair, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

def pairLin : KM →ₗ[KC] KC where
  toFun x := EE.pair x a
  map_add' := by simp only [EE.pair, Matrix.add_apply, add_mul, Finset.sum_add_distrib, implies_true]
  map_smul' := by simp only [EE.pair, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
    Finset.mul_sum, mul_assoc, implies_true]

theorem pair_zero : EE.pair 0 a = 0 := (pairLin a).map_zero

theorem pair_zero' : EE.pair a 0 = 0 := (pair_comm ..).trans (pair_zero _)

theorem pair_smul (c : KC) : EE.pair (c • a) b = c * EE.pair a b :=
  (pairLin b).map_smul c a

end

section
variable (s) (k : Beat)

/-- Test integral of the bilinear pairing. -/
def pairTest (f g : MF) : KC := test s k (fun X => EE.pair (f X) (g X))

variable (f g h : MF)

theorem pairTest_comm : pairTest s k f g = pairTest s k g f :=
  test_congr s k fun _ _ => pair_comm ..

theorem pairTest_sub : pairTest s k (f-g) h = pairTest s k f h - pairTest s k g h := by
  simp only [pairTest, Pi.sub_apply, pair_sub, test_sub]

theorem pairTest_smul (a : KC) : pairTest s k (a • f) g = a * pairTest s k f g := by
  simp only [pairTest, Pi.smul_apply, pair_smul, test_mul]

theorem pairTest_tone (j) :
    pairTest s k (fun X => tone s j X • f X) g = pairTest s (k-j) f g := by
  simp only [pairTest, pair_smul, test_tone]

theorem pairTest_sum {ι : Type} [Fintype ι] (v : ι → MF) :
    pairTest s k f (∑ i, v i) = ∑ i, pairTest s k f (v i) := by
  unfold pairTest
  rw [← test_sum]
  refine test_congr s k fun X _ => ?_
  rw [pair_comm, Finset.sum_apply, show EE.pair (∑ i, v i X) (f X) = _ from
    map_sum (pairLin (f X)) (fun i => v i X) Finset.univ]
  exact Finset.sum_congr rfl fun _ _ => pair_comm ..

variable {s} [IntegrationTheory] [GenericTheory] {A R : Type} [Reps A R] {μ : MeasureZ A}
variable [μ.Finite] {F : A → MF} {f}

theorem pairTest_integral (lf : LiftsOn (Function.uncurry F) (μ.set ×ˢ strip s))
    (hf : LiftsOn f (strip s)) :
    pairTest s k (fun X => ∫ᶻ a, F a X ∂μ) f = ∫ᶻ a, pairTest s k (F a) f ∂μ := by
  unfold pairTest
  rw [← test_integral k (f := fun a X => EE.pair (F a X) (f X))
    (pair_lifts lf (hf.comp (.snd .id) fun _ h => h.2))]
  exact test_congr s k fun X _ => map_integralZ μ _ ((pairLin (f X)).restrictScalars K)

end

/-! ## Ward identity -/

namespace Press
variable (z : Press s c b G n σ) {l : b.Wave → K} {p : ℝ} {k : Beat}

theorem lifts_F : LiftsOn z.sheets.F (strip s) :=
  z.earns.adapted.lifts.mono fun _ => z.chart.strip_low

variable [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [ArcTheory] [TransferTheory] [FilterTheory]

/-- Ward identity for a rotational test `V`. -/
theorem ward_test (hz : z.Level p) (hp : p ≤ 40.6*c.p)
    (hl : Rot s b l) (hk : CalmBeat s k)
    {V : ℤˣ → MF} (lf : ∀ e, Lifts (V e))
    (eqn : ∀ e X, V e X = wing s e (X 2) • tint s n z.v z.T l e X) :
    Price (p+s.fy (s.v 231.39))
      (pairTest s k z.sheets.F (∑ e, V e) + KC.I * (s.sound k : KC) * (bill z.T n).ww k l) := by
  have small : p - s.fy 10 ≤ 40.65*c.p := by
    linarith only [z.room, hp, show 0 ≤ s.fy 10 by xpay s.weight_pos [],
      show 0 ≤ s.fy (s.v 232) by xpay s.weight_pos []]
  have earn := z.delivery.ward hl small (z.earns.cash hz.bulk)
  rw [← z.current_test hl hk, pairTest_sum, ← Finset.sum_add_distrib]
  refine Price.sum fun e _ => ?_
  unfold pairTest
  rw [← test_add]
  have lifts := (pair_lifts z.lifts_F ((lf e).restrict _)).add
    ((z.div_current_lifts hl e).restrict _)
  refine (price_test_of_axial k lifts (p := p - s.fy 10 + s.fy (s.v 231.4)) ?_).mono ?_
  · simp only [eqn]
    exact earn e
  · rw [sub_eq_add_neg p, add_assoc, add_sub_assoc]
    exact add_le_add_right (by xpay s.weight_pos []) _

end Press

/-! ## A common form of variation

The weights on letter slots are given by a charge assigned to the letter,
plus a multiple of beat frequency. This lets us treat the actual time
translation in parallel with the rotations.
-/

namespace Press

/-- Marking for a field variation. The slope accounts for the time-test
weight of a beat offset; it is zero for rotations. -/
structure Mark (s : Stage) (b : Book) where
  charge : b.Wave → K
  slope : K
  weight : WeightOK s b charge
  price : Price 0 slope

namespace Mark

/-- Time marking, including the DC phase drift. -/
def temporal (z : Press s c b G n σ) : Mark s b :=
  ⟨z.time, s.α * s.ct, z.time_weight, (slope_price z.hs).mono (by xpay s.weight_pos [])⟩

def rotational {l} (h : Rot s b l) : Mark s b :=
  ⟨l, 0, weight_rot h, .zero⟩

variable (w : Mark s b)

def weightAt (m : Ink b.Wave) (i) :=
  m.word.dot w.charge + w.slope * s.sound i

def hue (m i) := KC.I * (w.weightAt m i : KC)

open Classical in
def mask (m : Ink b.Wave) (i : Beat) : KC :=
  if b.Clear m then 0 else w.hue m i

theorem lifts_hue : Lifts (Function.uncurry w.hue) := by
  have dot : Lifts (fun m : Ink b.Wave => m.word.dot w.charge) :=
    LiftsOn.id.ink_word.word_dot (f := fun _ => w.charge)
      (LiftsOn.id.snd.post w.weight.lifts)
  exact (LiftsOn.const _).mul (((LiftsOn.id.fst.post dot).add
    ((LiftsOn.const _).mul (s.lifts_sound (.snd .id)))).ofK)

theorem lifts_mask (hb : b.Valid s) : Lifts (Function.uncurry w.mask) := by
  classical
  exact (LiftsOn.id.fst.post hb.lifts_clear).if_then_else (.const 0) w.lifts_hue

theorem price_hue (hs : s.Valid) {i} (hi : Soft.Tick s i) (m) :
    Price (-(s.fy (s.v 230.80))) (w.hue m i) := by
  rw [← zero_add (-_)]
  refine Price.I.mul (.ofK (((w.weight.dot _).mono ?_).add
    ((w.price.mul (hs.price_sound hi.2)).mono ?_)))
  all_goals xpay s.weight_pos []

theorem first (a : Atom b) : w.hue {a} 0 = KC.I * (signed w.charge a : KC) := by
  rw [hue, weightAt, signed_dot, s.sound_zero, mul_zero, add_zero]

theorem mask_rot {l} (hl : Rot s b l) (m i) :
    (rotational hl).mask m i = KC.I * ((m.word.dot l : K) : KC) := by
  rw [mask]
  split
  · next h => rw [hl.ann m h, KC.ofK_zero, mul_zero]
  · simp only [hue, weightAt, rotational, zero_mul, add_zero]

end Mark

variable (z : Press s c b G n σ) (w : Mark s b)

def flash (e) (x : Slip b σ) (X) :=
  w.mask x.1.2 x.2 • wing s e (X 2) • term s z.v z.T.g e x X

/-- Hard variation on a half; the wing cutoff localizes it to that half. -/
def shade (e : ℤˣ) : MF := fun X =>
  ∫ᶻ x, z.flash w e x X ∂rolls s b σ n

/-- Tested variation, paired with residual. -/
def exposure (k : Beat) :=
  pairTest s k z.sheets.F (∑ e, z.shade w e)

theorem lifts_flash (e) : Soft.Rows (z.flash w e) (rolls s b σ n).set :=
  (((LiftsOn.id.fst.fst.snd).pair LiftsOn.id.fst.snd).post (w.lifts_mask z.hb)).smul
    (((LiftsOn.id.snd.apply 2).post (lifts_wing s e)).smul
      (z.story.metric.rolls z.hs z.motion e).rows)

theorem lit_flash {x e} (hd : x.1.1.size ≤ n)
    (h : z.flash w e x ≠ 0) :
    x.1.1 ≠ 0 ∧ Soft.Tick s x.2 ∧ (freq s b x.1.2 x.2).2 ≠ 0 := by
  rcases x with ⟨⟨d,m⟩,i⟩
  have nc : ¬ b.Clear m := fun hm => h (funext fun _ => by
    simp only [flash, Mark.mask, ite_eq_left hm, zero_smul, Pi.zero_apply])
  have nz : z.T.g e d m i ≠ 0 := fun eq => h (funext fun _ => by
    simp only [flash, term, eq, Pi.zero_apply, smul_zero])
  have fits := z.story.metric.fits e d hd m i nz
  refine ⟨?_, fits.2, hard_of_sector z.hb (fits.1.trans (hd.trans z.store.le))
    ((z.story.metric.cane e d hd m i).sector nz) nc i⟩
  change d ≠ 0
  rintro rfl
  have meq : m = 0 := Multiset.card_eq_zero.mp (by simpa using fits.1)
  exact nc (meq ▸ .zero)

theorem flash_axle {x} (hd : x.1.1.size ≤ n) (e) :
    Axle s (freq s b x.1.2 x.2).2 (z.flash w e x) :=
  (((Axle.of_flo (z.story.metric.cane e _ hd x.1.2 x.2).flo).weight
    (plume_shift s z.v x.1.2)).weight
      (f := fun X => wing s e (X 2)) (fun _ _ => congrArg _ (add_zero _))).weight
        (f := fun _ => w.mask x.1.2 x.2) fun _ _ => rfl

theorem flash_light {x} (hd : x.1.1.size ≤ n) (e) :
    Light (z.flash w e x) := by
  by_cases h : z.flash w e x = 0
  · rw [h]; exact .zero
  have g := ((z.story.cell _ hd _ _).hard (z.lit_flash w hd h).2.2).1 e
  exact ((g.smul _).smul _).smul _

theorem shade_light (e) : Light (z.shade w e) where
  sym X := by
    ext i j : 1
    simp only [shade, Matrix.transpose_apply, int_entry]
    exact integralZ_congr (μ := rolls s b σ n) fun x hx =>
      ((z.flash_light w (x := x) hx.1.1 e).sym X).apply _ _
  row X i := by
    rw [shade, int_entry]
    exact (integralZ_congr (μ := rolls s b σ n) (g := fun _ => 0)
      fun x hx => (z.flash_light w (x := x) hx.1.1 e).row ..).trans (integralZ_zero _)

theorem lit_shade {e X} (h : z.shade w e X ≠ 0) : X ∈ outside s c e :=
  z.chart.wing_out fun hw => h (by
    simp only [shade, flash, hw, zero_smul, smul_zero, integralZ_zero])

variable [GenericTheory]

theorem lifts_shade (e) : Lifts (z.shade w e) :=
  .integralZ_finite ((z.lifts_flash w e).comp (f := Prod.swap)
    (.pair (.snd .id) (.fst .id)) fun _ h => ⟨h.2,trivial⟩)

theorem shade_rot {l} (h : Rot s b l) (e X) :
    z.shade (.rotational h) e X = wing s e (X 2) • tint s n z.v z.T l e X := by
  rw [tint, rolls_send, ← integralZ_smul, shade]
  refine integralZ_congr fun x _ => ?_
  rw [flash, Mark.mask_rot, term, smul_comm _ (wing ..), smul_comm _ (plume ..)]
  rfl

theorem price_shade {e X} (hx : X ∈ zone s c e) :
    Price (-s.fy (s.v 230.81)) (z.shade w e X) := by
  let budget := -s.fy (s.v 230.80)
  refine (price_rolls z.hb (p := budget)
    ((z.lifts_flash w e).comp (f := fun x => (x,X)) (.pair .id (.const X))
      fun _ hx => ⟨hx,trivial⟩) ?_).mono (by unfold budget; xpay s.weight_pos [])
  intro x h
  change Price _ (z.flash w e x X)
  by_cases g : z.flash w e x = 0
  · rw [g]; exact .zero
  have lit := z.lit_flash w h.1.1 g
  have pm : Price budget (w.mask x.1.2 x.2) := by
    rw [Mark.mask]
    split
    · exact .zero
    · exact w.price_hue z.hs lit.2.1 _
  refine pm.smul (((price_wing s e _).smul ((price_plume ..).smul
    (z.wage _ h.1.1 lit.1 _ _ _ _ hx))).mono ?_)
  rw [zero_add, zero_add]
  exact le_add_of_nonneg_left (by xpay s.weight_pos [])

/-! ## Replacing physical density by pages -/

omit [GenericTheory] in
theorem hard_rows (e) : Soft.Rows (z.hardTerm e) (rolls s b σ n).set := by
  classical
  have h := (z.story.defect.rolls z.hs z.motion e).rows
  refine ((LiftsOn.id.fst.fst.snd.post z.hb.lifts_clear).if_then_else (.const 0) h).congr ?_
  rintro ⟨x,X⟩ _
  simp only [Function.uncurry, hardTerm]
  split <;> rfl

theorem soft_axle (e) : Axle s 0 (z.sheets.D e - z.hard e) := by
  rw [z.soft_sum, Axle.zero_iff]
  intro X u
  refine integralZ_congr fun x hx => ?_
  by_cases hm : b.Clear x.1.2
  · have g : Axle s (freq s b x.1.2 x.2).2 (term s z.v z.D e x) :=
      (Axle.of_flo (z.story.defect.cane e _ hx.1.1 _ _).flo).weight (plume_shift s z.v x.1.2)
    rw [soft_clear z.hb hm, Axle.zero_iff] at g
    rw [hardTerm, ite_eq_left hm, sub_zero, g]
  · rw [hardTerm, ite_eq_right hm, sub_self]
    rfl

variable [IntegrationTheory]

theorem soft_lifts (e) : Lifts (z.sheets.D e - z.hard e) :=
  (z.ready.uniformD e).lifts.sub (LiftsOn.integralZ_finite
    ((z.hard_rows e).comp (f := Prod.swap) (.pair (.snd .id) (.fst .id)) fun _ h => ⟨h.2,trivial⟩))

theorem exposure_soft (k e) :
    pairTest s k (z.sheets.D e - z.hard e) (z.shade w e) = 0 := by
  unfold shade
  rw [pairTest_comm, pairTest_integral k (F := z.flash w e)
    ((z.lifts_flash w e).mono fun _ h => ⟨h.1,trivial⟩) ((z.soft_lifts e).restrict _)]
  refine (integralZ_congr (g := fun _ => 0) ?_).trans (integralZ_zero _)
  intro x hx
  unfold pairTest
  by_cases h : z.flash w e x = 0
  · simp only [h, Pi.zero_apply, pair_zero, test_zero]
  have spin := (z.flash_axle w (x := x) hx.1.1 e).pair (z.soft_axle e)
  rw [add_zero] at spin
  exact test_axis z.hs k (pair_lifts
    ((z.lifts_flash w e).comp (f := fun X => (x,X)) (.pair (.const x) .id) fun _ _ => ⟨hx,trivial⟩)
    ((z.soft_lifts e).restrict _))
    (z.mesh _ _).2 (z.lit_flash w hx.1.1 h).2.2 spin

omit [GenericTheory] [IntegrationTheory] [Request] [Design] [Forecast] in
theorem pair_keep {f : MF} (hf : Light f) (g : MF) (X) :
    EE.pair (g X) (f X) = EE.pair (keepOff 1 g X) (f X) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [keepOff_apply]
  split
  · next h => rcases h with rfl|rfl <;> simp only [hf.row, hf.col, mul_zero]
  · rfl

theorem exposure_pages (lf : Lifts (Function.uncurry z.flag)) (k e) :
    pairTest s k (z.sheets.D e) (z.shade w e) = pairTest s k z.pages (z.shade w e) := by
  have g := z.exposure_soft w k e
  rw [pairTest_sub, sub_eq_zero] at g
  rw [g]
  refine test_congr s k fun X _ => ?_
  by_cases h : z.shade w e X = 0
  · rw [h, pair_zero', pair_zero']
  rw [pair_keep (z.shade_light w e)]
  rw [z.hard_pages ((LiftsOn.id.pair (.const X)).post lf) (z.lit_shade w h).1]

variable [ArcTheory] [RawTheory] [RecoveryKit]

theorem exposure_replace (lf : Lifts (Function.uncurry z.flag)) (k) :
    Price (40.84*c.p - s.fy (s.v 230.82))
      (z.exposure w k - pairTest s k z.pages (∑ e, z.shade w e)) := by
  rw [exposure, pairTest_sum, pairTest_sum, ← Finset.sum_sub_distrib]
  refine Price.sum fun e _ => ?_
  rw [← z.exposure_pages w lf, ← neg_sub (pairTest ..), ← pairTest_sub]
  have lv := pair_lifts (((z.ready.uniformD e).lifts.restrict _).sub z.lifts_F)
    ((z.lifts_shade w e).restrict _)
  refine (price_test k lv (p := 40.84*c.p + -s.fy (s.v 230.81)) ?_).neg.mono ?_
  · intro X _
    by_cases h : z.shade w e X = 0
    · rw [h, pair_zero']; exact .zero
    exact price_pair (z.ready.outer X (z.lit_shade w h)) (z.price_shade w (z.lit_shade w h).1)
  · rw [sub_eq_add_neg, add_sub_assoc]
    exact add_le_add_right (by xpay s.weight_pos []) _

end Press

/-! ## From pin readings to charges -/

namespace Press

variable (z : Press s c b G n σ) (w : Mark s b)

/-- Total variation field (both wings). -/
def lamp : MF := ∑ e, z.shade w e

variable {p : ℝ} {k : Beat}

/-- Three inputs for completing the charge estimates:
the axial variation *is* the axial derivative, the temporal one
is close, and there's an exact reading against every marked pin. -/
structure Focus : Prop where
  axial : Set.EqOn (Cal.D 1 z.sheets.g) (z.lamp (.rotational z.axis_rot)) (strip s)
  temporal : Raw.PriceOn (strip s) (s.fy (s.v 231.20))
    (Cal.D 0 z.sheets.g - z.lamp (.temporal z))
  lifts : Lifts (Function.uncurry z.flag)
  read (w : Mark s b) (a) {k} : CalmBeat s k →
    pairTest s k (z.flag a) (z.lamp w) = w.hue {a} k * z.r.strike a k

private def sendBack (k : Beat) (a) (j) :=
  z.due a j * (w.hue {a} (k-j) * z.r.strike a (k-j))

private theorem back_at (a k) :
    z.sendBack w k a k = KC.I * (signed w.charge a • z.cash a k) := by
  rw [sendBack, sub_self, w.first, cash, KC.smul_def]
  ring

variable [GenericTheory]

theorem lifts_lamp : Lifts (z.lamp w) := by
  change Lifts (fun X => (∑ e, z.shade w e) X)
  simp only [Finset.sum_apply]
  exact .sum fun e _ => z.lifts_shade w e

private theorem lifts_back (k) : Lifts (Function.uncurry (z.sendBack w k)) :=
  z.lifts_due.mul
    (((LiftsOn.id.fst.ms_singleton.pair ((LiftsOn.const k).sub LiftsOn.id.snd)).post w.lifts_hue).mul
      ((LiftsOn.id.fst.pair ((LiftsOn.const k).sub LiftsOn.id.snd)).post z.strike))

variable {z}

private theorem back_signal (hz : z.Level p) (hk : CalmBeat s k) :
    Price (p+s.fy (s.v 231.38))
      ((∫ᶻ x, z.sendBack w k x.1 x.2 ∂spreadZ s b) - KC.I * z.signal w.charge k) := by
  have diag : KC.I * z.signal w.charge k =
      ∫ᶻ a, z.sendBack w k a k ∂tabZ (Atom b) := by
    simp only [back_at, integralZ_const_mul_c, signal]
  rw [diag, spreadZ, integralZ_prod, ← integralZ_sub]
  have lf := z.lifts_back w k
  let q := -s.fy (s.v 230.80) + s.fy (s.v 231.4)
  refine (price_tabInt (atoms_card z.hb)
    (f := fun a => (∫ᶻ j, z.sendBack w k a j ∂s.beats) - z.sendBack w k a k)
    (.sub (.integralZ_finite (lf.restrict _)) ((LiftsOn.id.pair (.const k)).post lf))
    (q := p + q - s.fy (70*s.b')) ?_).mono ?_
  · intro a
    refine price_beats_off hk.mem (((LiftsOn.const a).pair .id).post lf) (fun j _ ne => ?_)
    by_cases e : z.due a j = 0
    · rw [sendBack, e, zero_mul]; exact .zero
    exact (hz.slots a j).mul ((w.price_hue z.hs (hk.sub (z.due_calm e)).tick _).mul
      (z.report.strike a _ (sub_ne_zero.mpr (Ne.symm ne))))
  · rw [add_sub_assoc, add_left_comm _ p]
    exact add_le_add_right (by unfold q; xpay s.weight_pos []) _

namespace Focus

variable [IntegrationTheory]
variable (f : z.Focus)
include f

private theorem read_pages (hk : CalmBeat s k) :
    pairTest s k z.pages (z.lamp w) = ∫ᶻ x, z.sendBack w k x.1 x.2 ∂spreadZ s b := by
  let v (x : Atom b × Beat) : MF := z.due x.1 x.2 • z.page x.1 x.2
  have lift : Lifts (Function.uncurry v) :=
    (LiftsOn.id.fst.post z.lifts_due).smul
      ((tone_liftsOn s (.snd (.fst .id)) (.snd .id)).smul
        ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post f.lifts))
  have showPages : z.pages = fun X => ∫ᶻ x, v x X ∂spreadZ s b :=
    funext fun _ => z.pages_spread
  rw [showPages, pairTest_integral k (lift.restrict _) ((z.lifts_lamp w).restrict _)]
  refine integralZ_congr fun x _ => ?_
  rw [sendBack, show v x = z.due x.1 x.2 •
    (fun X => tone s x.2 X • z.flag x.1 X) from rfl, pairTest_smul, pairTest_tone]
  by_cases e : z.due x.1 x.2 = 0
  · rw [e, zero_mul, zero_mul]
  rw [f.read w x.1 (hk.sub (z.due_calm e))]

variable [ArcTheory] [RawTheory] [RecoveryKit]

/-- Tested charge recoils onto the pin payments. -/
theorem signal_gap (hz : z.Level p) (hp : p ≤ 40.6*c.p) (hk : CalmBeat s k) :
    Price (p+s.fy (s.v 231.38)) (z.exposure w k - KC.I * z.signal w.charge k) := by
  refine triangle (y := pairTest s k z.pages (z.lamp w)) ?_ ?_
  · refine (z.exposure_replace w f.lifts k).mono ?_
    rw [le_sub_iff_add_le, add_assoc]
    exact (add_le_add_right (by xpay s.weight_pos []) _).trans (z.ready.margin hp)
  · rw [f.read_pages w hk]
    exact back_signal w hz hk

/-! ## Applying the flux tests -/

variable [TransferTheory] [FilterTheory] [ElemTheory]
variable {v : KC}

omit [GenericTheory] [IntegrationTheory] [ArcTheory] [RawTheory] [RecoveryKit]
    [TransferTheory] [FilterTheory] [ElemTheory] in
theorem axial_test (k) :
    pairTest s k z.sheets.F (Cal.D 1 z.sheets.g) = z.exposure (.rotational z.axis_rot) k :=
  test_congr s k fun _ hx => congrArg _ (f.axial hx)

variable (hz : z.Level p) (hp : p ≤ 40.6*c.p)
include hz hp

omit f [RawTheory] [RecoveryKit] in
theorem ward {l} (hl : Rot s b l) (hk : CalmBeat s k) :
    Price (p+s.fy (s.v 231.39))
      (z.exposure (.rotational hl) k + KC.I * (s.sound k • (bill z.T n).ww k l)) := by
  rw [KC.smul_def, ← mul_assoc]
  exact z.ward_test hz hp hl hk (z.lifts_shade _) (z.shade_rot hl)

omit [RawTheory] in
/-- The axial Ward identity at DC recovers the one edge leakage. -/
theorem leak (fl : Flow s z.sheets.g z.sheets.F p v) : Price (p+s.fy (s.v 231.30)) v := by
  apply fl.leak z.hs
  have q := ward hz hp z.axis_rot CalmBeat.zero
  rw [Stage.sound_zero, zero_smul, mul_zero, add_zero, ← f.axial_test] at q
  exact q.mono (add_le_add_right (by xpay s.weight_pos []) _)

omit [TransferTheory] [FilterTheory] [ElemTheory] in
theorem signal_plus (hk : CalmBeat s k) {x : KC}
    (h : Price (p+s.fy (s.v 231.14)) (z.exposure w k + KC.I * x)) :
    Price (p+s.fy (s.v 231.14)) (z.signal w.charge k + x) := by
  have q := h.sub ((f.signal_gap w hz hp hk).mono (add_le_add_right (by xpay s.weight_pos []) _))
  rw [sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left, add_comm (KC.I * x), ← mul_add] at q
  have r := q.div ExactPrice.I.low
  rwa [mul_div_cancel_left₀ _ ExactPrice.I.low.ne_zero, sub_zero] at r

omit [TransferTheory] [FilterTheory] [ElemTheory] in
theorem signal_price (hk : CalmBeat s k)
    (h : Price (p+s.fy (s.v 231.14)) (z.exposure w k)) :
    Price (p+s.fy (s.v 231.14)) (z.signal w.charge k) := by
  rw [← add_zero (z.signal ..)]
  apply f.signal_plus w hz hp hk
  rwa [mul_zero, add_zero]

/-- Recovery input for the two-root system. -/
theorem quiet : z.Quiet p := by
  obtain ⟨v, fl⟩ := z.ready.flow hp hz.toPaid
  have tq {k} (hk : CalmBeat s k) (i) :
      Price (p+s.fy (s.v 231.14)) (pairTest s k z.sheets.F (Cal.D i z.sheets.g)) :=
    (fl.quiet z.hs (f.leak hz hp fl) (hk.gain z.hs) i).mono
      (add_le_add_right (by xpay s.weight_pos []) _)
  refine ⟨hz, hp, fun hk => ?_, fun hk => ?_, fun hk i => ?_⟩
  · apply f.signal_price (.rotational z.axis_rot) hz hp hk
    rw [← f.axial_test]
    exact tq hk 1
  · apply f.signal_price (.temporal z) hz hp hk
    obtain ⟨U,w,sub,wide,reg,-⟩ := fl.regular
    let a := Cal.D 0 z.sheets.g
    let v := z.lamp (.temporal z)
    rename_i k
    have gap : Price (p+s.fy (s.v 231.14)) (pairTest s k (a-v) z.sheets.F) := by
      refine (price_test k (pair_lifts
        (((lifts_D reg wide 0).mono sub).sub ((z.lifts_lamp (.temporal z)).restrict _)) z.lifts_F)
        (fun _ hx => price_pair (f.temporal _ hx) (hz.bulk _ (z.chart.strip_low hx)))).mono ?_
      rw [add_comm _ p, add_sub_assoc]
      exact add_le_add_right (by xpay s.weight_pos []) _
    rw [pairTest_sub, pairTest_comm _ _ a, pairTest_comm _ _ v] at gap
    have q := (tq hk 0).sub gap
    rw [sub_sub_cancel] at q
    exact q
  · exact f.signal_plus (.rotational (z.N_rot i)) hz hp hk
      ((ward hz hp (z.N_rot i) hk).mono (add_le_add_right (by xpay s.weight_pos []) _))

end Focus
end Press
end

/-!
# Comparing the translation variations

ADS jbelt. Unlike estimates where errors in the input variables
would matter at their full cost, here we use the toric structure
and the non-DC savings in the low zone. The variation is tested
against residuals; an error smaller than the small parameters in
the charge solve suffices. For axial translation we get exact
equality.

This closes the bootstrap, given `Lens`: the required support
and frequency-width properties of certain fields, and an exact
pairing formula for pins against variations.
-/

namespace Press
open ZoomCalc Pod
open scoped Matrix ZoomCalc.Tablet FastAdd

variable [Request] [Design] [Forecast] [Zoom]
variable {s : Stage} {c : Chamber} {b : Book} {G : Rest} {n : ℕ} {σ : Type} [Finite σ]
variable (z : Press s c b G n σ)

/-- Window rule for hard terms. -/
def Window : Prop :=
  ∀ e (x : Slip b σ), x ∈ (rolls s b σ n).set → ¬ b.Clear x.1.2 →
    ∀ X, z.T.g e x.1.1 x.1.2 x.2 X ≠ 0 → wing s e (X 2) = shutter s e X

abbrev yMark := Mark.temporal z
abbrev uMark := Mark.rotational z.axis_rot

abbrev shard := term s z.v z.T.g

/-! ## Charges for a term -/

def jitter (m : Ink b.Wave) (X) :=
  s.α*s.ct * (z.v.rate s m.word (s.frame.t X) - z.v.dc m.word)

theorem chargeY (m i) :
    z.yMark.weightAt m i =
      (s.frame.lab (freq s b m i)).b + s.α*s.ct * z.v.dc m.word := by
  simp only [yMark, Mark.temporal, Mark.weightAt, time_word, freq, Frame.lab_add]
  have pulse : (s.frame.lab (s.sound i, 0)).b = s.α*s.ct * s.sound i := by
    change s.α * (s.ct * s.sound i + s.cz * 0) = _
    ring
  exact (add_right_comm _ _ _).trans
    (congrArg (fun v => (s.frame.lab (b.charge m.word)).b + v + _) pulse.symm)

theorem maskU (m i) :
    z.uMark.mask m i = KC.I * ((s.frame.lab (freq s b m i)).q : KC) := by
  rw [uMark, Mark.mask_rot, axis_word, freq, Frame.lab_add]
  have q : (s.frame.lab (s.sound i, 0)).q = 0 := mul_zero _
  change _ = _ * (((s.frame.lab (b.charge m.word)).q + (s.frame.lab (s.sound i, 0)).q : K) : KC)
  rw [q, add_zero]

variable [ArcTheory] [ElemTheory]

theorem D_plume (m) (i : Fin 4) (X) :
    Cal.D i (plume s z.v m) X =
      plume s z.v m X * KC.I *
      ((s.frame.t (Pi.single i 1) * z.v.rate s m.word (s.frame.t X) : K) : KC) := by
  have hol := (z.motion.uniform_phase m.word).holAt (s.frame.t X)
  have t : HasDifZ s.frame.t X (Pi.single i 1) _ := .linear .id s.frame.tLin
  have h := (t.comp hol).phase
  rw [hol.difZ_eq_smul, z.motion.slope] at h
  exact h.difZ

variable {x : Slip b σ} {e : ℤˣ} {X : K4}

/-- Differentiating the metric term in a toric direction. -/
theorem D_shard {k : Fin 4} (e) (hd : x.1.1.size ≤ n) {r : K}
    (h : k = 1 ∧ r = (s.frame.lab (freq s b x.1.2 x.2)).q ∨
      k = 0 ∧ r = (s.frame.lab (freq s b x.1.2 x.2)).b) (X) :
    Cal.D k (z.shard e x) X =
      (KC.I * ((r + s.frame.t (Pi.single k 1) * z.v.rate s x.1.2.word (s.frame.t X) : K) : KC)) •
        z.shard e x X := by
  let p := plume s z.v x.1.2
  let f := z.T.g e x.1.1 x.1.2 x.2
  have d : Cal.D k f X = (KC.I * (r : KC)) • f X := by
    have flo := (z.story.metric.cane e _ hd x.1.2 x.2).flo
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact flo.D_U X
    · exact flo.D_Y X
  have hol : HolAt p X := (uniform_plume z.hs z.motion le_rfl _).holAt X
  have hol' : HolAt f X := (z.story.metric.width e _ hd _ _).holAt X
  have deriv : Cal.D k (z.shard e x) X = Cal.D k p X • f X + p X • Cal.D k f X :=
    hol.difZ_smul' hol' _
  rw [deriv, d, D_plume, ← mul_smul, ← add_smul, KC.ofK_add]
  change _ = _ • p X • f X
  rw [← mul_smul]
  unfold p
  exact congrArg (· • f X) (by ring)

theorem U_shard (e) (hd : x.1.1.size ≤ n) (X) :
    Cal.D 1 (z.shard e x) X = z.uMark.mask x.1.2 x.2 • z.shard e x X := by
  have t : s.frame.t (Pi.single 1 1) = 0 := by simp [Frame.t]
  rw [z.D_shard e hd (.inl ⟨rfl,rfl⟩), t, zero_mul, add_zero, maskU]

theorem Y_shard (e) (hd : x.1.1.size ≤ n) (X) :
    Cal.D 0 (z.shard e x) X =
      (z.yMark.hue x.1.2 x.2 + KC.I * (z.jitter x.1.2 X : KC)) • z.shard e x X := by
  have t : s.frame.t (Pi.single 0 1) = s.α * s.ct := by simp [Frame.t, Stage.frame]
  rw [z.D_shard e hd (.inr ⟨rfl,rfl⟩), t, Mark.hue, chargeY, ← mul_add, ← KC.ofK_add]
  rw [jitter, add_assoc, ← mul_add, add_sub_cancel]

/-! ## Per-slip error for Y -/

theorem Y_soft_zero (e) (hd : x.1.1.size ≤ n) (hm : b.Clear x.1.2)
    (h : x.2 + b.cue x.1.2 = 0) (X) :
    Cal.D 0 (z.shard e x) X = 0 := by
  have lab : (s.frame.lab (0,0)).b = 0 := by
    change _ * (_ * 0 + _ * 0) = 0
    rw [mul_zero, mul_zero, add_zero, mul_zero]
  rw [z.D_shard e hd (.inr ⟨rfl,rfl⟩), freq_clear z.hb hm, h, s.sound_zero, lab,
    z.valid.rate_clear hm, mul_zero, add_zero, KC.ofK_zero, mul_zero, zero_smul]

theorem Y_slip (hd : x.1.1.size ≤ n) (hx : X ∈ zone s c e) :
    Price (s.fy (s.v 231.21) + x.1.2.card*s.volume)
      (Cal.D 0 (z.shard e x) X - z.yMark.mask x.1.2 x.2 • z.shard e x X) := by
  by_cases silent : z.T.g e x.1.1 x.1.2 x.2 = 0
  · have v : z.shard e x X = 0 := by simp only [shard, term, silent, Pi.zero_apply, smul_zero]
    rw [z.Y_shard e hd, v, smul_zero, smul_zero, sub_self]
    exact .zero
  obtain ⟨card,tick⟩ := z.story.metric.fits e _ hd _ _ silent
  rw [Mark.mask]
  split
  · rename_i hm
    rw [zero_smul, sub_zero]
    by_cases zero : x.2 + b.cue x.1.2 = 0
    · rw [Y_soft_zero z e hd hm zero]
      exact .zero
    rw [z.Y_shard e hd, jitter, z.valid.rate_clear hm, z.valid.dc_clear hm, sub_self, mul_zero,
      KC.ofK_zero, mul_zero, add_zero]
    refine ((z.yMark.price_hue z.hs tick _).smul ((price_plume ..).smul
      (z.high _ hd _ _ hm zero e X hx))).mono ?_
    rw [zero_add, ← add_assoc]
    exact add_le_add_left (by xpay s.weight_pos []) _
  · rename_i hm
    have nz : x.1.1 ≠ 0 := by
      intro h
      have g : x.1.2 = 0 := Multiset.card_eq_zero.mp (by simpa [h] using card)
      exact hm (g ▸ .zero)
    rw [z.Y_shard e hd, add_smul, add_sub_cancel_left]
    refine ((Price.I.mul ((slope_price z.hs).mul (z.motion.weak ..)).ofK).smul
      ((price_plume ..).smul (z.wage _ hd nz _ _ e X hx))).mono ?_
    rw [zero_add, zero_add, ← add_assoc _ (s.fy (s.v 219))]
    exact add_le_add_left (by xpay s.weight_pos []) _

/-! ## Putting in the cutoffs -/

omit [ArcTheory] [ElemTheory] in
theorem flash_diagonal (h : z.Window) (w : Mark s b)
    (hd : x ∈ (rolls s b σ n).set) (e X) :
    z.flash w e x X = shutter s e X • w.mask x.1.2 x.2 • z.shard e x X := by
  by_cases hm : b.Clear x.1.2
  · simp only [flash, Mark.mask, ite_eq_left hm, zero_smul, smul_zero]
  by_cases van : z.T.g e x.1.1 x.1.2 x.2 X = 0
  · simp only [shard, flash, term, van, smul_zero]
  rw [flash, h e x hd hm _ van, smul_comm]

theorem U_flash (h : z.Window) (hd : x ∈ (rolls s b σ n).set) (e X) :
    shutter s e X • Cal.D 1 (z.shard e x) X = z.flash z.uMark e x X := by
  rw [z.U_shard e hd.1.1, z.flash_diagonal h _ hd]

theorem Y_flash (h : z.Window) (hd : x ∈ (rolls s b σ n).set) (e)
    (hx : X ∈ c.lowΩ s) :
    Price (s.fy (s.v 231.21) + x.1.2.card*s.volume)
      (shutter s e X • Cal.D 0 (z.shard e x) X - z.flash z.yMark e x X) := by
  rw [z.flash_diagonal h _ hd, ← smul_sub]
  by_cases g : shutter s e X = 0
  · rw [g, zero_smul]; exact .zero
  · exact ((shutter_price ..).smul (z.Y_slip hd.1.1 ⟨hx,allows_of_shutter g⟩)).mono
      (zero_add _).ge

/-! ## Both variations -/

omit [ArcTheory] [ElemTheory] in
theorem shard_palette (e) : Palette (fee s) (z.shard e) (rolls s b σ n).set :=
  z.story.metric.rolls z.hs z.motion e

omit [ArcTheory] [ElemTheory] in
theorem shard_width (e) (x) (hd : x ∈ (rolls s b σ n).set) :
    UniformZ (fee s) (z.shard e x) :=
  ⟨((z.shard_palette e).reg hd).lifts,(z.shard_palette e).hol x hd⟩

variable [IntegrationTheory] [GenericTheory]

omit [ArcTheory] [ElemTheory] in
theorem D_half (e X k) :
    Cal.D k (z.sheets.h e) X = ∫ᶻ x, Cal.D k (z.shard e x) X ∂rolls s b σ n := by
  have g : z.sheets.h e = fun X => ∫ᶻ x, z.shard e x X ∂rolls s b σ n :=
    funext (send_term _ _)
  rw [g]
  exact D_integral (z.shard_palette e).rows (z.shard_width e) X k

open Filter in
omit [ElemTheory] in
theorem D_both {k : Fin 4} (hk : k = 0 ∨ k = 1) (hx : X ∈ c.lowΩ s) :
    Cal.D k z.sheets.g X = ∑ e, shutter s e X • Cal.D k (z.sheets.h e) X := by
  have ev : z.sheets.g =ᶠ[nhdsZ X] splice s z.sheets.h :=
    mem_of_superset (disc_mem_nhdsZ _) fun Y hy =>
      z.ready.opening.splice (z.chart.inside.span.thick X hx hy)
  refine (difZ_congr ev _).trans ?_
  have two : Finset.univ = ({-1,1} : Finset ℤˣ) := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (Int.units_eq_one_or e).symm
  rw [two, Finset.sum_pair (by decide)]
  exact splice_difZ s z.sheets.h (fun e => (z.ready.uniform e).holAt X) k hk

theorem axle_derivative (h : z.Window) (hx : X ∈ c.lowΩ s) :
    Cal.D 1 z.sheets.g X = z.lamp z.uMark X := by
  rw [z.D_both (.inr rfl) hx, lamp, Finset.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [D_half, ← integralZ_smul, shade]
  exact integralZ_congr fun _ hd => z.U_flash h hd _ _

theorem time_derivative [TransferTheory] [FilterTheory] (h : z.Window) (hx : X ∈ c.lowΩ s) :
    Price (s.fy (s.v 231.20)) (Cal.D 0 z.sheets.g X - z.lamp z.yMark X) := by
  rw [z.D_both (.inl rfl) hx, lamp, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Price.sum fun e _ => ?_
  rw [D_half, ← integralZ_smul, shade, ← integralZ_sub]
  refine (price_rolls z.hb ?_ (fun _ hd => z.Y_flash h hd e hx)).mono (by xpay s.weight_pos [])
  exact (((LiftsOn.const (shutter s e X)).smul
    (D_family (z.shard_palette e).rows (z.shard_width e) 0)).sub (z.lifts_flash z.yMark e)).comp
      (f := fun x => (x,X)) (.pair .id (.const X)) fun _ hx => ⟨hx,trivial⟩

/-! ## Closing the price bootstrap -/

/-- Geometric support plus pin calculus. These are the remaining
inputs to conclude recovery. -/
structure Lens : Prop where
  turns : z.Turns
  window : z.Window
  split (e : ℤˣ) : Recoil.Split s (zone s c e) (z.sheets.D e) (z.hard e)
  price (a) (X : K4) : Price (-s.fy (s.v 230.85)) (z.flag a X)
  lifts : Lifts (Function.uncurry z.flag)
  read (w : Mark s b) (a) {k} : CalmBeat s k →
    pairTest s k (z.flag a) (z.lamp w) = w.hue {a} k * z.r.strike a k

variable [TransferTheory] [FilterTheory]
variable {z} (h : z.Lens)

include h

theorem Lens.focus : z.Focus where
  axial _ hx := z.axle_derivative h.window (z.chart.strip_low hx)
  temporal _ hx := z.time_derivative h.window (z.chart.strip_low hx)
  lifts := h.lifts
  read := h.read

variable [RawTheory] [RecoveryKit] [Soft.Test] [Soft.Edge] [ProfileTheory]

/-- ADS jbelt recovery bootstrap. The input at price `p` is simultaneous:
through-residual, middle mismatch and slot residuals.
-/
theorem Lens.step {p} (hz : z.Level p) (hp : p ≤ 40.6*c.p) :
    z.Level (p + s.fy (s.v 210)) := by
  have slots := (h.focus.quiet hz hp).slots
  refine ⟨z.ready.step (z.seam h.turns) hp hz.toPaid ?_, fun a k =>
    (slots a k).mono (add_le_add_right (by xpay s.weight_pos []) _)⟩
  obtain ⟨v, fl⟩ := z.ready.flow hp hz.toPaid
  refine fun e => z.ready.defect hp hz.toPaid fl (h.focus.leak hz hp fl) (h.split e) ?_ ?_
  · intro X hx
    rw [z.keep_soft hx]
    exact Price.zero
  · intro X hx
    have liftX : Lifts (fun a => z.flag a X) := (LiftsOn.id.pair (.const X)).post h.lifts
    rw [z.hard_pages liftX hx]
    refine (z.pages_price liftX slots (fun a => h.price a X)).mono ?_
    rw [add_assoc p (s.fy (s.v 231.10)), add_left_comm _ p]
    exact add_le_add_right (by xpay s.weight_pos []) _

theorem Lens.recovered : z.Level (40.6*c.p) := by
  by_contra bad
  have small {q} (hq : z.Level q) : q < 40.6*c.p :=
    lt_of_not_ge fun e => bad (hq.mono e)
  obtain ⟨p,hp⟩ := z.start
  have reach (i : ℕ) : z.Level (p + i * s.fy (s.v 210)) := by
    induction i with
    | zero => simpa only [Nat.cast_zero, zero_mul, add_zero]
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact h.step ih (small ih).le
  obtain ⟨i,hi⟩ := exists_nat_gt ((40.6*c.p-p)/s.fy (s.v 210))
  rw [div_lt_iff₀ (by xpay s.weight_pos [])] at hi
  linarith only [hi, small (reach i)]

theorem Lens.trail : Raw.PriceOn (c.lowTrail s) (40.55*c.p) z.F0 := by
  refine (z.earns.cash h.recovered.bulk).mono ?_
  linarith only [z.room, show 0 ≤ s.fy 10 by xpay s.weight_pos [],
    show s.fy 10 ≤ s.fy (s.v 232) by xpay s.weight_pos []]

end Press

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery
