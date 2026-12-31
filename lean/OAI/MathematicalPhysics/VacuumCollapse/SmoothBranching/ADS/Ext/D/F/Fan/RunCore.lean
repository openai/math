module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.BoothCodec

/-!
# Final fan: the hard-sector solve

Part of ADS demit (and F §F.1). Here we work at the last splitting
station of an Era — many sectors have to be solved in sequence, but
we provide a generic linear solve, over the fixed background on the
fan, with properties to handle that sequencing and summation. We work
in Cartesian coordinates (with the parameters including passive clocks);
see also the boosted axial table amplitudes of Booth.Codec. Only the
two hard sectors: oscillatory in the clock variables with zero axial
number, and nonzero axial.

* `Launch` – incident legs at the new frequency
* `Seal` – records obstructions on the old rays, in two polarizations
  and at the normalization appropriate to the final control step
* `Sale` – sharp properties of the output, including coatom and
  coupling formulas
* `Ax.Good`, `Radio.Good` – solves in both sectors and recovery
* Interface: `Roll`
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide E.Place
open scoped Matrix

namespace SetUp

open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] (p : SetUp)

/-- Allowance for a solve. -/
abbrev tariff : ℝ := p.t.f * Design.c 190

/-- Useful accuracy for the TT and polarization formulas. -/
abbrev bonus : ℝ := 1e-30 * p.t.db

abbrev Lane := SW.Lane KC

/-! ## Launch -/

/-- T, v, ξ, η, offset. -/
abbrev Row := KV 5

def row : Fin 5 → ℝ :=
  ![time p.t.y, time p.t.y, width p.t.y, width₂ p.t.y, width p.t.y]

/-- Independent positive-leg launch profiles. Also launch their
conjugates on the flipped clauses. (Positive refers to the leg
count, not the signed frequency.) -/
abbrev Launch := p.S.Tx → Leg → Row → Lane

def Quiet (a : p.Launch) (c : p.S.Clause) : Prop :=
  ∀ t i (n : ℤ), n.natAbs = 1 → p.S.Pure c t i n → a t i = 0

def remove (t : p.S.Tx) (i : Leg) (z : Row) : KC :=
  if i = second then KC.wave (-(p.S.keyFreq p.t.y t (z 3) * z 4)) else 1

structure Launched (a : p.Launch) : Prop where
  bounded : ∃ q, Price q a
  lifts (i) : Lifts (fun z : p.S.Tx × Row => a z.1 i z.2)
  support {t i z} : a t i z ≠ 0 → p.S.Foot p.t.y t i (z 2) (z 3) (z 4)
  refrain {u v} : p.refrain u v → ∀ t i z, a t i (z + ![u,v,0,0,0]) = a t i z
  hol (t i z) : Hol (fun y => p.remove t i y • a t i y) (box p.row z)
  mark {t z} : a t mark z ≠ 0 → Price (-width p.t.y) (p.S.keyFreq p.t.y t (z 3))

def startRow (t : p.S.Tx) (i : Leg) (w : Air) : Row :=
  ![w 0,w 1,w 2,w 3,p.S.offset t i (stub w)]

/-! ## Seal -/

/-- T, v, ξ, offset. -/
abbrev Coupon := KV 4

def coupon : Fin 4 → ℝ := ![time p.t.y, time p.t.y, width p.t.y, width p.t.y]

/-- Polarization obstruction on the old clauses. -/
abbrev Seal := p.S.Clause → Coupon → Lane

structure Sealed (s : p.Seal) : Prop where
  bounded : ∃ q, Price q s
  lifts : Lifts (Function.uncurry s)
  support {c z} : s c z ≠ 0 → p.S.atTx c = none ∧ p.t.Foot (p.S.ray c) (z 2) (z 3)
  refrain {u v} : p.refrain u v → ∀ c z, s c (z + ![u,v,0,0]) = s c z
  hol (c z) : Hol (s c) (box p.coupon z)

def SealPair (s s' : p.Seal) : Prop :=
  ∀ c z i, conj (s c z i) = s' (p.S.flip c) z i

def redeem (c : p.S.Clause) (z : Coupon) (s η : K) : Air :=
  ![z 0,z 1,z 2,η,p.t.oldX (p.S.ray c) (z 3) s,s]

/-! ## Normalizations and model responses -/

def Ω (c : p.S.Clause) : K := p.S.scale (p.S.ray c)

/-- Signed frequency ratio (paid residual wave over common base
scale) in the negative-leg coatom case. -/
def ratio (c : p.S.Clause) (t : p.S.Tx) (i : Leg) : K :=
  2*K.pi * ((p.S.phase c).energy + (p.S.wave t i).energy) / p.Ω c

def vol (c : p.S.Clause) (w : Air) : K := (p.stagePlate c).vol (stub w)

/-- Source in the common normalization. -/
def due (f : Braid) : p.Amp := fun c w =>
  ((p.Ω c : KC)^2 * p.vol c w)⁻¹ • p.codeF f c w

def kRate : K := mon (-extra p.t.y - slit p.t.y)

/-- Old source, in traveling coordinates and with additional
normalization. Only the mean in the second clock. -/
def wind (f : Braid) (c : p.S.Clause) (z : Coupon) (s : K) : KM :=
  ∫ᶻ η, (↑(p.kRate * (p.t.energy c / p.Ω c)) : KC) • p.due f c (p.redeem c z s η) ∂unitZ

def pol (t : p.S.Tx) (i : Leg) (j : Fin 2) : KM :=
  Pane.cm (Gen.pol 1 1 (p.S.trans t i) j)

/-- Virtual mixed response. -/
def counter (t : p.S.Tx) (count : Charge) (F : KM) : KM :=
  let k := Pane.cv (p.S.chord t count)
  let g := Pane.cm Stage.flat
  (-SW.virtual g k (Pi.single 0 (k 0)⁻¹) (SW.sq g k)⁻¹ F)

/-- Coatom response (after multiplying by ratio). -/
def uptick (t : p.S.Tx) (i : Leg) (F : KM) : KM :=
  SW.writeTT (p.pol t i) fun j =>
    EE.pair (p.pol t i j) F / (4 * p.S.delta t i)

/-- Old receipt formula. -/
def returns (r : p.C.Ray) (F : K → KM) : Lane := fun j =>
  KC.I / (4 * p.S.payRow r j) *
    ∫ᶻ s, EE.pair (Pane.cm (Stage.screen p.C r j)) (F s) ∂volumeZ

/-! ## Sale -/

/-- Where we are at or with positive clearance from the floor
(zero depth) and still at work; no taper loss. -/
def Bright (c : p.S.Clause) (w : Air) : Prop :=
  stub w ∈ Glass.patch ∧
  p.scene.workX ((p.pane c).port (stub w) 2) ∧ 0 ≤ (p.pane c).port (stub w) 2

structure Sale (f : Braid) (a : p.Launch) (y : Braid) (s : p.Seal) : Prop where
  hard : p.AxHard y
  sealed : p.Sealed s
  quiet {c} : p.codeF f c = 0 → p.Quiet a c → p.codeY y c = 0 ∧ s c = 0
  price {q} : Price q f → Price q a →
    Price (q-p.tariff) y ∧ Price (q-p.tariff) s

  due_lifts (c) : Lifts (p.due f c)
  pure {c t i q} :
    p.S.Pure c t i 1 → p.codeF f c = 0 → Price q (a t i) →
    ∀ w, Price q (p.codeY y c w) ∧
      ∃ z : Lane, Price q z ∧ Price (q+p.bonus) (p.codeY y c w - SW.writeTT (p.pol t i) z) ∧
        (p.Bright c w → Price (q + 0.2 * tilt p.t.y) (z - a t i (p.startRow t i w)))
  mixed {c t q} :
    p.S.Mixed c → p.S.atTx c = some t → Price q (p.due f c) →
    ∀ w, Price q (p.codeY y c w) ∧
      Price (q+p.bonus) (p.codeY y c w - p.counter t (p.S.key c) (p.due f c w))
  aligned {c t i q} :
    p.S.Along c t i (-1) → ¬p.S.Pure c t i (-1) → Price q (p.due f c) →
    ∀ w, Price q ((p.ratio c t i : KC) • p.codeY y c w) ∧
      Price (q+p.bonus) ((p.ratio c t i : KC) • p.codeY y c w - p.uptick t i (p.due f c w))
  receipt {c q} :
    p.S.atTx c = none → Price q (p.wind f c) →
    ∀ z, Price (q + 5 * tilt p.t.y) (s c z - p.returns (p.S.ray c) (p.wind f c z))

/-! ## Interface -/

/-- Observing a stationary amplitude table with passive clocks set.
Used also when computing jets for the algebra of proper tags. -/
def ells (c : p.S.Clause) (r : KV 2) (z : K4) := r + p.clock ((p.pane c).port z)

def Grounded (c : p.S.Clause) (r : KV 2) (z : K4) : Prop :=
  p.Site c (p.ells c r z 0) (p.ells c r z 1) z

def listenAt (c : p.S.Clause) (r : KV 2) (v : K) (z : K4) : Air :=
  p.air c v (p.ells c r z 0) (p.ells c r z 1) z

/-- Axial solver, and balance sheet predicate at a residual. -/
structure Ax where
  solve : Braid → p.Launch → Braid
  «seal» : Braid → p.Launch → p.Seal
  Valid : Braid → p.Seal → Prop

variable {p} in
structure Ax.Good (x : p.Ax) : Prop where
  sale {f a} :
    p.AxHard f → p.Launched a → p.Sale f a (x.solve f a) (x.seal f a)
  pair {f g a} :
    p.AxHard f → p.AxHard g → p.Launched a → Pict.Pair f g →
      Pict.Pair (x.solve f a) (x.solve g a) ∧ p.SealPair (x.seal f a) (x.seal g a)
  valid {f a} :
    p.AxHard f → p.Launched a → x.Valid (f + p.L (x.solve f a)) (x.seal f a)
  zero : x.Valid 0 0
  add {f g s t} : x.Valid f s → x.Valid g t → x.Valid (f+g) (s+t)
  recover {f s q} :
    x.Valid f s → p.Div (q+100*p.b.tax) f → Price (q+100*p.b.tax) s →
    p.ROI (q+p.b.tax) f

  locate {A c r z} :
    p.Grounded c r z → p.Packed A → ∀ v,
      (∀ z' ∈ disc (0.018*p.t.db) z, p.Grounded c r z') ∧
      Hol (A c ∘ p.listenAt c r v) (disc (0.018*p.t.db) z)

/-- Clock solver; no seal required. -/
structure Radio (p : SetUp) where
  solve : Braid → Braid
  Valid : Braid → Prop

variable {p} in
structure Radio.Good (x : p.Radio) : Prop where
  hard {f} : p.ClockHard f → p.ClockHard (x.solve f)
  price {f q} : p.ClockHard f → Price q f → Price (q-p.tariff) (x.solve f)
  pair {f g} : p.ClockHard f → p.ClockHard g → Pict.Pair f g →
    Pict.Pair (x.solve f) (x.solve g)
  valid {f} : p.ClockHard f → x.Valid (f + p.L (x.solve f))
  zero : x.Valid 0
  add {f g} : x.Valid f → x.Valid g → x.Valid (f+g)
  recover {f q} : x.Valid f → p.Div (q+100*p.b.tax) f → p.ROI (q+p.b.tax) f

/-! ## Convenience lemmas -/

variable {p} {ι : Type*}

theorem Launched.zero : p.Launched 0 where
  bounded := ⟨0,.zero⟩
  lifts _ := .const _
  support e := (e rfl).elim
  refrain _ _ _ _ := rfl
  hol _ _ _ := by simp; exact .const _
  mark e := (e rfl).elim

theorem quiet_zero (c : p.S.Clause) : p.Quiet 0 c := fun _ _ _ _ _ => rfl

theorem Sealed.zero : p.Sealed 0 where
  bounded := ⟨0,.zero⟩
  lifts := .const _
  support e := (e rfl).elim
  refrain _ _ _ := rfl
  hol _ _ := .const _

theorem Sealed.add {s t} (hs : p.Sealed s) (ht : p.Sealed t) : p.Sealed (s + t) where
  bounded := by
    obtain ⟨_,u⟩ := hs.bounded
    obtain ⟨_,v⟩ := ht.bounded
    exact ⟨_, (u.mono (min_le_left ..)).add (v.mono (min_le_right ..))⟩
  lifts := hs.lifts.add ht.lifts
  support {c z} e := by
    by_cases h : s c z = 0
    · exact ht.support fun k => e (by simp [h,k])
    · exact hs.support h
  refrain h c z := by simp only [Pi.add_apply,hs.refrain h,ht.refrain h]
  hol c z := (hs.hol c z).add (ht.hol c z)

theorem Sealed.sum {s : Finset ι} {t : ι → p.Seal} (h : ∀ i ∈ s, p.Sealed (t i)) :
    p.Sealed (∑ i ∈ s, t i) :=
  Finset.sum_induction _ _ (fun _ _ => Sealed.add) Sealed.zero h

theorem Ax.Good.zero_solve {x : p.Ax} (h : x.Good) (g : p.AxHard 0) :
    x.solve 0 0 = 0 ∧ x.seal 0 0 = 0 := by
  have both q : Price q (x.solve 0 0) ∧ Price q (x.seal 0 0) := by
    rw [← add_sub_cancel_right q p.tariff]
    exact (h.sale g .zero).price .zero .zero
  exact ⟨zero_of_price (fun q => (both q).1), zero_of_price (fun q => (both q).2)⟩

theorem Ax.Good.sum {x : p.Ax} (h : x.Good) {s : Finset ι} {f : ι → Braid} {t : ι → p.Seal}
    (g : ∀ i ∈ s, x.Valid (f i) (t i)) : x.Valid (∑ i ∈ s, f i) (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact h.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.add (g i (by simp)) (ih fun j hj => g j (Finset.mem_insert_of_mem hj))

theorem Radio.Good.zero_solve {x : p.Radio} (h : x.Good) (g : p.ClockHard 0) :
    x.solve 0 = 0 := by
  apply zero_of_price
  intro q
  rw [← add_sub_cancel_right q p.tariff]
  exact h.price g .zero

theorem Radio.Good.sum {x : p.Radio} (h : x.Good) {s : Finset ι} {f : ι → Braid}
    (g : ∀ i ∈ s, x.Valid (f i)) : x.Valid (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => h.add) h.zero g

end SetUp

class Broadcast [Request] [Design] [Forecast] [Block] : Prop where
  run [Zoom] {p : SetUp} : p.OK → ∃ r : p.Radio, r.Good

class Roll [Request] [Design] [Forecast] [Block] : Prop where
  run [Zoom] {p : SetUp} : p.OK → (∃ x : p.Ax, x.Good) ∧ (∃ r : p.Radio, r.Good)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
