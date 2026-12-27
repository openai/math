module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Upgrade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Pot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Stack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Unlock

noncomputable section

/-!
Marker: an integer high-order tagged token for one bit, with
an economic right of recovery (payback). Used at slack places in
a dyadic round, together with a prefix gate.

This is where the marker/token recursion meets potential estimates.
From the stock of the bit stack, pay a small amount for the gate
that upgrades the secondary tags. Option to probe the primary tag
any time down the line, at a different entropy price than at the start.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open NumberField

variable {F K A B L : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
    {β : Basis K} {g : K →ₐ[ℚ] F} {C : ℕ} {R : ℝ} {v : FPlace F}

namespace Spin
variable (w : Spin C R)

@[expose] public section

def M : ℕ := 2 ^ (w.m * w.v)

lemma M_pos : 0 < w.M := pow_pos (by decide) _

def now (X : Stock F A) := X.pot w.e w.a w.P'
def later (X : Stock F A) := X.pot w.e w.a w.P

def ticket := C * (1+w.P')/w.Q - (w.P' - w.P) * Real.log 2

/-- Pay now and get paid back later. On any descendant stock Z one
can make the ancestor symbol agree on quiet pairs persistently,
paying back the now-potential up to a ticket amount `t`. -/
def Payback (X : Stock F A) (v : FPlace F) (t : ℝ) : Prop :=
  ∀ {B : Type} {Z : Stock F B} {q : B → A}, X.Yields w.e Z q →
    ∃ Y : Stock F B, Z.Yields w.e Y id ∧
      (∀ {B' : Type} {U : Stock F B'} {p : B' → B}, Y.Yields w.e U p → U.Agree w.e v (q ∘ p)) ∧
      w.later Y + w.now X ≤ w.later Z + t

structure Marker (g : K →ₐ[ℚ] F) (v : FPlace F) where
  Card : Type
  X : Stock F Card
  bit : Card → Fin 2
  t : Card → ℤ
  ready : X.Ready w.e
  tag : X.Tagged w.e g w.J w.m (fun x => t x)
  width : ∀ x ∈ X.values, |(t x : ℝ) - w.M * (bit x).val| ≤ w.M / (w.Q : ℝ)
  quiet {B : Type} {Z : Stock F B} {q : B → Card} :
    X.Yields w.e Z q → Z.Agree w.e v (fun b => t (q b) - w.M * (bit (q b)).val)
  recover {B : Type} {Z : Stock F B} {q : B → Card} :
    X.Yields w.e Z q → Z.Agree w.e v (bit ∘ q) → Z.Agree w.e v q
  pay : w.Payback X v w.ticket

lemma now_upgrade {X : Stock F A} {Y : Stock F B} {p} {t}
    (h : X.Upgrade w.e Y p t) :
    w.now Y ≤ w.now X + w.P' * t := by
  unfold now Stock.pot
  linarith only [mul_le_mul_of_nonneg_left h.height w.pos.le,
    mul_le_mul_of_nonneg_left h.entropy (w.prices.1.trans w.prices.2)]

lemma Qge : (1:ℝ) ≤ w.Q := by exact_mod_cast w.qpos

lemma Qpos : (0:ℝ) < w.Q := zero_lt_one.trans_le w.Qge

end

namespace Marker
open Gates Gates.Token Real

abbrev Seats := {s // Paid s}

local instance : Fintype Seats :=
  ((Set.finite_Iio (1000000:ℕ)).subset (t := {s | Paid s}) (fun _ h => h.2)).fintype
local notation "T" => (1000000 : ℝ)

/-- Each token window fits inside a secondary octave. -/
lemma bands :
    ∃ (I : Band) (L : Option Seats → ℝ),
      0 < L none ∧ w.a / L none = T ∧ (∀ s, L none < L (some s)) ∧
      w.J.sub (window (root w.m) I) ∧
      ∀ s : Seats, ∀ B : Band, B.a = L (some s) → 2*B.a < B.b →
        (window s.val I).Inside B := by
  obtain ⟨k,mild,eq⟩ := w.mild
  let I := stretch (w.a/10000000) k
  have ap := w.pos
  have sm : 0 < w.a/10000000 := by positivity
  have ia : 0.3*(w.a/10000000) ≤ I.a := by
    rw [stretch_a sm,mul_comm]
    exact mul_le_mul_of_nonneg_left mild.lower sm.le
  have ib : I.b ≤ 1.95*I.a := by
    rw [stretch_b sm,stretch_a sm,mul_left_comm]
    exact mul_le_mul_of_nonneg_left mild.ratio sm.le
  have many (s : Seats) : (10000 : ℝ) ≤ s.val := Nat.ofNat_le_cast.mpr s.prop.1
  refine ⟨I, (fun | none => w.a/T | some s => 0.99 * s.val * I.a),
    by positivity, by field_simp, ?_, ?_, ?_⟩
  · intro s
    linarith only [ia,mul_le_mul_of_nonneg_right (many s) I.pos.le,ap]
  · have ar := root_active w.m_pos
    have mp := mul_pos (Nat.cast_pos.mpr w.m_pos) ap
    rw [eq,Band.sub,window_a ar,window_b ar,stretch_a mp,stretch_b mp,
      stretch_a sm,stretch_b sm,root]
    push_cast
    constructor
    · linarith only [mul_pos ap k.pos]
    · linarith only [mul_pos ap k.pos_b]
  · intro s B b wide
    dsimp only at b
    have h := mul_le_mul_of_nonneg_right (many s) I.pos.le
    constructor
    · rw [window_a s.prop.1]
      linarith only [b,h,I.pos]
    · rw [window_b s.prop.1]
      linarith only [b,wide,h,ib,I.pos,
        mul_le_mul_of_nonneg_left ib (Nat.cast_nonneg s.val)]

local notation "N" => Fintype.card (Option Seats)

def floorCost := (N + tokenCost + 10) * 10000000

def D := w.Q ^ (tokenCost+1)
def primary := D w * w.Q^3

lemma dp : 0 < D w := pow_pos w.qpos _

lemma even (i : Option Seats) : 2 ∣ Stack.amp (D w) w.Q i := by
  have q : 2 ∣ w.Q := dvd_pow_self 2 w.rp.ne'
  have d : 2 ∣ D w := q.trans (dvd_pow_self _ (by omega))
  cases i
  · exact dvd_mul_of_dvd_left d _
  · exact d

lemma prim : primary w = w.Q^(tokenCost+1+3) := (pow_add ..).symm

lemma dyadic : ∃ k : ℕ, primary w = 2^k :=
  ⟨_,(prim w).trans (pow_mul ..).symm⟩

lemma taxes {n t c : ℕ} (h : (n+t+10)*10000000 ≤ c) :
    (t+1)*10000000 ≤ c ∧ 1000000*n ≤ c ∧ t ≤ c ∧ 10000 ≤ c ∧
    1000000*(t+5) ≤ c ∧ (n+1)*(3*1000000+1) ≤ c := by omega

variable (hc : floorCost ≤ C) (hn : 0 < w.n)
include hc hn

lemma clears : D w ^ root w.m ∣ w.M := by
  have limit := (taxes hc).1
  unfold D root M Q
  rw [← pow_mul, ← pow_mul]
  apply pow_dvd_pow
  calc
    _ = w.m * (((tokenCost+1)*10000000) * w.r) := by ring
    _ ≤ w.m * (C * w.r) := by gcongr
    _ ≤ _ := Nat.mul_le_mul_left _ (w.earn hn).1

omit hc hn in
lemma dSize : (w.Q : ℝ)^tokenCost ≤ D w := by
  rw [D,Nat.cast_pow]
  exact pow_le_pow_right₀ w.Qge (Nat.le_succ _)

omit hc hn in
lemma log_size : log w.Q ≤ w.r := by
  rw [w.qval,log_pow]
  apply mul_le_of_le_one_right (by positivity)
  linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

lemma budget : T * (N * log w.Q) ≤ w.P' := by
  have limit := (taxes hc).2.1
  rw [← mul_assoc]
  refine le_trans ?_ ((w.earn hn).2.trans w.prices.2)
  exact mul_le_mul (by exact_mod_cast limit) (log_size w) (log_nonneg w.Qge) (by positivity)

lemma probe_budget : T * (log w.Q + log (primary w)) ≤ w.P := by
  have limit := (taxes hc).2.2.2.2.1
  rw [prim,Nat.cast_pow,log_pow]
  push_cast
  refine le_trans ?_ (w.earn hn).2
  calc
    _ = (T * (tokenCost + 5)) * log w.Q := by ring
    _ ≤ C * (w.r : ℝ) :=
      mul_le_mul (by exact_mod_cast limit) (log_size w) (log_nonneg w.Qge) (by positivity)

omit hn in
lemma paid {x y z u b : ℝ}
    (stack : x ≤ T * b - w.P' * log 2 + N * (3*T+1)/w.Q)
    (upgrade : y ≤ x + w.P' * (1/w.Q))
    (probe : u ≤ z + (-T * b + w.P * log 2 + (3*T+1)/w.Q)) :
    u+y ≤ z + w.ticket := by
  have c : (N+1)*(3*T+1) ≤ C := by exact_mod_cast (taxes hc).2.2.2.2.2
  have big : (1:ℝ) ≤ C := by
    exact_mod_cast (show 1 ≤ 10000 by decide).trans (taxes hc).2.2.2.1
  have e := add_le_add c (le_mul_of_one_le_left (w.prices.1.trans w.prices.2) big)
  unfold ticket
  linear_combination stack + upgrade + probe + div_le_div_of_nonneg_right e w.Qpos.le

omit hc hn in section
abbrev StackCard := Stack.A Seats

def startBit (x : StackCard) : ℤ := x.1.val

lemma bit_cases (x : StackCard) : startBit x = 0 ∨ startBit x = 1 := by
  unfold startBit
  exact_mod_cast Stack.cases_two x.1

open scoped Classical in
def padAt (s : ℕ) (x : StackCard) : ℤ :=
  if hs : Paid s then (x.2 (some ⟨s,hs⟩)).val else 0

lemma pad_eq {s : ℕ} (hs : Paid s) (x : StackCard) :
    padAt s x = (x.2 (some ⟨s,hs⟩)).val := by simp [padAt,hs]

lemma small_pad {s : ℕ} (hs : Paid s) (x : StackCard) : |padAt s x| ≤ 1 := by
  rw [pad_eq hs]
  rw [abs_le]; omega
end

lemma build (g : K →ₐ[ℚ] F) (hv : v.p.val = 2) :
    Nonempty (w.Marker g v) := by
  obtain ⟨I,L,pos,ratio,lt,cover,width⟩ := bands w
  obtain ⟨X,B,r,left,pair,cost⟩ := Stack.stock w.e g (dp w) w.qpos w.pos.le
    L pos ratio lt (budget w hc hn)
  have fine : (C : ℝ) ≤ w.Q := w.fine.trans_eq w.qval.symm
  obtain ⟨_,_,tc,big,_⟩ := taxes hc
  obtain ⟨A,Y,f,t,k,wt,target,quiet⟩ :=
    Stock.token (g := g) r w.m_pos
      (le_trans (by exact_mod_cast big) fine) ((Nat.cast_le.mpr tc).trans fine)
      (dSize w) (clears w hc hn) (fun x _ => bit_cases x)
      (fun _ hs x _ => small_pad hs x) I cover (fun s hs => by
        let seat : Seats := ⟨s,hs⟩
        have h := pair (some seat)
        refine ⟨_,width seat _ (left _) h.wide,h.tag.congr ?_⟩
        intro x _
        dsimp only
        rw [pad_eq hs]
        rfl)
  have pad {A'} {Z : Stock F A'} {q : A' → A} (d : Y.Yields w.e Z q) (i) :
      Z.Agree w.e v (fun x => (f (q x)).2 i) :=
    ((pair i).yields (k.toYields.trans d)).agree d.ready (even w i) hv
  have recov {A'} {Z : Stock F A'} {q : A' → A} (d : Y.Yields w.e Z q)
      (a : Z.Agree w.e v (fun x => (f (q x)).1)) : Z.Agree w.e v q :=
    k.recover d (fun u => Prod.ext (a u) (funext fun i => pad d i u))
  refine ⟨⟨A,Y,fun x => (f x).1,t,k.ready,target,?_,?_,fun d a => recov d a,?_⟩⟩
  · simpa [startBit] using wt
  · intro _ Z q d
    refine quiet d (fun s hs u => ?_)
    dsimp only [Function.comp_apply]
    rw [pad_eq hs,pad_eq hs]
    exact congrArg (fun i => (i.val : ℤ)) (pad d (some ⟨s,hs⟩) u)
  · intro A' Z q d
    obtain ⟨U,u,a,c⟩ := ((pair none).yields (k.toYields.trans d)).probe
      d.ready (dyadic w) hv w.pos.le w.Qge
      (P := w.P) (by rw [left,ratio]; exact probe_budget w hc hn)
    rw [left,ratio] at c
    exact ⟨U,u,fun e => recov (d.trans (u.trans e)) (a e),
      paid w hc cost (w.now_upgrade k) c⟩

end Marker

public def markerCost : ℕ := Marker.floorCost

public lemma marker (g : K →ₐ[ℚ] F) (hv : v.p.val = 2) (hc : markerCost ≤ C)
    (hn : 0 < w.n) : Nonempty (w.Marker g v) :=
  Marker.build w hc hn g hv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Spin
