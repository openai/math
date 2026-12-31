module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Solver
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketExpression.Syntax


open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PacketExpression
open LocalizedVorticity SDK Book Set
open scoped FastVector

/-! ## Desk -/

abbrev Tape := ℝ → VF

/-- Desk reply: emission and data. -/
@[ext]
structure Report (V : Type*) where
  J : Tape
  data : V

/-- A segment with slot tags X to Y, badge set β,
and auxiliary computation type U → V. -/
structure Desk (X Y : Type) (β U V : Type*) extends Tip Y where
  owner : ℝ → β
  run : Env → (X → VF) → Option Tape → U → Report V

def Accept (c : Caps) (I : Set ℝ) : Option Tape → Prop
  | none => True
  | some q => c.Proxy I q

def Trial (m : Mode) (I : Set ℝ) (q : ℂ → Option Tape) : Prop :=
  q = (fun _ => none) ∨ ∃ v : ℂ → Tape, q = (fun z => some (v z)) ∧ TestTape m I v

theorem Trial.closed {m I} : Trial m I (fun _ => none) := Or.inl rfl
theorem Trial.supply {m I} {q : ℂ → Tape} (h : TestTape m I q) :
    Trial m I (fun z => some (q z)) := Or.inr ⟨_, rfl, h⟩

variable {X Y : Type} {β U V : Type*}

/-- Active environmental charges and profiles. There is no proxy charge
on an actual (closed) run. -/
structure Pass (c : Caps) (E : ℝ) (S : MotionSchedule)
    (e : Env) (f : X → VF) (q : Option Tape) : Prop where
  mild : c.Mild E S.I e
  profiles : c.Profiles E f
  accept : Accept c S.I q

abbrev GlassTest (X : Type*) := Mode → (ℂ → X) → Prop

/-- Standard analytic guarantees, including literal proxy substitution.
All run claims refer to a device-specific input domain, an arbitrary
one (not depending on proxies). -/
structure Warm (c : Caps) (E : ℝ) (D : Desk X Y β U V)
    (ok : U → Prop) (TU : GlassTest U) (TV : GlassTest V) : Prop
    extends Polished c E D.toTip where
  plain {e f q x} : Pass c E D.score e f q → ok x →
    Radiant.Plain c E D.score e (D.run e f q x).J
  pace {e f q x k B} : Pass c E D.score e f q → ok x →
    k ≤ c.depth → B ∈ Icc 1 c.high → Pace D.score.I k B e.w →
    Pace D.score.I k ((c.tax k) ^ 10 * B) (D.run e f q x).J
  test {m e} {f : ℂ → X → VF} {q x} :
    TestEnv m D.score.I e → (∀ i, TestVF m (fun z => f z i)) →
    Trial m D.score.I q → TU m x →
    (∀ z ∈ disk, Pass c E D.score (e z) (f z) (q z)) →
    (∀ z ∈ disk, ok (x z)) →
    TestTape m univ (fun z => (D.run (e z) (f z) (q z) (x z)).J) ∧
      TV m (fun z => (D.run (e z) (f z) (q z) (x z)).data)
  plug {e f x q} : Pass c E D.score e f none → ok x →
    EqOn q (c.proxyOf (D.run e f none x).J) D.score.J →
    D.run e f (some q) x = D.run e f none x
  same {v v'} : EqOn v v' D.score.J →
    ∀ {e f x}, D.run e f (some v) x = D.run e f (some v') x

/-! ## Script and restoration -/

/-- Badges: a bit book or none. -/
abbrev Bulletin (Γ : Ctx) := Option Γ.b.I

variable {Γ : Ctx} {F : Fam}

/-- A script. -/
abbrev Prog (Γ : Ctx) (F : Fam) := (i : F.I) → Expr Γ (F.P i)

/-- Data returned by the run of a script. -/
structure Voice (Γ : Ctx) (F : Fam) where
  vox : Vox Γ
  post : Value F

/-- Data returned by restoration. -/
structure Renew (Γ : Ctx) where
  bits : Value Γ.b
  gain : Value Γ.s

abbrev Script (X Y : Type) (Γ : Ctx) (F : Fam) :=
  Desk X Y (Bulletin Γ) (Value Γ.b) (Voice Γ F)

abbrev Restore (X : Type) (Γ : Ctx) :=
  Desk X X (Bulletin Γ) (Value Γ.b) (Renew Γ)

/-- Output payloads, via script evaluation. -/
def Voice.reply (v : Voice Γ F) (p : Prog Γ F) (s : Value Γ.s) : Value F :=
  fun i j => v.post i j * (p i).eval v.vox s j

def Renew.play (v : Renew Γ) (s : Value Γ.s) : Value Γ.s :=
  fun i j => v.gain i j * s i j

/-- Book values read by semantic tag. -/
def unroll (t : F.Slot ≃ X) (v : Value F) (x : X) : ℂ :=
  v (t.symm x).1 (t.symm x).2

def Ctx.vars (Γ : Ctx) (x : Value Γ.b) (s : Value Γ.s) : Value Γ.family :=
  Sum.rec x s

/-- Payloads by tag. -/
def Ctx.ports (Γ : Ctx) (t : Γ.family.Slot ≃ X) (x : Value Γ.b) (s : Value Γ.s) : X → ℂ :=
  unroll t (Γ.vars x s)

@[simp] theorem unroll_tag (t : F.Slot ≃ X) (v : Value F) (i : F.Slot) :
    unroll t v (t i) = v i.1 i.2 := by
  unfold unroll
  rw [t.symm_apply_apply]

theorem unroll_eq_iff {t : F.Slot ≃ X} {v : Value F} {a : X → ℂ} :
    unroll t v = a ↔ ∀ i j, v i j = a (t ⟨i, j⟩) := by
  rw [funext_iff, ← t.forall_congr_right, Sigma.forall]
  simp

def Ctx.key (Γ : Ctx) (t : Γ.family.Slot ≃ X) (i : Γ.b.I) (j : Γ.b.P i) : X :=
  t ⟨Sum.inl i, j⟩

def Ctx.wire (Γ : Ctx) (t : Γ.family.Slot ≃ X) (i : Γ.s.I) (j : Γ.s.P i) : X :=
  t ⟨Sum.inr i, j⟩

theorem Ctx.ports_eq_iff {t : Γ.family.Slot ≃ X} {x s} {a : X → ℂ} :
    Γ.ports t x s = a ↔
      (∀ i j, x i j = a (Γ.key t i j)) ∧ (∀ i j, s i j = a (Γ.wire t i j)) := by
  rw [ports, unroll_eq_iff]
  refine ⟨fun h => ⟨fun i j => h (.inl i) j, fun i j => h (.inr i) j⟩, ?_⟩
  rintro ⟨hx, hs⟩ i
  cases i
  · exact hx _
  · exact hs _

def FitsBox (r : ℝ) (x : Value F) := ∀ i j, ‖x i j‖ ≤ r

def ApartBy (r : ℝ) (x y : Value F) := ∀ i j, ‖x i j - y i j‖ ≤ r

def Signed (x : Value F) := ∀ i j, x i j = 1 ∨ x i j = -1

/-- `x` is near sign pattern `s`. -/
def Tilt (s x : Value F) := Signed s ∧ ApartBy 0.1 x s

def Latched (x : Value F) := ∃ s, Tilt s x

theorem Tilt.small {s x : Value F} (hx : Tilt s x) : FitsBox 1.1 x := by
  intro i j
  have : ‖s i j‖ ≤ 1 := by rcases hx.1 i j with h | h <;> simp [h]
  exact (norm_close (hx.2 i j) this).trans (by norm_num)

theorem Latched.inside {x : Value F} (hx : Latched x) : FitsBox 1.5 x := by
  obtain ⟨s, h⟩ := hx
  exact fun i j => (h.small i j).trans (by norm_num)

abbrev tolerance (E : ℝ) := E ^ (-0.014 : ℝ)

structure Voice.Fresh (E : ℝ) (x : Value Γ.b) (v : Voice Γ F) : Prop where
  bit : v.vox.bit = x
  close : v.vox.Close (tolerance E)
  post i j : ‖v.post i j - 1‖ ≤ tolerance E

structure Voice.Tested (m : Mode) (v : ℂ → Voice Γ F) : Prop where
  vox : TestVox m (fun z => (v z).vox)
  post : TestValue m (fun z => (v z).post)

structure Renew.Tested (m : Mode) (v : ℂ → Renew Γ) : Prop where
  bits : TestValue m (fun z => (v z).bits)
  gain : TestValue m (fun z => (v z).gain)

/-! ## Privacy -/

/-- Relational privacy, parametrized by which badges are visible.
For example we can test with no visible badges to observe just
the public part of the result.

Open runs only: and, crucially, no privacy through the proxy input.
We compare executions with the *same* environment, inlet profiles
and supplied proxy. No charges: this will hold on all such runs. -/
def Secure (D : Desk X Y β U V)
    (input : (β → Prop) → U → U → Prop)
    (output : (β → Prop) → V → V → Prop) : Prop :=
  ∀ (visible : β → Prop) (e f v) {x y}, input visible x y →
    let r := D.run e f (some v) x
    let s := D.run e f (some v) y
    output visible r.data s.data ∧
    ∀ t, visible (D.owner t) → r.J t = s.J t

def SameBits {Γ : Ctx} (visible : Bulletin Γ → Prop)
    (x y : Value Γ.b) : Prop :=
  ∀ i, visible (some i) → x i = y i

structure Vox.Same (visible : Bulletin Γ → Prop) (v w : Vox Γ) : Prop where
  air : v.toAir = w.toAir
  bit : SameBits visible v.bit w.bit
  multi i : visible (some i) → v.multi i = w.multi i

structure Voice.Same (visible : Bulletin Γ → Prop) (v w : Voice Γ F) : Prop extends
    vox : v.vox.Same visible w.vox where
  post : v.post = w.post

structure Renew.Same (visible : Bulletin Γ → Prop) (v w : Renew Γ) : Prop where
  bits : SameBits visible v.bits w.bits
  gain : v.gain = w.gain

/-! ## Semantics statements -/

/-- Script compiler semantics. -/
structure Scripted (c : Caps) (E : ℝ)
    (inlet : X → R3) (outlet : Y → R3) (tin : Γ.family.Slot ≃ X) (tout : F.Slot ≃ Y)
    (p : Prog Γ F) (D : Script X Y Γ F) : Prop extends
    Warm c E D (FitsBox 1.5) TestValue Voice.Tested where
  secure : Secure D SameBits Voice.Same
  fresh {e f q x} : Pass c E D.score e f q → FitsBox 1.5 x →
    (D.run e f q x).data.Fresh E x
  shadow {e f x s} : Pass c E D.score e f none → FitsBox 1.5 x → FitsBox (c.u 20) s →
    let r := D.run e f none x
    Shadow c D.score (c.cut E inlet) (c.cut E outlet) e (encode f (Γ.ports tin x s))
      (encode (D.profile e) (unroll tout (r.data.reply p s)))
      r.J (c.u 1850) (c.u 65000)

abbrev residue (E : ℝ) := E ^ (-0.013 : ℝ)

/-- Multi-round restoring semantics (in-place). -/
structure Restoration (c : Caps) (E : ℝ)
    (pos : X → R3) (tag : Γ.family.Slot ≃ X) (K : ℕ)
    (drift P G : ℝ) (D : Restore X Γ) : Prop extends
    Warm c E D Latched TestValue Renew.Tested where
  secure : Secure D SameBits Renew.Same
  tilt {e f q x s} : Pass c E D.score e f q → Tilt s x →
    Tilt s (D.run e f q x).data.bits
  bits {e f q x s} : Pass c E D.score e f q → Tilt s x →
    ApartBy (residue E + (1 / 2 : ℝ) ^ K) (D.run e f q x).data.bits s
  gain {e f q x} : Pass c E D.score e f q → Latched x →
    ∀ i j, ‖(D.run e f q x).data.gain i j - 1‖ ≤ drift
  forget {e f g q x y s} : Pass c E D.score e f q → Pass c E D.score e g q →
    Tilt s x → Tilt s y →
    ApartBy ((1 / 2 : ℝ) ^ K) (D.run e f q x).data.bits (D.run e g q y).data.bits
  shadow {e f x s} : Pass c E D.score e f none → Latched x → FitsBox (c.u 10) s →
    let r := D.run e f none x
    Shadow c D.score (c.cut E pos) (c.cut E pos) e (encode f (Γ.ports tag x s))
      (encode (D.profile e) (Γ.ports tag r.data.bits (r.data.play s)))
      r.J P G

abbrev Restored (c : Caps) (E : ℝ) (pos : X → R3) (tag : Γ.family.Slot ≃ X) (K : ℕ) :=
  Restoration c E pos tag K (residue E) (c.u 1900) (c.u 66000)

/-! ## Availability -/

/-- Capability on a Book grid cube. -/
structure Bench (c : Caps) (E : ℝ) (A : Set R3) (z : R3) (w n : ℕ) : Prop where
  allows : c.Allows E
  lanes : (n : ℝ) ≤ c.M ^ (1e-12 : ℝ)
  base : (10 : ℝ) ^ 5 ≤ n
  roomy : Roomy c E A z w n

def Placed (c : Caps) (E : ℝ) (z : R3) (w n : ℕ) (B : Bundle X)
    (pos : X → R3) : Prop :=
  ∃ L, Bundled w n B L ∧ locate (c.cell E) z L = pos

def pages (w : ℕ) : ℝ := 2 ^ (3 * w)
def quota (n : ℕ) : ℝ := (n : ℝ) ^ (0.2 : ℝ)

/-- Static costs for a script. -/
structure Priced (w n : ℕ) (p : Prog Γ F) : Prop where
  count : F.count ≤ quota n
  fees i : (p i).Fits (pages w)
  ops i : (p i).cost ≤ quota n

/-- Static costs for restoration (`K` rounds). -/
structure Budgeted (w n : ℕ) (Γ : Ctx) (K : ℕ) : Prop where
  fits : Γ.family.Fits (pages w)
  count : Γ.family.count ≤ quota n
  pos : 1 ≤ K
  rounds : K ≤ n

def Duration (c : Caps) (a b : ℝ) := b - a ∈ Icc (c.N ^ (-5 : ℝ)) 1

abbrev beat (c : Caps) := c.N ^ (-50 : ℝ)

/-- Capability at the shorter time scale (to allow chaining many
script calls for a restore). -/
def Translator (c : Caps) : Prop :=
  ∀ {X Y : Type} [Nonempty X] {Γ F} {p : Prog Γ F}
      {tin : Γ.family.Slot ≃ X} {tout : F.Slot ≃ Y} {inlet outlet} {E A z w n a b},
    Bench c E A z w n → b - a ∈ Icc (beat c) 1 →
    Placed c E z w n ⟨_, tin⟩ inlet → Placed c E z w n ⟨_, tout⟩ outlet →
    Priced w n p →
    ∃ D, Scripted c E inlet outlet tin tout p D ∧ Paid c A a b D.score

/-- Script engine with restoration. -/
structure Engine (c : Caps) : Prop where
  script : Translator c
  restore {X : Type} [Nonempty X] {Γ : Ctx}
      {tag : Γ.family.Slot ≃ X} {pos} {E A z w n a b K} :
    Bench c E A z w n → Duration c a b →
    Placed c E z w n ⟨_, tag⟩ pos →
    Budgeted w n Γ K →
    ∃ D, Restored c E pos tag K D ∧ Paid c A a b D.score

end StableCascade.PacketExpression

end

end OAI.MathematicalPhysics.NavierStokes
