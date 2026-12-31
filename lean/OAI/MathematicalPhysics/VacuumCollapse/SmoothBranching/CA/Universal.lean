module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CA.Scheduler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Aut

/-!
# A universal CA for printing jobs

One nearest-neighbor automaton works for **all** successful Tiny
commands, once boot repetition factor d is fixed. See Scheduler.lean. This implements Vg and the digital part of
Vh, independently of calendar and of which numerical algorithms will
be run.

Main ideas:

* Compile through the finite scan model. One scheduler step takes
  an epoch (tape length in ticks), just enough for scan propagation.
* Synchronize epochs via left and right waves using Pascal's triangle
  mod two. Even the initially dormant part of the array activates
  synchronously.
* Thus compositional implementation proofs; no need for elaborate
  local rule timing tables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CA

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

/-! ## Padded tapes and boot format -/

/-- Extend to the infinite tape by zero. -/
def pad {α : Type} [Zero α] (n : ℕ) (f : ℕ → α) (i : ℤ) :=
  if 0 ≤ i ∧ i < n then f i.toNat else 0

lemma pad_at {α : Type} [Zero α] {n} (f : ℕ → α) {i : ℕ} (h : i < n) :
    pad n f i = f i := by simp [pad, h]

/-- Encode the immutable data at boot time. The mark bit at this time
is the row parity; a transition detects end of row. -/
def romSeed (a : ℕ) (src : Op → ℕ) (r : ℕ) : ROM :=
  ⟨true, decide (r%2 = 0), a.testBit r, fun o => (src o).testBit r⟩

def bootSite (d n w a : ℕ) (src : Op → ℕ) (i : ℕ) : Boot :=
  ⟨decide (i < d),
   decide (n-d ≤ i),
   if i/w < w then romSeed a src (i/w) else 0⟩

def boot (d n w a : ℕ) (src : Op → ℕ) : ℤ → Boot :=
  pad n (bootSite d n w a src)

def HW.seed (h : HW) (d : ℕ) :=
  boot d h.n h.w h.advice (source h.prog)

/-- Boot constant on blocks of size d. -/
lemma repeat_boot {d n w : ℕ} (hd : 0 < d) (hn : d ∣ n) (hw : d ∣ w) (a src)
    {i j : ℤ} (e : i / d = j / d) : boot d n w a src i = boot d n w a src j := by
  obtain ⟨N,rfl⟩ := hn
  have p : (0 : ℤ) < d := by omega
  have cut (z : ℤ) : i < z*d ↔ j < z*d := by
    rw [← Int.ediv_lt_iff_lt_mul p, ← Int.ediv_lt_iff_lt_mul p, e]
  have band : (0 ≤ i ∧ i < ((d*N : ℕ) : ℤ)) ↔ (0 ≤ j ∧ j < ((d*N : ℕ) : ℤ)) := by
    have nonneg : 0 ≤ i ↔ 0 ≤ j := by simpa using (cut 0).not
    rw [nonneg, Int.natCast_mul, Int.mul_comm, cut]
  unfold boot pad
  split
  · rename_i h
    rw [ite_eq_left (band.mp h)]
    obtain ⟨w,rfl⟩ := hw
    have b := band.mp h
    have q : i.toNat / d = j.toNat / d := by
      rw [← Int.ofNat_inj, Int.natCast_ediv, Int.natCast_ediv,
        Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg b.1, e]
    have l : i.toNat < d ↔ j.toNat < d := by
      have : i < d ↔ j < d := by simpa using cut 1
      omega
    have r : d*N-d ≤ i.toNat ↔ d*N-d ≤ j.toNat := by
      rw [show d*N-d = (N-1)*d by rw [Nat.mul_comm (N-1), Nat.mul_sub, Nat.mul_one],
        ← Nat.le_div_iff_mul_le hd, ← Nat.le_div_iff_mul_le hd, q]
    simp only [bootSite, l, r, ← Nat.div_div_eq_div_mul, q]
  · rename_i h
    rw [ite_eq_right (mt band.mpr h)]

lemma boot_edges {d n w : ℕ} (hd : d ≤ w) (hw : 0 < w)
    {a src i} (ne : boot d n w a src i ≠ 0) :
    i < ((w*w : ℕ) : ℤ) ∨ n - (d : ℤ) ≤ i := by
  unfold boot pad at ne
  split at ne
  · by_contra e
    have q : ¬i.toNat/w < w := by rw [Nat.div_lt_iff_lt_mul hw]; omega
    have r : ¬n-d ≤ i.toNat := by omega
    have := Nat.mul_le_mul_right w hw
    have l : ¬i.toNat < d := by
      have : 1 * w ≤ w*w := this
      omega
    apply ne
    simp [bootSite, l, r, q]
    rfl
  · exact (ne rfl).elim

/-! ## Universal printing theorem -/

open Code

/-- Automaton with boot-symbol coding. -/
structure Kit where
  aut : Aut
  feed : Boot → ℕ
  zero : feed 0 = 0
  good (b) : feed b = 0 ∨ feed b ∈ aut.boots

namespace Kit

variable (c : Kit)

/-- Deterministic evolution from the boot format. -/
def orbit (h : HW) (d : ℕ) : ℕ → ℤ → ℕ
| 0 => fun i => c.feed (h.seed d i)
| t+1 => fun i => c.aut.step (fun j => orbit h d t (i + nbr j))

lemma orbit_mem (h d t i) : c.orbit h d t i ∈ c.aut.syms := by
  induction t generalizing i with
  | zero =>
    simp only [orbit]
    rcases c.good (h.seed d i) with e|m
    · rw [e]; exact c.aut.zero_mem
    · exact c.aut.boots_sub m
  | succ t ih => rw [orbit]; exact c.aut.step_mem fun _ => ih _

def Reads (x : ℕ) (o : Out) : Prop :=
  c.aut.print x = o.print ∧ c.aut.guard x = o.guard ∧ c.aut.tx x = c.feed o.tx

lemma reads_zero : c.Reads 0 0 := by
  change _ = false ∧ _ = false ∧ _ = c.feed 0
  rw [c.zero]
  exact c.aut.obs_zero (.inl rfl)

structure Success (d : ℕ) (h : HW) (j : Job) (goal : ℕ → ℕ → Out) : Prop where
  band (t i) : c.orbit h d t i ≠ 0 → 0 ≤ i ∧ i < h.n
  off (t i) : j.date j.last * h.n + h.n ≤ t → c.orbit h d t i = 0
  out (t i) : c.Reads (c.orbit h d t i) (pad h.n (goal t) i)

/-- Executes all jobs at these geometric parameters. -/
def Universal (d : ℕ) : Prop :=
  6 ≤ d → (∃ m : ℕ, d = 2^m) →
    ∀ (h : HW) (j : Job) goal time, d ≤ h.n → (∃ m : ℕ, h.n = 2^m) →
      j.Runs h time → j.Plan h.n goal →
      c.Success d h j goal

end Kit

end
end

noncomputable section
section
namespace Universal

/-! ## Synchrony -/

/-- Pascal's triangle wave. -/
def wave : ℕ → ℕ → Bool
| 0, i => decide (i = 0)
| _+1, 0 => true
| u+1, i+1 => wave u (i+1) ^^ wave u i

lemma wave_zero (u) : wave u 0 = true := by cases u <;> rfl

lemma wave_double (u i) :
    wave (2*u) (2*i) = wave u i ∧ wave (2*u) (2*i+1) = false ∧
    wave (2*u+1) (2*i) = wave u i ∧ wave (2*u+1) (2*i+1) = wave u i := by
  induction u using Nat.strongRecOn generalizing i with
  | ind u ih =>
    have even (j) : wave (2*u) (2*j) = wave u j ∧ wave (2*u) (2*j+1) = false := by
      cases u with
      | zero => simp [wave]; omega
      | succ u =>
        have h := ih u (by omega)
        constructor
        · cases j with
          | zero => simp [wave_zero]
          | succ j =>
            change wave (2*u+1+1) (2*j+1+1) = _
            rw [wave, (h j).2.2.2]
            change (wave _ (2*(j+1)) ^^ _) = _
            rw [(h _).2.2.1]
            exact (wave.eq_3 ..).symm
        · change wave (2*u+1+1) _ = _
          rw [wave, (h j).2.2.2, (h j).2.2.1, Bool.xor_self]
    refine ⟨(even i).1, (even i).2, ?_, ?_⟩
    · cases i with
      | zero => simp [wave_zero]
      | succ i =>
        change wave _ (2*i+1+1) = _
        rw [wave, (even i).2, Bool.xor_false]
        exact (even (i+1)).1
    · rw [wave, (even i).2, (even i).1, Bool.false_xor]

lemma wave_odd (u i) : wave (2*u+1) i = wave u (i/2) := by
  have e : i = 2*(i/2) ∨ i = 2*(i/2)+1 := by omega
  generalize i/2 = j at *
  rcases e with rfl|rfl
  · exact (wave_double _ _).2.2.1
  · exact (wave_double _ _).2.2.2

lemma wave_last {d} (pow : ∃ m : ℕ, d = 2^m) (i) :
    wave (d-1) i = decide (i < d) := by
  obtain ⟨m,rfl⟩ := pow
  induction m generalizing i with
  | zero => simp [wave]
  | succ m ih =>
    have := Nat.two_pow_pos m
    rw [Nat.pow_succ, show 2^m*2-1 = 2*(2^m-1)+1 by omega, wave_odd, ih]
    exact decide_eq_decide.mpr (by omega)

/-- Coincidence of left and right wave bits is a global synchronous signal. -/
lemma pulse {u i j n} (pow : ∃ m : ℕ, n = 2^m) (hu : u < n) (sum : i+j+1 = n) :
    (wave u i && wave u j) = decide (u+1 = n) := by
  obtain ⟨m,rfl⟩ := pow
  induction m generalizing u i j with
  | zero =>
    rw [Nat.pow_zero] at *
    rw [show u = 0 by omega, show i = 0 by omega, show j = 0 by omega]
    rfl
  | succ m ih =>
    rw [Nat.pow_succ] at *
    have par : u = 2*(u/2) ∨ u = 2*(u/2)+1 := by omega
    generalize u/2 = v at par
    rcases par with rfl|rfl
    · rw [decide_eq_false (by omega)]
      have : i = 2*(i/2)+1 ∨ j = 2*(j/2)+1 := by omega
      rcases this with e|e
      · rw [e, (wave_double _ _).2.1, Bool.false_and]
      · rw [e, (wave_double _ _).2.1, Bool.and_false]
    · rw [wave_odd, wave_odd, ih (by omega) (by omega)]
      exact decide_eq_decide.mpr (by omega)

/-! ## CA rule -/

structure Pair where
  l : Bool
  r : Bool
deriving Fintype

instance : Zero Pair := ⟨⟨false,false⟩⟩

def walls (n i : ℕ) : Pair := ⟨decide (i = 0), decide (i+1 = n)⟩

def waves (n u i : ℕ) : Pair := ⟨wave u i, wave u (n-1-i)⟩

def xorStep (wall l c r : Pair) : Pair :=
  ⟨wall.l || (c.l ^^ l.l), wall.r || (c.r ^^ r.r)⟩

def both (p : Pair) := p.l && p.r

lemma waves_zero {n i} (hi : i < n) : waves n 0 i = walls n i := by
  simp [waves, walls, wave, show n-1-i=0 ↔ i+1=n by omega]

lemma waves_both {n i u} (pow : ∃ m : ℕ, n = 2^m) (hi : i < n) (hu : u < n) :
    both (waves n u i) = decide (u+1 = n) :=
  pulse pow hu (by omega)

lemma wave_step {n i u} (hi : i < n) (l r)
    (hl : i ≠ 0 → l = waves n u (i-1)) (hr : i+1 < n → r = waves n u (i+1)) :
    xorStep (walls n i) l (waves n u i) r = waves n (u+1) i := by
  unfold xorStep walls waves
  congr 1
  · cases i with
    | zero => simp [wave_zero]
    | succ => rw [hl (by omega)]; simp [waves, wave]
  · rcases Nat.eq_or_lt_of_le hi with e|e
    · simp [show i+1=n from e, show n-1-i=0 by omega, wave_zero]
    · rw [hr e]
      simp [waves, Nat.ne_of_lt e, show n-1-i=n-1-(i+1)+1 by omega, wave]

/-- Fixed scheduler scans. -/
def scans := HW.read.choose
def nextSymbol : HW.Symbol → scans.L → scans.R → HW.Symbol :=
  HW.read.choose_spec.choose

instance : Fintype scans.L := Fintype.ofFinite _
instance : Fintype scans.R := Fintype.ofFinite _

/-- Payload during a live epoch. -/
structure Live (d : ℕ) where
  x : HW.Symbol
  timer : Fin (d+1)
  l : Option scans.L
  r : Option scans.R
deriving Fintype

structure Core (d : ℕ) where
  wall : Pair
  w : Pair
  payload : ROM ⊕ Live d
deriving Fintype

/-- Final symbol type. At boot instant only the boot track can be nonzero;
subsequently only the core. -/
structure Letter (d : ℕ) where
  boot : Boot
  core : Core d
deriving Fintype

variable {d : ℕ}

instance : Zero (Core d) := ⟨⟨0,0,.inl 0⟩⟩
instance : Zero (Letter d) := ⟨⟨0,0⟩⟩

def timer (d u : ℕ) : Fin (d+1) :=
  ⟨min d u, Nat.lt_succ_of_le (min_le_left ..)⟩

def sendL (l : Core d) : Option scans.L :=
  match l.payload with
  | .inl _ => none
  | .inr a => a.l.map (scans.push a.x)

def sendR (r : Core d) : Option scans.R :=
  match r.payload with
  | .inl _ => none
  | .inr a => a.r.map (scans.pull a.x)

/-- Propagation within an epoch. -/
def advance (l c r : Core d) : Core d :=
  ⟨c.wall, xorStep c.wall l.w c.w r.w,
   c.payload.map id fun a =>
    ⟨a.x,
     timer d (a.timer.val + 1),
     if c.wall.l then some scans.left else sendL l,
     if c.wall.r then some scans.right else sendR r⟩⟩

def start (p : Pair) (x : HW.Symbol) : Core d :=
  ⟨p, p, .inr
    ⟨x, timer d 0, if p.l then some scans.left else none, if p.r then some scans.right else none⟩⟩

/-- Epoch boundary update. -/
def restart (c : Core d) : Core d :=
  match c.payload with
  | .inl rom => start c.wall (.init rom)
  | .inr a =>
    if a.x.halt then 0
    else start c.wall (nextSymbol a.x (a.l.getD scans.left) (a.r.getD scans.right))

def raw (l c r : Core d) := if both c.w then restart c else advance l c r

def rule (l c r : Core d) :=
  raw (if l.wall.r then 0 else l) c (if r.wall.l then 0 else r)

def edge (c r : ROM) := c.area && (!r.area || c.mark != r.mark)

def toROM (c r : ROM) : ROM :=
  ⟨c.area, edge c r,
    edge c r && c.advice, fun o => edge c r && c.code o⟩

def unpack (l c r : Boot) : Core d :=
  ⟨⟨c.left && !l.left, c.right && !r.right⟩, ⟨c.left, c.right⟩, .inl (toROM c.rom r.rom)⟩

lemma unpack_zero (l r : Boot) : (unpack l 0 r : Core d) = 0 := rfl

def normal (c : Core d) : Letter d := ⟨0, c⟩
def seed (b : Boot) : Letter d := ⟨b, 0⟩

open Classical in
def step (l c r : Letter d) :=
  normal (if c.boot = 0 then rule l.core c.core r.core else unpack l.boot c.boot r.boot)

lemma step_normal (l c r : Core d) :
    step (normal l) (normal c) (normal r) = normal (rule l c r) := by
  rw [step, ite_eq_left (by rfl)]; rfl

lemma step_seed (l c r : Boot) :
    step (seed (d := d) l) (seed c) (seed r) = normal (unpack l c r) := by
  by_cases e : c = 0
  · subst c
    rw [step, ite_eq_left (by rfl), unpack_zero]
    rfl
  · rw [step, ite_eq_right (by exact e)]; rfl

def obs (x : Letter d) : Out :=
  match x.core.payload with
  | .inl _ => 0
  | .inr a => a.x.frame.out d a.timer

/-! ### Convert to natural-number alphabet -/

open Code

open Classical in
def enc (x : Letter d) : ℕ :=
  if x = 0 then 0 else (Fintype.equivFin _ x).val + 1

lemma enc_zero : enc (0 : Letter d) = 0 := ite_eq_left rfl

lemma enc_injective : Function.Injective (enc (d := d)) := by
  intro x y e
  unfold enc at e
  split at e <;> split at e
  · exact (by subst x; subst y; rfl)
  · omega
  · omega
  · exact (Fintype.equivFin _).injective (Fin.ext (Nat.succ.inj e))

instance : Nonempty (Letter d) := ⟨0⟩

def dec (d) := Function.invFun (enc (d := d))

lemma dec_enc (x : Letter d) : dec d (enc x) = x :=
  Function.leftInverse_invFun enc_injective _

lemma dec_zero : dec d 0 = 0 := by rw [← enc_zero (d := d), dec_enc]

def feed (d : ℕ) (b : Boot) := enc (seed (d := d) b)

lemma feed_zero : feed d 0 = 0 := enc_zero (d := d)

def syms (d : ℕ) := Finset.range (Fintype.card (Letter d) + 1)
def boots (d : ℕ) := (Finset.univ.image (feed d)).erase 0

lemma sym_mem (x : Letter d) : enc x ∈ syms d := by
  unfold syms enc
  rw [Finset.mem_range]
  split
  · exact Nat.zero_lt_succ _
  · exact Nat.succ_lt_succ (Fintype.equivFin _ x).isLt

lemma good (b) : feed d b = 0 ∨ feed d b ∈ boots d :=
  or_iff_not_imp_left.mpr fun ne =>
    Finset.mem_erase.mpr ⟨ne, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩

lemma from_feed {s} (h : s = 0 ∨ s ∈ boots d) : ∃ b, s = feed d b := by
  rcases h with rfl|h
  · exact ⟨0, feed_zero.symm⟩
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
  exact ⟨b,rfl⟩

def aut (d : ℕ) : Aut where
  syms := syms d
  boots := boots d
  step v := enc (step (dec d (v 0)) (dec d (v 1)) (dec d (v 2)))
  print s := (obs (dec d s)).print
  guard s := (obs (dec d s)).guard
  tx s := feed d (obs (dec d s)).tx
  zero_mem := by rw [← enc_zero (d := d)]; exact sym_mem _
  boots_sub := by
    intro s hs
    obtain ⟨b,rfl⟩ := from_feed (.inr hs)
    exact sym_mem _
  boot_ne h := (Finset.mem_erase.mp h).1
  step_zero := by
    simp only [dec_zero]
    rw [show step 0 0 (0 : Letter d) = 0 from step_normal 0 0 0, enc_zero]
  step_mem _ := sym_mem _
  tx_mem _ := good _
  obs_zero h := by
    obtain ⟨b,rfl⟩ := from_feed h
    rw [feed, dec_enc]
    exact ⟨rfl,rfl,feed_zero⟩

def kit (d : ℕ) : Kit := ⟨aut d, feed d, feed_zero, good⟩

lemma reads (x : Letter d) : (kit d).Reads (enc x) (obs x) := by
  simp only [Kit.Reads, kit, aut, dec_enc, and_self]

/-! ## Evolution on the finite tape -/

variable {h : HW} {t : ℕ}

def At (h : HW) (t : ℕ) (f : ℤ → Letter d) :=
  ∀ i, (kit d).orbit h d t i = enc (f i)

lemma at_zero (d) (h : HW) : At h 0 (fun i => seed (d := d) (h.seed d i)) :=
  fun i => by rw [Kit.orbit]; rfl

lemma At.next {f g : ℤ → Letter d} (a : At h t f)
    (e : ∀ i, step (f (i-1)) (f i) (f (i+1)) = g i) :
    At h (t+1) g := by
  intro i
  rw [Kit.orbit]
  unfold At at a
  simp only [a]
  dsimp only [kit, aut]
  rw [dec_enc, dec_enc, dec_enc, show nbr 1 = 0 from rfl, Int.add_zero, ← e]
  rfl

/-- Core evolution, boot track zero. -/
def Here (h : HW) (t : ℕ) (f : ℕ → Core d) :=
  At h t (fun i => normal (pad h.n f i))

lemma Here.next {f g : ℕ → Core d} (a : Here h t f)
    (wall : ∀ i, (f i).wall = walls h.n i)
    (s : ∀ i, i < h.n → ∀ l r,
      (i ≠ 0 → l = f (i-1)) → (i+1 < h.n → r = f (i+1)) →
      raw l (f i) r = g i) :
    Here h (t+1) g := by
  refine At.next a fun x => ?_
  rw [step_normal, rule]
  apply congrArg normal
  by_cases inside : 0 ≤ x ∧ x < h.n
  · simp only [pad, ite_eq_left inside]
    refine s _ (by omega) _ _ ?_ ?_
    · intro e
      simp only [ite_eq_left (show 0 ≤ x-1 ∧ x-1 < h.n by omega), wall,
        show (x-1).toNat = x.toNat-1 by omega]
      simp [walls, show x.toNat-1+1 ≠ h.n by omega]
    · intro e
      simp only [ite_eq_left (show 0 ≤ x+1 ∧ x+1 < h.n by omega), wall,
        show (x+1).toNat = x.toNat+1 by omega]
      simp [walls]
  · simp only [pad, ite_eq_right inside]
    refine (congrArg₂ (fun l r => raw l 0 r) ?_ ?_).trans
      (show raw (d := d) 0 0 0 = 0 from rfl)
    · by_cases left : 0 ≤ x-1 ∧ x-1 < h.n
      · simp only [ite_eq_left left, wall]
        simp [walls, show x.toNat-1+1 = h.n by omega]
      · simp only [ite_eq_right left, ite_self]
    · by_cases right : 0 ≤ x+1 ∧ x+1 < h.n
      · simp only [ite_eq_left right, wall]
        simp [walls, show (x+1).toNat = 0 by omega]
      · simp only [ite_eq_right right, ite_self]

/-! ## Correctness -/

/-- All geometric, timing and computation assumptions for execution. -/
structure Run (d : ℕ) where
  h : HW
  j : Job
  goal : ℕ → ℕ → Out
  time : ℕ
  lo : 6 ≤ d
  hi : d ≤ h.n
  dp : ∃ m : ℕ, d = 2^m
  np : ∃ m : ℕ, h.n = 2^m
  runs : j.Runs h time
  plan : j.Plan h.n goal

namespace Run

variable (p : Run d)

def stop := p.j.date p.j.last

lemma stop_pos : 1 < p.stop := p.runs.timing.one_lt le_rfl

/-- Scheduler scenario at epoch k+1. -/
def scene (k : ℕ) : HW.Scenario :=
  ⟨p.h, k, p.h.sched k, p.runs.hw⟩

def tape (k) := p.h.symbol k (p.h.sched k)

def live (k u i : ℕ) : Live d :=
  ⟨p.tape k i, timer d u,
   if i ≤ u then some (scans.l (p.scene k) i) else none,
   if p.h.n ≤ u+i+1 then some (scans.r (p.scene k) (i+1)) else none⟩

def payload : ℕ → ℕ → ℕ → ROM ⊕ Live d
| 0, _, i => .inl (p.h.rom i)
| k+1, u, i => .inr (p.live k u i)

/-- Expected state at epoch k offset u, after boot instant and
through last event epoch. -/
def core (k u i : ℕ) : Core d :=
  ⟨walls p.h.n i, waves p.h.n u i, p.payload k u i⟩

/-! ### Boot to dormant epoch -/

open Work

variable {k u i : ℕ}

lemma seed_left (x : ℤ) :
    (p.h.seed d x).left = decide (0 ≤ x ∧ x < d) := by
  have := p.hi
  unfold HW.seed boot pad
  split
  · exact decide_eq_decide.mpr (show x.toNat < d ↔ _ by omega)
  · rw [decide_eq_false (by omega)]; rfl

lemma seed_right (x : ℤ) :
    (p.h.seed d x).right = decide (p.h.n - (d : ℤ) ≤ x ∧ x < p.h.n) := by
  have := p.hi
  unfold HW.seed boot pad
  split
  · exact decide_eq_decide.mpr (show p.h.n - d ≤ x.toNat ↔ _ by omega)
  · rw [decide_eq_false (by omega)]; rfl

lemma seed_rom (i : ℕ) :
    (p.h.seed d i).rom =
      if area p.h.w i then romSeed p.h.advice (source p.h.prog) (i / p.h.w) else 0 := by
  unfold HW.seed boot pad
  split
  · simp [bootSite, area]
  · rename_i outside
    have : ¬area p.h.w i := fun e =>
      outside (by
        have := ((area_iff _ p.runs.hw.pos _).mp e).trans_le p.runs.hw.fit
        omega)
    rw [ite_eq_right this]; rfl

lemma seed_edge (i : ℕ) : edge (p.h.seed d i).rom (p.h.seed d (i+1)).rom =
    (row p.h.w).mark i := by
  rw [seed_rom, ← Int.natCast_add_one, seed_rom]
  by_cases a : area p.h.w i
  swap
  · rw [ite_eq_right a]
    simp only [row, Bool.eq_false_iff.mpr a]
    rfl
  rw [ite_eq_left a]
  by_cases c : col p.h.w i = 0
  · rw [(mark ..).mpr ⟨a,c⟩]
    split
    · rw [(boundary _ p.runs.hw.pos c).1]
      simp [edge, romSeed]
      omega
    · rfl
  · have e := (within _ c).1
    have a' : area p.h.w (i+1) := by simpa only [area, e] using a
    simp [a', e, edge, romSeed, row, c]

lemma boot_rom (i : ℕ) :
    toROM (p.h.seed d i).rom (p.h.seed d (i+1)).rom = p.h.rom i := by
  rw [toROM, seed_edge, seed_rom, HW.rom]
  dsimp only [Lane.bin]
  cases a : area p.h.w i
  · simp only [row, a]
    rfl
  · have hi : i / p.h.w < p.h.w := of_decide_eq_true a
    simp [romSeed, pos _ a, bit_ofNat hi]

lemma unpack_at {i : ℕ} (hi : i < p.h.n) :
    unpack (p.h.seed d (i-1)) (p.h.seed d i) (p.h.seed d (i+1)) =
      p.core 0 (d-1) i := by
  have := p.lo
  have := p.hi
  simp only [unpack, seed_left, seed_right, boot_rom, core, payload, walls, waves, wave_last p.dp]
  congr 2 <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

lemma boot : Here p.h 1 (p.core 0 (d-1)) := by
  refine (at_zero d _).next fun x => ?_
  rw [step_seed]
  apply congrArg normal
  by_cases inside : 0 ≤ x ∧ x < p.h.n
  · lift x to ℕ using inside.1
    have hi : x < p.h.n := by omega
    rw [p.unpack_at hi, pad_at _ hi]
  · have z : p.h.seed d x = 0 := ite_eq_right inside
    rw [z, unpack_zero, pad, ite_eq_right inside]

/-! ### Within epoch -/

lemma l_init (k) : scans.l (p.scene k) 0 = scans.left := scans.initL _
lemma r_init (k) : scans.r (p.scene k) p.h.n = scans.right := scans.initR _

lemma l_step (k) (hi : i < p.h.n) :
    scans.l (p.scene k) (i+1) = scans.push (p.tape k i) (scans.l (p.scene k) i) :=
  scans.stepL _ _ hi

lemma r_step (k) (hi : i < p.h.n) :
    scans.r (p.scene k) i = scans.pull (p.tape k i) (scans.r (p.scene k) (i+1)) :=
  scans.stepR _ _ hi

lemma l_spread (k u) (hi : i < p.h.n) (l)
    (hl : i ≠ 0 → l = p.core (k+1) u (i-1)) :
    (if (walls p.h.n i).l then some scans.left else sendL l) = (p.live k (u+1) i).l := by
  cases i with
  | zero => simp [walls, live, l_init]
  | succ i =>
    rw [hl (by omega)]
    by_cases e : i ≤ u <;>
      simp [walls, live, core, payload, sendL, e,
        p.l_step k (show i < p.h.n by omega)]

lemma r_spread (k u) (hi : i < p.h.n) (r)
    (hr : i+1 < p.h.n → r = p.core (k+1) u (i+1)) :
    (if (walls p.h.n i).r then some scans.right else sendR r) = (p.live k (u+1) i).r := by
  rcases (show i+1 ≤ _ from hi).eq_or_lt with e|e
  · simp [walls, live, e, r_init, show p.h.n ≤ u+1+i+1 by omega]
  · rw [hr e]
    by_cases z : p.h.n ≤ u+1+i+1 <;>
      simp [walls, live, core, payload, sendR, e.ne, p.r_step k e,
        show u+(i+1)=u+1+i by omega, z]

lemma within (a : Here p.h t (p.core k u)) (hu : u+1 < p.h.n) :
    Here p.h (t+1) (p.core k (u+1)) := by
  refine a.next (fun _ => rfl) fun i hi l r hl hr => ?_
  dsimp only [raw, core]
  rw [waves_both p.np hi (by omega), decide_eq_false hu.ne, ite_eq_right Bool.false_ne_true]
  dsimp only [advance]
  rw [wave_step hi _ _ (fun e => by rw [hl e]; rfl) (fun e => by rw [hr e]; rfl)]
  cases k with
  | zero => rfl
  | succ k =>
    simp only [payload, Sum.map_inr]
    rw [p.l_spread k u hi l hl, p.r_spread k u hi r hr]
    have eq : timer d ((p.live k u i).timer.val + 1) = timer d (u+1) := by
      apply Fin.ext
      dsimp only [timer, live]
      omega
    rw [eq]
    rfl

/-! ### Epoch transitions -/

lemma start_core (k) (hi : i < p.h.n) :
    start (walls p.h.n i) (p.tape k i) = p.core (k+1) 0 i := by
  rw [start, core, waves_zero hi]
  dsimp only [payload, walls, live]
  congr 3
  · by_cases h : i = 0 <;> simp [h, l_init]
  · rcases (show i+1 ≤ _ from hi).eq_or_lt with e|e
    · simp [e, r_init]
    · simp [e.ne, e.not_ge]

lemma next_tape (k) (hi : i < p.h.n) :
    nextSymbol (p.tape k i) (scans.l (p.scene k) i) (scans.r (p.scene k) (i+1)) =
      p.tape (k+1) i :=
  HW.read.choose_spec.choose_spec (p.scene k) i hi

lemma halt (hk : k+1 ≤ p.stop) :
    (p.tape k i).halt = true ↔ k+1 = p.stop :=
  (p.runs.emits hk).halt

lemma restart_core (hk : k ≤ p.stop) (hu : u+1 = p.h.n) (hi : i < p.h.n) :
    restart (p.core k u i) = if k = p.stop then 0 else p.core (k+1) 0 i := by
  cases k with
  | zero =>
    have first : p.tape 0 i = .init (p.h.rom i) := HW.symbol_init ..
    rw [ite_eq_right (by have := p.stop_pos; omega), ← p.start_core _ hi, first]
    rfl
  | succ k =>
    simp only [core, restart, payload, live, ite_eq_left (show i ≤ u by omega),
      ite_eq_left (show p.h.n ≤ u+i+1 by omega), Option.getD_some, p.halt hk]
    rw [p.next_tape _ hi, p.start_core _ hi]
    rfl

lemma transition (a : Here p.h t (p.core k u)) (hk : k ≤ p.stop) (hu : u+1 = p.h.n) :
    Here (d := d) p.h (t+1) (if k = p.stop then fun _ => 0 else p.core (k+1) 0) := by
  refine a.next (fun _ => rfl) fun i hi l r _ _ => ?_
  have e : both (p.core k u i).w = true :=
    (waves_both p.np hi (show u < _ by omega)).trans (decide_eq_true hu)
  rw [raw, ite_eq_left e, p.restart_core hk hu hi]
  split <;> rfl

/-! ### All times -/

lemma pad_zero (n i) : pad n (fun _ => (0 : Core d)) i = 0 := ite_self _

def Inv (t : ℕ) : Prop :=
  (∃ k u, k ≤ p.stop ∧ u < p.h.n ∧ t+d = k*p.h.n + u+2 ∧
     Here p.h t (p.core k u)) ∨
  (p.stop * p.h.n ≤ t ∧ ∀ i, (kit d).orbit p.h d t i = 0)

lemma inv (m) : p.Inv (m+1) := by
  induction m with
  | zero =>
    have := p.lo
    have := p.hi
    exact .inl ⟨0, d-1, Nat.zero_le _, by omega, by rw [Nat.zero_mul]; omega, p.boot⟩
  | succ m ih =>
    rcases ih with ⟨k,u,hk,hu,e,a⟩|⟨late,a⟩
    · rcases (show u+1 ≤ _ from hu).lt_or_eq with l|l
      · exact .inl ⟨k, u+1, hk, l, by omega, p.within a l⟩
      · have a' := p.transition a hk l
        rcases hk.lt_or_eq with lt|rfl
        · rw [ite_eq_right lt.ne] at a'
          exact .inl ⟨k+1, 0, lt, by omega, by rw [Nat.succ_mul]; omega, a'⟩
        · rw [ite_eq_left rfl] at a'
          refine .inr ⟨by have := p.hi; omega, fun i => (a' i).trans ?_⟩
          dsimp only
          rw [pad_zero]
          exact enc_zero
    · refine .inr ⟨Nat.le_succ_of_le late, fun i => ?_⟩
      rw [Kit.orbit]
      simp only [a]
      exact (kit d).aut.step_zero

lemma band (t) (x : ℤ) (out : ¬(0 ≤ x ∧ x < p.h.n)) : (kit d).orbit p.h d t x = 0 := by
  cases t with
  | zero =>
    rw [Kit.orbit]
    dsimp only
    rw [show p.h.seed d x = 0 from ite_eq_right out, (kit d).zero]
  | succ m =>
    rcases p.inv m with ⟨k,u,_,_,_,a⟩|⟨_,a⟩
    · refine (a x).trans ?_
      dsimp only
      rw [pad, ite_eq_right out]
      exact enc_zero
    · exact a x

lemma off (t i) (l : p.stop*p.h.n + p.h.n ≤ t) :
    (kit d).orbit p.h d t i = 0 := by
  have := p.lo
  have := p.hi
  cases t with
  | zero => omega
  | succ m =>
    rcases p.inv m with ⟨k,u,hk,hu,e,_⟩|⟨_,a⟩
    · have := Nat.mul_le_mul_right p.h.n hk
      omega
    · exact a i

lemma obs_core (k u i) :
    obs (normal (p.core k u i)) = (p.h.frame k i).out d u := by
  cases k with
  | zero => rw [Frame.constant _ (fun _ => rfl)]; rfl
  | succ => exact Frame.out_min ..

lemma success : (kit d).Success d p.h p.j p.goal := by
  refine ⟨fun t x ne => of_not_not (fun out => ne (p.band t x out)), p.off, ?_⟩
  intro t x
  by_cases inside : 0 ≤ x ∧ x < p.h.n
  swap
  · rw [p.band _ _ inside, pad, ite_eq_right inside]
    exact (kit d).reads_zero
  lift x to ℕ using inside.1
  have hi : x < p.h.n := by omega
  rw [pad_at _ hi]
  cases t with
  | zero =>
    rw [p.plan.init x hi, at_zero d p.h x]
    exact reads (seed _)
  | succ m =>
    rcases p.inv m with ⟨k,u,hk,hu,e,a⟩|⟨late,a⟩
    · rw [← p.plan.output p.runs p.lo p.hi e hu hi hk,
        ← p.obs_core, a x]
      dsimp only
      rw [pad_at _ hi]
      exact reads _
    · rw [a, p.plan.off _ _ hi late]
      exact (kit d).reads_zero

end Run
end Universal
end

open Universal in
/-- One finite nearest-neighbor automaton works for all successful
commands, depending only on the boot repetition factor d. -/
public theorem universal (d) : ∃ c : Kit, c.Universal d :=
  ⟨kit d, fun lo dp h j goal time hi np runs plan =>
    Run.success ⟨h,j,goal,time,lo,hi,dp,np,runs,plan⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CA
