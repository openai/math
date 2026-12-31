module

public import OAI.MathematicalPhysics.NewtonianGravity.Rev.Circuit
import OAI.MathematicalPhysics.NewtonianGravity.CircuitNC
import OAI.MathematicalPhysics.NewtonianGravity.Rev.Query

/-!
# The reversible compiler

## Reversible synthesis from a table

We can afford loops of exponential duration in the width, so synthesize
by **enumeration** (outer loops may also be exponential). Here is the
primitive we use: XOR a width-bit function of one bank into another.
The function's table can use a couple of probes to read-only data,
addressed by the input. We enumerate input words and guessed
probe results as *indices* in the expansion into gates; this way the
expansion needn't know the answers or the state.

We never have to compare intermediate gates with an oracle-dependent
circuit, nor transform an indexable circuit under gate substitution.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Rev.Query

structure Panel where
  w : ℕ
  work : ℕ → ℕ
  cap : ℕ
  read : ℕ → Wire

namespace Panel

variable (p : Panel)

def offset (d : Bool) (i : ℕ) := bif d then p.w + i else i
def bank (d : Bool) (i : ℕ) := p.work (p.offset d i)
def scratch (i : ℕ) := p.work (2 * p.w + i)
def slots := 3 * p.w + 4
def region := p.work '' Set.Iio p.slots

structure Good : Prop where
  inj : Set.InjOn p.work (Set.Iio p.slots)
  fixed : ∀ i < p.cap, (p.read i).On p.regionᶜ

structure On (D S : Set ℕ) : Prop where
  work : ∀ i < p.slots, p.work i ∈ D ∩ S
  read : ∀ i < p.cap, (p.read i).On S

def Stores (s : ℕ) (b : Bool) (x : ℕ) :=
  ∀ i < p.w, s.testBit (p.bank b i) = x.testBit i

structure Source (O : ℕ → Bool) (s : ℕ) (b : Bool) (x : ℕ) : Prop where
  value : p.Stores s b x
  oracle : ∀ i < p.cap, (p.read i).read s = O i

structure Holds (O : ℕ → Bool) (s : ℕ) (b : Bool) (x y : ℕ) : Prop extends p.Source O s b x where
  other : p.Stores s (!b) y

def Covers (t : ℕ → Row) := ∀ x, (t x).left < p.cap ∧ (t x).right < p.cap

variable {p} {D S : Set ℕ} {d e : Bool} {i j : ℕ}

private theorem off_lt (hi : i < p.w) (d) : p.offset d i < 2 * p.w := by
  cases d <;> simp only [offset, Bool.cond_false, Bool.cond_true] <;> omega

theorem off_slots (hi : i < p.w) (d) : p.offset d i < p.slots :=
  (off_lt hi d).trans (by unfold slots; omega)

private theorem aux_slots (hi : i ≤ p.w + 3) : 2 * p.w + i < p.slots := by
  unfold slots; omega

theorem On.bank (h : p.On D S) (hi : i < p.w) (d) : p.bank d i ∈ D ∩ S :=
  h.work _ (off_slots hi d)

private theorem On.scratch (h : p.On D S) (hi : i ≤ p.w + 3) : p.scratch i ∈ D ∩ S :=
  h.work _ (aux_slots hi)

private theorem region_bank (hi : i < p.w) (d) : p.bank d i ∈ p.region :=
  ⟨_, off_slots hi d, rfl⟩

private theorem region_scratch (hi : i ≤ p.w + 3) : p.scratch i ∈ p.region :=
  ⟨_, aux_slots hi, rfl⟩

private theorem Good.scratch (g : p.Good) :
    Set.InjOn p.scratch (Set.Iic (p.w + 3)) :=
  fun _ hi _ hj he => Nat.add_left_cancel (g.inj (aux_slots hi) (aux_slots hj) he)

private theorem Good.sep (g : p.Good) (hi : i ≤ p.w + 3) (hj : j < p.w) (d) :
    p.scratch i ≠ p.bank d j :=
  fun he => ((off_lt hj d).trans_le (Nat.le_add_right _ i)).ne
    (g.inj (off_slots hj d) (aux_slots hi) he.symm)

private theorem Good.bank (g : p.Good) (hi : i < p.w) (hj : j < p.w)
    (he : p.bank d i = p.bank e j) : d = e ∧ i = j := by
  have h := g.inj (off_slots hi d) (off_slots hj e) he
  cases d <;> cases e <;> simp only [offset, Bool.cond_true, Bool.cond_false] at h
  all_goals first | exact ⟨rfl, by omega⟩ | omega

private theorem Good.opposite (g : p.Good) (hi : i < p.w) (hj : j < p.w) (d) :
    p.bank d i ≠ p.bank (!d) j := by
  intro e
  have := (g.bank hi hj e).1
  cases d <;> contradiction

variable {O : ℕ → Bool} {s x y : ℕ}

theorem Holds.flip (h : p.Holds O s d x y) : p.Holds O s (!d) y x :=
  ⟨⟨h.other, h.oracle⟩, by rw [Bool.not_not]; exact h.value⟩

private theorem Source.toggle (h : p.Source O s d x) (g : p.Good)
    (hj : j < p.w) (b : Bool) :
    p.Source O (toggle s (p.bank (!d) j) b) d x where
  value _ hi := (testBit_toggle_of_ne (g.opposite hi hj d) _ _).trans (h.value _ hi)
  oracle i hi := by
    rw [Wire.read_toggle ((g.fixed i hi).ne (not_not.mpr (region_bank hj _)))]
    exact h.oracle i hi

/-! ### Construction -/

variable (p) (t : ℕ → Row) (d : Bool)

/-- Enabling conditions for bit j and candidate input (u,b). -/
def lit (j u : ℕ) (b : Bool × Bool) (i : ℕ) : Lit :=
  if i = 0 then (p.read (t u).left, b.1)
  else if i = 1 then (p.read (t u).right, b.2)
  else if i = 2 then (.const (((t u).result b).testBit j), true)
  else (.bit (p.bank d (i - 3)), u.testBit (i - 3))

def pulse (j u : ℕ) (b : Bool × Bool) : Circuit :=
  mcx (p.w + 3) (p.bank (!d) j) p.scratch (p.lit t d j u b)

def guesses : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

def cell (j u : ℕ) : Circuit :=
  guesses.flatMap (p.pulse t d j u)

def column (j : ℕ) : Circuit :=
  (List.range (2 ^ p.w)).flatMap (p.cell t d j)

/-- Source bank d; XOR into other bank. -/
def fragment : Circuit :=
  (List.range p.w).flatMap (p.column t d)

theorem length_cell (j u) : (p.cell t d j u).length = 4 * (8 * (p.w + 3) + 4) := by
  have h : NC.UniformBlocks guesses (p.pulse t d j u) (8 * (p.w + 3) + 4) :=
    fun _ _ => length_mcx ..
  exact h.length

theorem length_column (j) :
    (p.column t d j).length = 2 ^ p.w * (4 * (8 * (p.w + 3) + 4)) := by
  have h : NC.UniformBlocks (List.range (2 ^ p.w)) (p.cell t d j) _ :=
    fun _ _ => length_cell ..
  rw [column, h.length, List.length_range]

theorem length_fragment :
    (p.fragment t d).length = p.w * (2 ^ p.w * (4 * (8 * (p.w + 3) + 4))) := by
  have h : NC.UniformBlocks (List.range p.w) (p.column t d) _ :=
    fun _ _ => length_column ..
  rw [fragment, h.length, List.length_range]

variable {p t d}

theorem fragment_on (on : p.On D S) (ct : p.Covers t) (d) :
    (p.fragment t d).On D S := by
  apply Circuit.On.flatMap
  intro j hj
  apply Circuit.On.flatMap
  intro u _
  apply Circuit.On.flatMap
  intro b _
  refine mcx_on (on.bank (List.mem_range.mp hj) _).1 (fun _ => on.scratch) (fun i hi => ?_)
  unfold lit
  split
  · exact on.read _ (ct u).1
  split
  · exact on.read _ (ct u).2
  split
  · trivial
  · exact (on.bank (i := i - 3) (by omega) d).2

/-! ### Correctness -/

private theorem match_iff (ct : p.Covers t)
    (h : p.Source O s d x) (hx : x < 2 ^ p.w)
    (j) {u} (hu : u < 2 ^ p.w) (b) :
    matchAll (p.w + 3) (p.lit t d j u b) s = true ↔
      u = x ∧ b = (O (t x).left, O (t x).right) ∧ ((t x).eval O).testBit j = true := by
  rw [matchAll_eq_true]
  constructor
  · intro hm
    have e : u = x := by
      apply Nat.eq_of_testBit_eq
      intro i
      rcases lt_or_ge i p.w with hi | hi
      · simpa [lit, Wire.read, h.value i hi] using (hm (i + 3) (by omega)).symm
      · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hi
        rw [Nat.testBit_lt_two_pow (hu.trans_le hp), Nat.testBit_lt_two_pow (hx.trans_le hp)]
    subst u
    have eb : b = (O (t x).left, O (t x).right) :=
      Prod.ext
        ((hm 0 (by omega)).symm.trans (h.oracle _ (ct x).1))
        ((hm 1 (by omega)).symm.trans (h.oracle _ (ct x).2))
    subst b
    exact ⟨rfl, rfl, hm 2 (by omega)⟩
  · rintro ⟨rfl, rfl, hj⟩ i hi
    unfold lit
    split
    · exact h.oracle _ (ct u).1
    split
    · exact h.oracle _ (ct u).2
    split
    · exact hj
    · exact h.value (i - 3) (by omega)

private theorem run_pulse (g : p.Good) (ct : p.Covers t)
    (h : p.Source O s d x) (hx : x < 2 ^ p.w) (hj : j < p.w)
    {u} (hu : u < 2 ^ p.w) (b) :
    (p.pulse t d j u b).run s =
      if u = x ∧ b = (O (t x).left, O (t x).right)
      then toggle s (p.bank (!d) j) (((t x).eval O).testBit j)
      else s := by
  rw [pulse, run_mcx g.scratch (fun _ hi => g.sep hi hj _)]
  · have hm := match_iff ct h hx j hu b
    split
    · rename_i e
      exact congrArg _ (Bool.eq_iff_iff.mpr
        (hm.trans ((and_iff_right e.1).trans (and_iff_right e.2))))
    · rename_i e
      rw [Bool.eq_false_iff.mpr (fun hh => e ⟨(hm.mp hh).1, (hm.mp hh).2.1⟩), toggle_false]
  · have fixed i (hi : i < p.cap) :
        (p.read i).On (insert (p.bank (!d) j)
          (p.scratch '' Set.Iic (p.w + 3)))ᶜ :=
      (g.fixed i hi).mono (Set.compl_subset_compl.mpr
        (Set.insert_subset (region_bank hj _) (by
          rintro _ ⟨_, hi, rfl⟩
          exact region_scratch hi)))
    intro i hi
    unfold lit
    split
    · exact fixed _ (ct u).1
    split
    · exact fixed _ (ct u).2
    split
    · trivial
    have h' : i - 3 < p.w := by omega
    rintro (e | ⟨_, hk, e⟩)
    · exact g.opposite h' hj d e
    · exact g.sep hk h' d e

/-- Exactly one active case, the others leave memory unchanged (both
before and after that case). -/
private theorem single {α : Type} {f : α → Circuit} {xs : List α}
    {P : ℕ → Prop} {s' : ℕ} {k : α}
    (nodup : xs.Nodup) (mem : k ∈ xs) (hs : P s) (hs' : P s')
    (active : (f k).run s = s')
    (inactive : ∀ i ∈ xs, i ≠ k → ∀ t, P t → (f i).run t = t) :
    Circuit.run (xs.flatMap f) s = s' := by
  have all (ys : List α) (h : ∀ i ∈ ys, (f i).run s' = s') :
      Circuit.run (ys.flatMap f) s' = s' := by
    induction ys with
    | nil => rfl
    | cons i ys ih =>
      rw [List.flatMap_cons, Circuit.run_append, h i List.mem_cons_self]
      exact ih (fun _ hj => h _ (List.mem_cons_of_mem _ hj))
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    rw [List.flatMap_cons, Circuit.run_append]
    obtain ⟨notin, nodup⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp mem with rfl | hm
    · rw [active]
      exact all xs (fun j hj => inactive j (List.mem_cons_of_mem _ hj)
        (fun e => notin (e ▸ hj)) _ hs')
    · rw [inactive i List.mem_cons_self (fun e => notin (e ▸ hm)) s hs]
      exact ih nodup hm (fun j hj => inactive j (List.mem_cons_of_mem _ hj))

private theorem run_cell (g : p.Good) (ct : p.Covers t)
    (h : p.Source O s d x) (hx : x < 2 ^ p.w) (hj : j < p.w)
    {u} (hu : u < 2 ^ p.w) :
    (p.cell t d j u).run s =
      if u = x then toggle s (p.bank (!d) j) (((t x).eval O).testBit j) else s := by
  have guesses_full : ∀ b, b ∈ guesses := by decide
  refine single (P := fun s => p.Source O s d x)
    (k := (O (t x).left, O (t x).right))
    (by decide) (guesses_full _) h ?_ ?_ ?_
  · split
    · exact h.toggle g hj _
    · exact h
  · rw [run_pulse g ct h hx hj hu]
    simp
  · intro b _ hb _ h
    rw [run_pulse g ct h hx hj hu, ite_eq_right (fun e => hb e.2)]

private theorem run_column (g : p.Good) (ct : p.Covers t)
    (h : p.Source O s d x) (hx : x < 2 ^ p.w) (hj : j < p.w) :
    (p.column t d j).run s =
      toggle s (p.bank (!d) j) (((t x).eval O).testBit j) := by
  refine single (P := fun s => p.Source O s d x)
    List.nodup_range (List.mem_range.mpr hx) h (h.toggle g hj _) ?_ ?_
  · rw [run_cell g ct h hx hj hx, ite_eq_left rfl]
  · intro u hu ne _ h
    rw [run_cell g ct h hx hj (List.mem_range.mp hu), ite_eq_right ne]

theorem Holds.fragment (h : p.Holds O s d x y) (g : p.Good)
    (ct : p.Covers t) (hx : x < 2 ^ p.w) :
    p.Holds O ((p.fragment t d).run s) d x (y ^^^ (t x).eval O) := by
  let mem (n) := Circuit.run ((List.range n).flatMap (p.column t d)) s
  have loop (n) (hn : n ≤ p.w) :
      p.Source O (mem n) d x ∧ ∀ i < p.w,
        (mem n).testBit (p.bank (!d) i) =
          if i < n then (y ^^^ (t x).eval O).testBit i else y.testBit i := by
    induction n with
    | zero =>
      simp only [Nat.not_lt_zero, ite_false]
      exact ⟨h.toSource, h.other⟩
    | succ n ih =>
      obtain ⟨h₁, h₂⟩ := ih (Nat.le_of_succ_le hn)
      have e : mem (n + 1) = (p.column t d n).run (mem n) := by
        simp [mem, List.range_succ]
      rw [e, run_column g ct h₁ hx hn]
      refine ⟨h₁.toggle g hn _, fun i hi => ?_⟩
      by_cases eq : i = n
      · subst i
        rw [testBit_toggle_self, h₂ n hn, ite_eq_right (lt_irrefl _),
          ite_eq_left (Nat.lt_succ_self _), Nat.testBit_xor]
      rw [testBit_toggle_of_ne (fun e => eq (g.bank hi hn e).2), h₂ i hi]
      simp only [show i < n + 1 ↔ i < n by omega]
  obtain ⟨h₁, h₂⟩ := loop _ le_rfl
  exact ⟨h₁, fun i hi => (h₂ i hi).trans (ite_eq_left hi)⟩

end Panel
end OAI.MathematicalPhysics.NewtonianGravity.Rev.Query

/-! ### Uniform expansion of the table gadget. -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Rev.Query.Panel

open NC Filter

variable {α β : Type} {C : Ctx α} {m : NC.Mode}

structure Fast (m : NC.Mode) (C : Ctx α) (p : α → Panel) : Prop where
  w : Runs .nc C (fun a => (p a).w)
  poly : C.Poly (fun a => (p a).w)
  work : Each m C (fun a => (p a).slots) (fun a => (p a).work)
  read : Each m C (fun a => (p a).cap) (fun a => (p a).read)

namespace Fast

variable {p : α → Panel}

theorem lift (h : Fast m C p) {D : Ctx β} {k} (e : Ext C D k) :
    Fast m D (fun b => p (k b)) :=
  ⟨h.w.lift e, e.poly h.poly, fun e' => h.work (e.trans e'), fun e' => h.read (e.trans e')⟩

theorem bank (h : Fast m C p) (d : Bool) {i} (hi : Runs .nc C i)
    (hb : ∀ᶠ a in C.l, i a < (p a).w) :
    Runs m C (fun a => (p a).bank d (i a)) :=
  h.work (Ext.refl C)
    (show Runs .nc C (fun a => (p a).offset d (i a)) from
      (Runs.const d).cond (h.w.add hi) hi)
    (hb.mono fun _ hi => off_slots hi d)

variable {t : α → ℕ → Row}

private theorem indexPulse (h : Fast m C p) (d : Bool)
    (ct : ∀ a, (p a).Covers (t a))
    {j u} (hj : Runs .nc C j) (bj : ∀ᶠ a in C.l, j a < (p a).w) (hu : Runs .nc C u)
    (row : FastRow C (fun a => t a (u a))) (g : Bool × Bool) :
    Index m C (fun a => (p a).pulse (t a) d (j a) (u a) g) := by
  unfold pulse
  apply index_mcx (h.w.add (Runs.const _)) (h.bank (!d) hj bj)
  · intro β D k e i hi hb
    refine h.work e (((Runs.const 2).mul (h.w.lift e)).add hi) ?_
    exact hb.mono fun _ hb => by dsimp only [slots] at hb ⊢; omega
  · have hl := h.read (Ext.refl C) row.left (Eventually.of_forall fun a => (ct a _).1)
    have hr := h.read (Ext.refl C) row.right (Eventually.of_forall fun a => (ct a _).2)
    intro β D k e i hi hb
    have hw := (h.lift e).bank d (hi.sub (Runs.const 3))
      ((hb.and (e.tendsto.eventually bj)).mono (by
        rintro _ ⟨hx, hy⟩; dsimp only at hx hy ⊢; omega))
    unfold lit
    nc [row.result g]

private theorem indexCell (h : Fast m C p) (d : Bool)
    (ct : ∀ a, (p a).Covers (t a))
    {j u} (hj : Runs .nc C j) (bj : ∀ᶠ a in C.l, j a < (p a).w) (hu : Runs .nc C u)
    (row : FastRow C (fun a => t a (u a))) :
    Index m C (fun a => (p a).cell (t a) d (j a) (u a)) := by
  unfold cell
  generalize guesses = gs
  induction gs with
  | nil => exact Index.const []
  | cons g _ ih => exact (indexPulse h d ct hj bj hu row g).append ih

theorem index_fragment (h : Fast m C p) (d : Bool)
    (ct : ∀ a, (p a).Covers (t a))
    (fast : ∀ {β : Type} {D : Ctx β} {k}, Ext C D k → ∀ {u}, Runs .nc D u →
      FastRow D (fun b => t (k b) (u b))) :
    Index m C (fun a => (p a).fragment (t a) d) := by
  have hw := h.w
  have bw := hw.two_pow h.poly
  have size : Runs .nc C (fun a => 4 * (8 * ((p a).w + 3) + 4)) := by nc
  refine (Index.range (m := .nc) hw).flatMap (bw.mul size)
    (Eventually.of_forall fun _ _ _ => length_column ..) ?_
  intro β D k e j hj hb
  refine (Index.range (m := .nc) (bw.lift e)).flatMap (size.lift e)
    (Eventually.of_forall fun _ _ _ => length_cell ..) ?_
  intro γ F r e' u hu _
  exact indexCell (h.lift (e.trans e')) d (fun _ => ct _) (hj.lift e')
    (Eventually.of_forall fun _ => List.mem_range.mp (hb _))
    hu (fast (e.trans e') hu)

end Fast
end OAI.MathematicalPhysics.NewtonianGravity.Rev.Query.Panel

/-!
## Building the reversible compiler

Apply table synthesis to each forward/backward transition of the
trajectory. Use two banks. For one step: from `(x,0)` write y using the
forward transition, then erase x using the backward transition. Finally
transfer y back into the first bank by copying and erasing.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Rev.Query

open NC

variable (M : Machine) (q : ℕ) (p : Args)

def copy (x : ℕ) : Row := ⟨0, 0, fun _ => x⟩

def step (P : Panel) : Circuit :=
  P.fragment (transition M p false) false ++ P.fragment (transition M p true) true ++
  P.fragment copy true ++ P.fragment copy false

def loop (P : Panel) (n : ℕ) : Circuit :=
  (List.replicate n (step M p P)).flatten

def main (P : Panel) (target : ℕ) : Circuit :=
  let c := loop M p P (rounds M p.q)
  c ++ [.xor target (P.bank false (high M p.q))] ++ c.reverse

variable {M q p} {P : Panel}

structure Match (M : Machine) (p : Args) (P : Panel) : Prop where
  w : P.w = width M p.q
  cap : P.cap = 2 ^ p.q

namespace Match

theorem high_lt (h : Match M p P) : high M p.q < P.w := by rw [h.w]; exact Nat.lt_succ_self _

theorem trans (h : Match M p P) (b) : P.Covers (transition M p b) :=
  fun x => by rw [h.cap]; exact transition_bound ..

theorem copy (h : Match M p P) : P.Covers Query.copy :=
  fun x => by rw [h.cap]; exact ⟨Nat.two_pow_pos _, Nat.two_pow_pos _⟩

end Match

variable {D S : Set ℕ} {target : ℕ}

theorem step_on (h : Match M p P) (on : P.On D S) : (step M p P).On D S :=
  (((Panel.fragment_on on (h.trans _) _).append (Panel.fragment_on on (h.trans _) _)).append
    (Panel.fragment_on on h.copy _)).append (Panel.fragment_on on h.copy _)

theorem loop_succ (n) : loop M p P (n + 1) = loop M p P n ++ step M p P := by
  simp [loop, List.replicate_succ']

theorem loop_on (h : Match M p P) (on : P.On D S) (n) :
    (loop M p P n).On D S := by
  induction n with
  | zero => exact Circuit.on_nil
  | succ n ih =>
    rw [loop_succ]
    exact ih.append (step_on h on)

theorem main_on (h : Match M p P) (on : P.On D S) (ht : target ∈ D) :
    (main M p P target).On D S := by
  refine ((loop_on h on _).append ?_).append (loop_on h on _).reverse
  exact Circuit.on_cons.mpr ⟨⟨ht, (on.bank h.high_lt false).2, trivial⟩, Circuit.on_nil⟩

variable {s : ℕ} {O : ℕ → Bool}

theorem run_step (h : Match M p P) (g : P.Good) {i} (hi : i < rounds M p.q)
    (hs : P.Holds O s false (traj M p O i) 0) :
    P.Holds O ((step M p P).run s) false (traj M p O (i + 1)) 0 := by
  have bound (j) (hj : j ≤ rounds M p.q) : traj M p O j < 2 ^ P.w := by
    rw [h.w]
    exact traj_bound M p O hj
  have cp x : (copy x).eval O = x := rfl
  have h₁ := hs.fragment g (h.trans false) (bound _ hi.le)
  rw [transition_fwd, Nat.zero_xor] at h₁
  have h₂ := h₁.flip.fragment g (h.trans true) (bound _ hi)
  rw [transition_bwd, Nat.xor_self] at h₂
  have h₃ := h₂.fragment g h.copy (bound _ hi)
  rw [cp, Nat.zero_xor] at h₃
  have h₄ := h₃.flip.fragment g h.copy (bound _ hi)
  rw [cp, Nat.xor_self] at h₄
  simp only [step, Circuit.run_append]
  exact h₄

theorem run_loop (h : Match M p P) (g : P.Good)
    (hs : P.Holds O s false 0 0) {i} (hi : i ≤ rounds M p.q) :
    P.Holds O ((loop M p P i).run s) false (traj M p O i) 0 := by
  induction i with
  | zero =>
    rw [traj_zero]
    exact hs
  | succ i ih =>
    rw [loop_succ, Circuit.run_append]
    exact run_step h g hi (ih (Nat.le_of_succ_le hi))

theorem run_main (h : Match M p P) (g : P.Good)
    (hs : P.Holds O s false 0 0)
    (on : P.On D S) (other : target ∉ S)
    {uses b} (halts : M.Halts O p.q uses (M.init p.n p.addr p.prog) b) :
    (main M p P target).run s = toggle s target b := by
  have hit := (run_loop h g hs le_rfl).value _ h.high_lt
  have ne : P.bank false (high M p.q) ≠ target :=
    fun e => other (e ▸ (on.bank h.high_lt false).2)
  simp only [main, Circuit.run_append, Circuit.run_cons, Circuit.run_nil]
  rw [Gate.act_xor ne, hit, traj_result halts,
    (loop_on h on _).reverse.toggle other, Circuit.run_reverse_run]

/-! ### Cost and padding -/

def K (M : Machine) := 14 * coeff M + 14

theorem slots (h : Match M p P) : P.slots ≤ K M * (p.q + 1) := by
  rw [Panel.slots, h.w, width, high, depth, K, Nat.add_mul, Nat.mul_assoc 14]
  omega

theorem fragment_le (P : Panel) (t d) :
    (P.fragment t d).length ≤ 2 ^ (3 * P.w + 7) := by
  rw [Panel.length_fragment,
    show 3 * P.w + 7 = P.w + (P.w + (P.w + 7)) by omega,
    pow_add, pow_add, pow_add]
  have := Nat.lt_two_pow_self (n := P.w)
  exact Nat.mul_le_mul this.le (Nat.mul_le_mul_left _ (by omega))

theorem step_le (M p P) :
    (step M p P).length ≤ 2 ^ (3 * P.w + 9) := by
  simp only [step, List.length_append]
  refine le_trans (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (fragment_le ..) (fragment_le ..)) (fragment_le ..))
    (fragment_le ..)) ?_
  rw [show 3 * P.w + 9 = (3 * P.w + 7) + 2 by omega, pow_add _ (3 * P.w + 7) 2]
  omega

theorem loop_length (M p P n) :
    (loop M p P n).length = n * (step M p P).length := by
  induction n with
  | zero => simp [loop]
  | succ n ih => rw [loop_succ, List.length_append, ih, Nat.succ_mul]

theorem main_length (h : Match M p P) (target) :
    (main M p P target).length ≤ 2 ^ (K M * (p.q + 1)) := by
  let e := depth M p.q * 2 + (3 * P.w + 9)
  have hloop : (loop M p P (rounds M p.q)).length ≤ 2 ^ e := by
    rw [loop_length, rounds, count, ← pow_mul, pow_add]
    exact Nat.mul_le_mul_left _ (step_le ..)
  have bound : e + 2 ≤ K M * (p.q + 1) := by
    dsimp only [e]
    rw [h.w, width, high, depth, K, Nat.add_mul, Nat.mul_assoc 14]
    omega
  simp only [main, List.length_append, List.length_cons, List.length_nil, List.length_reverse]
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) bound)
  rw [pow_add]
  have := Nat.two_pow_pos e
  omega

def idle (i : ℕ) : Gate := ⟨i, .const false, .const false⟩

def circuit (M : Machine) (p : Args) (P : Panel) (target : ℕ) : Rev.Circuit :=
  fit (2 ^ (K M * (p.q + 1))) (idle target) (main M p P target)

theorem circuit_on (h : Match M p P) (on : P.On D S) (ht : target ∈ D) :
    (circuit M p P target).On D S := by
  rw [circuit, fit_of_le (main_length h _)]
  refine (main_on h on ht).append ?_
  intro g hg
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hg
  exact ⟨ht, trivial, trivial⟩

theorem run_circuit (h : Match M p P) (target s) :
    (circuit M p P target).run s = (main M p P target).run s := by
  have aux n s : Circuit.run (List.replicate n (idle target)) s = s := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, Circuit.run_cons]
      exact ih
  rw [circuit, fit_of_le (main_length h _), Circuit.run_append, aux]

theorem correct (h : Match M p P)
    {uses b} (halts : M.Halts O p.q uses (M.init p.n p.addr p.prog) b)
    (inj : Set.InjOn P.work (Set.Iio (K M * (p.q + 1))))
    (other : ∀ i < K M * (p.q + 1), target ≠ P.work i)
    (clean : ∀ i < K M * (p.q + 1), s.testBit (P.work i) = false)
    (fixed : ∀ i < 2 ^ p.q, (P.read i).On
      (insert target (P.work '' Set.Iio (K M * (p.q + 1))))ᶜ)
    (input : ∀ i < 2 ^ p.q, (P.read i).read s = O i) :
    (circuit M p P target).run s = toggle s target b := by
  have le := Set.Iio_subset_Iio (slots h)
  rw [← h.cap] at fixed input
  have g : P.Good :=
    ⟨inj.mono le, fun i hi => (fixed i hi).mono (Set.compl_subset_compl.mpr
      ((Set.image_mono le).trans (Set.subset_insert ..)))⟩
  have init (d) : P.Stores s d 0 := fun i hi => by
    rw [Nat.zero_testBit]
    exact clean _ (le (P.off_slots hi d))
  have on : P.On Set.univ {target}ᶜ :=
    ⟨fun _ hi => ⟨trivial, (other _ (le hi)).symm⟩,
      fun i hi => (fixed i hi).mono (Set.compl_subset_compl.mpr
        (Set.singleton_subset_iff.mpr (Set.mem_insert ..)))⟩
  rw [run_circuit h]
  exact run_main h g ⟨⟨init _, input⟩, init _⟩ on (fun e => e rfl) halts

/-! ### Uniform expansion -/

theorem index (M : Machine) {α : Type} {C : Ctx α} {m : NC.Mode}
    {p : α → Args} {P : α → Panel} {t : α → ℕ}
    (h : ∀ a, Match M (p a) (P a)) (hp : Runs .nc C p) (bq : C.Poly (fun a => (p a).q))
    (hf : Panel.Fast m C P) (ht : Runs m C t) :
    Index m C (fun a => circuit M (p a) (P a) (t a)) := by
  have it b : Index m C (fun a => (P a).fragment (transition M (p a) b) b) :=
    hf.index_fragment b (fun a => (h a).trans _) (fun e _ hu =>
      fast_transition M (hp.lift e) (e.poly bq) b hu)
  have ic b : Index m C (fun a => (P a).fragment copy b) :=
    hf.index_fragment b (fun a => (h a).copy)
      (fun _ _ hu => ⟨Runs.const 0, Runs.const 0, fun _ => hu⟩)
  have is : Index m C (fun a => step M (p a) (P a)) := by unfold step; nc
  have il : Index m C (fun a => loop M (p a) (P a) (rounds M (p a).q)) := by
    unfold loop; nc
  have hb := hf.bank false (runs_high M (Args.runs_q hp))
    (Filter.Eventually.of_forall fun a => (h a).high_lt)
  unfold circuit main idle
  nc

def panel (M : Machine) (q : ℕ) (work : ℕ → ℕ) (read : ℕ → Wire) : Panel :=
  ⟨width M q, work, 2 ^ q, read⟩

theorem build (M : Machine) : Nonempty (Compiler M) :=
  ⟨{ K := K M
     pos := by unfold K; omega
     compile := fun q n a g target work read =>
       circuit M ⟨q, n, a, g⟩ (panel M q work read) target
     length := fun _ _ _ _ _ _ _ => length_fit ..
     on := by
       intro q n a g target work read D S ht hw hr
       have h : Match M ⟨q, n, a, g⟩ (panel M q work read) := ⟨rfl, rfl⟩
       exact circuit_on h ⟨fun i hi => hw i (hi.trans_le (slots h)), hr⟩ ht
     correct := by
       intro q n a g target work read s b O uses
       have h : Match M ⟨q, n, a, g⟩ (panel M q work read) := ⟨rfl, rfl⟩
       exact correct h
     index := by
       intro α C m q n a g target work read hq bq hn ha hg ht hw hr
       have h i : Match M ⟨q i, n i, a i, g i⟩ (panel M (q i) (work i) (read i)) := ⟨rfl, rfl⟩
       exact index M h (Args.runs_mk hq hn ha hg) bq
         ⟨runs_width M hq, poly_width M bq,
           fun e _ hi hb => hw e hi (hb.mono fun _ hi => hi.trans_le (slots (h _))),
           hr⟩ ht }⟩

end OAI.MathematicalPhysics.NewtonianGravity.Rev.Query

namespace OAI.MathematicalPhysics.NewtonianGravity.Rev

/-- Uniform reversible bit-query compiler. -/
public theorem compilerTheorem : CompilerTheorem := Query.build

end OAI.MathematicalPhysics.NewtonianGravity.Rev
