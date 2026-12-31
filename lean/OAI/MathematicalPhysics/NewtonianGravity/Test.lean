module

public import OAI.MathematicalPhysics.NewtonianGravity.Index
public import OAI.MathematicalPhysics.NewtonianGravity.NC.RawQ
public import Mathlib.Data.Nat.Sqrt
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
import OAI.MathematicalPhysics.NewtonianGravity.NC.List

/-!
# Computational contracts for schedules and stop requests

Paper I §§M, ZC, ZD. For the two-ended construction and applications including Paper IV.

* Scheduled information for predictions (`Song.Known`).
* The `Test` input; can depend on a conserved scalar and a ghost sequence.
* `Test.Robust`: computation from coarse measurements. Implies exact locality
  suitable for stitching with a changing ghost.
* `Chat`: a contract for suffix programs; installing these in tests.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity

/-! ## The score

Computations with placements or references require the schedule
over suitable ranges. `Song.Known` expresses that a sufficiently long prefix
is computationally available. It refers to indices and tape (both sides,
and messages); normally the theme is fixed.
-/

open NC

instance : Encode Side where
  code
    | .future => 0
    | .past => 1
  inj := by rintro (_ | _) (_ | _) <;> decide

namespace One

instance : Encode Edge where
  code e := code (e.side, e.i)
  inj := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    injection Encode.inj h with hs hi
    cases hs; cases hi; rfl

variable {r : ℕ}

abbrev Note (r : ℕ) := (Fin (r + 1) × Fin (r + 1)) × List Bool

def Song.note (s : Song r) (i : ℕ) : Note r :=
  ((s.tape .future i, s.tape .past i), s.msg i)

/-- The score through depth `b` (inclusive). -/
def Song.take (s : Song r) (b : ℕ) : List (Note r) :=
  (List.range (b + 1)).map s.note

theorem Song.Same.take {s w : Song r} {b : ℕ} (h : s.Same w b) :
    s.take b = w.take b := by
  apply List.map_congr_left
  intro i hi
  have hi := Nat.le_of_lt_succ (List.mem_range.mp hi)
  simp only [note, h.tape _ _ hi, h.msg _ hi]

structure Song.Known {α : Type} (m : Mode) (C : Ctx α) (s : α → Song r)
    (b : α → ℕ) : Prop where
  runs_c : Runs m C fun a => (s a).c
  poly_c : C.Poly fun a => (s a).c
  runs_depth : Runs m C b
  poly_depth : C.Poly b
  runs_take : Runs m C fun a => (s a).take (b a)

abbrev Ghost := ℕ → Bool

def Ghost.take (τ : Ghost) (n : ℕ) : List Bool :=
  (List.range n).map τ

def ghostDepth (c j : ℕ) : ℕ :=
  if 2 ^ c ≤ j then ghostBits j else 0

def Ghost.label (τ : Ghost) (c j : ℕ) : List Bool :=
  τ.take (ghostDepth c j)

@[simp] theorem Ghost.length_take (τ : Ghost) (n) : (τ.take n).length = n := by simp [take]

theorem Ghost.take_take (τ : Ghost) {n n' : ℕ} (h : n ≤ n') :
    (τ.take n').take n = τ.take n := by
  simp only [take, ← List.map_take, List.take_range, min_eq_left h]

theorem ghostDepth_le (c j) : ghostDepth c j ≤ ghostBits j := by
  unfold ghostDepth; split
  · exact le_rfl
  · exact Nat.zero_le _

theorem ghostDepth_mono (c) : Monotone (ghostDepth c) := by
  intro i j h
  by_cases hi : 2 ^ c ≤ i
  · rw [ghostDepth, ghostDepth, ite_eq_left hi, ite_eq_left (hi.trans h)]
    exact Nat.mul_le_mul_left _ (Nat.size_le_size (Nat.add_le_add_right h _))
  · rw [ghostDepth, ite_eq_right hi]
    exact Nat.zero_le _

theorem Ghost.label_take (τ : Ghost) (c) {i j : ℕ} (h : i ≤ j) :
    (τ.label c j).take (ghostDepth c i) = τ.label c i :=
  τ.take_take (ghostDepth_mono c h)

/-! ## Tests -/

open Filter

/-- Cumulative stopping quotas, starting at 0. -/
structure Quota (q : ℕ → ℝ) : Prop where
  mono : Monotone q
  le_one : ∀ i, q i ≤ 1
  zero : q 0 = 0

structure Test (r : ℕ) where
  good : Set ℝ
  sched : ℝ → ℕ → Ghost → Tape r
  stop : ℝ → ℕ → ℕ → ℝ
  past : ℝ → ℕ → ℕ → Bool

/-- Default schedule on the first `j` blocks for sufficiently large `c`. -/
def Test.Prefix (t : Test r) (p : Palette r) (j : ℕ) : Prop :=
  ∀ᶠ c in atTop, ∀ z ∈ t.good, ∀ τ, (t.sched z c τ).Prefix p j

theorem Test.Prefix.mono {t : Test r} {p : Palette r} {j i : ℕ}
    (h : t.Prefix p j) (hij : i ≤ j) : t.Prefix p i :=
  Filter.Eventually.mono h fun _ hc _ hz _ => (hc _ hz _).mono hij

/-! ## Robustness

The real operands are normalized masses and the invariant. We provide
measurements to √n bits, where n is size in bits, expecting robust computation:

* exact or approximate, as specified;
* given access to measurements (coarse data need not themselves satisfy
  the mathematical input conditions), and discrete arguments;
* required only when the invariant lies in a good set, which need not
  be recognizable;
* uniform NC in some cases; for scheduling, positive space rate,
  with resource cutoff (larger cutoff: more index range for less rate).

For schedules and stops computed without measurements, e.g. in
constructing examples of Paper I Theorem B with fixed laws, measurement
error isn't an issue; of course the resource bounds still have to be met.
-/

variable {α ι : Type}

/-- Access via NC to some measurement to √n bits. -/
def HasSample (C : Ctx α) (x : α → ℝ) : Prop :=
  ∃ q, RunsQ .nc C q ∧
    ∀ᶠ a in C.l, |x a - q a| ≤ ((2 : ℝ) ^ (C.n a).sqrt)⁻¹

/-- Computational scenarios for the scheduling/stopping interface. -/
structure Sample (C : Ctx α) (m : ι → ℝ) (G : Set ℝ) (z : α → ℝ) : Prop where
  tendsto : Tendsto C.n C.l atTop
  good : ∀ᶠ a in C.l, z a ∈ G
  mass : ∀ i, HasSample C (fun _ => m i)
  invariant : HasSample C z

/-- An integer argument is at most polynomial in size, not just in bits. -/
structure Slot (C : Ctx α) (j : α → ℕ) : Prop where
  runs : Runs .nc C j
  poly : C.Poly j

/-- Robust computation (exact, discrete answer). -/
def Robust {β : Type} [Encode β] (m : ι → ℝ) (G : Set ℝ) (f : ℝ → ℕ → β) : Prop :=
  ∀ {α : Type} {C : Ctx α} {z j}, Sample C m G z → Slot C j →
    Runs .nc C (fun a => f (z a) (j a))

/-- Robust computation of stopping thresholds, to an accuracy
that suffices given guard strips. -/
def RobustCut (m : ι → ℝ) (G : Set ℝ) (f : ℝ → ℕ → ℕ → ℝ) : Prop :=
  ∀ {α : Type} {C : Ctx α} {z j k}, Sample C m G z → Slot C j → Slot C k →
    ∃ q, RunsQ .nc C q ∧
      ∀ᶠ a in C.l, |f (z a) (j a) (k a) - q a| ≤ (((j a : ℝ) + k a + 1) ^ 100)⁻¹

def RobustPast (m : ι → ℝ) (G : Set ℝ) (f : ℝ → ℕ → ℕ → Bool) : Prop :=
  ∀ {α : Type} {C : Ctx α} {z j k}, Sample C m G z → Slot C j → Slot C k →
    Runs .nc C (fun a => f (z a) (j a) (k a))

/-- Computational contract on one side of a test's schedule. Given index
and the ghost label there, answer which tone to play at that block. -/
def Schedules (m : ι → ℝ) (G : Set ℝ) (J : ℕ)
    (f : ℝ → ℕ → Ghost → ℕ → Fin (r + 1)) : Prop :=
  ∀ ⦃α : Type⦄ ⦃C : Ctx α⦄ ⦃z : α → ℝ⦄ ⦃c j : α → ℕ⦄ ⦃τ : α → Ghost⦄,
    Sample C m G z → Slot C c → Slot C j →
    Runs .nc C (fun a => (τ a).label (c a) (j a)) →
    (∀ᶠ a in C.l, j a ≤ (J + 1) * C.n a) →
    Runs (.rate ((J : ℝ) + 1)⁻¹) C (fun a => f (z a) (c a) (τ a) (j a))

/-- Robust computation of a test. The quota bound and monotonicity of
`stop` are checked separately. -/
structure Test.Robust (t : Test r) (m : ι → ℝ) (J : ℕ) : Prop where
  sched (s : Side) : Schedules m t.good J (fun z c τ => t.sched z c τ s)
  stop : RobustCut m t.good t.stop
  past : RobustPast m t.good t.past

theorem Test.Robust.mono {t : Test r} {m : ι → ℝ} {I J : ℕ}
    (h : t.Robust m J) (le : I ≤ J) : t.Robust m I := by
  refine { h with sched := ?_ }
  intro s α C z c j τ hz hc hj hm hl
  exact (h.sched s hz hc hj hm (hl.mono fun _ h => h.trans
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ le)))).rate_mono
    (inv_anti₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
      (by exact_mod_cast Nat.succ_le_succ le))

/-! ## Exact locality

For a fixed good invariant, schedules are needed to depend only on the
*local* ghost label as far as ghost dependence goes. Even though computation
is asymptotic, exact locality follows from `Schedules`. The contractual
call can be made in a context with no dependence on the rest of the ghost,
and with coarse data for any fixed values of the (finitely many) real operands:
pad out to arbitrarily large input length with the requisite measurements.
-/

variable {m : ι → ℝ} {G : Set ℝ} {J : ℕ}
variable {β : Type} {C : Ctx α} {D : Ctx β}

lemma HasSample.lift {x : α → ℝ} {f} (h : HasSample C x) (e : Ext C D f) :
    HasSample D (fun b => x (f b)) := by
  obtain ⟨q, hq, he⟩ := h
  exact ⟨_, hq.lift e, (e.tendsto.eventually he).mono fun b hb => (e.n b) ▸ hb⟩

lemma Sample.lift {z : α → ℝ} (h : Sample C m G z) {f} (e : Ext C D f) :
    Sample D m G (fun b => z (f b)) :=
  ⟨(h.tendsto.comp e.tendsto).congr e.n, e.tendsto.eventually h.good,
    fun i => HasSample.lift (f := f) (h.mass i) e, HasSample.lift h.invariant e⟩

-- A nonvacuous context giving samples of any finitely many operands.
private lemma samples (X : Finset ℝ) :
    ∃ C : Ctx ℕ, C.l.NeBot ∧ Tendsto C.n C.l atTop ∧
      ∀ x ∈ X, HasSample C (fun _ => x) := by
  induction X using Finset.induction with
  | empty =>
    exact ⟨⟨id, atTop, fun _ => 0, IsPoly.const _⟩, inferInstanceAs (atTop : Filter ℕ).NeBot,
      tendsto_id, fun x hx => False.elim ((Finset.notMem_empty x) hx)⟩
  | @insert x X _ ih =>
    obtain ⟨C, hl, hn, hX⟩ := ih
    let y a := Int.fract x * (2 : ℝ) ^ (C.n a)
    have hp (n : ℕ) : 0 < (2 : ℝ) ^ n := pow_pos zero_lt_two n
    have hy a : 0 ≤ y a := mul_nonneg (Int.fract_nonneg _) (hp _).le
    have h : C.Small (fun a => ⌊y a⌋₊) := by
      refine IsPoly.self.mono (.of_forall fun a => Nat.size_le.mpr ((Nat.floor_lt (hy a)).mpr ?_))
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact mul_lt_of_lt_one_left (hp _) (Int.fract_lt_one _)
    refine ⟨C.more _ h, hl, hn, fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with he | hX'
    · subst z
      refine ⟨_, (RunsQ.intCast (Runs.const ⌊x⌋)).add
        ((RunsQ.natCast Runs.extra).div ((RunsQ.ofNat 2).pow Runs.n IsPoly.self)),
        Eventually.of_forall fun a => ?_⟩
      apply le_trans _ (inv_anti₀ (hp _) (pow_le_pow_right₀ one_le_two (C.n a).sqrt_le_self))
      rw [← sub_sub, ← one_div, sub_div' (hp _).ne', abs_div, abs_of_pos (hp _)]
      apply div_le_div_of_nonneg_right _ (hp _).le
      change |y a - ↑⌊y a⌋₊| ≤ 1
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (hy _)))]
      exact (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le
    · exact HasSample.lift (hX _ hX') (Ext.more h)

lemma Schedules.agree [Fintype ι] {f : ℝ → ℕ → Ghost → ℕ → Fin (r + 1)}
    (h : Schedules m G J f) {z} (hz : z ∈ G) {c j} {τ τ' : Ghost}
    (he : τ.label c j = τ'.label c j) : f z c τ j = f z c τ' j := by
  obtain ⟨C, hl, hn, hX⟩ := samples (insert z (Finset.univ.image m))
  have smp : Sample C m G (fun _ => z) :=
    ⟨hn, .of_forall fun _ => hz, fun i => hX _ (by simp), hX _ (by simp)⟩
  -- Extend by a hidden ghost having the same label; the answer
  -- has to be independent of this extension.
  let D := C.fiber (fun _ g => (g : Ghost).label c j = τ.label c j)
  have smp' : Sample D m G (fun _ => z) := smp.lift (Ext.fiber _ _)
  have slot k : Slot D (fun _ => k) := ⟨Runs.const _, IsPoly.const _⟩
  have label : Runs .nc D (fun b => b.2.label c j) :=
    (Runs.const (τ.label c j)).congr (C.eventually_fiber.mpr
      (.of_forall fun _ _ h => h.symm))
  have len := smp'.tendsto.eventually (eventually_ge_atTop j)
  obtain ⟨S, hS, hloc⟩ := (h (τ := Prod.snd) smp' (slot c) (slot j) label
    (len.mono fun _ hi => hi.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))).local
  obtain ⟨a, ha⟩ := (C.eventually_fiber.mp hS).exists
  exact hloc _ (ha τ rfl) _ (ha τ' he.symm) rfl rfl

def bandwidth (K j : ℕ) : ℕ :=
  3 * j.size + K

def Hears (C : Ctx α) (τ : α → Ghost) (j : α → ℕ) (K : ℕ) : Prop :=
  Runs .nc C (fun a => (τ a).take (bandwidth K (j a)))

/-- The echo variant, with depth and positive rate allowances.
This suffices for palette schedules. -/
def Chat {β : Type} [Encode β] (m : ι → ℝ) (G : Set ℝ) (f : ℝ → Ghost → ℕ → β)
    (J : ℕ) : Prop :=
  ∃ K, ∀ {α : Type} {C : Ctx α} {z τ j}, Sample C m G z → Slot C j → Hears C τ j K →
    (∀ᶠ a in C.l, j a ≤ (J + 1) * C.n a) →
      Runs (.rate ((J : ℝ) + 1)⁻¹) C (fun a => f (z a) (τ a) (j a))

/-- Exact rational, NC, any polynomial depth, for height programs. -/
def ChatQ (m : ι → ℝ) (G : Set ℝ) (f : ℝ → Ghost → ℕ → ℝ) : Prop :=
  ∃ K, ∀ {α : Type} {C : Ctx α} {z τ j}, Sample C m G z → Slot C j → Hears C τ j K →
    RunsQ .nc C (fun a => f (z a) (τ a) (j a))

/-- Hold the start letter for the first `2^c` slots; then play the suffix. -/
def hold (p : Palette r) (s : Side) (c : ℕ)
    (f : ℕ → Fin (r + 1)) (j : ℕ) :=
  if j < 2 ^ c then p.start s else f (j - 2 ^ c)

private lemma bandwidth_le {K c j : ℕ} (hc : K ≤ c) (hj : 2 ^ c ≤ j) :
    bandwidth K (j - 2 ^ c) ≤ ghostDepth c j := by
  rw [ghostDepth, ite_eq_left hj, ghostBits, bandwidth]
  have := Nat.size_le_size (Nat.sub_le j (2 ^ c))
  have := Nat.size_le_size (show j ≤ j + 1 from Nat.le_succ j)
  have := Nat.lt_size.mpr hj
  omega

private lemma schedule_side (p : Palette r) (s : Side)
    {e : ℝ → Ghost → ℕ → Fin (r + 1)} (he : Chat m G e J) :
    ∃ f, Schedules m G J f ∧ ∀ᶠ c in atTop, ∀ z τ, f z c τ = hold p s c (e z τ) := by
  obtain ⟨K, he⟩ := he
  refine ⟨fun z c τ j =>
    if K ≤ c ∧ 2 ^ c ≤ j then e z τ (j - 2 ^ c) else p.start s, ?_, ?_⟩
  swap
  · filter_upwards [eventually_ge_atTop K] with c hc z τ
    funext j
    simp only [hold, ← not_le, hc, true_and, ite_not]
  intro α C z c j τ hz hc hj hτ hl
  have hpow := hc.runs.two_pow hc.poly
  apply (((Runs.const K).le hc.runs).and (hpow.le hj.runs)).up.cases
  · let A := {a | K ≤ c a ∧ 2 ^ c a ≤ j a}
    let j' a := j a - 2 ^ (c a)
    have ext := Ext.on C A
    have slot : Slot (C.on A) j' :=
      ⟨(hj.runs.sub hpow).lift ext, ext.poly (hj.poly.sub _)⟩
    have hears : Hears (C.on A) τ j' K :=
      ((hτ.lift ext).take (((Runs.const 3).mul slot.runs.size).add (Runs.const K))).congr
        (C.mem_on.mono fun a ha => (τ a).take_take (bandwidth_le ha.1 ha.2))
    exact (he (hz.lift ext) slot hears
      ((ext.tendsto.eventually hl).mono fun _ ha => (Nat.sub_le ..).trans ha)).congr
      (C.mem_on.mono fun _ ha => (ite_eq_left ha).symm)
  · exact (Runs.const _).congr (C.mem_on.mono fun _ ha => (ite_eq_right ha).symm)

/-- Install prescribed suffix schedules after a shared holding prefix. -/
theorem hold_test (p : Palette r) {e : ℝ → Ghost → Tape r}
    (hc : ∀ s, Chat m G (fun z τ => e z τ s) J)
    {stop past} (hs : RobustCut m G stop) (hp : RobustPast m G past) :
    ∃ t : Test r, t.Robust m J ∧ t.Prefix p J ∧ t.good = G ∧
      t.stop = stop ∧ t.past = past ∧
      ∀ᶠ c in atTop, ∀ z τ s, t.sched z c τ s = hold p s c (e z τ s) := by
  choose f run eventually using fun s => schedule_side p s (hc s)
  have ev := eventually_all.mpr eventually
  refine ⟨⟨G, fun z c τ s => f s z c τ, stop, past⟩,
    ⟨run, hs, hp⟩, ?_, rfl, rfl, rfl,
    ev.mono fun _ h z τ s => h s z τ⟩
  filter_upwards [ev, eventually_ge_atTop J] with c hf hJ z _ τ s j hj
  change f s z c τ j = _
  rw [hf, hold, ite_eq_left ((hj.trans_le hJ).trans Nat.lt_two_pow_self)]

end One
end OAI.MathematicalPhysics.NewtonianGravity
