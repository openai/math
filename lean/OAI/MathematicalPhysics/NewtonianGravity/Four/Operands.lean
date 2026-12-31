module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Readings
public import OAI.MathematicalPhysics.NewtonianGravity.Test
import OAI.MathematicalPhysics.NewtonianGravity.Four.Metric
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
import Mathlib.Logic.Godel.GodelBetaFunction

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Scheduler

open NC Filter

/-! ## Checking a primitive recursive computation -/

/-- Checking the claim `f n = v` at stage `s`. -/
structure Check (f : ℕ → ℕ) where
  ok : ℕ → ℕ → ℕ → Prop
  comp : Comp 0 (fun n v s => ans (ok n v s))
  runs {α : Type} {C : Ctx α} {n v s : α → ℕ} :
    Runs .nc C n → Runs .nc C v → Runs .nc C s → C.Poly s →
    Runs .nc C (fun a => ok (n a) (v a) (s a))
  sound {n v s} : ok n v s → f n = v
  complete (n) : ∀ᶠ s in atTop, ok n (f n) s

public theorem runs_pair {α : Type} {C : Ctx α} {x y : α → ℕ}
    (hx : Runs .nc C x) (hy : Runs .nc C y) :
    Runs .nc C (fun a => Nat.pair (x a) (y a)) := by
  unfold Nat.pair
  nc

attribute [local nc] runs_pair Check.runs

namespace Check
variable {f g : ℕ → ℕ}

def zero : Check (fun _ => 0) where
  ok _ v _ := 0 = v
  comp := by effective
  runs := by nc
  sound := id
  complete _ := Eventually.of_forall fun _ => rfl

def succ : Check Nat.succ where
  ok n v _ := n + 1 = v
  comp := by effective
  runs := by nc
  sound := id
  complete _ := Eventually.of_forall fun _ => rfl

def left : Check (fun n => n.unpair.1) where
  ok n v s := ∃ w < s, Nat.pair v w = n
  comp := by effective
  runs := by nc
  sound := by
    rintro n v s ⟨w, _, rfl⟩
    rw [Nat.unpair_pair]
  complete n := (eventually_gt_atTop n.unpair.2).mono fun _ h => ⟨_, h, Nat.pair_unpair n⟩

def right : Check (fun n => n.unpair.2) where
  ok n v s := ∃ w < s, Nat.pair w v = n
  comp := by effective
  runs := by nc
  sound := by
    rintro n v s ⟨w, _, rfl⟩
    rw [Nat.unpair_pair]
  complete n := (eventually_gt_atTop n.unpair.1).mono fun _ h => ⟨_, h, Nat.pair_unpair n⟩

def pair (F : Check f) (G : Check g) : Check (fun n => Nat.pair (f n) (g n)) where
  ok n v s := ∃ x < s, ∃ y < s, F.ok n x s ∧ G.ok n y s ∧ Nat.pair x y = v
  comp := by
    have hf := F.comp
    have hg := G.comp
    effective
  runs := by nc
  sound := by
    rintro n v s ⟨x, _, y, _, hx, hy, rfl⟩
    rw [F.sound hx, G.sound hy]
  complete n := by
    filter_upwards [eventually_gt_atTop (f n), eventually_gt_atTop (g n),
      F.complete n, G.complete n] with s hx hy hf hg using ⟨_, hx, _, hy, hf, hg, rfl⟩

def compose (F : Check f) (G : Check g) : Check (fun n => f (g n)) where
  ok n v s := ∃ x < s, G.ok n x s ∧ F.ok x v s
  comp := by
    have hf := F.comp
    have hg := G.comp
    effective
  runs := by nc
  sound := by
    rintro n v s ⟨x, _, hx, hv⟩
    rw [G.sound hx, F.sound hv]
  complete n := by
    filter_upwards [eventually_gt_atTop (g n), G.complete n, F.complete (g n)]
      with s hx hg hf using ⟨_, hx, hg, hf⟩

/-- Gödel beta capture of a finite trace. -/
def atIndex (a b i : ℕ) : ℕ := a % ((i+1)*b + 1)

theorem capture (t : ℕ → ℕ) (len : ℕ) :
    ∃ a b, ∀ i < len, atIndex a b i = t i := by
  let l := List.ofFn (fun i : Fin len => t i)
  let c := Nat.unbeta l
  refine ⟨c.unpair.1, c.unpair.2, fun i hi => ?_⟩
  have hi' : i < l.length := by simpa only [l, List.length_ofFn] using hi
  have e : c.beta i = l[i] := Nat.beta_unbeta_coe l ⟨i, hi'⟩
  exact e.trans (List.getElem_ofFn _)

/-- The primitive recursion. -/
noncomputable def traceAt (f g : ℕ → ℕ) (x y : ℕ) : ℕ :=
  Nat.rec (f x) (fun i v => g (Nat.pair x (Nat.pair i v))) y

/-- Verify a trace at stage `s` (caller ensures `y < s`). -/
def traceOK (F : Check f) (G : Check g) (x y v s : ℕ) :=
  ∃ a < s, ∃ b < s,
    atIndex a b y = v ∧
    F.ok x (atIndex a b 0) s ∧
    ∀ i < s, y ≤ i ∨
      G.ok (Nat.pair x (Nat.pair i (atIndex a b i))) (atIndex a b (i+1)) s

theorem trace_sound (F : Check f) (G : Check g) {x y v s : ℕ}
    (hy : y < s) (h : F.traceOK G x y v s) :
    traceAt f g x y = v := by
  obtain ⟨a, _, b, _, rfl, h₀, hstep⟩ := h
  suffices ∀ i ≤ y, traceAt f g x i = atIndex a b i from this y le_rfl
  intro i hi
  induction i with
  | zero => exact F.sound h₀
  | succ i ih =>
    change g (Nat.pair x (Nat.pair i (traceAt f g x i))) = _
    rw [ih (Nat.le_of_succ_le hi)]
    exact G.sound ((hstep i ((Nat.le_of_succ_le hi).trans_lt hy)).resolve_left
      (Nat.not_le_of_gt hi))

theorem trace_complete (F : Check f) (G : Check g) (x y : ℕ) :
    ∀ᶠ s in atTop, F.traceOK G x y (traceAt f g x y) s := by
  let t := traceAt f g x
  obtain ⟨a, b, hc⟩ := capture t (y+1)
  have hstep : ∀ᶠ s in atTop, ∀ i : Fin y,
      G.ok (Nat.pair x (Nat.pair i (t i))) (t (i+1 : ℕ)) s :=
    eventually_all.mpr fun i => G.complete _
  filter_upwards [eventually_gt_atTop a, eventually_gt_atTop b, F.complete x, hstep]
    with s ha hb h₀ hs
  refine ⟨a, ha, b, hb, hc y (Nat.lt_succ_self _), ?_, fun i _ => ?_⟩
  · rw [hc 0 (Nat.zero_lt_succ _)]
    exact h₀
  · rcases le_or_gt y i with h | h
    · exact Or.inl h
    · right
      rw [hc i (Nat.lt_succ_of_lt h), hc _ (Nat.succ_lt_succ h)]
      exact hs ⟨i, h⟩

theorem comp_trace (F : Check f) (G : Check g) :
    Comp 0 (fun x y v s => ans (F.traceOK G x y v s)) := by
  have hf := F.comp
  have hg := G.comp
  unfold traceOK atIndex
  effective

@[local nc] theorem runs_trace (F : Check f) (G : Check g)
    {α : Type} {C : Ctx α} {x y v s : α → ℕ}
    (hx : Runs .nc C x) (hy : Runs .nc C y)
    (hv : Runs .nc C v) (hs : Runs .nc C s) (bs : C.Poly s) :
    Runs .nc C (fun a => F.traceOK G (x a) (y a) (v a) (s a)) := by
  unfold traceOK atIndex
  nc

def prec (F : Check f) (G : Check g) : Check (Nat.unpaired (traceAt f g)) where
  ok n v s := ∃ x < s, ∃ y < s, Nat.pair x y = n ∧ F.traceOK G x y v s
  comp := by
    have := F.comp_trace G
    effective
  runs := by nc
  sound := by
    rintro n v s ⟨x, _, y, hy, rfl, h⟩
    rw [Nat.unpaired, Nat.unpair_pair]
    exact F.trace_sound G hy h
  complete n := by
    filter_upwards [eventually_gt_atTop n.unpair.1, eventually_gt_atTop n.unpair.2,
      F.trace_complete G n.unpair.1 n.unpair.2] with s hx hy h
    exact ⟨_, hx, _, hy, Nat.pair_unpair n, h⟩

theorem exists_of_primrec (hf : Nat.Primrec f) : Nonempty (Check f) := by
  induction hf with
  | zero => exact ⟨zero⟩
  | succ => exact ⟨succ⟩
  | left => exact ⟨left⟩
  | right => exact ⟨right⟩
  | pair _ _ hf hg => exact hf.map2 pair hg
  | comp _ _ hf hg => exact hf.map2 compose hg
  | prec _ _ hf hg => exact hf.map2 prec hg

end Check

/-! ## Normal form -/

open Primrec in
/-- Normal form: c.e. predicates as projections of primitive recursive graphs. -/
theorem witness {p : ℕ → Prop} (hp : Comp 0 p) :
    ∃ f, Nat.Primrec f ∧ ∀ n, p n ↔ ∃ w, f (Nat.pair n w) = 1 := by
  classical
  obtain ⟨r, hr, he⟩ := GM.stages (Comp.re_iff.mp hp)
  refine ⟨fun c => if r c.unpair.1 c.unpair.2 then 1 else 0, ?_, ?_⟩
  · exact nat_iff.mp (Primrec.ite (hr.comp (fst.comp unpair) (snd.comp unpair))
      (const 1) (const 0))
  · simp [he]

/-! ## Slow semidecision with a tape -/

variable {D : Set (ℕ → Bool)}

/-- A trial checking a c.e. predicate on tapes and natural numbers. -/
public structure Trial where
  accepts : (ℕ → Bool) → ℕ → ℕ → Prop
  comp : Comp 0 (fun t n s => ans (accepts t n s))
  runs {α : Type} {C : Ctx α} {t : α → ℕ → Bool} {n s : α → ℕ} :
    Runs .nc C n → Runs .nc C s → C.Poly s → Each .nc C s t →
    Runs .nc C (fun a => accepts (t a) (n a) (s a))
  mono t n : Monotone (accepts t n)
  congr {t u : ℕ → Bool} {n s} : (∀ i < s, t i = u i) →
    (accepts t n s ↔ accepts u n s)

theorem presents_tape :
    Presents (fun (t : D) (q : ℕ × Bool) => t.val q.1 = q.2) := by
  have h : Presents (fun b c : Bool => b = c) :=
    Presents.of_test (by effective) (fun _ hg => Comp.of_graph hg)
  exact Presents.subtype.trans h.post.uncurry

def prefixOf (t : ℕ → Bool) (l w : ℕ) : Prop :=
  ∀ i < l, t i = w.testBit i

def codePrefix (n l w : ℕ) : ℕ :=
  Nat.pair n (Nat.pair l w)

/-- A c.e. disjunction of cylinders relative to the promise set. -/
theorem cylinders {p : D → ℕ → Prop} (hp : Comp 0 p) :
    ∃ c : ℕ → Prop, Comp 0 c ∧
      ∀ (t : D) n, p t n ↔ ∃ l w, c (codePrefix n l w) ∧ prefixOf t.val l w := by
  have hp' : Comp 0 (fun n t => p t n) := by effective
  obtain ⟨q, hq, he⟩ := hp'.decomp₂ presents_tape
  let cert n (l w : ℕ) :=
    ∃ u, q n u ∧ ∀ i ∈ u, i.1 < l ∧ w.testBit i.1 = i.2
  refine ⟨fun x => cert x.unpair.1 x.unpair.2.unpair.1 x.unpair.2.unpair.2, ?_, ?_⟩
  · unfold cert
    effective
  intro t n
  simp only [codePrefix, Nat.unpair_pair]
  refine (he n t).trans ?_
  constructor
  · rintro ⟨u, hu, ht⟩
    let l := u.toFinset.sup Prod.fst + 1
    have hw : prefixOf t.val l (bits l t.val) :=
      fun i hi => by rw [testBit_bits, ite_eq_left hi]
    refine ⟨l, _, ⟨u, hu, fun i hi => ?_⟩, hw⟩
    have hlt : i.1 < l := Nat.lt_succ_of_le (Finset.le_sup (List.mem_toFinset.mpr hi))
    exact ⟨hlt, (hw _ hlt).symm.trans (ht i hi)⟩
  · rintro ⟨l, w, ⟨u, hu, hu'⟩, hw⟩
    exact ⟨u, hu, fun i hi => (hw _ (hu' i hi).1).trans (hu' i hi).2⟩

/-- Test cylinders of length `l` and code `w`; certify them by witness
`b` and successful check at substage `u`. -/
def tryAll {f : ℕ → ℕ} (F : Check f) : Trial where
  accepts t n s := ∃ l < s, ∃ u < s, ∃ w < s, ∃ b < s,
    F.ok (Nat.pair (codePrefix n l w) b) 1 u ∧ prefixOf t l w
  comp := by
    have := F.comp
    unfold codePrefix prefixOf
    effective
  runs := by
    intro α C t n s hn hs bs ht
    apply hs.exists_lt bs
    intro _ D p e l hl hb
    have bl : D.Poly l := (e.poly bs).mono (hb.mono fun _ => Nat.le_of_lt)
    have htl : Each .nc D l (fun a => t (p a)) := by
      intro _ _ _ e' _ hi hi'
      exact ht (e.trans e') hi ((hi'.and (e'.tendsto.eventually hb)).mono fun _ h => h.1.trans h.2)
    apply (hs.lift e).exists_lt (e.poly bs)
    intro _ _ _ e' u hu hb'
    have := ((e.trans e').poly bs).mono (hb'.mono fun _ => Nat.le_of_lt)
    unfold codePrefix prefixOf
    nc
  mono t n := by
    rintro s s' le ⟨l, hl, u, hu, w, hw, b, hb, h⟩
    exact ⟨l, hl.trans_le le, u, hu.trans_le le, w, hw.trans_le le, b, hb.trans_le le, h⟩
  congr := by
    rintro t t' n s ht
    constructor <;> rintro ⟨l, hl, u, hu, w, hw, b, hb, ok, he⟩ <;>
      refine ⟨l, hl, u, hu, w, hw, b, hb, ok, fun i hi => ?_⟩
    · rw [← ht i (hi.trans hl), he i hi]
    · rw [ht i (hi.trans hl), he i hi]

/-- Arbitrary c.e. tests on a tape and a natural number can be evaluated,
in the limit, by a series of NC trials. The stage-`s` trial only needs the
first `s` bits of the tape; correctness (acceptance iff some stage succeeds)
is asserted under the tape promise. -/
public theorem trial {p : D → ℕ → Prop} (hp : Comp 0 p) :
    ∃ T : Trial, ∀ (t : D) n, p t n ↔ ∃ s, T.accepts t.val n s := by
  obtain ⟨c, hc, he⟩ := cylinders hp
  obtain ⟨f, hf, hw⟩ := witness hc
  obtain ⟨F⟩ := Check.exists_of_primrec hf
  refine ⟨tryAll F, fun t n => (he t n).trans ?_⟩
  constructor
  · rintro ⟨l, w, h, ht⟩
    obtain ⟨b, hb⟩ := (hw _).mp h
    obtain ⟨u, ok⟩ := (F.complete (Nat.pair (codePrefix n l w) b)).exists
    rw [hb] at ok
    obtain ⟨s, hl, hu, hw, hb⟩ := ((eventually_gt_atTop l).and <| (eventually_gt_atTop u).and
      ((eventually_gt_atTop w).and (eventually_gt_atTop b))).exists
    exact ⟨s, l, hl, u, hu, w, hw, b, hb, ok, ht⟩
  · rintro ⟨s, l, _, u, _, w, _, b, _, ok, ht⟩
    exact ⟨l, w, (hw _).mpr ⟨b, F.sound ok⟩, ht⟩

open OAI.MathematicalPhysics.NewtonianGravity.One Set

noncomputable section
@[expose] public section

/-! ## Grid margins -/

namespace Grid

/-- Distance to a binary grid. -/
def margin (x : ℝ) (k : ℕ) : ℝ :=
  let i := ⌊x * 2 ^ k⌋
  min (x - i / 2 ^ k) ((i + 1 : ℝ) / 2 ^ k - x)

variable {x y : ℝ} {k : ℕ}

private lemma floor_iff {i : ℤ} : ⌊x * 2 ^ k⌋ = i ↔
    i / 2 ^ k ≤ x ∧ x < (i + 1 : ℝ) / 2 ^ k :=
  Int.floor_eq_iff.trans (and_congr (div_le_iff₀ (pow_pos zero_lt_two k)).symm
    (lt_div_iff₀ (pow_pos zero_lt_two k)).symm)

lemma nonneg (x : ℝ) (k : ℕ) : 0 ≤ margin x k := by
  obtain ⟨a, b⟩ := (floor_iff (x := x) (k := k)).mp rfl
  exact le_min (sub_nonneg.mpr a) (sub_nonneg.mpr b.le)

lemma pos (hx : ¬Dyadic x) (k : ℕ) : 0 < margin x k := by
  have h : (⌊x * 2 ^ k⌋ : ℝ) < x * 2 ^ k :=
    (Int.floor_le _).lt_of_ne (fun e => hx ⟨k, _, e.symm⟩)
  exact lt_min (sub_pos.mpr ((div_lt_iff₀ (pow_pos zero_lt_two k)).mpr h))
    (sub_pos.mpr (floor_iff.mp rfl).2)

lemma floor_eq (h : |x - y| < margin x k) :
    ⌊x * 2 ^ k⌋ = ⌊y * 2 ^ k⌋ := by
  symm
  apply floor_iff.mpr
  exact ⟨((sub_lt_sub_iff_left x).mp
      ((le_abs_self _).trans_lt (lt_min_iff.mp h).1)).le,
    (sub_lt_sub_iff_right x).mp ((le_abs_self _).trans_lt
      ((abs_sub_comm y x).trans_lt (lt_min_iff.mp h).2))⟩

lemma agree (h : |x - y| < margin x k) :
    ∀ j < k, binary x j = binary y j :=
  ((binary_floor_iff x y k).mp (floor_eq h)).2

lemma variation (x y : ℝ) (k : ℕ) : |margin x k - margin y k| ≤ |x - y| := by
  by_cases he : ⌊x * 2 ^ k⌋ = ⌊y * 2 ^ k⌋
  · rw [margin, margin, he]
    refine (abs_min_sub_min_le_max ..).trans ?_
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_left, abs_sub_comm y x, max_self]
  · rw [abs_sub_le_iff]
    constructor
    · refine (sub_le_self _ (nonneg ..)).trans ?_
      exact le_of_not_gt fun h => he (floor_eq h)
    · refine (sub_le_self _ (nonneg ..)).trans ?_
      rw [abs_sub_comm]
      exact le_of_not_gt fun h => he (floor_eq h).symm

lemma vertex (hx : x ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    ∃ j : Fin (2 ^ k + 1), margin x k = |x - j.val / 2 ^ k| := by
  have p : 0 < (2 : ℝ) ^ k := pow_pos zero_lt_two k
  have n := Int.floor_nonneg.mpr (mul_nonneg hx.1 p.le)
  let i : Fin (2 ^ k) := ⟨_, (Int.toNat_lt n).mpr (Int.floor_lt.mpr (by
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_lt_of_lt_one_left p hx.2))⟩
  have e : (i.val : ℝ) = ⌊x * 2 ^ k⌋ :=
    (Int.cast_natCast _).symm.trans (congrArg _ (Int.toNat_of_nonneg n))
  rw [← abs_of_nonneg (nonneg x k)]
  simp only [margin]
  rcases min_choice (x - (⌊x * 2 ^ k⌋ : ℝ) / 2 ^ k)
      (((⌊x * 2 ^ k⌋ : ℝ) + 1) / 2 ^ k - x) with h | h
  · exact ⟨i.castSucc, by rw [h, Fin.val_castSucc, e]⟩
  · exact ⟨i.succ, by rw [h, Fin.val_succ, Nat.cast_succ, e, abs_sub_comm]⟩

end Grid

variable {N : ℕ} {α : Type} {C : Ctx α}

/-! ## Common tape utilities -/

/-- Input: `N+1` real operands. -/
abbrev Input (N : ℕ) := Fin (N+1) → ℝ

/-- Tape: interleave binary expansions. -/
def tape (x : Input N) : Ghost :=
  fun j => binary (x ⟨j % (N+1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩) (j / (N+1))

def row (i : Fin (N+1)) (t : Ghost) : Ghost := fun k => t (i.val + (N+1) * k)

theorem row_tape (i : Fin (N+1)) (x : Input N) : row i (tape x) = binary (x i) := by
  funext k
  simp only [row, tape, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt, Fin.eta,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_succ _), Nat.div_eq_of_lt i.isLt, zero_add]

theorem tape_agree {x y : Input N} {k : ℕ}
    (h : ∀ i, |x i - y i| < Grid.margin (x i) k) :
    ∀ j < k, tape x j = tape y j :=
  fun j hj => Grid.agree (h _) _ ((Nat.div_le_self j _).trans_lt hj)

theorem comp_row : Comp 0 (row (N := N)) := by
  unfold row
  effective

theorem tape_comp {x : Input N} {o : Oracle} (hx : Comp o x) :
    Comp o (tape x) := by
  let f i := binary (x i)
  have hf : Comp o f := Comp.pi_iff.mpr fun i => Comp.binary_iff.mpr (Comp.pi_iff.mp hx i)
  change Comp o (fun j => f ⟨j % (N+1), _⟩ (j / (N+1)))
  effective

theorem tape_each {x : α → Input N} {k : α → ℕ}
    (hx : ∀ i, RunsQ .nc C (fun a => x a i)) (hk : C.Poly k) :
    Each .nc C k (fun a => tape (x a)) := by
  intro δ D p e j hj hb
  have hi : Runs .nc D (fun a =>
      (⟨j a % (N+1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ : Fin (N+1))) := by nc
  have hxi := RunsQ.eval_finite (f := fun a => x (p a)) (fun i => (hx i).lift e) hi
  have : D.Poly (fun a => j a / (N+1)) :=
    (e.poly hk).mono (hb.mono fun _ h => (Nat.div_le_self ..).trans h.le)
  unfold tape binary
  nc

/-! ## Discharging an oracle on a promise -/

variable {m : Mass (Fin N)}

section
variable [Rep α]

/-- Discharge provided we can compute this *constant* oracle on the promise. -/
theorem discharge {β : Type} [Rep β] {o : Oracle} {x : β} (hx : Comp o x)
    (ho : Comp 0 (fun _ : α => o)) : Comp 0 (fun _ : α => x) := by
  have : Comp 0 (fun _ : α => (⟨o, rfl⟩ : {z : Oracle // z = o})) := ho.sub_mk
  exact hx.discharge.comp this

/-- Compute a constant real ⇒ compute its (also constant) binary code.
Crucially, this is *not* an effective procedure converting a varying real to its code. -/
theorem const_code {x : ℝ} (hx : Comp 0 (fun _ : α => x)) :
    Comp 0 (fun _ : α => realCode x) := by
  by_cases h : Dyadic x
  · obtain ⟨q, rfl⟩ := h.rational
    exact (Comp.realCode_iff'.mpr (by effective)).const
  · exact Comp.comp_realCode hx (fun _ => h)

theorem const_massOracle (hm : ∀ i, Comp 0 (fun _ : α => m i)) :
    Comp 0 (fun _ : α => massOracle m) := by
  have pack : Comp 0 (fun (codes : Fin N → Oracle) k =>
      if h : (Nat.unpair k).1 < N then codes ⟨_, h⟩ (Nat.unpair k).2 else 0) := by effective
  have hc : Comp 0 (fun (_ : α) i => realCode (m i)) :=
    Comp.pi_iff₂.mpr fun i => const_code (hm i)
  exact pack.comp hc

end

/-! ## Sampling lemmas and growth bound for sample accuracy -/

/-- Square roots eventually dominate any polylog. -/
theorem polylog_le_sqrt {f : α → ℕ} (hf : Polylog C.l C.n f)
    (hn : Tendsto C.n C.l atTop) : ∀ᶠ a in C.l, f a ≤ (C.n a).sqrt := by
  obtain ⟨k, hk⟩ := Polylog.rate (hf.mul hf) (1/2) (half_pos one_pos)
  filter_upwards [hk, (tendsto_natCast_atTop_atTop.comp hn).eventually
    (eventually_ge_atTop (k*2))] with a hk hn
  rw [zero_add, one_div, ← div_eq_inv_mul] at hk
  exact Nat.le_sqrt.mpr ((Nat.cast_le (α := ℝ)).mp (hk.trans
    ((add_le_add le_rfl ((le_div_iff₀ zero_lt_two).mpr hn)).trans_eq (add_halves _))))

/-- Collect finitely many samples with the given accuracy guarantee. -/
theorem sample_all {x : α → Input N}
    (h : ∀ i, HasSample C (fun a => x a i)) :
    ∃ y : α → Input N, (∀ i, RunsQ .nc C (fun a => y a i)) ∧
      ∀ᶠ a in C.l, ∀ i, |x a i - y a i| ≤ (2 ^ (C.n a).sqrt)⁻¹ := by
  choose y hy he using h
  exact ⟨fun a i => y i a, hy, eventually_all.mpr he⟩

theorem sample_rational (q : ℚ) : HasSample C (fun _ => q) :=
  ⟨_, RunsQ.ratCast q, Eventually.of_forall fun _ => by
    rw [sub_self, abs_zero]; exact inv_nonneg.mpr (pow_nonneg zero_le_two _)⟩

end

end
end OAI.MathematicalPhysics.NewtonianGravity.Four.Scheduler

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open Filter

namespace Decoder

/-- A secondary tag: also label the tail after the first low set bit. -/
noncomputable def tag (j : ℕ) : ℕ :=
  Nat.pair (label j) (label (j / 2 ^ label j / 2))

@[effective] lemma comp_tag {o : Oracle} : Comp o tag := by unfold tag; effective

lemma frequently_tag (i : ℕ) : ∃ᶠ j in atTop, tag j = i := by
  let w := i.unpair.1
  refine frequently_atTop.mpr fun k => ?_
  obtain ⟨s, hs, hs'⟩ := frequently_atTop.mp (frequently_label i.unpair.2) k
  refine ⟨_, hs.trans (le_encode w s), ?_⟩
  rw [tag, label_at, Nat.mul_div_cancel_left _ (NeZero.pos _),
    show (2 * s + 1) / 2 = s by omega, hs']
  exact Nat.pair_unpair _

lemma of_tag {j w s : ℕ} (hj : 0 < j) (h : tag j = Nat.pair w s) :
    label j = w ∧ s < j := by
  rcases Nat.pair_eq_pair.mp h with ⟨h₁, rfl⟩
  let k := j / 2 ^ label j / 2
  refine ⟨h₁, (label_le_log k).trans_lt ?_⟩
  by_cases hk : k = 0
  · rw [hk, Nat.log2_zero]; exact hj
  have hkj : k ≤ j := (Nat.div_le_self ..).trans (Nat.div_le_self ..)
  exact (Nat.log2_lt hk).mpr (hkj.trans_lt Nat.lt_two_pow_self)

end Decoder

/-- Parameters to select a sparse family of encounter slots covering all high bands. -/
structure Tempo where
  stride : ℕ
  offset : ℕ
  stride_pos : 0 < stride

namespace Tempo

variable (t : Tempo)

/-- Active band as a function of slot. 0 means inactive. -/
def band (h : ℕ) : ℕ :=
  let j := (h / t.stride).log2
  if h = t.stride * 2 ^ j ∧ 0 < j then t.offset + j else 0

noncomputable def label (h : ℕ) : ℕ := Decoder.label (t.band h)

@[effective] lemma comp_band {o : Oracle} : Comp o t.band := by unfold band; effective

lemma band_on {j : ℕ} (hj : 0 < j) :
    t.band (t.stride * 2 ^ j) = t.offset + j := by
  simp [band, Nat.mul_div_cancel_left _ t.stride_pos, Nat.log2_two_pow, hj]

lemma exists_of_active {h : ℕ} (hne : t.band h ≠ 0) :
    ∃ j, 0 < j ∧ h = t.stride * 2 ^ j ∧ t.band h = t.offset + j := by
  dsimp only [band] at hne ⊢
  split at hne
  · rename_i hh
    exact ⟨_, hh.2, hh.1, ite_eq_left hh⟩
  · contradiction

lemma band_inj {h k : ℕ} (hne : t.band h ≠ 0) (he : t.band h = t.band k) : h = k := by
  obtain ⟨i, -, hi, hi'⟩ := t.exists_of_active hne
  obtain ⟨j, -, hj, hj'⟩ := t.exists_of_active (he ▸ hne)
  rw [hi, hj, add_left_cancel (hi'.symm.trans (he.trans hj'))]

noncomputable def tag (h : ℕ) : ℕ := Decoder.tag (t.band h)

@[effective] lemma comp_tag {o : Oracle} : Comp o t.tag := Decoder.comp_tag.comp t.comp_band

lemma frequently_tag (w : ℕ) :
    ∃ᶠ h in atTop, 0 < t.band h ∧ t.tag h = w := by
  refine frequently_atTop.mpr fun k => ?_
  obtain ⟨j, hj, hj'⟩ := frequently_atTop.mp (Decoder.frequently_tag w)
    (t.offset + k + 1)
  refine ⟨t.stride * 2 ^ (j - t.offset), ?_, ?_⟩
  · have : k < j - t.offset := by omega
    exact le_trans (this.trans Nat.lt_two_pow_self).le
      (Nat.le_mul_of_pos_left _ t.stride_pos)
  · rw [tag, t.band_on (by omega), Nat.add_sub_of_le (by omega)]
    exact ⟨by omega, hj'⟩

/-- Fit to log-speeds `b * h`: placement within the middle half of the band. -/
def Fits (b : ℝ) : Prop :=
  0 < b ∧ b * t.stride ∈ Set.Icc (5 / 4 * 2 ^ t.offset) (7 / 4 * 2 ^ t.offset)

lemma exists_fits {b : ℝ} (hb : 0 < b) : ∃ t : Tempo, t.Fits b := by
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (2 * b) one_lt_two
  let x := 5 / 4 * 2 ^ d / b
  have hx : 0 < x := by unfold x; positivity
  refine ⟨⟨⌈x⌉₊, d, Nat.ceil_pos.mpr hx⟩, hb, (div_le_iff₀' hb).mp (Nat.le_ceil x), ?_⟩
  change b * ⌈x⌉₊ ≤ 7 / 4 * (2 : ℝ) ^ d
  apply (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hx.le).le hb.le).trans
  rw [mul_add, show b * x = _ from mul_div_cancel₀ _ hb.ne', mul_one]
  linarith only [hd]

variable {t} {b : ℝ}

lemma Fits.bounds {h : ℕ} (hf : t.Fits b) (hne : t.band h ≠ 0) :
    b * h ∈ Set.Icc (5 / 4 * 2 ^ t.band h) (7 / 4 * 2 ^ t.band h) := by
  obtain ⟨j, -, hj, hj'⟩ := t.exists_of_active hne
  rw [hj', hj, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, pow_add, ← mul_assoc, ← mul_assoc]
  have hp : 0 ≤ (2 : ℝ) ^ j := (pow_pos zero_lt_two _).le
  exact ⟨mul_le_mul_of_nonneg_right hf.2.1 hp, mul_le_mul_of_nonneg_right hf.2.2 hp⟩

private lemma gap {a u D v w : ℝ} {k : ℕ}
    (hu : 0 < u) (hD : 0 ≤ D) (h : (a + D) / u < 2 ^ k) (hv : 0 ≤ v) (hw : k + v ≤ w) :
    a * 2 ^ v + D < u * 2 ^ w :=
  calc
    _ ≤ (a + D) * 2 ^ v := by
      rw [add_mul]
      exact add_le_add_right (le_mul_of_one_le_right hD (Real.one_le_rpow one_le_two hv)) _
    _ < u * 2 ^ k * 2 ^ v :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀' hu).mp h)
        (Real.rpow_pos_of_pos zero_lt_two _)
    _ ≤ u * 2 ^ w := by
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add zero_lt_two]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hw) hu.le

/-- For all sufficiently late active slots: magnitudes of the right order imply
strict decoding in the assigned band, even after any bounded perturbation. -/
lemma Fits.eventually (hf : t.Fits b) {C D : ℝ} (hC : 0 < C) (hD : 0 ≤ D) :
    ∀ᶠ h : ℕ in atTop, t.band h ≠ 0 →
      ∀ x y : ℝ, |x| ∈ Set.Icc (2 ^ (b * h) / C) (C * 2 ^ (b * h)) →
      |y - x| ≤ D → y ∈ Decoder.openBand (t.band h) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max ((1 + D) / C⁻¹) ((C + D) / 1)) one_lt_two
  have hg : Tendsto (fun h : ℕ => b * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hf.1
  filter_upwards [hg.eventually (eventually_ge_atTop (7 * (k : ℝ)))] with h hh
  intro hne x y hx hy
  obtain ⟨hl, hr⟩ := hf.bounds hne
  have lo : k + (2 : ℝ) ^ t.band h ≤ b * h := by linarith only [hl, hh, Nat.cast_nonneg (α := ℝ) k]
  have hi : k + b * h ≤ (2 : ℝ) ^ (t.band h + 1) := by
    rw [pow_succ]
    linarith only [hr, hh]
  have g₁ := gap (inv_pos.mpr hC) hD (lt_of_le_of_lt (le_max_left ..) hk)
    (pow_pos zero_lt_two _).le lo
  have g₂ := gap zero_lt_one hD (lt_of_le_of_lt (le_max_right ..) hk)
    (mul_nonneg hf.1.le (Nat.cast_nonneg _)) hi
  rw [one_mul, ← div_eq_inv_mul] at g₁
  rw [one_mul] at g₂
  have edge (j : ℕ) : Decoder.edge j = 2 ^ ((2 : ℝ) ^ j) := by
    rw [Decoder.edge, ← Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hd := abs_le.mp ((abs_abs_sub_abs_le_abs_sub y x).trans hy)
  refine ⟨.inr ?_, ?_⟩
  · rw [edge]
    exact lt_of_add_lt_add_right ((g₁.trans_le hx.1).trans_le
      (by linarith only [hd.1]))
  · rw [edge]
    exact ((sub_le_iff_le_add'.mp hd.2).trans
      (add_le_add_left hx.2 D)).trans_lt g₂

end Tempo

end OAI.MathematicalPhysics.NewtonianGravity.Four
end

/-! ### Speed band and tag computation -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open NC Filter

variable {α : Type*} {C : Ctx α} {m : Mode} {j : α → ℕ}

lemma poly_log (hj : Runs m C j) : C.Poly (fun a => (j a).log2) := by
  refine IsPoly.mono (f := fun a => (j a).size) hj.small (Eventually.of_forall fun a => ?_)
  by_cases h : j a = 0
  · rw [h]; exact le_rfl
  exact ((Nat.log2_lt h).mpr (Nat.lt_size_self _)).le

public section

@[nc] theorem Decoder.runs_label (hj : Runs m C j) : Runs m C (fun a => Decoder.label (j a)) := by
  have := poly_log hj
  simp only [Decoder.label_eq_sum, Nat.dvd_iff_mod_eq_zero]
  nc

variable (t : Tempo)

@[nc] theorem Tempo.runs_band (hj : Runs m C j) : Runs m C (fun a => t.band (j a)) := by
  have := poly_log (hj.div (.const t.stride))
  unfold Tempo.band
  nc

@[nc] theorem Decoder.runs_tag (hj : Runs m C j) : Runs m C (fun a => Decoder.tag (j a)) := by
  have : C.Poly (fun a => Decoder.label (j a)) :=
    IsPoly.mono (poly_log hj) (Eventually.of_forall fun _ => Decoder.label_le_log _)
  unfold Decoder.tag Nat.pair
  nc

@[nc] theorem Tempo.runs_tag (hj : Runs m C j) : Runs m C (fun a => t.tag (j a)) :=
  Decoder.runs_tag (t.runs_band hj)

end
end OAI.MathematicalPhysics.NewtonianGravity.Four
