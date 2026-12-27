module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Firm

/-!
# Expressions over a collection of seed PP systems
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable (R : Realization)

/-- The three kinds of operator/play. -/
inductive Play
  | finite (p : Nat.Primes) (j : ℕ) (x : At R (p.val ^ j))
  | tower (p : Nat.Primes) (κ : Coil R p)
  | rational (f : Word R)

variable {R} {p : Nat.Primes} {i j : ℕ} {w : Well}

/-- Available actions. -/
inductive Out (p : Nat.Primes) : Play R → (j : ℕ) → At R (p.val ^ j) → Prop
  | finite {i j : ℕ} {x} (h : i ≤ j) :
      Out p (.finite p j x) i (R.red (pow_dvd_pow _ h) x)
  | tower {κ j} :
      Out p (.tower p κ) j (κ.entry j)
  | rational {κ : Coil R p} {f j} (h : κ.Acts f) :
      Out p (.rational f) j (κ.entry j)

lemma Out.self (p : Nat.Primes) (j : ℕ) (x : At R (p.val ^ j)) :
    Out p (.finite p j x) j x := by
  simpa using Out.finite (x := x) le_rfl

/-- Available actions of a collection of plays. -/
def offered (B : Set (Play R)) (p : Nat.Primes) (j : ℕ) : Set (At R (p.val ^ j)) :=
  {x | ∃ X ∈ B, Out p X j x}

variable (w) (s : Systems R)

/-- Input PP system: licence the seed relations and available actions. -/
def input (B : Set (Play R)) : Systems R :=
  fun p j => s p j ⊔ PPSystem.ofOps (offered B p j)

def primeOffers (B : Set (Play R)) : PrimeSets R := fun p => offered B p 1

def words (B : Set (Play R)) : Set (Word R) := {f | Play.rational f ∈ B}

/-- The five generation laws from predecessors in B. -/
inductive Law (B : Set (Play R)) : Play R → Prop
  | finite {p j x} (h : x ∈ (input s B p j).maps) : Law B (.finite p j x)
  | tower {p κ} (h : Tracks (fun j A => (input s B p j).Good A) κ) : Law B (.tower p κ)
  | integral {f} (hi : Integral f) (h : Shadows (fun p j A => (input s B p j).Good A) f) :
      Law B (.rational f)
  | ultra {f} (h : f ∈ screen w (primeOffers B) ∅) :
      Law B (.rational f)
  | hearth {f} (hi : Integral f) (h : arch R f ∈ hut (words B)) :
      Law B (.rational f)

/-! ## Trimming predecessor sets -/

abbrev draft (B : Set (Play R)) : Pack R :=
  (input s B, words B)

lemma offered_mono : Monotone (offered (R := R)) :=
  fun _ _ h _ _ _ ⟨X,hX,o⟩ => ⟨X,h hX,o⟩

lemma draft_mono : Monotone (draft s) :=
  fun _ _ h =>
    ⟨fun _ _ => sup_le_sup le_rfl (PPSystem.ofOps_le.mpr fun _ hx =>
      PPSystem.subset_ofOps _ (offered_mono h _ _ hx)),
     fun _ hf => h hf⟩

variable {w s}

/-- Each rule needs only countably many predecessor plays.
One is free to include zero as an earlier action before using the ultra rule,
so inputs on an ultrafilter-large set of primes can be padded with zero.
-/
lemma Law.trim {B : Set (Play R)} {X} (h : Law w s B X) :
    ∃ b : Set (Play R), b.Countable ∧ b ⊆ B ∧ Law w s b X := by
  let I := {b : Set (Play R) // b.Countable ∧ b ⊆ B}
  have high (c : Set I) (hc : c.Countable) : ∃ d : I, ∀ b ∈ c, b.val ⊆ d.val := by
    have := hc.to_subtype
    exact ⟨⟨⋃ b : c, b.val.val,Set.countable_iUnion fun b => b.val.property.1,
      Set.iUnion_subset fun b => b.val.property.2⟩,
      fun b hb => Set.subset_iUnion (fun b : c => b.val.val) ⟨b,hb⟩⟩
  have pick (Y) (hy : Y ∈ B) : ∃ b : I, Y ∈ b.val :=
    ⟨⟨{Y},Set.countable_singleton _,Set.singleton_subset_iff.mpr hy⟩,rfl⟩
  let P (b : I) := draft s b.val
  have coll : Collects P :=
    fun c hc => let ⟨d,h⟩ := high c hc; ⟨d,fun b hb => draft_mono s (h b hb)⟩
  have le : draft s B ≤ ⨆ b, P b := by
    obtain ⟨e,_⟩ := high ∅ Set.countable_empty
    constructor
    · intro p j
      refine sup_le (le_sup_left.trans ((le_iSup P e).1 p j)) (PPSystem.ofOps_le.mpr ?_)
      rintro _ ⟨Y,hY,o⟩
      obtain ⟨b,hb⟩ := pick Y hY
      exact PPSystem.maps_mono (le_sup_right.trans ((le_iSup P b).1 p j))
        (PPSystem.subset_ofOps _ ⟨Y,hb,o⟩)
    · intro f hf
      obtain ⟨b,hb⟩ := pick _ hf
      exact (le_iSup P b).2 hb
  suffices ∃ b : I, Law w s b.val X from
    let ⟨b,h⟩ := this; ⟨_,b.property.1,b.property.2,h⟩
  cases h with
  | finite h =>
    obtain ⟨b,h⟩ := coll.mem.mp (PPSystem.maps_mono (le.1 _ _) h)
    exact ⟨b,.finite h⟩
  | tower h =>
    obtain ⟨b,h⟩ := coll.tracks (h.mono fun _ _ ha => le.1 _ _ ha)
    exact ⟨b,.tower h⟩
  | integral i h =>
    obtain ⟨b,h⟩ := coll.shadows (h.mono fun _ _ _ ha => le.1 _ _ ha)
    exact ⟨b,.integral i h⟩
  | hearth i h =>
    obtain ⟨b,h⟩ := coll.home (hut_mono le.2 h)
    exact ⟨b,.hearth i h⟩
  | ultra h =>
    let v (b : I) := primeOffers b.val
    have hv : primeOffers B ≤ ⨆ b, v b := by
      rintro p _ ⟨Y,hY,o⟩
      obtain ⟨b,hb⟩ := pick Y hY
      exact le_iSup v b p ⟨Y,hb,o⟩
    obtain ⟨b,h⟩ := screen_of_iSup w v (fun _ => ∅) (fun c hc =>
      let ⟨d,h⟩ := high c hc
      ⟨d,fun b hb => ⟨fun p => offered_mono (h b hb) p 1,.rfl⟩⟩)
      (screen_mono w hv (Set.empty_subset _) h)
    exact ⟨b,.ultra h⟩

/-! ## Expression induction -/

variable (w s)

/-- Has an expression. Induction allows a countable set of direct predecessors. -/
inductive Expr : Play R → Prop
  | build {B X} (law : Law w s B X)
      (count : B.Countable) (ready : ∀ Y ∈ B, Expr Y) : Expr X

abbrev exprs : Set (Play R) := {X | Expr w s X}

/-- The provisional package generated by the seed. -/
def stage : Pack R := draft s (exprs w s)

lemma seed_le : s ≤ (stage w s).1 := fun _ _ => le_sup_left

variable {w s} {X Y : Play R}

lemma Expr.of_law (l : Law w s (exprs w s) X) : Expr w s X :=
  let ⟨_,c,h,l⟩ := l.trim
  .build l c (fun _ hy => h hy)

lemma expr_finite {x} (h : x ∈ ((stage w s).1 p j).maps) :
    Expr w s (.finite p j x) :=
  .of_law (.finite h)

lemma Expr.land (h : Expr w s X) {x} (o : Out p X j x) :
    x ∈ ((stage w s).1 p j).maps :=
  PPSystem.maps_mono le_sup_right (PPSystem.subset_ofOps _ ⟨X,h,o⟩)

lemma stage_acts {f : Word R} {κ : Coil R p} (h : f ∈ (stage w s).2)
    (c : κ.Acts f) (j : ℕ) :
    κ.entry j ∈ ((stage w s).1 p j).maps :=
  Expr.land h (.rational c)

/-- At this stage the screen criterion needs only finite generators. -/
lemma finite_screen {f : Word R} :
    f ∈ (stage w s).2 ↔ f ∈ screen w (first (stage w s).1) ∅ := by
  constructor
  · intro h
    have hi (i : Integral f) : f ∈ screen w (first (stage w s).1) ∅ :=
      screen_integral w i fun p => stage_acts h (integralCoil_acts p i) 1
    have e : Expr w s (.rational f) := h
    obtain ⟨law,_,ready⟩ := e
    cases law with
    | integral i _ => exact hi i
    | hearth i _ => exact hi i
    | ultra u =>
      refine screen_mono w ?_ le_rfl u
      rintro p _ ⟨X,hX,o⟩
      exact (ready X hX).land o
  · intro h
    refine Expr.of_law (.ultra (screen_mono w ?_ le_rfl h))
    intro p x hx
    exact ⟨_,expr_finite hx,.self ..⟩

theorem firm_stage (w) (s : Systems R) : Firm w (stage w s) where
  red i _ h := (expr_finite h).land (.finite i)
  acts := stage_acts
  tracks h _ := (Expr.of_law (.tower h)).land .tower
  shadows i h := Expr.of_law (.integral i h)
  hearth i h := Expr.of_law (.hearth i h)
  test h := finite_screen.mpr (screen_le w le_rfl (fun _ => finite_screen.mp) h)

/-! ## Minimality -/

/-- Induction motive for showing that a play fits in a package. -/
structure Fits (P : Pack R) (X : Play R) : Prop where
  out {p j x} : Out p X j x → x ∈ (P.1 p j).maps
  rational {f} : X = .rational f → f ∈ P.2

variable {P : Pack R} {B : Set (Play R)}

lemma input_le (seed : s ≤ P.1) (h : ∀ X ∈ B, Fits P X) :
    input s B ≤ P.1 := by
  intro p j
  refine sup_le (seed p j) (PPSystem.ofOps_le.mpr ?_)
  rintro _ ⟨X,hX,o⟩
  exact (h X hX).out o

lemma Firm.rat (hp : Firm w P) {f} (hf : f ∈ P.2) :
    Fits P (.rational f) where
  out h := by cases h with | rational c => exact hp.acts hf c _
  rational e := by cases e; exact hf

lemma Firm.expr (hp : Firm w P) (seed : s ≤ P.1) (h : Expr w s X) :
    Fits P X := by
  induction h with
  | build law _ _ ih =>
    have le := input_le seed ih
    cases law with
    | @finite q k y a =>
      refine ⟨?_,by simp⟩
      intro p j x o
      cases o with | finite i => exact hp.red i (PPSystem.maps_mono (le q k) a)
    | @tower q κ b =>
      refine ⟨?_,by simp⟩
      intro p j x o
      cases o with | tower => exact hp.tracks (b.mono fun k _ h => le q k h) j
    | integral i c => exact hp.rat (hp.shadows i (c.mono fun p j _ h => le p j h))
    | ultra d =>
      refine hp.rat (hp.test (screen_mono w ?_ (Set.empty_subset _) d))
      rintro p _ ⟨X,hX,o⟩
      exact (ih X hX).out o
    | hearth i e =>
      exact hp.rat (hp.hearth i (hut_mono (fun _ hf => (ih _ hf).rational rfl) e))

lemma stage_minimal (hp : Firm w P) (seed : s ≤ P.1) :
    stage w s ≤ P :=
  ⟨input_le seed (fun _ => hp.expr seed),
   fun _ h => (hp.expr seed h).rational rfl⟩

lemma stage_mono : Monotone (stage (R := R) w) :=
  fun _ _ le => stage_minimal (firm_stage ..) (le.trans (seed_le w _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
