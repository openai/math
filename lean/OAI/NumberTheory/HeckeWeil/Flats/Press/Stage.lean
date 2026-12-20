module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Format
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Validator
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Table

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

variable (c : Scale)

/-- Budget for gates, seed bits and job count per slot. -/
@[oom_hint] def charge := toll c ⌜1000000000⌝

/-- Budget for job uses per page per slot. -/
@[oom_hint] def rent := c.T ^ 2 / c.p ^ 5

/-- Scratch depth boundary. -/
@[oom_hint] def floorAt (n : ℕ) := n * strip c

/-- One-step precision. -/
@[oom_hint] def aim := 64 * c.r * c.E

/-- Cumulative after n slots. -/
@[oom_hint] def quality (n : ℕ) := 32 * c.r * c.E - n

/-- Interface for terms at one point in the expansion: public and private data pair,
validity invariant `ok`, value (the term as a function of exterior). Also how to read
private data from scratch. -/
structure Stage where
  Public : Type
  [bus : Bus Public]
  Local : Type
  view : c.Scratch → Local
  ok : Public → Local → Prop
  value : Public → Local → c.Exterior → ℚ

attribute [instance] Stage.bus

variable {c : Scale}

/-- Product of gate test and verification job outputs. -/
def audit {I : Type} [Fintype I] (d : c.Dictionary) (x : c.Exterior) (u : c.Scratch)
    (a : Prop × (I → c.Job)) : ℚ :=
  if a.1 then ∏ i, ((a.2 i).eval d x u : ℚ) else 0

/-- Rational indicator. -/
def yes (P : Prop) : ℚ := if P then 1 else 0

/-- Expansion protocol. A candidate child is determined by public choice (`Seed`)
and private choice (`Secret`); `valid` decides whether to keep it. -/
structure Draft (s t : Stage c) where
  Seed : Type
  Secret : Type
  Index : Type
  [fin_seed : Fintype Seed]
  [fin_secret : Fintype Secret]
  [fin_index : Fintype Index]
  [bus : Bus Seed]
  [pins : Finite (Pin Seed)]
  [ready : Ready Seed]
  /-- Reads private choice from scratch. -/
  tape : Tape c Secret
  /-- Dictionary requirements. -/
  need : c.Dictionary → Prop
  valid : s.Public → s.Local → Seed → Secret → Prop
  /-- Update public data. -/
  info : s.Public → Seed → t.Public
  /-- Update private data. -/
  hide : s.Local → Secret → t.Local
  /-- From public information only: pass condition and verification jobs. -/
  jobs : s.Public → Seed → Prop × (Index → c.Job)

attribute [instance] Draft.fin_seed Draft.fin_secret Draft.fin_index
    Draft.bus Draft.pins Draft.ready

namespace Draft

variable {s t : Stage c} (v : Draft s t)

/-- Public part of protocol on which we charge gates. -/
def plan (p : s.Public × v.Seed) := (v.info p.1 p.2, v.jobs p.1 p.2)

/-- Contribution of candidate child. -/
def pay (a : s.Public) (b : s.Local) (x : c.Exterior) (i : v.Seed) (j : v.Secret) : ℚ :=
  if v.valid a b i j then t.value (v.info a i) (v.hide b j) x else 0

/-- Protocol soundness on `length` slots from `start`: budgets; tape and key reservations;
private data updated coherently; from a valid parent, valid extensions give valid
children and respect page budgets; can verify branch validity by filter and jobs;
candidate sum approximates parent. -/
structure Sound (start length precision : ℕ) : Prop where
  width_le : width v.Seed ≤ length * charge c
  count : Nat.card v.Index ≤ length * charge c
  before : v.tape.Before (floorAt c (start + length))
  after : v.tape.After (floorAt c start)
  dict : Reserved start (start + length) v.need
  gates : Gates v.plan (length * charge c - 1)
  view (u) : t.view u = v.hide (s.view u) (v.tape.get u)
  ok (a b i j) : s.ok a b → v.valid a b i j → t.ok (v.info a i) (v.hide b j)
  load (a b i j p) : s.ok a b → v.valid a b i j →
    (∑ k, ((v.jobs a i).2 k).uses p) ≤ length * rent c
  test (a u i d x) : s.ok a (s.view u) → v.need d →
    audit d x u (v.jobs a i) = yes (v.valid a (s.view u) i (v.tape.get u))
  near (a b x) : s.ok a b →
    Near precision (s.value a b x) (∑ i, ∑ j, v.pay a b x i j)

end Draft

/-- Single expansion step. -/
def Advance (s t : Stage c) (start length : ℕ) : Prop :=
  ∃ v : Draft s t, v.Sound start length (aim c)

/-- Cumulative protocol. -/
def Run (s t : Stage c) (n : ℕ) : Prop :=
  0 < n ∧ ∃ v : Draft s t, v.Sound 0 n (quality c n)

variable {I J A : Type}

/-- Joining two arrays. -/
def concat (x : I → A) (y : J → A) : I ⊕ J → A := Sum.elim x y

@[wire_rule] lemma concat_gates [Bus A] :
    Gates (fun p : (I → A) × (J → A) => concat p.1 p.2) 0 := by
  refine Makes.sub ?_
  rintro _ ⟨⟨i | j, k⟩, rfl⟩
  · exact ⟨Sum.inl ⟨i, k⟩, rfl⟩
  · exact ⟨Sum.inr ⟨j, k⟩, rfl⟩

/-- Combine verifications. -/
def serialTest (a : Prop × (I → c.Job)) (b : Prop × (J → c.Job)) :=
  (a.1 ∧ b.1, concat a.2 b.2)

lemma audit_serial [Fintype I] [Fintype J] (d : c.Dictionary) (x u)
    (a : Prop × (I → c.Job)) (b : Prop × (J → c.Job)) :
    audit d x u (serialTest a b) = audit d x u a * audit d x u b := by
  by_cases h : a.1 <;> by_cases k : b.1 <;>
    simp [audit, serialTest, h, k, Fintype.prod_sum_type, concat]

lemma rent_serial [Fintype I] [Fintype J]
    (a : Prop × (I → c.Job)) (b : Prop × (J → c.Job)) (p : c.Page) :
    (∑ k, ((serialTest a b).2 k).uses p) =
      (∑ k, (a.2 k).uses p) + ∑ k, (b.2 k).uses p := by
  rw [Fintype.sum_sum_type]; rfl

end OAI.NumberTheory.HeckeWeil.Flats.Press
