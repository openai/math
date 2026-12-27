module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SenseBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TTb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlaceAtlas

/-!
# Geometry of operation lifting on plots

Sensors `s : Sonde R b B` test a family at a particular index and
coefficient prime power. `Dial` indexes the twists on our plot:
either ordinary or with leg offsets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat Log

variable {α I : Type}

/-- Index for testing the integral lifts. -/
def Sonde (_R : Realization) (_b : Budget α) (_B : α → AxBlock ℝ I) :=
  α × Nat.Primes × ℕ

variable {R : Realization} {b : Budget α} {B : α → AxBlock ℝ I}

namespace Sonde

variable (s : Sonde R b B)

abbrev i : α := s.1
abbrev p : Nat.Primes := s.2.1
abbrev n : ℕ := s.2.2

def mk (i : α) (p : Nat.Primes) (n : ℕ) : Sonde R b B := ⟨i,p,n⟩

@[simp] lemma mk_self : mk s.i s.p s.n = s := rfl

section
variable (j : α) (q : Nat.Primes) (k : ℕ)

@[simp] lemma i_mk : (mk j q k : Sonde R b B).i = j := rfl
@[simp] lemma p_mk : (mk j q k : Sonde R b B).p = q := rfl
@[simp] lemma n_mk : (mk j q k : Sonde R b B).n = k := rfl

end

@[ext] lemma ext {s t : Sonde R b B} (hi : s.i = t.i) (hp : s.p = t.p) (hn : s.n = t.n) :
    s = t := Prod.ext hi (Prod.ext hp hn)

/-- The corresponding pointwise sensor. -/
@[instance_reducible] def sense : Sense R s.p I :=
  ⟨s.n, (B s.i).map phy⟩

@[simp] lemma sense_n : s.sense.n = s.n := rfl
@[simp] lemma sense_B : s.sense.B = (B s.i).map phy := rfl

/-- Change of plot with same coefficient prime and exponent. -/
abbrev atIndex {β J : Type} {c : Budget β} {B' : β → AxBlock ℝ J} (j : β) :
    Sonde R c B' :=
  ⟨j,s.p,s.n⟩

end Sonde

/-- Ordinary controlled twists. -/
abbrev OTb (b : Budget α) (I : Type) :=
  Twist I (Ctrl b.u Pole) (Ctrl b.u Seam)

variable {T : Type} [AddCommGroup T] [PartialOrder T]

/-- Twists on a plot. -/
structure Dial (b : Budget α) (I T : Type) [AddCommGroup T] [PartialOrder T] where
  plain : OTb b I →+o T
  eval : α → T →+o TT I
  eval_plain : ∀ i d, eval i (plain d) = LegTwist.plain (d.eval i)
  refl : ∀ {d e}, (∀ i, eval i d ≤ eval i e) → d ≤ e

namespace Dial

attribute [simp] eval_plain

variable (D : Dial b I T)

lemma le_iff_eval {d e : T} : d ≤ e ↔ ∀ i, D.eval i d ≤ D.eval i e :=
  ⟨fun h i => (D.eval i).monotone' h, D.refl⟩

lemma ext_eval {d e : T} (h : ∀ i, D.eval i d = D.eval i e) : d = e :=
  le_antisymm (D.refl fun i => (h i).le) (D.refl fun i => (h i).ge)

@[simp] lemma plain_le_plain (d e : OTb b I) :
    D.plain d ≤ D.plain e ↔ d ≤ e := by
  simp [D.le_iff_eval, Twist.le_iff_eval]

/-- Ordinary twists, no leg offsets. -/
def ord (b : Budget α) (I : Type) : Dial b I (OTb b I) where
  plain := .id _
  eval i := LegTwist.plain.comp (Twist.evalHom b.u i)
  eval_plain _ _ := rfl
  refl h := Twist.le_iff_eval.mpr fun i => (h i).1

/-- Twists with leg offsets. -/
def leg (b : Budget α) (I : Type) : Dial b I (TTb b I) where
  plain := LegTwist.plain
  eval := LegTwist.evalHom b
  eval_plain _ _ := rfl
  refl := LegTwist.le_iff_eval.mpr

@[simp] lemma ord_plain (d : OTb b I) : (ord b I).plain d = d := rfl
@[simp] lemma leg_plain (d : OTb b I) : (leg b I).plain d = LegTwist.plain d := rfl
@[simp] lemma ord_eval (i : α) (d : OTb b I) :
    (ord b I).eval i d = LegTwist.plain (d.eval i) := rfl
@[simp] lemma leg_eval (i : α) (d : TTb b I) :
    (leg b I).eval i d = d.eval i := rfl

/-- Atlas rays of ordinary twists mapped into the plot. -/
def rays : RayData I (Ctrl b.u ℝ) T where
  ray x c := D.plain.comp (((atlas (Ctrl b.u Pole)).rays I (Ctrl b.u Seam)).ray x c)

lemma ord_rays : (ord b I).rays = (atlas (Ctrl b.u Pole)).rays I (Ctrl b.u Seam) := rfl

lemma leg_rays : (leg b I).rays =
    LegTwist.rays ((atlas (Ctrl b.u Pole)).rays I (Ctrl b.u Seam)) (ClosedLeg b) := rfl

lemma eval_ray (i : α) (x : I) (c : Bool) (w : Ctrl b.u ℝ) :
    D.eval i (D.rays.ray x c w) =
      LegTwist.unary x ((atlas Pole).ray c (w i)) := by
  unfold rays
  rw [OrderAddMonoidHom.comp_apply, D.eval_plain]
  rw [Atlas.rays, OrderAddMonoidHom.comp_apply]
  simp
  rfl

variable [IsOrderedAddMonoid T]

theorem rays_eval (i : α) :
    (TMap.ofHom (D.eval i)).Rays D.rays
      (LegTwist.rays ((atlas Pole).rays I Seam) Leg) := by
  intro x w v
  exact ⟨x, ⟨w.val i, w.property i⟩, ⟨v.val i, v.property i⟩,
    Subtype.ext (D.eval_ray i x false _), Subtype.ext (D.eval_ray i x true _)⟩

/-- Ordinary cut viewed as a plot cut. -/
def cut : Cut (OTb b I) →+o Cut T := (TMap.ofHom D.plain).cut

@[simp] lemma coe_cut (z : Cut (OTb b I)) : (D.cut z : T) = D.plain z := rfl

end Dial

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
