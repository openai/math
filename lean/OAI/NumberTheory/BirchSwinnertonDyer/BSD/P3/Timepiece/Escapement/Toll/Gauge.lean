module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll.Terms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic

/-!
# The abstract cost calculus
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll

open P2 Absolute SharedCat Set Filter MeasureTheory
open Nat (Primes)
open scoped Cut ENNReal

variable {I : Type} {p : Primes}

/-! ## Rules of the calculus -/

section

abbrev Axe (p : Primes) := Cut (RefinedPole p)
abbrev Job (I : Type) (p : Primes) := Cut (T I p)

def em {P : Type} [AddCommGroup P] [PartialOrder P] [Mass P ℝ] (a : Cut P) : ℝ≥0∞ :=
  ENNReal.ofReal (mass a.val)

/-- Pins: dominated by ordinary pins. -/
def Stone (a : Axe p) : Prop :=
  ∃ b : Cut Pole, b.val.IsPin ∧ a.val ≤ ordinary (RefinedPole p) b.val

lemma stone_of_pin (b : Cut Pole) (pin : b.val.IsPin) :
    Stone (cutMap (ordinary (RefinedPole p)) b) := ⟨b, pin, le_rfl⟩

lemma stone_stamp (d : Stop p) : Stone (stamp d) := by
  use ⟨‖d.val‖ • Pole.atBase (.finite p), smul_nonneg (norm_nonneg _) (Pole.atBase_nonneg _)⟩
  refine ⟨(Pole.isPin_atBase _).smul _, ?_⟩
  rw [RefinedPole.ordinary_uniform]
  exact map_rel _ ((le_abs_self _).trans (Duration.abs_le_const_norm _))

structure Schedule (I : Type) (p : Primes) where
  x : I
  y : I
  c : ℝ≥0∞
  fee : T I p → List (Job I p) → ℝ≥0∞

namespace Schedule
variable (g : Schedule I p)

def X : Axe p →+o Job I p := cutMap (Twist.unaryHom g.x)
def Y : Axe p →+o Job I p := cutMap (Twist.unaryHom g.y)
def bar : Cut Seam →+o Job I p := cutMap (Twist.pairHom g.x g.y)

def Implied (a b r : Job I p) : Prop :=
  ∀ D L, (∃ s ∈ L, s ≤ a) → (∃ s ∈ L, s ≤ b) → g.fee D L ≤ g.fee D (r :: L)

end Schedule

structure Valid (g : Schedule I p) : Prop where
  ne : g.x ≠ g.y
  finite : g.c ≠ ⊤
  weak {D L K} : (∀ t ∈ K, ∃ s ∈ L, s ≤ t) → g.fee D L ≤ g.fee D K
  zero (D L) : g.fee D (0 :: L) = 0
  split (D L a b) :
    g.fee D ((a+b) :: L) ≤ g.fee D (a :: L) + g.fee (D-a.val) (b :: L)
  rule {a b r} : (phaseBonus p).Rule a b r → g.Implied a b r
  crt {i : I} {a b : Axe p} : apart a.val b.val → g.Implied (unaryCut i a) (unaryCut i b) 0
  box (D) {a b} : Stone a → Stone b →
    g.fee D [g.X a, g.Y b] = g.c * (em a * em b)
  strip (D) {b} {E : Cut Seam} : Stone b → E.val.Compact →
    g.fee D [g.bar E, g.Y b] = g.c * (em E * em b)
  pair (D) {F : Level} {E Q} : Dyad F E Q →
    g.fee D [g.bar E, g.bar Q] = g.c * ENNReal.ofReal (E.val.contact Q.val)

namespace Valid
variable {g : Schedule I p} (v : Valid g)
variable {D : T I p} {L K : List (Job I p)}
include v

lemma sub (h : K ⊆ L) : g.fee D L ≤ g.fee D K := v.weak fun t ht => ⟨t, h ht, le_rfl⟩

lemma same (h : ∀ t, t ∈ L ↔ t ∈ K) : g.fee D L = g.fee D K :=
  le_antisymm (v.sub fun t => (h t).mpr) (v.sub fun t => (h t).mp)

lemma swap (a b) : g.fee D (a :: b :: L) = g.fee D (b :: a :: L) :=
  v.same fun _ => (List.Perm.swap b a L).mem_iff

lemma crtX {a b} (ha : g.X a ∈ L) (hb : g.X b ∈ L) (hd : apart a.val b.val) :
    g.fee D L = 0 := by
  have h : g.Implied (g.X a) (g.X b) 0 := v.crt hd
  apply nonpos_iff_eq_zero.mp
  exact (h D L ⟨_,ha,le_rfl⟩ ⟨_,hb,le_rfl⟩).trans_eq (v.zero D L)

lemma crtY {a b} (ha : g.Y a ∈ L) (hb : g.Y b ∈ L) (hd : apart a.val b.val) :
    g.fee D L = 0 := by
  have h : g.Implied (g.Y a) (g.Y b) 0 := v.crt hd
  apply nonpos_iff_eq_zero.mp
  exact (h D L ⟨_,ha,le_rfl⟩ ⟨_,hb,le_rfl⟩).trans_eq (v.zero D L)

end Valid

end

/-! ## Guard recipes -/

section

variable {E Q : Cut Seam} {F : Level} {U V : Set (Phase p)}

lemma Dyad.apart (h : Dyad F E Q) : apart E.val Q.val := by
  intro z
  by_contra! bad
  have hn := h.diff (F.resTime z) (F.resTime z)
  rw [h.lvl.down_resTime, h.lvl'.down_resTime] at hn
  exact hn (lt_of_le_of_ne (E.property z) (Ne.symm bad.1))
    (lt_of_le_of_ne (Q.property z) (Ne.symm bad.2)) rfl

/-- Refinement of `leastGuard` (computed at F). -/
def guard (p : Primes) (F : Level) (R S : Rx) : Axe p :=
  ⟨ordinary _ (leastGuard F R S), map_nonneg _ (leastGuard_nonneg F R S)⟩

variable {x y : I}

open Rx

lemma guard_edges (sep : apart E.val Q.val) (ck : E.val.Compact) (ck' : Q.val.Compact)
    (lvl : E.val.AtLevel F) (lvl' : Q.val.AtLevel F) (ne : x ≠ y) :
    (phaseBonus p).Rule (seamCut x y E) (seamCut x y Q)
      (unaryCut y (guard p F (ofSeam E.val) (ofSeam Q.val))) := by
  refine .inl (.costEdges ne ck ck' sep ((Seam.costEdges_iff ..).mpr ⟨_, rfl, ?_⟩))
  exact (finiteCosts_apart E.property Q.property sep ck ck').guards
    ((atLevel_ofSeam ..).mpr lvl) ((atLevel_ofSeam ..).mpr lvl')

lemma Dyad.ruleY (h : Dyad F E Q) (ne : x ≠ y) :
    (phaseBonus p).Rule (seamCut x y E) (seamCut x y Q)
      (unaryCut y (guard p F (ofSeam E.val) (ofSeam Q.val))) :=
  guard_edges h.apart h.ck h.ck' h.lvl h.lvl' ne

lemma Dyad.ruleX (h : Dyad F E Q) (ne : x ≠ y) :
    (phaseBonus p).Rule (seamCut x y E) (seamCut x y Q)
      (unaryCut x (guard p F (ofSeam E.val.transpose) (ofSeam Q.val.transpose))) := by
  rw [← seamCut_rev y x E, ← seamCut_rev y x Q]
  refine guard_edges ?_ h.ck.transpose h.ck'.transpose h.lvl.transpose h.lvl'.transpose ne.symm
  intro z
  change E.val.transpose _ = _ ∨ Q.val.transpose _ = _
  simp only [Seam.toProfile_transpose, Profile.transpose_apply]
  exact (h.apart _).imp (fun e => by rw [e, mul_zero]) (fun e => by rw [e, mul_zero])

lemma guard_pin (ne : x ≠ y) (ck : E.val.Compact) (lvl : E.val.AtLevel F)
    (a : Cut Pole) (pin : a.val.IsPin) (al : a.val.AtLevel F) :
    (phaseBonus p).Rule (seamCut x y E)
      (unaryCut y (cutMap (ordinary (RefinedPole p)) a))
      (unaryCut x (guard p F (ofSeam E.val.transpose) (ofX a.val))) := by
  rw [← seamCut_rev y x E]
  refine .inl (.costPin ne.symm ((Seam.costPin_iff ..).mpr
    ⟨_, _, rfl, rfl, a.property, pin, ?_⟩))
  obtain ⟨b, hb⟩ := ck.transpose
  exact (finiteCosts_pin (revCut E).property (fun z hz => (le_abs_self _).trans (hb z hz.ne'))).guards
    ((atLevel_ofSeam ..).mpr lvl.transpose) ((atLevel_ofX ..).mpr al)

lemma Paid.le {d : Stop p} {R S : Rx} (h : Paid d U F R S) (mU : MeasurableSet U) :
    Duration.cut U (guard p F R S).val.here ≤ d.val := by
  rw [Duration.le_iff]
  change ∀ᵐ φ, Duration.cut U (RefinedPole.duration p _) φ ≤ d.val φ
  filter_upwards [h, Duration.cut_ae mU (RefinedPole.duration p (leastGuard F R S)),
    RefinedPole.duration_ae p (leastGuard F R S), Duration.nonneg_iff.mp d.property] with φ hφ e e' hn
  rw [e]
  by_cases u : φ ∈ U
  · rw [indicator_of_mem u, e', ← (leastGuard_level ..).down_res]
    exact leastGuard_le hn (hφ u)
  · rw [indicator_of_notMem u]
    exact hn

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll
