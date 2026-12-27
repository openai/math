module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.L1
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecLevel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
## Probe recipes

A `Pattern` prescribes depths at finitely many geometric points.
We describe probing recipes as composites of splittings, each licensed
by a certificate family in ordinary geometry.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open Filter
open Pole (H H_nonneg isPin_H)

structure Pole.IsFee (p : Pole) : Prop where
  nonneg : 0 ≤ p
  pin : p.IsPin

namespace Pole.IsFee
variable {p q : Pole}
lemma zero : IsFee 0 := ⟨le_rfl,.zero⟩
lemma arch : IsFee H := ⟨H_nonneg,isPin_H⟩
lemma add (hp : p.IsFee) (hq : q.IsFee) : (p+q).IsFee :=
  ⟨add_nonneg hp.nonneg hq.nonneg,hp.pin.add hq.pin⟩
lemma smul (hp : p.IsFee) {c : ℝ} (h : 0 ≤ c) : (c • p).IsFee :=
  ⟨smul_nonneg h hp.nonneg,hp.pin.smul c⟩
lemma width (hp : p.IsFee) : 0 ≤ p.width := Pole.width_nonneg hp.nonneg
end Pole.IsFee

namespace Pencil

structure Tint (P : Pencil) (F : Level) (q : Pole) (s : P.USec) : Prop where
  bound (v : AbsPlace) : s.l1 v ≤ Real.exp (q (.inl v))
  level : s.AtLevel F

variable {P Q : Pencil}

/-- A budget for all the matrix entries of an operator. -/
def Tints (f : P.USec →ₗ[Qbar] Q.USec) (d : ℕ) (F : Level) (p : Pole) : Prop :=
  ∀ m : P.HMon d, Q.Tint F p (f (P.uMon m.1))

end Pencil
end BSD.P2

namespace BSD.P2.Diagonal

open Pencil Filter

variable {P : Pencil}

abbrev Pattern (P : Pencil) := P.Point →₀ ℚ

namespace Pattern

/-- Total depth. -/
def mass : Pattern P →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => 1)

lemma mass_def (D : Pattern P) : mass D = D.sum (fun _ a => a) := by
  simp [mass, Finsupp.linearCombination_apply]

lemma mass_nonneg {D : Pattern P} (h : 0 ≤ D) : 0 ≤ mass D := by
  rw [mass_def]; exact Finset.sum_nonneg (fun _ _ => h _)

lemma mass_mono {D E : Pattern P} (h : D ≤ E) : mass D ≤ mass E := by
  rw [← sub_nonneg, ← map_sub]
  exact mass_nonneg (sub_nonneg.mpr h)

@[simp] lemma mass_single (x : P.Point) (a : ℚ) :
    mass (Finsupp.single x a) = a := by simp [mass]

end Pattern
open Pattern

/-- Depths proportional to zeros of a section. -/
def ink (s : P.USec) (t : ℚ) : Pattern P :=
  t • s.zeros.mapRange (Nat.cast : ℕ → ℚ) (by simp)

@[simp] lemma ink_apply (s : P.USec) (t : ℚ) (x) :
    ink s t x = t * s.zeros x := rfl

lemma ink_nonneg {s : P.USec} {t : ℚ} (h : 0 ≤ t) : 0 ≤ ink s t := by
  intro x; change 0 ≤ _; rw [ink_apply]; positivity

lemma smul_ink (t) (s : P.USec) (b : ℚ) :
    t • ink s b = ink s (t*b) := by
  ext; simp [mul_assoc]

@[simp] lemma ink_zero (s : P.USec) : ink s 0 = 0 := by simp [ink]

lemma mass_ink {s : P.USec} {k : ℕ} (hs : P.At k s) (hn : s ≠ 0) (b : ℚ) :
    mass (ink s b) = b * (k * P.deg) := by
  rw [ink, map_smul, smul_eq_mul, mass_def, Finsupp.sum_mapRange_index (fun _ => rfl),
    show s.zeros.sum (fun _ m => (m : ℚ)) = k * (P.deg : ℚ) by
      exact_mod_cast hs.zeros_sum hn]

lemma mem_zeros_of_ink {s : P.USec} {b : ℚ} {x}
    (hx : x ∈ (ink s b).support) : x ∈ s.zeros.support := by
  contrapose! hx
  rw [Finsupp.notMem_support_iff] at hx ⊢
  simp [hx]

variable (P) in
/-- Baseline depths at infinity. -/
def infy (d : ℚ) : Pattern P :=
  ink P.uY (d / P.deg)

@[simp] lemma mass_infy (P : Pencil) (d : ℚ) : mass (infy P d) = d := by
  rw [infy,mass_ink P.pure_uY P.uY_ne_zero,Nat.cast_one,one_mul]
  exact div_mul_cancel₀ _ (by exact_mod_cast P.deg_pos.ne')

lemma infy_apply (d : ℚ) (x : P.Point) :
    infy P d x = d / P.deg * (P.tY x).order.toNat := by
  have h : (P.uY.zeros x : ℕ∞) = (P.tY x).order := by
    rw [P.pure_uY.zeros_eq P.uY_ne_zero]
    simpa using Sec.order_Y (fun _ : Unit => P) () x
  simp [infy, ← h]

lemma infy_zero {x : P.Point} (hx : P.y0 x = 1) (d : ℚ) : infy P d x = 0 := by
  simp [infy_apply,P.tY_of_y0 hx]

lemma infy_add (P : Pencil) (u v : ℚ) : infy P (u+v) = infy P u + infy P v := by
  ext; simp [infy_apply,add_div,add_mul]

lemma infy_nonneg {u : ℚ} (hu : 0 ≤ u) : 0 ≤ infy P u :=
  ink_nonneg (by positivity)

/-! ### An offer

`left` and `right`: desired vanishing in the two summands, scaled
by shares totaling one. Output = right summand; the higher its
share, the less we pay for it, by a proportional rebate.
`need` and `keep`: simultaneous constraints on input and output.
-/

structure SplitSpec (P : Pencil) where
  left : Pattern P
  right : Pattern P
  need : Pattern P
  keep : Pattern P
  base : Pole
  extra : Pole

namespace SplitSpec

def full (S : SplitSpec P) := S.base + S.extra
def net (S : SplitSpec P) (t : ℚ) := S.full - (t : ℝ) • S.extra

structure Ok (S : SplitSpec P) : Prop where
  left : 0 ≤ S.left
  right : 0 ≤ S.right
  need : 0 ≤ S.need
  keep : 0 ≤ S.keep
  base : S.base.IsFee
  extra : S.extra.IsFee

variable {S : SplitSpec P}

lemma Ok.full (h : S.Ok) : S.full.IsFee := h.base.add h.extra

lemma Ok.net (h : S.Ok) {t : ℚ} (ht : t ≤ 1) : (S.net t).IsFee := by
  have h₀ : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr (by exact_mod_cast ht)
  simpa [SplitSpec.net,SplitSpec.full,sub_smul,add_sub_assoc] using h.base.add (h.extra.smul h₀)

end SplitSpec

/-- A pair of shares for a bucket. -/
structure Tag where
  t : ℚ
  u : ℚ
  tl : 0 ≤ t
  th : t ≤ 1
  ul : 0 ≤ u
  uh : u ≤ 1

abbrev Unary (Q : Pencil) := Q.USec →ₗ[Qbar] Q.USec

variable {Q : Pencil}

def Realizes (f : P.Point → Q.Point) (K : ℕ) (s : Q.USec) (D : Pattern P) : Prop :=
  ∀ x, (⌊K * D x⌋₊ : ℕ∞) ≤ s.order () (f x)

/-- One scale's bucket decomposition, in a specified pencil with a map
on points for reading the patterns. The maps add to the identity on the
domain having input vanishing. -/
structure Buckets (f : P.Point → Q.Point) (S : SplitSpec P)
    (F : Level) (b : Pole) (d K : ℕ) {I : Type} [Fintype I] (tag : I → Tag)
    (L : I → Unary Q) : Prop where
  tint i : Tints (L i) d F ((K : ℝ) • S.net (tag i).u + b)
  piece {s} : Q.At d s → ∀ i, Q.At d (L i s) ∧
    Realizes f K (L i s) ((tag i).t • S.left) ∧
    Realizes f K (L i s) ((tag i).u • S.right) ∧ Realizes f K (L i s) S.keep
  sum {s} : Q.At d s → Realizes f K s S.need → ∑ i, L i s = s

/-- Splitting certificates. At all sufficiently high field levels,
for any slack, we get a fixed finite set of buckets with depth shares
totaling at least one minus slack, for all sufficiently large factorial scales. -/
structure Offers (f : P.Point → Q.Point) (a : ℚ) (S : SplitSpec P) : Prop
    extends S.Ok where
  cert : ∀ᶠ F in atTop, ∀ ε : ℚ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (tag : I → Tag) (b : Pole),
      (∀ i, 1 - ε ≤ (tag i).t + (tag i).u) ∧
      ∀ᶠ n : ℕ in atTop, ∃ L, Buckets f S F b (Q.power a n.factorial) n.factorial tag L

/-! ### Recipes -/

/-- `Plan a c D E G`: on input vanishing through G, we can match
through D while vanishing through E, for cost c. -/
inductive Plan (a : ℚ) : Pole → Pattern P → Pattern P → Pattern P → Prop
| zero (E) : Plan a 0 0 E 0
| id (D) : Plan a 0 D 0 0
| offer {S : SplitSpec P} (h : Offers _root_.id a S) {t u : ℚ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t + u ≤ 1) :
    Plan a (S.net u) (t • S.left) (u • S.right ⊔ S.keep) S.need
| flip {c D E G} (p : Plan a c D E G) : Plan a c E D G
| mono {c D E G D' E' G'}
    (p : Plan a c D E G) (d : D' ≤ D) (e : E' ≤ E) (g : G ≤ G') :
    Plan a c D' E' G'
| thenDo {c c' D E G D' E' R}
    (p : Plan a c D E G)
    (q : Plan a c' D' E' E) (h : D ≤ D') (r : R ≤ E) (s : R ≤ D') :
    Plan a (c+c') D (R ⊔ E') G

namespace Plan
variable {a : ℚ} {c : Pole} {D E G : Pattern P}

lemma fee (p : Plan a c D E G) : c.IsFee := by
  induction p with
  | zero | id => exact .zero
  | offer h _ _ _ => exact h.toOk.net (by linarith)
  | flip _ ih => exact ih
  | mono _ _ _ _ ih => exact ih
  | thenDo _ _ _ _ _ ih jh => exact ih.add jh

end Plan

/-- A probe recipe: match at x through t, vanish through complementary
pattern comp. Thus unique. -/
structure Card (P : Pencil) (a : ℚ) where
  x : P.Point
  t : ℚ
  comp : Pattern P
  total : a ≤ mass ((0 ⊔ Finsupp.single x t) ⊔ comp)
  fee : Pole
  plan : Plan a fee (Finsupp.single x t) comp 0

namespace Card

variable {a t : ℚ}

lemma nonneg (u : Card P a) : 0 ≤ u.fee := u.plan.fee.nonneg
lemma pin (u : Card P a) : u.fee.IsPin := u.plan.fee.pin

lemma small (x : P.Point) (ht : t ≤ 0) :
    ∃ u : Card P a, u.x = x ∧ u.t = t ∧ u.fee = 0 :=
  ⟨⟨x,t, infy P a, (mass_infy _ _).ge.trans (mass_mono le_sup_right), 0,
    (Plan.zero _).mono (Finsupp.single_nonpos.mpr ht) le_rfl le_rfl⟩,
    rfl,rfl,rfl⟩

lemma large (x : P.Point) (ht : a ≤ t) :
    ∃ u : Card P a, u.x = x ∧ u.t = t ∧ u.fee = 0 := by
  have h : a ≤ mass (Finsupp.single x t) := by simpa
  exact ⟨⟨x,t,0,h.trans (mass_mono (le_sup_right.trans le_sup_left)),0,
    .id _⟩,rfl,rfl,rfl⟩

end Card

/-- A plan totaling exactly the width. Thus a whole projector
when the need pattern is zero. -/
structure Duplex (a : ℚ) (c : Pole) (D E G : Pattern P) : Prop where
  left : 0 ≤ D
  right : 0 ≤ E
  dis : Disjoint D.support E.support
  total : mass D + mass E = a
  plan : Plan a c D E G

namespace Duplex

variable {a : ℚ} {D E G : Pattern P} {c : Pole}

lemma sup_eq_add (hD : 0 ≤ D) (hE : 0 ≤ E) (h : Disjoint D.support E.support) :
    D ⊔ E = D + E := by
  ext x
  rw [Finsupp.sup_apply,Finsupp.add_apply]
  by_cases hx : D x = 0
  · simp [hx,(show 0 ≤ E x from hE x)]
  · have he : E x = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h
      (Finsupp.mem_support_iff.mpr hx))
    simp [he,(show 0 ≤ D x from hD x)]

lemma mass_sup (s : Duplex a c D E G) : mass (D ⊔ E) = a := by
  rw [sup_eq_add s.left s.right s.dis,map_add,s.total]

lemma symm (s : Duplex a c D E G) : Duplex a c E D G :=
  ⟨s.right,s.left,s.dis.symm,(add_comm ..).trans s.total,s.plan.flip⟩

variable {x : P.Point} {t : ℚ}

lemma erase_nonneg (h : 0 ≤ D) : 0 ≤ D.erase x := by
  classical
  intro y
  rw [Finsupp.erase_apply]
  split; exact le_rfl; exact h y

lemma sup_erase (h : 0 ≤ D) (hx : D x = t) :
    Finsupp.single x t ⊔ D.erase x = D := by
  classical
  ext y
  have hy : 0 ≤ D y := h y
  rcases eq_or_ne y x with rfl|hne
  · simp [← hx,hy]
  · simp [hne,hy]

/-- Isolate the point, then apply the whole projection. -/
lemma finish (s : Duplex a c D E G) (hx : D x = t) {p}
    (h : Plan a p (Finsupp.single x t) (D.erase x ⊔ G) 0) :
    ∃ k : Card P a, k.x = x ∧ k.t = t ∧ k.fee = p+c ∧ k.comp = D.erase x ⊔ E := by
  have e := sup_erase s.left hx
  refine ⟨⟨_,_,_,?_,_,?_⟩,rfl,rfl,rfl,rfl⟩
  · rw [sup_assoc, ← sup_assoc (Finsupp.single ..),e,
      sup_eq_right.mpr (s.left.trans le_sup_left),s.mass_sup]
  · exact h.thenDo (s.plan.mono le_rfl le_rfl le_sup_right)
      (le_sup_left.trans e.le) le_sup_left (le_sup_right.trans e.le)

end Duplex
end BSD.P2.Diagonal

end OAI.NumberTheory.BirchSwinnertonDyer
