module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mooring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Matches
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MeasureCut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shine

/-!
# Phase mask laws at a fixed sensor

Masks are finitely additive Boolean projections attached to measurable
sets of tuples of phases, on the slot in this sensor in a given twist.
In particular these are *before* taking sections. The laws are provided

* on slots and twists without legs,
* pinned over p at each of
  - the axes used for the mask,
  - axes of the word insertion.

We specify here what is needed: restriction compatibility,
sub-selection of axes, matching support in presence of seam constraints,
and redundancy of adding a seam cut for heavy windings. This last
property is in the form of a vanishing of a composite, enough to
factor arrows on the old slot (in this sector) through the smaller slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P4

open P2 P3 SharedCat
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}

namespace STw

/-- All cuts are bare. -/
def Bare (ps : List (Cut (STw p I))) :=
  ∀ q ∈ ps, q.val.leg = 0

variable {ps qs : List (Cut (STw p I))} {q : Cut (STw p I)}

lemma Bare.subset (h : Bare ps) (k : qs ⊆ ps) : Bare qs :=
  fun _ m => h _ (k m)

@[simp] lemma bare_nil : Bare ([] : List (Cut (STw p I))) := by simp [Bare]

@[simp] lemma bare_cons : Bare (q :: ps) ↔ q.val.leg = 0 ∧ Bare ps := by simp [Bare]

@[simp] lemma bare_append : Bare (ps ++ qs) ↔ Bare ps ∧ Bare qs := by
  simp only [Bare,List.mem_append,or_imp,forall_and]

lemma bare_map_plainCut (ps : List (Cut (SBase p I))) : Bare (ps.map plainCut) := by
  intro q m
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  rfl

end STw

open LegTwist

namespace Sense

variable [Finite I] [LinearOrder I] (S : Sense R p I)
variable {J K : Type} {a : J ↪ I} {x y : I}
variable {ps qs : List (Cut (STw p I))} {t t' : STw p I}

/-- Conditions on a sensor slot and the active axes for masks. -/
structure Lit (w : Wrd I) (ps : List (Cut (STw p I))) (a : J ↪ I) : Prop where
  bare : STw.Bare ps
  active (j : J) : S.Moored ps (a j)
  moored : ∀ x ∈ w.axes, S.Moored ps x

lemma lit_one (hp : STw.Bare ps) (ha : ∀ j, S.Moored ps (a j)) :
    S.Lit 1 ps a :=
  ⟨hp,ha,by simp⟩

namespace Lit
variable {S} {w : Wrd I} {l : Letter} {c : ℝ}

lemma one (h : S.Lit w ps a) : S.Lit 1 ps a :=
  S.lit_one h.bare h.active

lemma ins (h : S.Lit w ps a) (hm : S.Moored ps x) :
    S.Lit (.ins l x c) ps a :=
  ⟨h.bare, h.active, by simpa⟩

lemma active_ins (h : S.Lit w ps a) (j : J) :
    S.Lit (.ins l (a j) c) ps a :=
  h.ins (h.active _)

lemma root (h : S.Lit (.ins l x c) ps a) : S.Moored ps x :=
  h.moored x (by simp)

lemma res (h : S.Lit w ps a) (k : S.Restr ps qs) (hb : STw.Bare qs) :
    S.Lit w qs a :=
  ⟨hb,fun _ => (h.active _).res k, fun _ m => (h.moored _ m).res k⟩

lemma sub (h : S.Lit w ps a) (b : K ↪ J) :
    S.Lit w ps (b.trans a) :=
  ⟨h.bare,fun _ => h.active _,h.moored⟩

end Lit

/-- System of phase masks on a word. -/
structure Masking (w : Wrd I) where
  mask {J : Type} (ps) (a : J ↪ I) (t) : MCut (J → Phase p) ((S.slot w ps).obj t)
  raise {J : Type} {ps} {a : J ↪ I} (hp : S.Lit w ps a)
      {t t' : STw p I} (ht : t.leg = 0) (ht' : t'.leg = 0) (f : t ⟶ t') :
    (mask ps a t).Twine (mask ps a t') ((S.slot w ps).map f)
  restrict {J : Type} {ps qs} {a : J ↪ I} (hp : S.Lit w ps a)
      (hb : STw.Bare qs) {t : STw p I} (ht : t.leg = 0) (h : S.Restr ps qs) :
    (mask ps a t).Twine (mask qs a t) ((S.res w h).app t)
  sub {J K : Type} {ps} {a : J ↪ I} (hp : S.Lit w ps a)
      {t : STw p I} (ht : t.leg = 0)
      (b : K ↪ J) {U : Set (K → Phase p)} (m : MeasurableSet U) :
    (mask ps a t).cut ((fun z => z ∘ b) ⁻¹' U) =
      (mask ps (b.trans a) t).cut U
  matches_support {J : Type} {ps} {a : J ↪ I} (hp : S.Lit w ps a)
      {t : STw p I} (ht : t.leg = 0)
      {x y : J} (ne : x ≠ y) {E : Cut Seam} (hc : E.val.Compact)
      (kill : S.Killed ps (edgeCut (a x) (a y) E)) :
    (mask ps a t).Supported {z | ∃ d, E.val.Matches (z x,z y) d}
  redundant {J : Type} {ps} {a : J ↪ I} (hp : S.Lit w ps a)
      {t : STw p I} (ht : t.leg = 0)
      {x y : J} (ne : x ≠ y) {E : Cut Seam} (hc : E.val.Compact)
      {c d : NNReal}
      (hx : S.Killed ps (STw.width p (a x) c))
      (hy : S.Killed ps (STw.width p (a y) d))
      {U : Set (J → Phase p)} (m : MeasurableSet U)
      (heavy : ∀ z ∈ U, E.val.Heavy c d (z x,z y)) :
    QSlot.inc (S.slot w ps) (edgeCut (a x) (a y) E) t ≫
      (mask ps a t).cut U = 0

namespace Masking

variable {S} {w : Wrd I} (M : S.Masking w)

lemma sub_eq (hp : S.Lit w ps a) (ht : t.leg = 0)
    (b : K ↪ J) {c : K ↪ I} (h : ∀ k, a (b k) = c k)
    {U : Set (K → Phase p)} (m : MeasurableSet U) :
    (M.mask ps a t).cut ((fun z => z ∘ b) ⁻¹' U) =
      (M.mask ps c t).cut U := by
  have : b.trans a = c := by ext k; exact h k
  subst c
  exact M.sub hp ht b m

end Masking

end Sense

namespace Foam

section
variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
variable {κ : Type} [Fintype κ] [DecidableEq κ] {X Y : C}

/-- A tuple of columns invertible up to the factor `n`. -/
def Pan (n : ℕ) (u : κ → (X ⟶ Y)) : Prop :=
  ∃ v : κ → (Y ⟶ X),
    (∀ i j, u i ≫ v j = if i = j then n • 𝟙 X else 0) ∧
    ∑ i, v i ≫ u i = n • 𝟙 Y

variable {n : ℕ} {u : κ → (X ⟶ Y)}

lemma Pan.map (h : Pan n u) (F : C ⥤ D) [F.Additive] :
    Pan n (fun i => F.map (u i)) := by
  obtain ⟨v,h,g⟩ := h
  refine ⟨fun i => F.map (v i), fun i j => ?_, ?_⟩
  · by_cases e : i = j <;> simp [← F.map_comp, h, e]
  · simpa only [F.map_sum, F.map_comp, F.map_nsmul,F.map_id] using congrArg F.map g

lemma Pan.inj {Z : C} (h : Pan n u) {f g : Y ⟶ Z}
    (e : ∀ i, u i ≫ f = u i ≫ g) : n • f = n • g := by
  obtain ⟨v,-,h⟩ := h
  calc
    n • f = (n • 𝟙 Y) ≫ f := by simp
    _ = (n • 𝟙 Y) ≫ g := by simp [← h,Preadditive.sum_comp,e]
    _ = _ := by simp

end
end Foam

/-- Positive insertion of a primary word. -/
abbrev Primary.printAt (A : Primary) (x : I) (c : ℝ) : Wrd I :=
  .ins (.plus A) x c

namespace Sense

variable [Finite I] [LinearOrder I] (S : Sense R p I)

/-- Small API of phase masks and whitening columns used here. -/
structure Reel where
  /-- Scalar masks. -/
  base : S.Masking 1
  /-- Masks on primary insertions. -/
  ins (A : Primary) (x : I) (c : ℝ) : S.Masking (A.printAt x c)
  /-- Whitening columns. -/
  beam (ps) (A : Primary) (x : I) (c : ℝ) :
    (A.obj.ι → Mist p) →+ (S.slot 1 ps ⟶ S.slot (A.printAt x c) ps)
  res_beam {ps qs} {x} (h : S.Moored ps x) (k : S.Restr ps qs) (A) (c) (u) :
    S.res 1 k ≫ beam qs A x c u =
      beam ps A x c u ≫ S.res (A.printAt x c) k
  twine_beam {ps} {x} (h : S.Moored ps x) (A) (c) (u)
      {J : Type} {a : J ↪ I} (hp : S.Lit 1 ps a)
      {t : STw p I} (ht : t.leg = 0) :
    (base.mask ps a t).Twine ((ins A x c).mask ps a t) ((beam ps A x c u).app t)
  beam_congr {ps} {x} {N} (h : S.Flood ps x N) (A) (c)
      {u v} (d : ∀ i, Mist.z p ^ N ∣ u i - v i) :
    beam ps A x c u = beam ps A x c v
  pan_beam {ps} {x} {N} (h : S.Flood ps x N) (A) (c)
      {κ : Type} [Fintype κ] [DecidableEq κ]
      {M : Matrix _ κ (Mist p)} {L} {n : ℕ}
      (f : Surf.Turns (Mist.z p ^ N) (n : Mist p) M L)
      (g : Surf.Turns (Mist.z p ^ N) (n : Mist p) L M) :
    Foam.Pan n (fun i => beam ps A x c (M.col i))

attribute [reassoc] Reel.res_beam

end Sense
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
