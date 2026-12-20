module

public import OAI.NumberTheory.BSD.AG.VB.LineSection
public import OAI.NumberTheory.BSD.AG.Coh.VB
import OAI.NumberTheory.BSD.AG.Coh.Cech
import OAI.NumberTheory.BSD.AG.VB.LineFactor
import OAI.NumberTheory.BSD.AG.Space.OpenMap
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# A two-section Koszul patch

Write a section s as a combination of a,b, given a solution on one
open around all common zeros, and vanishing of first cohomology on
the residual line. The pair a,b need not be regular.

We start with an arbitrary extension to a raw solution. Adjust by
Koszul syzygies to make it regular. Only overlaps with unit opens
matter, so this needs no syzygy uniqueness on the common zero locus.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG
open IsLocalRing Filter Topology

variable {X : Space} {L A B : Line X} {U : Open X} {a b s f g : Val X}

/-! ## Cover check using fields -/

private theorem cover (ha : A.Section a) (hb : B.Section b)
    (hc : ∀ p : Point X, IsField p.R → a p.x = 0 → b p.x = 0 → p ∈ U)
    (p : Point X) (h : p ∉ U) :
    IsUnit (a p.x) ∨ IsUnit (b p.x) := by
  by_contra! hn
  let q : Point X := ⟨LR.of (ResidueField p.R), X.map (residue p.R) p.x⟩
  have hq : q ∈ U :=
    hc q (Field.toIsField (ResidueField p.R))
      ((ha.map_eq_zero ..).mpr ((residue_eq_zero_iff _).mpr hn.1))
      ((hb.map_eq_zero ..).mpr ((residue_eq_zero_iff _).mpr hn.2))
  obtain ⟨t,ht,hu⟩ := isOpen_point_iff.mp U.2 (test p.x)
    ⟨q.R, residue p.R⟩ hq
  have ht' : IsUnit (residue p.R t) := ht
  specialize hu ⟨p.R, RingHom.id _⟩ ((residue_ne_zero_iff_isUnit _).mp ht'.ne_zero)
  exact h (by simpa [Hom.point] using hu)

/-! ## Extending the raw solution -/

private theorem extend
    (hc : ∀ p : Point X, p ∉ U → IsUnit (a p.x) ∨ IsUnit (b p.x))
    {f g : Val U.space} (hf : ((L-A).pull U.incl).Section f)
    (hg : ((L-B).pull U.incl).Section g)
    (he : U.incl.val s = U.incl.val a * f + U.incl.val b * g) :
    ∃ f g : Val X, (L-A).SectionOn U f ∧ (L-B).SectionOn U g ∧ s = a*f + b*g := by
  have h (p : Point X) :
      ∃ x y : p.R, s p.x = a p.x * x + b p.x * y ∧
        ∀ hp : p ∈ U, x = f ⟨p.x,hp⟩ ∧ y = g ⟨p.x,hp⟩ := by
    by_cases hp : p ∈ U
    · exact ⟨_, _, congrArg (Val.eval (X := U.space) (R := p.R) ⟨p.x,hp⟩) he, fun _ => ⟨rfl,rfl⟩⟩
    rcases hc p hp with h|h
    · refine ⟨Ring.inverse (a p.x) * s p.x, 0, ?_, fun h' => (hp h').elim⟩
      rw [mul_zero, add_zero, ← mul_assoc, Ring.mul_inverse_cancel _ h, one_mul]
    · refine ⟨0, Ring.inverse (b p.x) * s p.x, ?_, fun h' => (hp h').elim⟩
      rw [mul_zero, zero_add, ← mul_assoc, Ring.mul_inverse_cancel _ h, one_mul]
  choose x y hxy hfg using h
  let F : Val X := .ofFun (fun t => x ⟨_,t⟩)
  let G : Val X := .ofFun (fun t => y ⟨_,t⟩)
  have e : U.incl.val F = f := Val.ext _ _ fun t => (hfg _ t.property).1
  have e' : U.incl.val G = g := Val.ext _ _ fun t => (hfg _ t.property).2
  exact ⟨F, G, Line.sectionOn_open_iff.mpr (e.symm ▸ hf), Line.sectionOn_open_iff.mpr (e'.symm ▸ hg),
    Val.ext _ _ fun t => hxy ⟨_,t⟩⟩

/-! ## Local corrections -/

variable {p : Point X}

private theorem reg_of_mul (ha : A.RegAt p a) (hu : IsUnit (a p.x))
    (h : L.RegAt p (a*f)) : (L-A).RegAt p f := by
  rw [sub_eq_add_neg]
  apply (h.mul (ha.inv hu)).congr
  filter_upwards [ha.eventually_unit hu] with q hq
  rw [Val.mul_apply, Val.mul_apply, mul_comm (a q.x), mul_assoc]
  rw [show a q.x * a.inv q.x = 1 from Ring.mul_inverse_cancel _ hq, mul_one]

private def Good (L A B : Line X) (a b f g : Val X) (p : Point X) (r : Val X) : Prop :=
  (L-A).RegAt p (f+b*r) ∧ (L-B).RegAt p (g-a*r)

private theorem eq_correct (he : s = a*f+b*g) (r : Val X) :
    s = a*(f+b*r)+b*(g-a*r) := by
  rw [he]
  ring

private theorem good_left (hs : L.RegAt p s) (ha : A.RegAt p a) (hb : B.RegAt p b)
    (he : s = a*f+b*g) (hu : IsUnit (a p.x)) :
    Good L A B a b f g p (a.inv*g) := by
  let r := a.inv*g
  have hg : (L-B).RegAt p (g-a*r) := by
    apply ((L-B).regAt_zero p).congr
    filter_upwards [ha.eventually_unit hu] with q hq
    rw [Val.sub_apply, Val.mul_apply, Val.mul_apply, ← mul_assoc,
      show a q.x * a.inv q.x = 1 from Ring.mul_inverse_cancel _ hq,
      one_mul, sub_self]
    rfl
  refine ⟨reg_of_mul ha hu ?_, hg⟩
  have h := hb.mul hg
  rw [add_sub_cancel] at h
  have h' := hs.sub h
  rw [eq_correct he r, add_sub_cancel_right] at h'
  exact h'

private theorem good_right (hs : L.RegAt p s) (ha : A.RegAt p a) (hb : B.RegAt p b)
    (he : s = a*f+b*g) (hu : IsUnit (b p.x)) :
    Good L A B a b f g p (-(b.inv*f)) := by
  have h := good_left hs hb ha (he.trans (add_comm ..)) hu
  rw [Good, mul_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  exact ⟨h.2,h.1⟩

variable {r t : Val X}

private theorem Good.diff (hr : Good L A B a b f g p r)
    (ht : Good L A B a b f g p t)
    (ha : A.RegAt p a) (hb : B.RegAt p b)
    (hu : IsUnit (a p.x) ∨ IsUnit (b p.x)) :
    (L-A-B).RegAt p (r-t) := by
  cases hu with
  | inl h =>
    rw [sub_right_comm]
    apply reg_of_mul ha h
    rw [mul_sub, show a*r-a*t = (g-a*t) - (g-a*r) by abel]
    exact ht.2.sub hr.2
  | inr h =>
    apply reg_of_mul hb h
    rw [mul_sub, show b*r-b*t = (f+b*r) - (f+b*t) by abel]
    exact hr.1.sub ht.1

private theorem Good.change (hr : Good L A B a b f g p r)
    (ha : A.RegAt p a) (hb : B.RegAt p b)
    (h : (L-A-B).RegAt p (t-r)) : Good L A B a b f g p t := by
  have h1 := hb.mul h
  rw [sub_right_comm] at h
  have h2 := ha.mul h
  rw [add_sub_cancel] at h1 h2
  constructor
  · rw [show f+b*t = (f+b*r)+b*(t-r) by rw [mul_sub]; abel]
    exact hr.1.add h1
  · rw [show g-a*t = (g-a*r)-a*(t-r) by rw [mul_sub]; abel]
    exact hr.2.sub h2

/-! ## Patch -/

private def unitOpen (ha : A.Section a) : Open X :=
  ⟨{p | IsUnit (a p.x)}, isOpen_iff_mem_nhds.mpr fun p hp => (ha p).eventually_unit hp⟩

private inductive Patch where
  | core | left | right

private theorem patch
    (hs : L.Section s) (ha : A.Section a) (hb : B.Section b)
    (hh : Subsingleton ((L-A-B).H 1))
    (hc : ∀ p : Point X, p ∉ U → IsUnit (a p.x) ∨ IsUnit (b p.x))
    (hf : (L-A).SectionOn U f) (hg : (L-B).SectionOn U g)
    (he : s = a*f + b*g) :
    ∃ f g : Val X, (L-A).Section f ∧ (L-B).Section g ∧ s = a*f + b*g := by
  let V : Patch → Open X
    | .core => U
    | .left => unitOpen ha
    | .right => unitOpen hb
  let r : Patch → Val X
    | .core => 0
    | .left => a.inv*g
    | .right => -(b.inv*f)
  have cover (p : Point X) : ∃ i, p ∈ V i := by
    by_cases hp : p ∈ U
    · exact ⟨.core, hp⟩
    rcases hc p hp with h|h
    · exact ⟨.left, h⟩
    · exact ⟨.right, h⟩
  have good (i : Patch) (p : Point X) (hp : p ∈ V i) :
      Good L A B a b f g p (r i) := by
    cases i with
    | core => simp [Good, r, hf p hp, hg p hp]
    | left => exact good_left (hs p) (ha p) (hb p) he hp
    | right => exact good_right (hs p) (ha p) (hb p) he hp
  obtain ⟨t,ht⟩ := Line.exists_sectionOn_sub hh V r cover (by
    rintro i j p ⟨hi,hj⟩
    by_cases hu : IsUnit (a p.x) ∨ IsUnit (b p.x)
    · exact (good i p hi).diff (good j p hj) (ha p) (hb p) hu
    have he' (k) (hk : p ∈ V k) : k = .core := by
      cases k with
      | core => rfl
      | left => exact (hu (.inl hk)).elim
      | right => exact (hu (.inr hk)).elim
    rw [he' i hi, he' j hj, sub_self]
    exact Line.regAt_zero ..)
  have H (p : Point X) : Good L A B a b f g p t := by
    obtain ⟨i,hi⟩ := cover p
    exact (good i p hi).change (ha p) (hb p) (ht i p hi)
  exact ⟨_,_,fun p => (H p).1, fun p => (H p).2, eq_correct he t⟩

public theorem koszul_open
    (hs : L.Section s) (ha : A.Section a) (hb : B.Section b)
    (hh : Subsingleton ((L-A-B).H 1))
    (hc : ∀ p : Point X, IsField p.R → a p.x = 0 → b p.x = 0 → p ∈ U)
    {f g : Val U.space} (hf : ((L-A).pull U.incl).Section f)
    (hg : ((L-B).pull U.incl).Section g)
    (he : U.incl.val s = U.incl.val a * f + U.incl.val b * g) :
    ∃ f g : Val X, (L-A).Section f ∧ (L-B).Section g ∧ s = a*f + b*g := by
  have hc' := cover ha hb hc
  obtain ⟨_,_,hf,hg,he⟩ := extend hc' hf hg he
  exact patch hs ha hb hh hc' hf hg he

public theorem koszul_disjoint
    (hs : L.Section s) (ha : A.Section a) (hb : B.Section b)
    (hh : Subsingleton ((L-A-B).H 1))
    (hc : ∀ p : Point X, IsField p.R → a p.x = 0 → b p.x = 0 → False) :
    ∃ f g : Val X, (L-A).Section f ∧ (L-B).Section g ∧ s = a*f + b*g :=
  koszul_open (U := ⊥) hs ha hb hh hc (Line.section_zero _) (Line.section_zero _)
    (Val.ext _ _ fun x => False.elim x.property)

end OAI.NumberTheory.BSD.AG
