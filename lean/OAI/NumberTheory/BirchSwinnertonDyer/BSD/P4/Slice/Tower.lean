module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Laws.Subdivision
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rename

/-!
# Fixed-root windows and towers

The universal property via readings at all tests with that face and one
given root, compatible just with shrinking. Also define the universal
property over a small sector using a single tower of windows; see `Completion/API.lean`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice

open P3.Stars CategoryTheory Limits
universe v u

variable {ι : Type} {p : Aster ι Unit → Prop}
variable {C : Type u} [Category.{v} C]

namespace Test

variable {a b : Test p}

lemma times_iff (a : Test p) (t) :
    t ∈ a.times ↔ ∃ x ∈ a.val.mask, x.t = t := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨x,hx,rfl,-⟩ := (a.val.positive_iff (t := t) (g := fun _ => ())).mp h
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact a.val.positive hx

lemma times_nonempty (a : Test p) : a.times.Nonempty ↔ a.val.mask.Nonempty := by
  simp only [Set.Nonempty, times_iff]
  constructor
  · rintro ⟨_,x,hx,_⟩; exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩; exact ⟨_,x,hx,rfl⟩

lemma times_subset (h : a ≤ b) : b.times ⊆ a.times := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := (b.times_iff t).mp ht
  exact (a.times_iff _).mpr ⟨x,h.2 hx,rfl⟩

lemma restrict_of_le (h : a ≤ b) (hc : a.center = b.center) (hne : b.times.Nonempty) :
    a.Restrict b :=
  ⟨h.1,hc,fun _ hi => Aster.wind_le_of_le h hc ((b.times_nonempty).mp hne) hi ()⟩

lemma shrink_of_le (h : a ≤ b) (hf : a.face = b.face) (hc : a.center = b.center)
    (hne : b.times.Nonempty) : a.Shrink b :=
  ⟨restrict_of_le h hc hne, hf⟩

end Test

variable [Preadditive C] {B : Base ι Unit} {X : Slice p C} {l : X.Laws}
variable {I : Finset ι} {r : ι} {s : Set (ι → ℝ)} {Z : C}

namespace Completion

variable (F : Completion l)

/-- Equality is tested at a single root. -/
lemma fixed_ext (dp : Domain B p) (hr : r ∈ I)
    {f g : Z ⟶ F.diagram.obj I}
    (h : ∀ (a : Test p) (ha : a.face = I), a.center = r →
      f ≫ F.eval a ha.ge = g ≫ F.eval a ha.ge) : f = g :=
  (F.fixed dp l.subdivision I r hr).hom_ext (fun a ha => h a ha.1 ha.2)

section

variable (dp : Domain B p) (hr : r ∈ I)
variable (x : ∀ a : Test p, a.face = I → a.center = r → (Z ⟶ X.obj a))
variable (hx : ∀ ⦃a b : Test p⦄ (h : a.Shrink b) (fa ra fb rb),
  x a fa ra ≫ X.arr h.le = x b fb rb)

include dp hr hx in
lemma fixed_exists :
    ∃ f : Z ⟶ F.diagram.obj I, ∀ a fa ra, f ≫ F.eval a fa.ge = x a fa ra := by
  obtain ⟨f,hf⟩ := (F.fixed dp l.subdivision I r hr).liftExists (U := Z) {
    proj := fun a h => x a h.1 h.2
    w := by
      intro a b g ha hb
      obtain h|h := (Test.times b).eq_empty_or_nonempty
      · exact (l.isZero h).eq_of_tgt ..
      · exact hx (Test.shrink_of_le (leOfHom g) (ha.1.trans hb.1.symm)
          (ha.2.trans hb.2.symm) h) ha.1 ha.2 hb.1 hb.2
  }
  exact ⟨f,fun a fa ra => hf a ⟨fa,ra⟩⟩

/-- Lift a compatible family at a fixed root. -/
def fixedLift : Z ⟶ F.diagram.obj I :=
  (F.fixed_exists dp hr x hx).choose

@[reassoc]
lemma fixedLift_eval (a : Test p) (fa : a.face = I) (ra : a.center = r) :
    F.fixedLift dp hr x hx ≫ F.eval a fa.ge = x a fa ra :=
  (F.fixed_exists dp hr x hx).choose_spec a fa ra

end

/-- Restrict to fewer windows on the same axes. -/
def restrict {q : Aster ι Unit → Prop}
    (dp : Domain B p) (dq : Domain B q) (le : q ≤ p) : Completion (l.restrict le) :=
  F.reduce dq dp le l.subdivision rfl

end Completion

/-- The tower grows thick enough along a sector. Formulated using cutoffs.
Typical case: on the sector every spoke lies in a prescribed compact
interval, and the tower grows uniformly thick on a neighborhood of these
intervals; pick smooth plateau cutoffs. -/
def Thick (I : Finset ι) (r : ι) (s : Set (ι → ℝ)) (t : ℕ → Test p) : Prop :=
  ∃ u : ι → Window,
    (∀ i y, u i y ≤ 1) ∧
    (∀ x ∈ s, ∀ i ∈ I, i ≠ r → u i (x i - x r) = 1) ∧
    ∀ M : ℝ, ∃ k, ∀ i ∈ I, i ≠ r → ∀ y, 0 < u i y → M ≤ (t k).wind i y

/-- An increasing tower of tests with a fixed face and root. -/
structure Tower (p : Aster ι Unit → Prop) (I : Finset ι) (r : ι) where
  test : ℕ → Test p
  face (n) : (test n).face = I
  center (n) : (test n).center = r
  step (n) : (test (n+1)).Shrink (test n)

variable (F : Completion l) (t : Tower p I r)

lemma Tower.shrink {n m} (h : n ≤ m) : (t.test m).Shrink (t.test n) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact (t.step _).trans ih

include t in
lemma Tower.mem : r ∈ I := by
  have := (t.test 0).mem
  rwa [t.center,t.face] at this

/-- Universal property of sector via a tower. -/
structure TowerLimit (s : Set (ι → ℝ)) : Prop where
  ext ⦃Z : C⦄ ⦃f g : Z ⟶ F.diagram.obj I⦄
    (hf : f ≫ (F.sector I).cut s = f)
    (hg : g ≫ (F.sector I).cut s = g)
    (h : ∀ n, f ≫ F.eval (t.test n) (t.face n).ge = g ≫ F.eval (t.test n) (t.face n).ge) :
    f = g
  lift ⦃Z : C⦄ (x : ∀ n, Z ⟶ X.obj (t.test n))
    (compat : ∀ n, x (n+1) ≫ X.arr (t.step n).le = x n)
    (fixed : ∀ n, x n ≫ X.cut (t.test n) s = x n) :
    ∃ f : Z ⟶ F.diagram.obj I, f ≫ (F.sector I).cut s = f ∧
      ∀ n, f ≫ F.eval (t.test n) (t.face n).ge = x n

lemma Tower.compat (l : X.Laws) (x : ∀ n, Z ⟶ X.obj (t.test n))
    (hx : ∀ n, x (n+1) ≫ X.arr (t.step n).le = x n)
    {m n} (le : m ≤ n) : x n ≫ X.arr (t.shrink le).le = x m := by
  induction le with
  | refl => rw [l.arr_refl,Category.comp_id]
  | step le ih =>
    rw [l.arr_trans (t.step _).le (t.shrink le).le, ← Category.assoc,hx,ih]

variable {F t}

lemma TowerLimit.on_smaller {s' : Set (ι → ℝ)} (h : TowerLimit F t s)
    (hs : IsSector I s) (hs' : IsSector I s') (le : s' ⊆ s) :
    TowerLimit F t s' where
  ext _ _ _ hf hg w :=
    h.ext (by nth_rw 1 [← hf]; rw [Category.assoc,(F.sector I).comp_of_subset hs' hs le,hf])
      (by nth_rw 1 [← hg]; rw [Category.assoc,(F.sector I).comp_of_subset hs' hs le,hg]) w
  lift _ x compat fixed := by
    obtain ⟨f,-,hf⟩ := h.lift x compat fun n => by
      nth_rw 1 [← fixed n]
      rw [Category.assoc, ← l.cut_inter (hs'.mono (t.face n).ge) (hs.mono (t.face n).ge),
        Set.inter_eq_self_of_subset_left le,fixed]
    exact ⟨f ≫ (F.sector I).cut s',
      by rw [Category.assoc,(F.sector I).idem hs'],
      fun n => by rw [Category.assoc,F.sector_eval hs',← Category.assoc,hf,fixed]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice
