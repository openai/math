module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PairLine
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith

/-!
# Lattice incidence

Consider a lattice where "multiplication by a is integral from x to y"
defines incidence. Units act by degree-preserving order isomorphisms.
`Charge` specifies the optimal degree gain needed for a pair.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

variable {k A L : Type} [Field k] [CommRing A] [Algebra k A] [Lattice L]

structure Edifice (k A L : Type) [Field k] [CommRing A] [Algebra k A] [Lattice L] where
  d : L → ℝ
  mono : Monotone d
  modular (x y) : d (x ⊓ y) + d (x ⊔ y) = d x + d y
  reach : L → L → Submodule k A
  one {x y} : 1 ∈ reach x y ↔ x ≤ y
  mul {x y z a b} : a ∈ reach x y → b ∈ reach y z → a*b ∈ reach x z
  sup {x y z a} : a ∈ reach x z → a ∈ reach y z → a ∈ reach (x ⊔ y) z
  move : Aˣ → L ≃o L
  unit {u : Aˣ} {x y} : (u : A) ∈ reach x y ↔ move u x ≤ y
  back (u : Aˣ) (x) : ((u⁻¹ : Aˣ) : A) ∈ reach (move u x) x
  deg (u x) : d (move u x) = d x

namespace Edifice

variable (E : Edifice k A L) {x y z : L} {a b : A}

lemma src (h : x ≤ y) (ha : a ∈ E.reach y z) : a ∈ E.reach x z :=
  one_mul a ▸ E.mul (E.one.mpr h) ha

lemma tgt (ha : a ∈ E.reach x y) (h : y ≤ z) : a ∈ E.reach x z :=
  mul_one a ▸ E.mul ha (E.one.mpr h)

lemma here (u : Aˣ) (x) : (u : A) ∈ E.reach x (E.move u x) :=
  E.unit.mpr le_rfl

lemma from_move (u : Aˣ) :
    a ∈ E.reach (E.move u x) y ↔ (u:A)*a ∈ E.reach x y :=
  ⟨E.mul (E.here u x), fun ha => by simpa using E.mul (E.back u x) ha⟩

lemma slide {u v : Aˣ} (ha : a ∈ E.reach x y) (he : (u:A)*b = a*v) :
    b ∈ E.reach (E.move u x) (E.move v y) := by
  rw [E.from_move, he]
  exact E.mul ha (E.here v y)

lemma then_move (u v : Aˣ) (x) :
    E.move v (E.move u x) = E.move (u*v) x := by
  refine eq_of_forall_ge_iff (fun y => ?_)
  rw [← E.unit, ← E.unit, E.from_move (a := (v:A))]
  rfl

lemma split (V : Submodule k A) (a b : A) {l r : k} (hne : l ≠ r) :
    (a ∈ V ∧ b ∈ V) ↔ (a + l • b ∈ V ∧ a + r • b ∈ V) := by
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨V.add_mem ha (V.smul_mem _ hb), V.add_mem ha (V.smul_mem _ hb)⟩
  · rintro ⟨hl,hr⟩
    have he := V.sub_mem hl hr
    rw [add_sub_add_left_eq_sub, ← sub_smul] at he
    have hb : b ∈ V := (V.smul_mem_iff (sub_ne_zero.mpr hne)).mp he
    exact ⟨(V.add_mem_iff_left (V.smul_mem _ hb)).mp hl,hb⟩

/-- Infimum attainable gain when walking with a pair. -/
structure Charge (a b : A) (m : ℝ) : Prop where
  le {x y : L} : a ∈ E.reach x y → b ∈ E.reach x y → m ≤ E.d y - E.d x
  near {ε : ℝ} : 0 < ε → ∃ x y, a ∈ E.reach x y ∧ b ∈ E.reach x y ∧ E.d y - E.d x ≤ m + ε

/-- A pencil chain. -/
structure Chain (m : ℝ) where
  a : ℤ → A
  b : ℤ → A
  charge (i) : E.Charge (a i) (b i) m
  l : ℤ → Aˣ
  r : ℤ → Aˣ
  switch (i) (x y : L) : (a i ∈ E.reach x y ∧ b i ∈ E.reach x y) ↔
    ((l i:A) ∈ E.reach x y ∧ (r i:A) ∈ E.reach x y)
  commute (i) : r i * l (i+1) = l i * r (i+1)

namespace Chain

variable {E} {m : ℝ} (t : E.Chain m)

def line : PairLine E.d where
  l i := E.move (t.l i)
  r i := E.move (t.r i)
  deg_l _ := E.deg _
  deg_r _ := E.deg _
  commute i x := by rw [E.then_move, E.then_move, t.commute]

lemma up_le {i} :
    t.line.up i x ≤ y ↔ t.a i ∈ E.reach x y ∧ t.b i ∈ E.reach x y :=
  sup_le_iff.trans (((t.switch i _ _).trans (and_congr E.unit E.unit)).symm)

lemma gain (i x) : m ≤ t.line.gain i x := by
  obtain ⟨ha,hb⟩ := t.up_le.mp (le_refl (t.line.up i x))
  exact (t.charge i).le ha hb

lemma tight {ε} (he : 0 < ε) : ∃ g, t.line.Tight (m+ε) g := by
  obtain ⟨x,y,ha,hb,h⟩ := (t.charge 0).near he
  exact ⟨_,(t.line.tight_walk E.modular E.mono x).mono
    ((sub_le_sub (E.mono (t.up_le.mpr ⟨ha,hb⟩)) le_rfl).trans h)⟩

/-- Quadratic extension: adjoin a commuting extra two-step whose square
already respects paths, preserving tightness. -/
lemma adjoin (y : ℤ → A) (z : ℤ → Aˣ)
    (ha : ∀ i, (z i:A) * t.a (i+2) = t.a i * z (i+1))
    (hb : ∀ i, (z i:A) * t.b (i+2) = t.b i * z (i+1))
    (hz : ∀ g, t.line.Path g → ∀ i, ((z i:A) - y i) ∈ E.reach (g i) (g (i+2)))
    (hsq : ∀ g, t.line.Path g → ∀ i, (y i * y (i+2)) ∈ E.reach (g i) (g (i+2+2)))
    {ε} (he : 0 < ε) :
    ∃ f, t.line.Tight (m+ε) f ∧ ∀ i, y i ∈ E.reach (f i) (f (i+2)) := by
  obtain ⟨g,hg⟩ := t.tight (half_pos he)
  let h i := E.move (z (i-2)) (g (i-2))
  let f i := g i ⊔ h i
  have hh : t.line.Tight (m+ε/2) h := by
    constructor
    · intro j
      obtain ⟨i,rfl⟩ : ∃ i : ℤ, j = i+2 := ⟨j-2,by omega⟩
      obtain ⟨ha',hb'⟩ := t.up_le.mp (hg.path i)
      apply t.up_le.mpr
      simp only [h, add_sub_cancel_right, show i+2+1-2 = i+1 by omega]
      exact ⟨E.slide ha' (ha i), E.slide hb' (hb i)⟩
    · intro i
      simpa only [h, E.deg, show i+1-2=i-2+1 by omega] using hg.bound (i-2)
  refine ⟨f, (hg.sup E.modular E.mono hh t.gain).mono (by linarith), ?_⟩
  have hy i : y i ∈ E.reach (g i) (f (i+2)) := by
    have u : (z i:A) ∈ E.reach (g i) (h (i+2)) := by simpa [h] using E.here (z i) (g i)
    simpa using (E.reach (g i) (f (i+2))).sub_mem
      (E.tgt u le_sup_right) (E.tgt (hz g hg.path i) le_sup_left)
  intro j
  apply E.sup (hy j)
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, j = i+2 := ⟨j-2,by omega⟩
  simp only [h, add_sub_cancel_right, E.from_move]
  have hy' := E.mul (hz g hg.path i) (hy (i+2))
  rw [sub_mul] at hy'
  have sq : _ ∈ E.reach (g i) (f (i+2+2)) := E.tgt (hsq g hg.path i) le_sup_left
  simpa using (E.reach _ _).add_mem hy' sq

end Chain

/-- Pencil avoidance. -/
def Wide (k A : Type) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∀ (a b : ℤ → A), (∀ i, IsCoprime (a i) (b i)) →
    ∃ l r : k, l ≠ r ∧ (∀ i, IsUnit (a i + l • b i)) ∧ ∀ i, IsUnit (a i + r • b i)

/-- Join target and meet source against a pair. -/
lemma dual (hw : Wide k A) (hab : IsCoprime a b) :
    ∃ F G : L → L,
      (∀ x y, F x ≤ y ↔ a ∈ E.reach x y ∧ b ∈ E.reach x y) ∧
      (∀ x y, x ≤ G y ↔ a ∈ E.reach x y ∧ b ∈ E.reach x y) ∧
      (∀ x, E.d (G x) + E.d (F x) = E.d x + E.d x) := by
  obtain ⟨l,r,hne,hl,hr⟩ := hw (fun _ => a) (fun _ => b) (fun _ => hab)
  let u := (hl 0).unit
  let v := (hr 0).unit
  let p : PairLine E.d := {
    l := fun _ => E.move u
    r := fun _ => E.move v
    deg_l := fun _ => E.deg _
    deg_r := fun _ => E.deg _
    commute := fun _ _ => by rw [E.then_move, E.then_move, mul_comm]
  }
  have up x y : p.up 0 x ≤ y ↔ a ∈ E.reach x y ∧ b ∈ E.reach x y :=
    sup_le_iff.trans <| (and_congr E.unit E.unit).symm.trans (split _ _ _ hne).symm
  refine ⟨p.up 0,p.down 0,up,
    fun x y => (p.up_le 0).symm.trans (up x y), fun x => ?_⟩
  have he : E.d (p.up 0 x) - E.d x = E.d x - E.d (p.down 0 x) := p.gain_next E.modular 0 x
  linarith
