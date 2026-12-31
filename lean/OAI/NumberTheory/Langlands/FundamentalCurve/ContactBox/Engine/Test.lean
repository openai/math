module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Engine.Theater
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Street.Rectangle

/-!
# Edge and self tests on arbitrary thinnings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

namespace Engine
open Filter
variable {ι : Type} {U : UFrame ι}
variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K] {S : Site K}
    {I : Type} [Fintype I] {V : ι → Tray K I}
    [U.CI] [HasRoll] (E : Engine S)

/-- Test operator at the indicated occurrence. -/
def test {i j : I} {r : Ray K} (a : Signal U V i j r) := E.step U a.idx

theorem tests_commute {i j k l : I} {r s} (a : Signal U V i j r) (b : Signal U V k l s) :
    Commute (E.test a) (E.test b) := E.commute ..

/-- Product of test occurrences (even translated ones), with combined
profile. Reverse any number of times, also on self edges. -/
inductive Play : I → I → Light K → (E.street U V).Action → Prop where
  | test (i j r) (a : Signal U V i j r) (h : i = j → r.val.Away) :
      Play i j r.val (E.test a)
  | zero (i j) : Play i j 0 1
  | add {i j F G T T'} :
      Play i j F T → Play i j G T' → Play i j (F+G) (T*T')
  | reverse {i j F T} : Play i j F T → Play j i F.back T

/-- Slit characterization by active readings in broad rectangles.
Each opened ambient houses this slit (and gives the same description).
One may think of one active age, instead of a symmetric, two-neutral-factors
presentation. -/
def IsSlit (i j : I) (F : Light K) (A : (E.street U V).Mark) : Prop :=
  ∀ w : Shape I, ∀ h : S.Covers (w i) (w j) F,
    ∀ Z : (E.film U V w).Lens S i j, Z.pad (A.val w) = Z.cut F h

/-- Test theorem conclusions, for a system with all tests available.
Preservation of downsets and slits already inherent (`RMap.img_le`),
commutativity in `tests_commute` (even for unrelated edges).
The laws are on a `Street` of ages, so hold automatically after arbitrary
rectangle erosions; see also `Street.rectangle` and `Street.pre_of_same`.
-/
structure Laws (U : UFrame ι) [U.CI] (V : ι → Tray K I) : Prop where
  slit {i j} (ne : i ≠ j) (F) : ∃! A : (E.street U V).Mark, E.IsSlit i j F A
  product {i j} (ne : i ≠ j) {F} {T : (E.street U V).Action} (p : E.Play i j F T) :
    E.IsSlit i j F T.kerMark
  self {i F} {T : (E.street U V).Action} (p : E.Play i i F T) :
    T.kerMark = (E.street U V).axis i (S.depth F)
  slide {i j} (ne : i ≠ j) {F G} {T : (E.street U V).Action} (p : E.Play i j G T)
      {A B : (E.street U V).Mark} (ha : E.IsSlit i j F A) (hb : E.IsSlit i j (F+G) B) (w) :
    (T.act w).img (B.val w) ≤ A.val w

variable {E}
    {i j : I} {F : Light K} {T : (E.street U V).Action}

lemma Play.away (p : E.Play i j F T) : i = j → F.Away := by
  induction p with
  | test _ _ _ _ h => exact h
  | zero => exact fun _ => Light.away_zero
  | add _ _ a b => exact fun h => (a h).add (b h)
  | reverse _ a => exact fun h => (a h.symm).back

lemma Play.comm (p : E.Play i j F T) {k l : I} {r} (a : Signal U V k l r) :
    Commute T (E.test a) := by
  induction p with
  | test => exact E.tests_commute ..
  | zero => exact Commute.one_left _
  | add _ _ a b => exact a.mul_left b
  | reverse _ a => exact a

lemma IsSlit.unique {A B : (E.street U V).Mark}
    (h : E.IsSlit i j F A) (g : E.IsSlit i j F B) (ne : i ≠ j) : A = B := by
  have wide (w : Shape I) (hc : S.Covers (w i) (w j) F) : A.val w = B.val w := by
    let Z := E.lens w U V ne
    have e : Z.pad (A.val w) = Z.pad (B.val w) := by rw [h w hc, g w hc]
    exact le_antisymm (Z.le.mp e.le) (Z.le.mp e.ge)
  refine le_antisymm (Street.Mark.le_eventually _ _ i ?_) (Street.Mark.le_eventually _ _ i ?_)
  all_goals
    intro w
    filter_upwards [S.eventually_covers (w j) F] with s hs pos
    rw [wide _ (by rwa [Shape.set_self,Shape.set_other _ _ _ ne.symm])]

variable [T2Space K]

lemma test_isSlit {r} (a : Signal U V i j r) :
    E.IsSlit i j r.val (E.test a).kerMark :=
  fun _ h Z => Z.slit a h

section

variable (E) (c : Catalog U V)

lemma plays (i j : I) (F : Light K) (hf : i = j → F.Away) :
    E.Play i j F ((E.catalogLab c).test i j F) := by
  simpa using! Play.test (E := E) i j F.ray (c i j F.ray) (by simpa)

lemma catalog_isSlit (i j : I) (F : Light K) :
    E.IsSlit i j F ((E.catalogLab c).test i j F).kerMark := by
  simpa using! test_isSlit (E := E) (c i j F.ray)

end

omit [T2Space K] in
lemma Play.comm' (p : E.Play i j F T) {k l G R} (q : E.Play k l G R) : Commute T R := by
  induction q with
  | test => exact p.comm _
  | zero => exact Commute.one_right _
  | add _ _ a b => exact a.mul_right b
  | reverse _ a => exact a

lemma Play.kernel (p : E.Play i j F T) (c : Catalog U V) :
    T.kerMark = ((E.catalogLab c).test i j F).kerMark := by
  induction p with
  | test i j r a h =>
    rcases eq_or_ne i j with rfl|ne
    · rw [(E.catalogLab c).test_self i (h rfl)]
      exact Street.Mark.ext (funext fun w =>
        (E.film U V w).kernel_self (E.reads w V) a (h rfl))
    exact IsSlit.unique (test_isSlit a) (E.catalog_isSlit c _ _ _) ne
  | zero => exact ((E.catalogLab c).test_zero ..).symm
  | @add i j F G _ _ p q a b =>
    have t := E.plays c i j F p.away
    have s := E.plays c i j G q.away
    rw [(E.catalogLab c).test_add p.away q.away]
    exact le_antisymm
      (Street.Action.ker_mul a.le b.le (q.comm' t) (s.comm' t))
      (Street.Action.ker_mul a.ge b.ge (s.comm' p) (q.comm' p))
  | reverse p a => exact a.trans ((E.catalogLab c).test_rev p.away)

lemma Play.slit (p : E.Play i j F T) (c : Catalog U V) : E.IsSlit i j F T.kerMark :=
  p.kernel c ▸ E.catalog_isSlit c i j F

/-- P2, Edge and self tests (see also `Street.rectangle`,
`Street.pre_of_same` and `Engine.tests_commute`). -/
theorem laws (E : Engine S) (c : Catalog U V) : E.Laws U V where
  slit ne F := ⟨_,E.catalog_isSlit c _ _ F,fun _ h => h.unique (E.catalog_isSlit c _ _ F) ne⟩
  product _ _ _ p := p.slit c
  self p := (p.kernel c).trans ((E.catalogLab c).test_self _ (p.away rfl))
  slide {i j} ne {F G T} p _ _ ha hb w := by
    have t := E.plays c i j F (by simp [ne])
    rw [ha.unique (t.slit c) ne,hb.unique ((t.add p).slit c) ne]
    exact ((T.act w).gc ..).mpr le_rfl

end Engine

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
