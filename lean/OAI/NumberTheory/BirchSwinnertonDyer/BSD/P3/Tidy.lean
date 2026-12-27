module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.GoodOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Lens

/-!
# Efficient unary calculus

For a wire family indexed by `I`, require wire inclusions and critical slot
reads to be tame families, whenever source and target have (positive part of)
width of scaled moderate growth. For shifted arrows, similarly for the cost of
the shift and its action on wires.

This is a **strict** condition, tested on raw matrices. It implies corresponding
statements in the virtual category.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3

open P2 Rect SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ]
variable {I J : Type}

/-- Width bounded above by a (scaled) moderate quantity. -/
def WidthOK (b : Budget I) (p : I → P) : Prop :=
  ScaledModerate b.v b.T (fun i => (mass (p i))⁺)

namespace WidthOK

variable {b : Budget I} {p q : I → P}

lemma const (b : Budget I) (x : P) : WidthOK b (fun _ => x) := ScaledModerate.const _ _ _

lemma zero (b : Budget I) : WidthOK b (fun _ => (0 : P)) := const _ _

lemma mono (h : WidthOK b p) {c} (le : b.Le c) : WidthOK c p :=
  ScaledModerate.mono h le.rel le.scaleRatio

lemma pull (h : WidthOK b p) (r : J → I) : WidthOK (b.comp r) (fun j => p (r j)) :=
  ScaledModerate.comp h r

lemma reindex (h : WidthOK b p) (r : J → I) {c} (le : (b.comp r).Le c) :
    WidthOK c (fun j => p (r j)) := (h.pull r).mono le

lemma sm (h : WidthOK b p) : ScaledModerate b.v b.T (fun i => (mass (p i))⁺) := h

lemma of_bound {u} (h : ScaledModerate b.v b.T u) (le : ∀ i, mass (p i) ≤ u i) :
    WidthOK b p :=
  h.of_le fun i => by
    rw [abs_of_nonneg (posPart_nonneg _)]
    exact sup_le ((le i).trans (le_abs_self _)) (abs_nonneg _)

lemma of_sm (h : ScaledModerate b.v b.T (fun i => mass (p i))) : WidthOK b p :=
  of_bound h fun _ => le_rfl

lemma of_mass_le (h : WidthOK b p) (le : ∀ i, mass (q i) ≤ mass (p i)) : WidthOK b q :=
  of_bound h fun i => (le i).trans (le_posPart _)

lemma of_le (h : WidthOK b p) (le : ∀ i, q i ≤ p i) : WidthOK b q :=
  h.of_mass_le fun i => mass.monotone' (le i)

lemma add (h : WidthOK b p) (g : WidthOK b q) : WidthOK b (fun i => p i + q i) := by
  apply of_bound (h.sm.add g.sm)
  intro i
  rw [map_add]
  exact add_le_add (le_posPart _) (le_posPart _)

end WidthOK

variable {R : Type*} [Ring R]
variable {S : I → Subring R}
variable {U V W : ∀ i, P ⥤ RawOver (S i)}
variable {d e p q : I → P}

/-- Uniformly tame binary wires. Inclusions and reads have strict control
whenever source and target fit the budget by width. -/
structure Tidy (L : Plot R) (b : Budget I) (W : ∀ i, P ⥤ RawOver (S i)) : Prop where
  binary (i) : Binary 0 (W i)
  go' : ∀ {J : Type} (r : J → I) {c}, (b.comp r).Le c →
    ∀ {p q : J → P}, WidthOK c q → ∀ h : ∀ j, p j ≤ q j,
      L.GoodOver c (fun j => (W (r j)).go (h j))
  read' : ∀ {J : Type} (r : J → I) {c}, (b.comp r).Le c →
    ∀ {p : J → P} {A : J → Lens P}, WidthOK c p → WidthOK c (fun j => (A j).top) →
      (∀ j, (A j).Fits (p j)) → L.GoodOver c (fun j => (A j).read (W (r j)) (p j))

namespace Tidy

variable {L : Plot R} {b : Budget I} (hW : Tidy L b W)
include hW

lemma reindex (r : J → I) {c} (le : (b.comp r).Le c) :
    Tidy L c (fun j => W (r j)) where
  binary j := hW.binary (r j)
  go' _ _ h := hW.go' _ (le.then h)
  read' _ _ h := hW.read' _ (le.then h)

lemma pull (r : J → I) : Tidy L (b.comp r) (fun j => W (r j)) := hW.reindex r .rfl

lemma go (hq : WidthOK b q) (h : ∀ i, p i ≤ q i) :
    L.GoodOver b (fun i => (W i).go (h i)) :=
  hW.go' (fun i => i) .rfl hq h

lemma id (hp : WidthOK b p) :
    L.GoodOver b (fun i => 𝟙 ((W i).obj (p i))) :=
  (hW.go hp (fun _ => le_rfl)).congr (fun i => by simp)

lemma fits (hp : WidthOK b p) :
    b.Fits (fun i => ((W i).obj (p i)).raw.shape) := (hW.id hp).src

lemma read {A : I → Lens P} (hp : WidthOK b p) (ha : WidthOK b (fun i => (A i).top))
    (h : ∀ i, (A i).Fits (p i)) :
    L.GoodOver b (fun i => (A i).read (W i) (p i)) :=
  hW.read' (fun i => i) .rfl hp ha h

end Tidy

variable [IsOrderedAddMonoid P]

/-- A shifted arrow family is tame if the shift has admissible width (upper bound)
and all actions between wires of admissible widths have good matrices.
Quantifying over reindexings ensures heredity. -/
structure TidySat (L : Plot R) (b : Budget I) (f : ∀ i, Sat (V i) (W i) (d i)) : Prop where
  width : WidthOK b d
  app' : ∀ {J : Type} (r : J → I) {c}, (b.comp r).Le c →
    ∀ {p q : J → P}, WidthOK c p → WidthOK c q → ∀ h : ∀ j, p j + d (r j) ≤ q j,
      L.GoodOver c (fun j => (f (r j)).app _ _ (h j))

namespace TidySat

variable {L : Plot R} {b : Budget I}
variable {f g : ∀ i, Sat (V i) (W i) (d i)}

lemma reindex (hf : TidySat L b f) (r : J → I) {c} (le : (b.comp r).Le c) :
    TidySat L c (fun j => f (r j)) where
  width := hf.width.reindex r le
  app' _ _ h := hf.app' _ (le.then h)

lemma pull (hf : TidySat L b f) (r : J → I) :
    TidySat L (b.comp r) (fun j => f (r j)) :=
  hf.reindex r .rfl

lemma app (hf : TidySat L b f)
    (hp : WidthOK b p) (hq : WidthOK b q) (h : ∀ i, p i + d i ≤ q i) :
    L.GoodOver b (fun i => (f i).app _ _ (h i)) :=
  hf.app' (fun i => i) .rfl hp hq h

lemma app_self (hf : TidySat L b f) (hp : WidthOK b p) :
    L.GoodOver b (fun i => (f i).app (p i) _ le_rfl) :=
  hf.app hp (hp.add hf.width) (fun _ => le_rfl)

lemma id (hW : Tidy L b W) :
    TidySat L b (fun i => Sat.id (W i)) := by
  refine ⟨.zero _, ?_⟩
  intro J r c le p q hp hq h
  exact hW.go' r le hq (p := p) (fun j => by simpa using h j)

lemma zero (hV : Tidy L b V) (hW : Tidy L b W) (hd : WidthOK b d) :
    TidySat L b (fun i => (0 : Sat (V i) (W i) (d i))) := by
  refine ⟨hd, ?_⟩
  intro J r c le p q hp hq h
  exact Plot.GoodOver.zero ((hV.reindex r le).fits hp) ((hW.reindex r le).fits hq)

lemma add (hf : TidySat L b f) (hg : TidySat L b g) :
    TidySat L b (fun i => f i + g i) := by
  refine ⟨hf.width, ?_⟩
  intro J r c le p q hp hq h
  exact (hf.app' r le hp hq h).add (hg.app' r le hp hq h)

lemma neg (hf : TidySat L b f) :
    TidySat L b (fun i => -f i) := by
  refine ⟨hf.width, ?_⟩
  intro J r c le p q hp hq h
  exact (hf.app' r le hp hq h).neg

lemma sub (hf : TidySat L b f) (hg : TidySat L b g) :
    TidySat L b (fun i => f i - g i) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma relax (hf : TidySat L b f) (he : WidthOK b e) (le : ∀ i, d i ≤ e i) :
    TidySat L b (fun i => (f i).relax (le i)) := by
  refine ⟨he, ?_⟩
  intro J r c le' p q hp hq h
  exact hf.app' r le' hp hq (fun j => (add_le_add_right (le _) _).trans (h j))

lemma comp {g : ∀ i, Sat (W i) (U i) (e i)}
    (hf : TidySat L b f) (hg : TidySat L b g) :
    TidySat L b (fun i => (f i).comp (g i)) := by
  refine ⟨hf.width.add hg.width, ?_⟩
  intro J r c le p q hp hq h
  exact ((hf.reindex r le).app_self hp).comp
    (hg.app' r le (hp.add (hf.width.reindex r le)) hq (by simpa [add_assoc]))

lemma sum (hV : Tidy L b V) (hW : Tidy L b W) (hd : WidthOK b d)
    {n : I → Shape} (hn : b.Fits n) (F : ∀ i, n i → Sat (V i) (W i) (d i))
    (hF : TidySat L (b.comp Sigma.fst) (fun ij : (Σ i, n i) => F ij.1 ij.2)) :
    TidySat L b (fun i => ∑ j, F i j) := by
  refine ⟨hd, ?_⟩
  intro J r c le p q hp hq h
  refine (Plot.GoodOver.sum (hn.reindex r le) (fun j k => (F _ k).app _ _ (h j))
    ((hV.reindex r le).fits hp) ((hW.reindex r le).fits hq) ?_).congr (by simp)
  exact hF.app' (fun jk : (Σ j, n (r j)) => ⟨r jk.1, jk.2⟩) (le.comp Sigma.fst)
    (hp.pull _) (hq.pull _) (fun jk => h jk.1)

end TidySat

namespace Tidy

variable {L : Plot R} {b : Budget I} (hW : Tidy L b W)
include hW

omit [IsOrderedAddMonoid P] in
/-- Test goodness only on targets of positive mass. -/
lemma test_target {X : ∀ i, RawOver (S i)} (hx : b.Fits (fun i => (X i).raw.shape))
    (hp : WidthOK b p) (f : ∀ i, X i ⟶ (W i).obj (p i))
    (h : ∀ {J : Type} (r : J → I), (∀ j, 0 < mass (p (r j))) →
      L.GoodOver (b.comp r) (fun j => f (r j))) :
    L.GoodOver b f := by
  apply Plot.GoodOver.cases (fun i => 0 < mass (p i))
  · exact h _ (fun j => j.property)
  · refine ((Plot.GoodOver.zero hx (hW.fits hp) (L := L)).pull _).congr ?_
    rintro ⟨i, hi⟩
    exact ((hW.binary i).zero _ (by simpa using hi)).eq_of_tgt _ _

/-- Detect goodness through inclusions. -/
lemma cancel_go [Flexible P] (hq : WidthOK b q) (le : ∀ i, p i ≤ q i)
    {X : ∀ i, RawOver (S i)} {f : ∀ i, X i ⟶ (W i).obj (p i)}
    (hf : L.GoodOver b (fun i => f i ≫ (W i).go (le i))) :
    L.GoodOver b f := by
  have hp := hq.of_le le
  refine hW.test_target hf.src hp f ?_
  intro J r pos
  choose d hd hm hfresh using fun j =>
    Flexible.fresh (q (r j) - p (r j)) (sub_nonneg.mpr (le _)) _ (pos j).le
  let A (j : J) : Lens P := ⟨p (r j), d j, hd j, (hm j).symm⟩
  have fit (j) : (A j).Fits (q (r j)) := by
    rw [Lens.Fits, posPart_eq_self.mpr (sub_nonneg.mpr (show (A j).top ≤ _ from le _))]
    exact hfresh j
  refine ((hf.pull r).comp ((hW.pull r).read (A := A) (hq.pull r) (hp.pull r) fit)).congr ?_
  intro j
  rw [Category.assoc, Lens.go_read (hW.binary _) (fit j)]
  exact (congrArg _ (Lens.read_top (hW.binary _) (A j))).trans (Category.comp_id _)

end Tidy

namespace TidySat

variable {L : Plot R} {b : Budget I} {f : ∀ i, Sat (V i) (W i) (d i)}

lemma test (hW : Tidy L b W) (hd : WidthOK b d)
    (h : ∀ {J : Type} (r : J → I) {c}, (b.comp r).Le c →
      ∀ {p : J → P}, WidthOK c p →
      L.GoodOver c (fun j => (f (r j)).app (p j) _ le_rfl)) :
    TidySat L b f := by
  refine ⟨hd, ?_⟩
  intro J r c le p q hp hq g
  exact ((h r le hp).comp (hW.go' r le hq g)).congr
    (fun j => (f _).post le_rfl (homOfLE (g j)))

lemma of_relax [Flexible P] (hW : Tidy L b W) (le : ∀ i, d i ≤ e i)
    (hf : TidySat L b (fun i => (f i).relax (le i))) :
    TidySat L b f := by
  refine test hW (hf.width.of_le le) ?_
  intro J r c hb p hp
  refine (hW.reindex r hb).cancel_go (hp.add (hf.width.reindex r hb))
    (fun j => add_le_add_right (le _) _) ?_
  refine ((hf.reindex r hb).app_self hp).congr (fun j => ?_)
  exact ((f _).post le_rfl (homOfLE (add_le_add_right (le _) _))).symm

end TidySat

end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
