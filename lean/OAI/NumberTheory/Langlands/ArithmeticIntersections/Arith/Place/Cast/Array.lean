module

import Mathlib.Algebra.BigOperators.Ring.Finset
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
public import OAI.NumberTheory.Langlands.BiproConcrete
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ArithTail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.IsPartProj.PartProj
public import OAI.CategoryTheory.Langlands.TensorUnitCoherence

@[expose] public section
noncomputable section

/-!
# Comparing window quotients

First step of grouping, P1 `amb:groups`. Compare two families of lines
in a third, lower family. Assume both comparisons invertible at v.
This allows matching local quotient maps, tested on arbitrary pairs of
lifts into the lines. In particular we get a projection on windows
compatible with slides.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cast

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} {ι : Type} {u v : R.Place}

def UnitAt (v : R.Place) {X Y : R.C} (f : Mor X Y) : Prop :=
  ∀ d, ((v.tail d).map f).IsIso

theorem UnitAt.wl {X Y : R.C} {f : Mor X Y} (h : UnitAt v f) (A : R.C) :
    UnitAt v (A ◁ₐ f) := by
  intro d
  apply Mor.IsIso.of_seq_left _ (tAssoc ..).hom_isIso
  rw [reduce_map, tAssoc_nat₂]
  exact Mor.IsIso.seq (tAssoc ..).hom_isIso ((tLeft A).map_isIso (h d))

theorem UnitAt.bijective {X Y : R.C} {f : Mor X Y} (h : UnitAt v f)
    {Z} (hz : v.IsLocal Z) : Function.Bijective (f ≫ₐ · : Mor Y Z → Mor X Z) := by
  obtain ⟨d, hd⟩ := hz
  have hk := hd.mono (le_max_left d 0)

  constructor
  · intro g g' he
    have eq : v.tailDesc hk g = v.tailDesc hk g' := by
      apply (h d).cancel_left.mp
      apply (v.cutTail_epic _ _).cancel.mp
      rw [← Mor.seq_assoc, ← v.cutTail_nat, ← Mor.seq_assoc (v.cutTail ..),
        ← v.cutTail_nat]
      simpa only [Mor.seq_assoc, cut_tailDesc] using he
    rw [← v.cut_tailDesc hk g, eq, cut_tailDesc]
  · intro g
    refine ⟨v.cutTail d Y ≫ₐ (h d).iso.inv ≫ₐ v.tailDesc hk g, ?_⟩
    show f ≫ₐ _ = g
    rw [← Mor.seq_assoc, v.cutTail_nat, Mor.seq_assoc]
    change v.cutTail d X ≫ₐ (h d).iso.hom ≫ₐ (h d).iso.inv ≫ₐ _ = _
    rw [IsoA.hom_inv_seq, cut_tailDesc]

structure TestSpan (u v : R.Place) (t : ℝ) where
  src : R.Bundle
  a : Mor src.obj (u.line t)
  b : Mor src.obj (v.line t)
  twin : src.map (u.lineBundle t) a = src.map (v.lineBundle t) b
  left : UnitAt v a
  right : UnitAt v b
  first : a.IsIso ∨ b.IsIso

def Crosses (u v : R.Place) : Prop := ∀ t, Nonempty (TestSpan u v t)

variable {t : ℝ}

theorem paired {C : Ac} {X Y Z W T : C} {a : Mor X Y} {b : Mor X Z}
    (l : a.IsIso ∨ b.IsIso) {p : Mor Y T} {q : Mor Z T} (e : a ≫ₐ p = b ≫ₐ q)
    {f : Mor W Y} {g : Mor W Z} (h : ∀ r, f = r ≫ₐ a ↔ g = r ≫ₐ b) :
    f ≫ₐ p = g ≫ₐ q := by
  obtain ⟨r, hr⟩ : ∃ r, f = r ≫ₐ a := by
    rcases l with ⟨i, _, hi⟩|⟨i, _, hi⟩
    · exact ⟨f ≫ₐ i, by rw [Mor.seq_assoc, hi, Mor.seq_aid]⟩
    · exact ⟨g ≫ₐ i, (h _).mpr (by rw [Mor.seq_assoc, hi, Mor.seq_aid])⟩
  rw [(h _).mp hr, hr, Mor.seq_assoc, e, Mor.seq_assoc]

/-- Factoring paired tests when one leg invertible. -/
theorem TestSpan.compat (l : TestSpan u v t)
    {Y} {p : Mor (u.line t) Y} {q : Mor (v.line t) Y} (e : l.a ≫ₐ p = l.b ≫ₐ q)
    (A : R.Bundle) (f : Mor A.obj (u.line t)) (g : Mor A.obj (v.line t))
    (h : A.map (u.lineBundle t) f = A.map (v.lineBundle t) g) :
    f ≫ₐ p = g ≫ₐ q := by
  apply paired l.first e
  intro r
  rw (transparency := .instances) [← (A.map_injective (u.lineBundle t)).eq_iff,
    ← (A.map_injective (v.lineBundle t)).eq_iff, Bundle.map_seq _ l.src, Bundle.map_seq _ l.src,
    l.twin, h]

theorem TestSpan.step_twin {s} (l : TestSpan u v s) (h : s ≤ t) :
    l.src.map (u.lineBundle t) (l.a ≫ₐ u.step s t) =
      l.src.map (v.lineBundle t) (l.b ≫ₐ v.step s t) := by
  rw (transparency := .instances) [Bundle.map_seq _ (u.lineBundle s),
    Bundle.map_seq _ (v.lineBundle s), u.map_step h, v.map_step h, l.twin]
  rfl

namespace Crosses

variable (h : Crosses u v) {a b : ℝ}
include h

theorem exProj (a b) : ∃ p, u.IsSectorProj v a b p := by
  rcases le_total b a with hab|hab
  · have z := v.window_isZero hab
    exact ⟨0, fun _ _ _ _ => (z.eq_to _).trans (z.eq_to _).symm⟩
  have localW := v.isLocal_window a b
  obtain ⟨l⟩ := h b
  obtain ⟨k, e⟩ := (l.left.bijective localW).2 (l.b ≫ₐ v.windowProj a b)
  have w : u.step a b ≫ₐ k = 0 := by
    obtain ⟨m⟩ := h a
    apply (m.left.bijective localW).1
    show m.a ≫ₐ _ = m.a ≫ₐ _
    rw [← Mor.seq_assoc, l.compat e _ _ _ (m.step_twin hab),
      Mor.seq_assoc, (v.windowProj_short hab).exact.seq_eq_zero, Mor.seq_zero, Mor.seq_zero]
  refine ⟨(u.windowProj_short hab).exact.desc (u.windowProj_epic _ _) k w, ?_⟩
  intro A f g hf
  rw [ExactA.seq_desc]
  exact l.compat e _ _ _ hf

theorem sector (a b) : u.IsSectorProj v a b (u.sectorProj v a b) := by
  rw [sectorProj, dite_eq_left (h.exProj a b)]
  exact (h.exProj a b).choose_spec

theorem criterion {p} : u.IsSectorProj v a b p ↔ p = u.sectorProj v a b := by
  refine ⟨fun hp => ?_, by rintro rfl; exact h.sector _ _⟩
  obtain ⟨l⟩ := h b
  apply (u.windowProj_epic _ _).cancel.mp
  apply (l.left.bijective (v.isLocal_window ..)).1
  exact (hp _ _ _ l.twin).trans (h.sector _ _ _ _ _ l.twin).symm

theorem epic (a b) : (u.sectorProj v a b).Epic := by
  let S := (u.sectorProj v a b).range
  have z : S.proj = 0 := by
    obtain ⟨l⟩ := h b
    apply (v.windowProj_epic _ _).cancel.mp
    apply (l.right.bijective ((v.isLocal_window ..).of_epic S.proj_epic)).1
    have zero : u.sectorProj v a b ≫ₐ S.proj = 0 := Mor.seq_range_proj _
    show l.b ≫ₐ _ = l.b ≫ₐ _
    rw [← Mor.seq_assoc, ← h.sector _ _ _ _ _ l.twin,
      Mor.seq_assoc, Mor.seq_assoc, zero]
    simp
  intro x
  show x ∈ S
  rw [← S.ker_proj]
  show S.proj x = 0
  rw [z]
  simp

end Crosses

theorem TestSpan.shift_twin (l : TestSpan u v t) (B : R.Bundle) :
    (B.tensor l.src).map (B.shift u t) (B.obj ◁ₐ l.a) =
      (B.tensor l.src).map (B.shift v t) (B.obj ◁ₐ l.b) := by
  unfold Bundle.shift
  rw (transparency := .instances) [Bundle.map_to_reframe, Bundle.map_to_reframe,
    Bundle.map_tensor, Bundle.map_tensor, l.twin]

namespace Crosses

variable (h : Crosses u v) {a b : ℝ}
include h

theorem out_test (A B : R.Bundle) (f : Mor A.obj (u.shift b B.obj))
    (g : Mor A.obj (v.shift b B.obj))
    (e : A.map (B.shift u b) f = A.map (B.shift v b) g) (a) :
    f ≫ₐ u.proj a b _ ≫ₐ u.partOut v a b _ = g ≫ₐ v.proj a b _ := by
  obtain ⟨l⟩ := h b
  have hi : (B.obj ◁ₐ l.a).IsIso ∨ (B.obj ◁ₐ l.b).IsIso :=
    l.first.imp ((tLeft _).map_isIso) ((tLeft _).map_isIso)
  apply paired hi
  · unfold proj partOut
    rw (transparency := .instances) [← wl_seq, ← wl_seq, ← wl_seq, h.sector _ _ _ _ _ l.twin]
  · intro r
    rw (transparency := .instances) [← (A.map_injective (B.shift u b)).eq_iff,
      ← (A.map_injective (B.shift v b)).eq_iff,
      Bundle.map_seq _ (B.tensor l.src), Bundle.map_seq _ (B.tensor l.src), l.shift_twin, e]

theorem out_ext (B : R.Bundle) {Y} (hy : v.IsLocal Y)
    {k l : Mor (u.reduce a b B.obj) Y}
    (eq : ∀ (A : R.Bundle) (f : Mor A.obj (u.shift b B.obj)) (g : Mor A.obj (v.shift b B.obj)),
      A.map (B.shift u b) f = A.map (B.shift v b) g →
      f ≫ₐ u.proj a b _ ≫ₐ k = f ≫ₐ u.proj a b _ ≫ₐ l) :
    k = l := by
  obtain ⟨m⟩ := h b
  apply (u.proj_epic _ _ _).cancel.mp
  apply ((m.left.wl B.obj).bijective hy).1
  exact eq _ _ _ (m.shift_twin _)

end Crosses

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cast

/-!
# Chinese remainder

A family of epis onto objects local at pairwise coprime places is jointly epic.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cast

open scoped Ac

variable {R : Arith} {ι : Type} {u v : R.Place}

section

variable [Fintype ι] {X : ι → R.C}

/-- As for lengths (`Length.LengthBipro`). -/
theorem deg_prodPi (S : ∀ i, Sb (X i)) :
    R.deg (Sb.prodPi S).obj = ∑ i, R.deg (S i).obj := by
  classical
  let U (s : Finset ι) := Sb.prodPi fun i => if i ∈ s then S i else ⊥
  have aux (s : Finset ι) : R.deg (U s).obj = ∑ i ∈ s, R.deg (S i).obj := by
    induction s using Finset.induction_on with
    | empty => simp [U]
    | @insert i s hi ih =>
      let p := bipro.proj X i
      have h : U (insert i s) ⊓ p.ker = U s := by
        apply Sb.ext
        intro x
        constructor
        · rintro ⟨ha, hb⟩ j
          by_cases hj : j = i
          · subst j
            simp only [ite_eq_right hi]
            exact hb
          · simpa [hj] using ha j
        · intro ha
          have h0 : p x = 0 := by simpa [hi] using ha i
          refine ⟨fun j => ?_, h0⟩
          by_cases hj : j = i
          · subst j
            rw [show bipro.proj X i x = 0 from h0]
            exact Sb.zero_mem _
          · simpa [hj] using ha j
      have hp : p.push (U (insert i s)) = S i := by simp [U,p]
      rw [← sub_add_cancel (R.deg (U (insert i s)).obj) (R.deg (_ ⊓ p.ker).obj), ← R.deg_push p, hp, h, ih, Finset.sum_insert hi]
  simpa [U] using aux Finset.univ

theorem deg_bipro (X : ι → R.C) : R.deg (bipro X) = ∑ i, R.deg (X i) := by
  simpa using deg_prodPi (X := X) (fun _ => ⊤)

end

section

variable {v : ι → R.Place} (cop : Pairwise fun i j => (v i).Coprime (v j))
include cop

theorem crt_aux {Y : ι → R.C} (hy : ∀ i, (v i).IsLocal (Y i))
    (s : Finset ι) {X Z} (p : ∀ i, Mor X (Y i)) (hp : ∀ i ∈ s, (p i).Epic)
    (g : ∀ i, Mor (Y i) Z) (h : ∑ i ∈ s, p i ≫ₐ g i = 0) :
    ∀ i ∈ s, g i = 0 := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨d, hd⟩ := hy i
    have rest : ∀ j ∈ s, g j = 0 := by
      apply ih (p := fun j => (v i).lower (-d) X ≫ₐ p j)
      · intro j hj
        rw [← (v i).lower_nat]
        apply Mor.Epic.seq
          (((v i).shift_exact _).map_epic (hp j (Finset.mem_insert_of_mem hj)))
        apply ((v i).cutTail_exact hd.1 (Y j)).epic_iff.mpr
        exact ((cop (ne_of_mem_of_not_mem hj hi)).reduce (hy j) _ _).eq_to _
      · simp only [Mor.seq_assoc]
        rw [← Mor.seq_sum]
        have e : (v i).lower (-d) X ≫ₐ ∑ j ∈ insert i s, p j ≫ₐ g j = 0 := by rw [h]; simp
        rwa [Finset.sum_insert hi, Mor.seq_add, ← Mor.seq_assoc, ← (v i).lower_nat,
          ((v i).lower_eq_zero hd.1).mpr hd, Mor.seq_zero, Mor.zero_seq, zero_add] at e
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · apply (hp _ hj).cancel.mp
      rw [Mor.seq_zero, ← h, Finset.sum_insert hi,
        Finset.sum_eq_zero (fun k hk => by rw [rest k hk, Mor.seq_zero]), add_zero]
    · exact rest j hj

variable [Fintype ι]

theorem crt {Y : ι → R.C} (hy : ∀ i, (v i).IsLocal (Y i))
    {X} (p : ∀ i, Mor X (Y i)) (hp : ∀ i, (p i).Epic) :
    (bipro.lift p).Epic := by
  let e := bipro.lift p
  let g := e.range.proj
  have z : g = 0 := by
    apply bipro.ext_out
    intro i
    rw [Mor.seq_zero]
    apply crt_aux cop hy Finset.univ p (fun i _ => hp i)
      (fun i => bipro.incl Y i ≫ₐ g) _ i (Finset.mem_univ _)
    have h : (bipro.lift p ≫ₐ aid _) ≫ₐ g = 0 := by
      rw [Mor.seq_aid]
      exact e.seq_range_proj
    rw [← bipro.total, Mor.seq_sum, Mor.sum_seq] at h
    simpa only [Mor.seq_assoc, bipro.lift_proj_seq] using h
  intro x
  show x ∈ e.range
  rw [← e.range.ker_proj]
  show g x = 0
  rw [z]
  simp

theorem crtIso {Y : ι → R.C} (hy : ∀ i, (v i).IsLocal (Y i))
    {X} [IsTorsion X] (p : ∀ i, Mor X (Y i)) (hp : ∀ i, (p i).Epic)
    (hs : ∑ i, R.deg (Y i) = R.deg X) :
    (bipro.lift p).IsIso := by
  let f := bipro.lift p
  have epi : f.Epic := crt cop hy p hp
  refine Mor.Monic.isIso ?_ epi
  have h := R.deg_exact ⟨f.ker.incl_monic, f.exact_ker, epi⟩
  rw [deg_bipro, hs] at h
  have d : R.deg f.ker.obj = 0 := add_right_cancel (h.symm.trans (zero_add _).symm)
  exact f.exact_ker.monic_iff.mpr ((R.deg_eq_zero.mp d).eq_from _)

end

variable [Fintype ι]

/-- Split diagram, to carry a decomposition through additive functors. -/
structure Split (v : ι → R.Place) {X : R.C} {Y : ι → R.C} (p : ∀ i, Mor X (Y i))
    (q : ∀ i, Mor (Y i) X) : Prop where
  cop : Pairwise fun i j => (v i).Coprime (v j)
  loc (i) : (v i).IsLocal (Y i)
  diag (i) : q i ≫ₐ p i = aid _
  total : ∑ i, p i ≫ₐ q i = aid _

variable {v : ι → R.Place} {X : R.C} {Y : ι → R.C}

theorem split_of_iso (cop : Pairwise fun i j => (v i).Coprime (v j))
    (hy : ∀ i, (v i).IsLocal (Y i)) (p : ∀ i, Mor X (Y i)) (h : (bipro.lift p).IsIso) :
    ∃ q, Split v p q := by
  let e := h.iso
  have eproj i : e.hom ≫ₐ bipro.proj Y i = p i := bipro.lift_proj ..
  refine ⟨fun i => bipro.incl Y i ≫ₐ e.inv, cop, hy, fun i => ?_, ?_⟩
  · rw [Mor.seq_assoc, ← eproj, e.inv_hom_seq, bipro.incl_proj]
  · conv_rhs => rw [← e.hom_inv, ← Mor.aid_seq e.inv, ← bipro.total, Mor.sum_seq, Mor.seq_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Mor.seq_assoc, ← Mor.seq_assoc e.hom, eproj]

namespace Split

variable {p : ∀ i, Mor X (Y i)} {q : ∀ i, Mor (Y i) X}
  (h : Split v p q)
include h

theorem iso {Z} (e : IsoA Z X) :
    Split v (fun i => e.hom ≫ₐ p i) (fun i => q i ≫ₐ e.inv) where
  cop := h.cop
  loc := h.loc
  diag i := by rw [Mor.seq_assoc, e.inv_hom_seq, h.diag]
  total := by
    simp only [Mor.seq_assoc, ← Mor.seq_sum]
    simp only [← Mor.seq_assoc (p _), ← Mor.sum_seq]
    rw [h.total, Mor.aid_seq, e.hom_inv]

theorem map (F : AF R.C R.C) (hy : ∀ i, (v i).IsLocal (F (Y i))) :
    Split v (fun i => F.map (p i)) (fun i => F.map (q i)) where
  cop := h.cop
  loc := hy
  diag i := by rw [← F.map_seq, h.diag, F.map_aid]
  total := by simp only [← F.map_seq, ← F.map_sum, h.total, F.map_aid]

theorem epic (i : ι) : (p i).Epic := by
  intro x
  exact ⟨q i x, by rw [← Mor.seq_apply, h.diag, Mor.aid_apply]⟩

theorem monic (i : ι) : (q i).Monic := by
  intro x y e
  have z := congrArg (p i) e
  rwa [← Mor.seq_apply, ← Mor.seq_apply, h.diag, Mor.aid_apply, Mor.aid_apply] at z

theorem range (i : ι) : (p i ≫ₐ q i).range = (q i).range := by
  rw [Mor.range_seq, (h.epic i).range, Mor.push_top]

theorem isPart (i : ι) : (v i).IsPartProj (p i ≫ₐ q i) where
  isLocal := by rw [h.range]; exact (h.loc i).of_epic (q i).factor_epic
  in_proj hz f := by
    symm
    nth_rw 1 [← Mor.seq_aid f]
    rw [← h.total, Mor.seq_sum]
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne => by
      rw [← Mor.seq_assoc, (h.cop ne.symm).eq_zero hz (h.loc j) (f ≫ₐ p j), Mor.zero_seq])
  proj_out hz f := by
    symm
    nth_rw 1 [← Mor.aid_seq f]
    rw [← h.total, Mor.sum_seq]
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne => by
      rw [Mor.seq_assoc, (h.cop ne).eq_zero (h.loc j) hz (q j ≫ₐ f), Mor.seq_zero])

theorem partProj (i : ι) : (v i).partProj X = p i ≫ₐ q i :=
  (h.isPart i).partProj_eq

theorem part (i : ι) : (v i).part X = (q i).range := by
  rw [Place.part, h.partProj, h.range]

theorem jointIso : (bipro.lift p).IsIso := by
  refine Mor.Monic.isIso ?_ (crt h.cop h.loc p h.epic)
  let g := ∑ i, bipro.proj Y i ≫ₐ q i
  have hg : bipro.lift p ≫ₐ g = aid _ := by
    simp [g, Mor.seq_sum, h.total]
  intro x y he
  have z := congrArg g he
  rwa [← Mor.seq_apply, ← Mor.seq_apply, hg, Mor.aid_apply, Mor.aid_apply] at z

theorem sum_proj : ∑ i, (v i).partProj X = aid _ := by
  simp only [h.partProj, h.total]

theorem sum_deg : ∑ i, R.deg ((v i).part X).obj = R.deg X := by
  rw [R.deg_iso h.jointIso.iso, deg_bipro]
  simp only [h.part, R.deg_range_of_monic (h.monic _)]

end Split

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cast

/-!
# Group decomposition

Assume a grouped place comes with crossing data. Comparing windows and
using CRT splits all local objects, compatibly with arrows and tensors.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cast

open scoped Ac

variable {R : Arith} {ι : Type} {u v : R.Place}

structure Aligned (u : R.Place) (v : ι → R.Place) : Prop where
  group : u.Groups v
  cross i : Crosses u (v i)

namespace Aligned

variable [Fintype ι] {v : ι → R.Place} (h : Aligned u v)
include h

theorem windowIso (a b) : (bipro.lift (fun i => u.sectorProj (v i) a b)).IsIso := by
  refine crtIso h.group.coprime (fun _ => isLocal_window ..) _
    (fun i => (h.cross i).epic a b) ?_
  simp only [deg_window, ← Finset.sum_mul, h.group.sum_weight]

theorem windowSplit (a b) :
    Split v (fun i => u.sectorProj (v i) a b) (fun i => u.sectorIn (v i) a b) := by
  let p := fun i => u.sectorProj (v i) a b
  obtain ⟨q, hq⟩ := split_of_iso h.group.coprime (fun _ => isLocal_window ..)
    p (h.windowIso a b)
  have eq : (fun i => u.sectorIn (v i) a b) = q := by
    funext i
    let r := u.sectorIn (v i) a b
    have hr : r ≫ₐ p i = aid _ := by
      have hex : ∃ s, s ≫ₐ p i = aid _ := ⟨_, hq.diag i⟩
      unfold r sectorIn
      rw [dite_eq_left hex]
      exact hex.choose_spec
    show r = _
    rw [← (hq.isPart i).in_proj (hq.loc i) r, ← Mor.seq_assoc, hr, Mor.aid_seq]
  rw [eq]
  exact hq

theorem reduceSplit (a b X) :
    Split v (fun i => u.partOut (v i) a b X) (fun i => u.partIn (v i) a b X) :=
  (h.windowSplit a b).map (tLeft X) (fun i => (v i).isLocal_reduce a b X)

theorem narrowSplit {d X} (hx : u.Killed d X) :
    ∃ (p : ∀ i, Mor X ((v i).tail d X)), ∃ q, Split v p q := by
  have he : (u.cutTail d X).IsIso :=
    ((u.cutTail_exact hx.1 X).monic_iff.mpr ((u.lower_eq_zero hx.1).mpr hx)).isIso
      (u.cutTail_epic _ _)
  exact ⟨_, _, (h.reduceSplit _ _ X).iso he.iso⟩

theorem killed_part {d X} (hx : u.Killed d X) (i : ι) :
    (v i).Killed d ((v i).part X).obj := by
  obtain ⟨p, q, hq⟩ := h.narrowSplit hx
  rw [hq.part]
  exact ((v i).killed_tail hx.1 X).of_epic (q i).factor_epic

theorem part {X} (hx : u.IsLocal X) (i : ι) :
    (v i).IsPartProj ((v i).partProj X) := by
  obtain ⟨d, hd⟩ := hx
  obtain ⟨p, q, hq⟩ := h.narrowSplit hd
  rw [hq.partProj]
  exact hq.isPart i

theorem via_functor {X} (hx : u.IsLocal X) (F : AF R.C R.C)
    (hf : ∀ i A, (v i).IsLocal A → (v i).IsLocal (F A)) (i : ι) :
    (v i).partProj (F X) = F.map ((v i).partProj X) := by
  obtain ⟨d, hd⟩ := hx
  obtain ⟨p, q, hq⟩ := h.narrowSplit hd
  rw [hq.partProj, (hq.map F (fun j => hf _ _ (hq.loc j))).partProj, F.map_seq]

theorem coprime_iff (w : R.Place) : u.Coprime w ↔ ∀ i, (v i).Coprime w := by
  refine ⟨fun c i a b x y =>
    c.reduce ((h.group.under i).isLocal ((v i).isLocal_window a b)) x y, ?_⟩
  intro c
  refine Coprime.symm (fun x y a b => ?_)
  have id := (h.reduceSplit a b (w.window x y)).total.symm
  have z := id.trans (Finset.sum_eq_zero fun i _ => by
    have h0 : IsZeroA ((v i).reduce a b (w.window x y)) := (c i).symm x y a b
    rw [h0.eq_to (u.partOut (v i) a b _), Mor.zero_seq])
  exact z

theorem unique {w : R.Place} (hw : w.Groups v) : u = w := by
  have weight : u.weight = w.weight :=
    h.group.sum_weight.symm.trans hw.sum_weight
  suffices low : ∀ t ≤ 0, w.path t = u.path t by
    have path : u.path = w.path := by
      funext t
      rcases le_total t 0 with ht|ht
      · exact (low t ht).symm
      · have e : w.twist (-t) = u.twist (-t) := Twist.ext (low _ (neg_nonpos.mpr ht))
        rw [twist_neg, twist_neg, neg_inj] at e
        exact congrArg Twist.form e.symm
    cases u; cases w; congr
  intro t ht
  obtain ⟨f, hf⟩ := (path_le_iff _ _).mp (show w.path t ≤ u.path 0 from
    (w.path_mono ht).trans (by rw [w.path_zero, u.path_zero]))
  have eq : f ≫ₐ u.windowProj t 0 = 0 := by
    apply (h.windowIso t 0).cancel_right.mp
    apply bipro.ext_in
    intro i
    have le : w.twist t ≤ (v i).twist t := by
      rw [← neg_le_neg_iff, ← twist_neg, ← twist_neg]
      exact hw.under i (-t) (neg_nonneg.mpr ht)
    obtain ⟨g, hg⟩ := (path_le_iff _ _).mp (show w.path t ≤ (v i).path t from le)
    have e : (w.lineBundle t).map (u.lineBundle 0) f =
        (w.lineBundle t).map ((v i).lineBundle 0) (g ≫ₐ (v i).step t 0) := by
      rw (transparency := .instances) [Bundle.map_seq _ ((v i).lineBundle t), hg,
        (v i).map_step ht, hf, Mor.aid_seq]
      rfl
    rw (transparency := .instances) [Mor.seq_assoc, bipro.lift_proj, Mor.seq_assoc,
      (h.cross i).sector _ _ _ _ _ e, Mor.seq_assoc, ((v i).windowProj_short ht).exact.seq_eq_zero]
    simp
  let k : Mor (w.line t) (u.line t) :=
    (u.windowProj_short ht).exact.lift (u.step_monic ht) f eq
  have e : k ≫ₐ u.step t 0 = f := ExactA.lift_seq ..
  have ek : (w.lineBundle t).map (u.lineBundle t) k = aid _ := by
    rw (transparency := .instances) [← e, Bundle.map_seq _ (u.lineBundle t),
      u.map_step ht, Mor.seq_aid] at hf
    exact hf
  have m : k.Monic := ((w.lineBundle t).monic_map_iff (u.lineBundle t) k).mp
    (by rw [ek]; exact (Mor.IsIso.aid _).monic)
  let i := (R.isIso_of_deg m (by simp) (by simp [weight])).iso
  refine le_antisymm ((path_le_iff _ _).mpr ⟨_, ek⟩)
    ((path_le_iff _ _).mpr ⟨i.inv, ?_⟩)
  exact (w.lineBundle t).map_inv_of_hom (u.lineBundle t)
    (f := i) (g := IsoA.refl _) ek

omit [Fintype ι] in
theorem law : GroupLaw u v where
  unique := by
    have := h.group.finite
    let := Fintype.ofFinite ι
    intro
    exact h.unique
  coprime_iff := by
    have := h.group.finite
    let := Fintype.ofFinite ι
    exact h.coprime_iff
  sum_proj hx := by
    obtain ⟨d, hd⟩ := hx
    obtain ⟨_, _, split⟩ := h.narrowSplit hd
    exact split.sum_proj
  sum_deg hx := by
    obtain ⟨d, hd⟩ := hx
    obtain ⟨_, _, split⟩ := h.narrowSplit hd
    exact split.sum_deg

end Aligned

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cast
