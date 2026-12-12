import OAI.CategoryTheory.BigradedDG.Morita.ThickClosure
import OAI.Geometry.ExoticSphere.AnnularWords.SkeinTriple

/-!
Writhe shifts in half-units encode the two smoothings of a crossing in a distinguished triangle.
-/

/-! ## Arithmetic of half-shifts and crossing triples -/

namespace OAI.Geometry

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open ExoticSphere.AnnularWords

variable {S : Morita.BundledCategory}

namespace ExoticSphere.AnnularWords

lemma writheShift_zero : writheShift 0 = 0 := rfl

lemma writheShift_neg (n) : writheShift (-n) = -writheShift n := rfl

lemma writheShift_add (m n) : writheShift (m+n) = writheShift m + writheShift n :=
  Prod.ext rfl (neg_add m n)

lemma WritheEquivalent.refl (a : WrithedObject S) : WritheEquivalent a a :=
  ⟨0, by simp, ⟨.refl ..⟩⟩

lemma WritheEquivalent.symm {a b : WrithedObject S} (h : WritheEquivalent a b) :
    WritheEquivalent b a :=
  let ⟨n, e, ⟨f⟩⟩ := h
  ⟨-n, by omega, ⟨f.symm⟩⟩

lemma WritheEquivalent.trans {a b c : WrithedObject S} (h : WritheEquivalent a b)
    (g : WritheEquivalent b c) :
    WritheEquivalent a c :=
  let ⟨m, p, ⟨f⟩⟩ := h
  let ⟨n, q, ⟨u⟩⟩ := g
  ⟨n+m, by omega, by rw [writheShift_add]; exact ⟨f.trans u⟩⟩

lemma WritheEquivalent.mk_iff {x y : S} {v w : ℤ} :
    WritheEquivalent ⟨x, v⟩ ⟨y, w⟩ ↔
      ∃ n, v = w+2*n ∧ Nonempty (S.ShiftedIso x y (writheShift n)) :=
  Iff.rfl

lemma WritheEquivalent.isomorphic_iff {x y : S} {v} :
    WritheEquivalent ⟨x, v⟩ ⟨y, v⟩ ↔ S.Isomorphic x y := by
  rw [WritheEquivalent.mk_iff]
  constructor
  · rintro ⟨n, h, ⟨f⟩⟩
    obtain rfl : n = 0 := by omega
    exact ⟨f.iso⟩
  · rintro ⟨f⟩
    exact ⟨0, by omega, ⟨f.change⟩⟩

end ExoticSphere.AnnularWords

namespace Skein.ResolutionCube

abbrev GradedFamily (S : Morita.BundledCategory) := ℤ → Set S

def WritheClosure (D : Set (WrithedObject S)) : GradedFamily S :=
  fun k x => ∃ a ∈ D, WritheEquivalent a ⟨x, -k⟩

namespace WritheClosure

variable {D D' : Set (WrithedObject S)} {k l n : ℤ} {x y : S}

lemma elim (h : WritheClosure D k x) :
    ∃ a ∈ D, ∃ n, a.writhe + k = 2*n ∧ Nonempty (S.ShiftedIso a.obj x (writheShift n)) := by
  obtain ⟨a, p, n, e, f⟩ := h
  change a.writhe = -k + _ at e
  exact ⟨a, p, n, by omega, f⟩

lemma mk {a : WrithedObject S} (p : a ∈ D) (h : a.writhe + k = 2*n)
    (c : S.ShiftedIso a.obj x (writheShift n)) : WritheClosure D k x :=
  ⟨a, p, n, show a.writhe = -k + 2*n by omega, ⟨c⟩⟩

lemma self {a : WrithedObject S} (p : a ∈ D) : WritheClosure D (-a.writhe) a.obj :=
  mk (n := 0) p (by omega) (.refl ..)

lemma transport (h : WritheClosure D k x) (c : WritheEquivalent ⟨x, -k⟩ ⟨y, -l⟩) :
    WritheClosure D l y :=
  let ⟨a, p, d⟩ := h
  ⟨a, p, d.trans c⟩

lemma shift (h : WritheClosure D k x) (c : S.ShiftedIso x y (writheShift n)) {l}
    (e : k + 2*n = l := by omega) :
    WritheClosure D l y :=
  transport h ⟨_, show -k = -l + 2*n by omega, ⟨c⟩⟩

end WritheClosure

/-- Three sets of objects, linked by triangles surjecting to each. -/
structure FormsTriangles (a b c : Set S) : Prop where
  left {x} : a x → ∃ y z, b y ∧ c z ∧ S.FormsTriangle x y z
  middle {y} : b y → ∃ x z, a x ∧ c z ∧ S.FormsTriangle x y z
  right {z} : c z → ∃ x y, a x ∧ b y ∧ S.FormsTriangle x y z

def CrossingTriangle (A B C : GradedFamily S) : Prop :=
  ∀ k, FormsTriangles (A (k+1)) (B k) (C (k-1))

def Resolves (b : Fin 3 → WrithedObject S) : Prop :=
  ∃ (p : ℤ) (y : Fin 3 → S),
    (∀ j, WritheEquivalent (b j) ⟨y j, p-crossingSign j⟩) ∧ S.FormsTriangle (y 0) (y 1) (y 2)

variable {h : Morita.PerfectHulls} {R : EnhancedSewing.PhasedCategories}
  {W : Manifold.Collars.CollaredPiece 2}

open EnhancedSewing

lemma writheClosure_tangle (s : WritheCorrection.WritheResolution h R W)
    (c : PhasedTangle (nil .lifted W)) :
    WritheClosure (s.realizations c.tangle) (-(s.writhe c.tangle))
      ((WritheCorrection.perfectHull h R W).includeObj c) :=
  WritheClosure.self (s.quoted_mem c)

lemma iso_tangle (s : WritheCorrection.WritheResolution h R W)
    (no : WritheCorrection.HasPhaseLift W)
    (c : PhasedTangle (nil .lifted W)) {x}
    (e : WritheClosure (s.realizations c.tangle) (-(s.writhe c.tangle)) x) :
    ∃ d : PhasedTangle (nil .lifted W), d.tangle = c.tangle ∧
      (WritheCorrection.category h R W).Isomorphic ((WritheCorrection.perfectHull h R W).includeObj
          d) x := by
  obtain ⟨b, m, q⟩ := e
  rw [neg_neg] at q
  obtain ⟨d, hc, p⟩ := s.unique_up_to_writhe no c b m
  rw [WritheCorrection.quoted, hc] at p
  exact ⟨_, hc, WritheEquivalent.isomorphic_iff.mp (p.symm.trans q)⟩

theorem CrossingTriangle.complete {D : Fin 3 → Set (WrithedObject S)}
    (g : CrossingTriangle (WritheClosure (D 0)) (WritheClosure (D 1)) (WritheClosure (D 2)))
    (i : Fin 3) (a : WrithedObject S) (ha : a ∈ D i) :
    ∃ b, (∀ j, b j ∈ D j) ∧ b i = a ∧ Resolves b := by
  let k := -a.writhe - crossingSign i
  have hx : WritheClosure (D i) (k + crossingSign i) a.obj := by
    rw [show k + crossingSign i = -a.writhe by dsimp [k]; omega]
    exact WritheClosure.self ha
  have loop : ∃ y : Fin 3 → S, y i = a.obj ∧
      (∀ j, WritheClosure (D j) (k + crossingSign j) (y j)) ∧ S.FormsTriangle (y 0) (y 1) (y 2) := by
    have t :
        FormsTriangles (WritheClosure (D 0) (k+crossingSign 0)) (WritheClosure (D 1)
            (k+crossingSign 1)) (WritheClosure (D 2) (k+crossingSign 2)) := by
      rw [show k+crossingSign 1 = k by exact add_zero k]
      exact g k
    fin_cases i
    · obtain ⟨y, z, r, s, t⟩ := t.left hx
      refine ⟨![a.obj, y, z], rfl, ?_, t⟩
      intro j; fin_cases j
      · exact hx
      · exact r
      · exact s
    · obtain ⟨y, z, r, s, t⟩ := t.middle hx
      refine ⟨![y, a.obj, z], rfl, ?_, t⟩
      intro j; fin_cases j
      · exact r
      · exact hx
      · exact s
    · obtain ⟨y, z, r, s, t⟩ := t.right hx
      refine ⟨![y, z, a.obj], rfl, ?_, t⟩
      intro j; fin_cases j
      · exact r
      · exact s
      · exact hx
  obtain ⟨y, eq, r, t⟩ := loop
  have all (j) : ∃ b ∈ D j, (i = j → b = a) ∧ WritheEquivalent b ⟨y j, -k - crossingSign j⟩ := by
    by_cases h : i = j
    · subst j
      refine ⟨_, ha, fun _ => rfl, ?_⟩
      rw [eq, show -k - crossingSign i = a.writhe by dsimp [k]; omega]
      exact WritheEquivalent.refl _
    · rw [show -k - crossingSign j = -(k+crossingSign j) by omega]
      obtain ⟨b, p, q⟩ := r j
      exact ⟨_, p, (fun e => (h e).elim), q⟩
  choose b m e c using all
  exact ⟨_, m, e _ rfl, -k, y, c, t⟩

lemma Resolves.body {b : Fin 3 → WrithedObject (WritheCorrection.category h R W)}
    (t : Resolves b) : WritheCorrection.Resolves h R b := by
  obtain ⟨p, y, g, t⟩ := t
  choose n f g using g
  change ∀ j, (b j).writhe = p - crossingSign j + 2 * n j at f
  refine ⟨fun j => n j - n 1, fun j => ?_, ?_⟩
  · have := f j
    have e := f 1
    have r : crossingSign 1 = 0 := rfl
    change _ = _ + 2*(n j - n 1)
    omega
  · have u (j : Fin 3) : Nonempty ((WritheCorrection.category h R W).ShiftedIso (y j)
        ((WritheCorrection.perfectHull h R W).shift (writheShift (n j - n 1)) (b j).obj) (writheShift (-n 1))) := by
      have e : writheShift (-n 1) = writheShift (n j - n 1) + - writheShift (n j) := by
        rw [← writheShift_neg, ← writheShift_add, show n j - n 1 + -n j = -n 1 by omega]
      rw [e]
      exact ⟨(g j).some.symm.trans ((WritheCorrection.perfectHull h R W).perfect.shift.some.iso _
            _)⟩
    exact t.shift (u 0).some (u 1).some (u 2).some

theorem CrossingTriangle.complete_body {D : Fin 3 →
      Set (WrithedObject (WritheCorrection.category h R W))}
    (g : CrossingTriangle (WritheClosure (D 0)) (WritheClosure (D 1)) (WritheClosure (D 2)))
    (i : Fin 3) (a : WrithedObject (WritheCorrection.category h R W)) (ha : a ∈ D i) :
    ∃ b, (∀ j, b j ∈ D j) ∧ b i = a ∧ WritheCorrection.Resolves h R b := by
  obtain ⟨b, m, e, t⟩ := g.complete (D := D) i _ ha
  exact ⟨_, m, e, t.body⟩

end Skein.ResolutionCube

end

end OAI.Geometry
