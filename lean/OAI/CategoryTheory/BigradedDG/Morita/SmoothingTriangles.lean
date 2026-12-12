import OAI.CategoryTheory.BigradedDG.Morita.PerfectTriangles

/-!
A crossing and its two smoothings determine shifted triangles. Degree restrictions detect the maps
and identify the corresponding objects.
-/

/-! ## The ordinary six arrows at a crossing -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

variable {S T : BundledCategory}

namespace Crossing

def smoothingShift : Degree := (1, -1)

def saddleDegree : Degree := (0, 1)

structure LeadingHom {x y : S} (d : Degree) (a : S.cohomology x y) : Prop where
  gr : Homogeneous d a
  ne : a ≠ 0
  spans : ∀ {b}, Homogeneous d b → ∃ c : ℂ, b = c • a
  bound : ∀ {g} {b : S.cohomology x y}, Homogeneous g b → b ≠ 0 → g.1 = d.1 ∧ d.2 ≤ g.2

abbrev SimpleDegreeZeroEnd (x : S) := LeadingHom 0 (S.underlying.one x)

def NegativeTriangle {A I J : S} (k : S.cohomology J A) (a : S.cohomology A I)
    (s : S.cohomology I J) :
    Prop :=
  ∃ (jm : S) (p : S.ShiftedIso J jm smoothingShift), S.PerfectTriangle (k ⋄ p.inv) a (p.val ⋄ s)

def PositiveTriangle {I B J : S} (i : S.cohomology I B) (j : S.cohomology B J)
    (t : S.cohomology J I) :
    Prop :=
  ∃ (jp : S) (q : S.ShiftedIso J jp (-smoothingShift)), S.PerfectTriangle i (q.val ⋄ j) (t ⋄ q.inv)

end Crossing

open Crossing in

/-- Ordinary crossing data. -/
structure Crossing (S : BundledCategory) (A B I J : S) where
  k : S.cohomology J A
  a : S.cohomology A I
  s : S.cohomology I J
  i : S.cohomology I B
  j : S.cohomology B J
  t : S.cohomology J I
  minus : NegativeTriangle k a s
  plus : PositiveTriangle i j t
  pureA : SimpleDegreeZeroEnd A
  pureB : SimpleDegreeZeroEnd B
  pureI : SimpleDegreeZeroEnd I
  pureJ : SimpleDegreeZeroEnd J
  leadingHom_s : LeadingHom saddleDegree s
  leadingHom_t : LeadingHom saddleDegree t
  st_ne : s ⋄ t ≠ 0
  ts_ne : t ⋄ s ≠ 0

namespace ShiftedIso
variable {x y z : S} {d e : Degree}

lemma crossing_after (p : S.ShiftedIso y z d) (f : S.cohomology x y) :
    p.inv ⋄ p.val ⋄ f = f := by rw [← cohomComp_assoc, p.cancel.2, id_cohomComp]

lemma crossing_after' (p : S.ShiftedIso y z d) (f : S.cohomology x z) :
    p.val ⋄ p.inv ⋄ f = f := by rw [← cohomComp_assoc, p.cancel.1, id_cohomComp]

lemma crossing_before (p : S.ShiftedIso x y d) (f : S.cohomology x z) :
    (f ⋄ p.inv) ⋄ p.val = f := by rw [cohomComp_assoc, p.cancel.2, cohomComp_id]

lemma crossing_before' (p : S.ShiftedIso x y d) (f : S.cohomology y z) :
    (f ⋄ p.val) ⋄ p.inv = f := by rw [cohomComp_assoc, p.cancel.1, cohomComp_id]

lemma crossing_left_ne (p : S.ShiftedIso y z d) {f : S.cohomology x y} (n : f ≠ 0) :
    p.val ⋄ f ≠ 0 := by
  intro h
  apply n
  rw [← p.crossing_after f, h, map_zero]

lemma crossing_right_ne (p : S.ShiftedIso x y d) {f : S.cohomology y z} (n : f ≠ 0) :
    f ⋄ p.val ≠ 0 := by
  intro h
  apply n
  rw [← p.crossing_before' f, h, map_zero]
  rfl

end ShiftedIso

namespace Crossing
variable {x y z : S} {d e : Degree}

lemma LeadingHom.left {a : S.cohomology x y} (h : LeadingHom d a) (p : S.ShiftedIso y z e) :
    LeadingHom (e+d) (p.val ⋄ a) where
  gr := p.gr.mul h.gr
  ne := p.crossing_left_ne h.ne
  spans := by
    intro b g
    obtain ⟨c, k⟩ := h.spans (neg_add_cancel_left e d ▸ p.grInv.mul g)
    refine ⟨c, ?_⟩
    rw [← p.crossing_after' b, k, map_smul]
  bound := by
    intro g b l n
    obtain ⟨h, k⟩ := h.bound (p.grInv.mul l) (p.symm.crossing_left_ne n)
    simp only [Prod.fst_add, Prod.fst_neg, Prod.snd_add, Prod.snd_neg] at h k ⊢
    omega

lemma LeadingHom.right {a : S.cohomology y z} (h : LeadingHom d a) (p : S.ShiftedIso x y e) :
    LeadingHom (d+e) (a ⋄ p.val) where
  gr := h.gr.mul p.gr
  ne := p.crossing_right_ne h.ne
  spans := by
    intro b g
    obtain ⟨c, k⟩ := h.spans (add_neg_cancel_right d e ▸ g.mul p.grInv)
    refine ⟨c, ?_⟩
    rw [← p.crossing_before b, k, map_smul]
    rfl
  bound := by
    intro g b l n
    obtain ⟨h, k⟩ := h.bound (l.mul p.grInv) (p.symm.crossing_right_ne n)
    simp only [Prod.fst_add, Prod.fst_neg, Prod.snd_add, Prod.snd_neg] at h k ⊢
    omega

lemma SimpleDegreeZeroEnd.shiftedIso (h : SimpleDegreeZeroEnd x) (p : S.ShiftedIso x y d) :
    SimpleDegreeZeroEnd y := by
  have g := (h.left p).right p.symm
  change LeadingHom (d+0+ -d) ((p.val ⋄ S.underlying.one x) ⋄ p.inv) at g
  rwa [cohomComp_id, p.cancel.1, add_zero, add_neg_cancel] at g

lemma SimpleDegreeZeroEnd.iso (h : SimpleDegreeZeroEnd x) (p : S.Iso x y) : SimpleDegreeZeroEnd y :=
  h.shiftedIso p.change

lemma LeadingHom.map_iff {F : S ⥤ₕ T} {a : S.cohomology x y}
    (ff : Function.Bijective (F.underlying.mapCohomology (i := x) (i' := y))) :
    LeadingHom d (F.underlying.mapCohomology a) ↔ LeadingHom d a := by
  let f := F.underlying.mapCohomology (i := x) (i' := y)
  have ne {b} : f b ≠ 0 ↔ b ≠ 0 :=
    not_congr <| by simpa only [map_zero] using (show f b = f 0 ↔ _ from ff.1.eq_iff)
  refine ⟨fun h => ⟨f.reflects_degree ff.1 h.gr, ne.mp h.ne, ?_,
            fun q n => h.bound (f.map_degree q) (ne.mpr n)⟩,
          fun h => ⟨f.map_degree h.gr, ne.mpr h.ne, ?_, ?_⟩⟩
  · intro b g
    obtain ⟨c, k⟩ := h.spans (f.map_degree g)
    exact ⟨c, ff.1 (k.trans (map_smul f _ _).symm)⟩
  · intro b
    obtain ⟨b, rfl⟩ := ff.2 b
    intro g
    obtain ⟨c, rfl⟩ := h.spans (f.reflects_degree ff.1 g)
    exact ⟨c, map_smul f _ _⟩
  · intro _ b
    obtain ⟨b, rfl⟩ := ff.2 b
    exact fun g n => h.bound (f.reflects_degree ff.1 g) (ne.mp n)

lemma SimpleDegreeZeroEnd.map_iff (F : S ⥤ₕ T)
    (ff : Function.Bijective (F.underlying.mapCohomology (i := x) (i' := x))) :
    SimpleDegreeZeroEnd (F.obj x) ↔ SimpleDegreeZeroEnd x := by
  simpa only [SimpleDegreeZeroEnd, F.underlying.mapCohomology_one] using LeadingHom.map_iff (F := F)
    (a := S.underlying.one x) (d := 0) ff

variable {A B I J : S} (u : S.Crossing A B I J)

lemma gr_k : Homogeneous smoothingShift u.k := by
  obtain ⟨_, p, h⟩ := u.minus
  have g := h.gr₁.mul p.gr
  rwa [zero_add, p.crossing_before] at g

lemma gr_a : Homogeneous 0 u.a := by
  obtain ⟨_, _, h⟩ := u.minus
  exact h.gr₂

lemma gr_s : Homogeneous saddleDegree u.s := u.leadingHom_s.gr

lemma gr_i : Homogeneous 0 u.i := by
  obtain ⟨_, _, h⟩ := u.plus
  exact h.gr₁

lemma gr_j : Homogeneous smoothingShift u.j := by
  obtain ⟨_, q, h⟩ := u.plus
  have g := q.grInv.mul h.gr₂
  rwa [add_zero, neg_neg, q.crossing_after] at g

lemma gr_t : Homogeneous saddleDegree u.t := u.leadingHom_t.gr

lemma ak : u.a ⋄ u.k = 0 := by
  obtain ⟨_, p, h⟩ := u.minus
  rw [← p.crossing_before u.k, ← cohomComp_assoc, h.gf, map_zero]
  rfl

lemma sa : u.s ⋄ u.a = 0 := by
  obtain ⟨_, p, h⟩ := u.minus
  rw [← p.crossing_after u.s, cohomComp_assoc, h.hg, map_zero]

lemma ji : u.j ⋄ u.i = 0 := by
  obtain ⟨_, q, h⟩ := u.plus
  rw [← q.crossing_after u.j, cohomComp_assoc, h.gf, map_zero]

lemma tj : u.t ⋄ u.j = 0 := by
  obtain ⟨_, q, h⟩ := u.plus
  have g := h.hg
  rwa [cohomComp_assoc, q.crossing_after] at g

lemma it : u.i ⋄ u.t = 0 := by
  obtain ⟨_, q, h⟩ := u.plus
  rw [← q.crossing_before u.t, ← cohomComp_assoc, h.fh, map_zero]
  rfl

def negativeToPositive : S.cohomology A B := u.i ⋄ u.a

def positiveToNegative : S.cohomology B A := u.k ⋄ u.j

lemma degree_negativeToPositive : Homogeneous 0 u.negativeToPositive :=
  add_zero (0 : Degree) ▸ u.gr_i.mul u.gr_a

variable {A' B' I' J' : S}

private def compareShifts {x y z : S} {d}
    (p : S.ShiftedIso x y d) (p' : S.ShiftedIso x z d) : S.Iso y z :=
  { val := p'.val ⋄ p.inv
    inv := p.val ⋄ p'.inv
    degree := by simpa using p'.gr.mul p.grInv
    inv_degree := by simpa using p.gr.mul p'.grInv
    inverse_laws := ⟨by rw [cohomComp_assoc, p.crossing_after,p'.cancel.1],
               by rw [cohomComp_assoc,p'.crossing_after,p.cancel.1]⟩ }

lemma NegativeTriangle.perfectTriangle {k : S.cohomology J A} {a : S.cohomology A I}
    {s : S.cohomology I J}
    (h : NegativeTriangle k a s) {m : S} (p : S.ShiftedIso J m smoothingShift) :
    S.PerfectTriangle (k ⋄ p.inv) a (p.val ⋄ s) := by
  obtain ⟨_, p', h'⟩ := h
  have t := h'.conjugate (compareShifts p' p) (CohomologyIso.refl _ A) (CohomologyIso.refl _ I)
  change S.PerfectTriangle (S.underlying.one A ⋄ (k ⋄ p'.inv) ⋄ p'.val ⋄ p.inv)
    (S.underlying.one I ⋄ a ⋄ S.underlying.one A)
    ((p.val ⋄ p'.inv) ⋄ (p'.val ⋄ s) ⋄ S.underlying.one I) at t
  rwa [id_cohomComp, cohomComp_assoc k, p'.crossing_after,
    cohomComp_id, id_cohomComp, cohomComp_id, cohomComp_assoc, p'.crossing_after] at t

lemma PositiveTriangle.perfectTriangle {i : S.cohomology I B} {j : S.cohomology B J}
    {t : S.cohomology J I}
    (h : PositiveTriangle i j t) {m : S} (q : S.ShiftedIso J m (-smoothingShift)) :
    S.PerfectTriangle i (q.val ⋄ j) (t ⋄ q.inv) := by
  obtain ⟨_, q', h'⟩ := h
  have e := h'.conjugate (CohomologyIso.refl _ I) (CohomologyIso.refl _ B) (compareShifts q' q)
  change S.PerfectTriangle (S.underlying.one B ⋄ i ⋄ S.underlying.one I)
    ((q.val ⋄ q'.inv) ⋄ (q'.val ⋄ j) ⋄ S.underlying.one B)
    (S.underlying.one I ⋄ (t ⋄ q'.inv) ⋄ q'.val ⋄ q.inv) at e
  rwa [id_cohomComp, cohomComp_id, cohomComp_id, cohomComp_assoc, q'.crossing_after,
    id_cohomComp, cohomComp_assoc, q'.crossing_after] at e

private def transferShift {x y z : S} {d}
    (p : S.ShiftedIso x y d) (w : S.Iso x z) : S.ShiftedIso z y d where
  val := p.val ⋄ w.inv
  inv := w.val ⋄ p.inv
  gr := by simpa using p.gr.mul w.inv_degree
  grInv := by simpa using w.degree.mul p.grInv
  cancel := ⟨by rw [cohomComp_assoc,← cohomComp_assoc w.inv,w.inverse_laws.2,id_cohomComp,p.cancel.1],
             by rw [cohomComp_assoc,p.crossing_after,w.inverse_laws.1]⟩

lemma NegativeTriangle.iso {k : S.cohomology J A} {a : S.cohomology A I} {s : S.cohomology I J}
    (h : NegativeTriangle k a s) (w : S.Iso A A') (r : S.Iso I I') (u : S.Iso J J') :
    NegativeTriangle (w.val ⋄ k ⋄ u.inv) (r.val ⋄ a ⋄ w.inv) (u.val ⋄ s ⋄ r.inv) := by
  obtain ⟨m, p, h⟩ := h
  refine ⟨m, transferShift p u, ?_⟩
  change S.PerfectTriangle ((w.val ⋄ k ⋄ u.inv) ⋄ u.val ⋄ p.inv) _
    ((p.val ⋄ u.inv) ⋄ u.val ⋄ s ⋄ r.inv)
  rw [cohomComp_assoc, cohomComp_assoc k, ← cohomComp_assoc u.inv, u.inverse_laws.2, id_cohomComp,
    cohomComp_assoc p.val, ← cohomComp_assoc u.inv, u.inverse_laws.2, id_cohomComp]
  have t := h.conjugate (CohomologyIso.refl _ _) w r
  change S.PerfectTriangle (w.val ⋄ (k ⋄ p.inv) ⋄ S.underlying.one _) _
    (S.underlying.one _ ⋄ (p.val ⋄ s) ⋄ r.inv) at t
  rwa [cohomComp_id, id_cohomComp, cohomComp_assoc] at t

lemma PositiveTriangle.iso {i : S.cohomology I B} {j : S.cohomology B J} {t : S.cohomology J I}
    (h : PositiveTriangle i j t) (w : S.Iso B B') (r : S.Iso I I') (u : S.Iso J J') :
    PositiveTriangle (w.val ⋄ i ⋄ r.inv) (u.val ⋄ j ⋄ w.inv) (r.val ⋄ t ⋄ u.inv) := by
  obtain ⟨m, q, h⟩ := h
  refine ⟨m, transferShift q u, ?_⟩
  change S.PerfectTriangle _ ((q.val ⋄ u.inv) ⋄ u.val ⋄ j ⋄ w.inv)
    ((r.val ⋄ t ⋄ u.inv) ⋄ u.val ⋄ q.inv)
  rw [cohomComp_assoc, ← cohomComp_assoc u.inv, u.inverse_laws.2, id_cohomComp,
    cohomComp_assoc, cohomComp_assoc t, ← cohomComp_assoc u.inv, u.inverse_laws.2, id_cohomComp]
  have e := h.conjugate r w (CohomologyIso.refl _ _)
  change S.PerfectTriangle _ (S.underlying.one _ ⋄ (q.val ⋄ j) ⋄ w.inv)
    (r.val ⋄ (t ⋄ q.inv) ⋄ S.underlying.one _) at e
  rwa [id_cohomComp, cohomComp_assoc, cohomComp_id] at e

def iso (v : S.Iso A A') (w : S.Iso B B') (r : S.Iso I I') (d : S.Iso J J') :
    S.Crossing A' B' I' J' where
  k := v.val ⋄ u.k ⋄ d.inv
  a := r.val ⋄ u.a ⋄ v.inv
  s := d.val ⋄ u.s ⋄ r.inv
  i := w.val ⋄ u.i ⋄ r.inv
  j := d.val ⋄ u.j ⋄ w.inv
  t := r.val ⋄ u.t ⋄ d.inv
  minus := u.minus.iso v r d
  plus := u.plus.iso w r d
  pureA := u.pureA.iso v
  pureB := u.pureB.iso w
  pureI := u.pureI.iso r
  pureJ := u.pureJ.iso d
  leadingHom_s := by simpa using! (u.leadingHom_s.right r.symm.change).left d.change
  leadingHom_t := by simpa using! (u.leadingHom_t.right d.symm.change).left r.change
  st_ne := by
    rw [cohomComp_assoc, cohomComp_assoc u.s, ← cohomComp_assoc r.inv, r.inverse_laws.2,
        id_cohomComp, ← cohomComp_assoc u.s]
    exact d.change.crossing_left_ne (d.symm.change.crossing_right_ne u.st_ne)
  ts_ne := by
    rw [cohomComp_assoc, cohomComp_assoc u.t, ← cohomComp_assoc d.inv, d.inverse_laws.2,
        id_cohomComp, ← cohomComp_assoc u.t]
    exact r.change.crossing_left_ne (r.symm.change.crossing_right_ne u.ts_ne)

end Crossing

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

/-! ## Detection on both sides of the crossing -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

variable {S T : BundledCategory}

namespace Crossing

structure SmoothingTriangle {x y A : S} (k : S.cohomology x A) (a : S.cohomology A y)
    (s : S.cohomology y x) :
    Prop where
  formsTriangle : S.PerfectTriangle k a s
  pureX : SimpleDegreeZeroEnd x
  pureY : SimpleDegreeZeroEnd y
  leadingHom : LeadingHom step s
  reverseHom : ∃ f : S.cohomology x y, LeadingHom (-1, 2) f ∧ f ⋄ s ≠ 0

namespace SmoothingTriangle
variable {x y A : S} {k : S.cohomology x A} {a : S.cohomology A y} {s : S.cohomology y x}

lemma a_ne (h : SmoothingTriangle k a s) : a ≠ 0 := by
  intro e
  obtain ⟨f, g, p⟩ := (h.formsTriangle.pre y).gh.graded (d := -step) (y := S.underlying.one y)
    (by rw [neg_add_cancel]; exact S.underlying.one_degree _) (by rw [id_cohomComp, e])
  have n : f ≠ 0 := by
    intro t
    apply h.pureY.ne
    rw [←p, t, map_zero]
    rfl
  obtain ⟨_, r, _⟩ := h.reverseHom
  have b : (2 : ℤ) ≤ 0 := (r.bound g n).2
  omega

lemma k_ne (h : SmoothingTriangle k a s) : k ≠ 0 := by
  intro e
  obtain ⟨f, g, p⟩ := (h.formsTriangle.post x).hf.graded (d := -step) (y := S.underlying.one x)
    (by rw [neg_add_cancel]; exact S.underlying.one_degree _) (by rw [cohomComp_id, e])
  have n : f ≠ 0 := by
    intro t
    apply h.pureX.ne
    rw [←p, t, map_zero]
  obtain ⟨_, r, _⟩ := h.reverseHom
  have b : (2 : ℤ) ≤ 0 := (r.bound g n).2
  omega

lemma bound_y (h : SmoothingTriangle k a s) {g} {b : S.cohomology A y} (gb : Homogeneous g b)
    (n : b ≠ 0) :
    (g.1 = 0 ∧ 0 ≤ g.2) ∨ (g.1 = -1 ∧ 2 < g.2) := by
  by_cases p : b ⋄ k = 0
  · obtain ⟨z, gz, rfl⟩ := (h.formsTriangle.pre y).hf.graded_zero gb p
    exact .inl (h.pureY.bound gz (by rintro rfl; exact n (by rw [map_zero]; rfl)))
  · obtain ⟨f, r, t⟩ := h.reverseHom
    have gbk : Homogeneous g (b ⋄ k) := by simpa using gb.mul h.formsTriangle.gr₁
    obtain ⟨g₁, g₂⟩ := r.bound gbk p
    refine .inr ⟨g₁, lt_of_le_of_ne g₂ ?_⟩
    intro q
    have eg : g = (-1, 2) := Prod.ext g₁ q.symm
    subst g
    obtain ⟨c, u⟩ := r.spans gbk
    have cn : c ≠ 0 := by rintro rfl; rw [u,zero_smul] at p; exact p rfl
    have nz : (c • f) ⋄ s ≠ 0 := by
      rw [map_smul]
      exact smul_ne_zero cn t
    rw [← u, cohomComp_assoc, h.formsTriangle.fh, map_zero] at nz
    exact nz rfl

lemma spans_a (h : SmoothingTriangle k a s) {b} (gb : Homogeneous 0 b) : ∃ c : ℂ, b = c • a := by
  have p : b ⋄ k = 0 := by
    by_contra n
    obtain ⟨_, r, _⟩ := h.reverseHom
    have q : (2 : ℤ) ≤ 0 := (r.bound (gb.mul h.formsTriangle.gr₁) n).2
    omega
  obtain ⟨z, gz, rfl⟩ := (h.formsTriangle.pre y).hf.graded_zero gb p
  obtain ⟨c, rfl⟩ := h.pureY.spans gz
  exact ⟨c, by rw [map_smul, LinearMap.smul_apply, id_cohomComp]⟩

lemma bound_x (h : SmoothingTriangle k a s) {g} {b : S.cohomology A x} (gb : Homogeneous g b)
    (n : b ≠ 0) :
    (g.1 = 0 ∨ g.1 = 1) ∧ 0 < g.2 := by
  by_cases p : b ⋄ k = 0
  · obtain ⟨z, gz, rfl⟩ := (h.formsTriangle.pre x).hf.graded_zero gb p
    have zn : z ≠ 0 := by rintro rfl; exact n (by rw [map_zero]; rfl)
    obtain ⟨g₁, g₂⟩ := h.leadingHom.bound gz zn
    refine ⟨.inr g₁, lt_of_le_of_ne g₂ ?_⟩
    intro q
    have eg : g = step := Prod.ext g₁ q.symm
    subst g
    obtain ⟨c, rfl⟩ := h.leadingHom.spans gz
    exact n (by rw [map_smul, LinearMap.smul_apply, h.formsTriangle.hg, smul_zero])
  · have gbk : Homogeneous g (b ⋄ k) := by simpa using gb.mul h.formsTriangle.gr₁
    obtain ⟨g₁, g₂⟩ := h.pureX.bound gbk p
    refine ⟨.inl g₁, lt_of_le_of_ne g₂ ?_⟩
    intro q
    have eg : g = 0 := Prod.ext g₁ q.symm
    subst g
    obtain ⟨c, u⟩ := h.pureX.spans gbk
    have cn : c ≠ 0 := by rintro rfl; rw [u,zero_smul] at p; exact p rfl
    have nz : (c • S.underlying.one x) ⋄ s ≠ 0 := by
      rw [map_smul, LinearMap.smul_apply, id_cohomComp]
      exact smul_ne_zero cn h.leadingHom.ne
    rw [←u, cohomComp_assoc, h.formsTriangle.fh, map_zero] at nz
    exact nz rfl

end SmoothingTriangle

/-- Allowed support of crossing-to-crossing Hom. -/
def DegreeRegion (d g : Degree) : Prop :=
  (g.1 = d.1 ∧ d.2 ≤ g.2) ∨
  ((g.1 = d.1 - 1 ∨ g.1 = d.1 - 2) ∧ d.2 + 2 < g.2)

structure LeadingClass {A B : S} (d : Degree) (f : S.cohomology A B) : Prop where
  ne : f ≠ 0
  spans : ∀ {b}, Homogeneous d b → ∃ c : ℂ, b = c • f
  bound : ∀ {g} {b : S.cohomology A B}, Homogeneous g b → b ≠ 0 → DegreeRegion d g

section
variable {x y A x' y' B : S} {k : S.cohomology x A} {a : S.cohomology A y} {s : S.cohomology y x}
  {i : S.cohomology x' B} {j : S.cohomology B y'} {t : S.cohomology y' x'} {d e : Degree}

private lemma bound_q (l : SmoothingTriangle k a s) (q : S.ShiftedIso y' x e)
    (h : e + d = (2, -2)) {g} {z : S.cohomology A y'}
    (gz : Homogeneous g z) (nz : z ≠ 0) :
    (g.1 = d.1 - 1 ∨ g.1 = d.1 - 2) ∧ d.2 + 2 < g.2 := by
  have b := l.bound_x (q.gr.mul gz) (q.crossing_left_ne nz)
  have h₁ : e.1 + d.1 = 2 := congrArg Prod.fst h
  have h₂ : e.2 + d.2 = -2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add] at b
  omega

lemma SmoothingTriangle.leadingClass (l : SmoothingTriangle k a s) (r : S.PerfectTriangle i j t)
    (p : S.ShiftedIso y x' d) (q : S.ShiftedIso y' x e) (h : e + d = (2, -2)) :
    LeadingClass d (i ⋄ p.val ⋄ a) where
  ne := by
    intro w
    obtain ⟨z, gz, u⟩ := (r.post A).hf.graded (d := d-step)
      (by simpa using p.gr.mul l.formsTriangle.gr₂) w
    have nz : z ≠ 0 := by
      rintro rfl
      exact p.crossing_left_ne l.a_ne (u.symm.trans (map_zero _))
    have b : d.2 + 2 < d.2 - 0 := (bound_q l q h gz nz).2
    omega
  spans := by
    intro b gb
    have e₀ : j ⋄ b = 0 := by
      by_contra n
      have bnd : d.2 + 2 < 0 + d.2 := (bound_q l q h (r.gr₂.mul gb) n).2
      omega
    obtain ⟨z, gz, rfl⟩ := (r.post A).fg.graded_zero gb e₀
    obtain ⟨c, u⟩ := l.spans_a (neg_add_cancel d ▸ p.grInv.mul gz)
    refine ⟨c, ?_⟩
    rw [← p.crossing_after' z, u, map_smul, map_smul]
  bound := by
    intro g b gb n
    by_cases e₀ : j ⋄ b = 0
    · obtain ⟨z, gz, rfl⟩ := (r.post A).fg.graded_zero gb e₀
      have nz : z ≠ 0 := by rintro rfl; exact n (map_zero _)
      have bl := l.bound_y (p.grInv.mul gz) (p.symm.crossing_left_ne nz)
      simp only [Prod.fst_add, Prod.fst_neg, Prod.snd_add, Prod.snd_neg] at bl
      unfold DegreeRegion
      omega
    · exact .inr (bound_q l q h (zero_add g ▸ r.gr₂.mul gb) e₀)

end

variable {A B I J : S} (u : S.Crossing A B I J)

lemma smoothingTriangle_minus {m : S} (p : S.ShiftedIso J m smoothingShift) :
    SmoothingTriangle (u.k ⋄ p.inv) u.a (p.val ⋄ u.s) where
  formsTriangle := u.minus.perfectTriangle p
  pureX := u.pureJ.shiftedIso p
  pureY := u.pureI
  leadingHom := u.leadingHom_s.left p
  reverseHom := ⟨u.t ⋄ p.inv, u.leadingHom_t.right p.symm,
    by rw [cohomComp_assoc,p.crossing_after]; exact u.ts_ne⟩

lemma smoothingTriangle_plus {m : S} (q : S.ShiftedIso J m (-smoothingShift)) :
    SmoothingTriangle u.i (q.val ⋄ u.j) (u.t ⋄ q.inv) where
  formsTriangle := u.plus.perfectTriangle q
  pureX := u.pureI
  pureY := u.pureJ.shiftedIso q
  leadingHom := u.leadingHom_t.right q.symm
  reverseHom := ⟨q.val ⋄ u.s, u.leadingHom_s.left q, by
    rw [cohomComp_assoc, ← cohomComp_assoc u.s]
    exact q.crossing_left_ne (q.symm.crossing_right_ne u.st_ne)⟩

lemma k_ne : u.k ≠ 0 := by
  obtain ⟨_, p, _⟩ := u.minus
  intro h
  exact (u.smoothingTriangle_minus p).k_ne (by rw [h, map_zero]; rfl)

lemma a_ne : u.a ≠ 0 := by
  obtain ⟨_, p, _⟩ := u.minus
  exact (u.smoothingTriangle_minus p).a_ne

lemma i_ne : u.i ≠ 0 := by
  obtain ⟨_, q, _⟩ := u.plus
  exact (u.smoothingTriangle_plus q).k_ne

lemma j_ne : u.j ≠ 0 := by
  obtain ⟨_, q, _⟩ := u.plus
  intro h
  exact (u.smoothingTriangle_plus q).a_ne (by rw [h, map_zero])

lemma leadingClassF : LeadingClass 0 u.negativeToPositive := by
  obtain ⟨_, p, _⟩ := u.minus
  obtain ⟨_, q, t⟩ := u.plus
  have e := (u.smoothingTriangle_minus p).leadingClass t (.refl _ I) (q.symm.trans p) rfl
  change LeadingClass 0 (u.i ⋄ S.underlying.one I ⋄ u.a) at e
  rwa [id_cohomComp] at e

lemma leadingClassG : LeadingClass (smoothingShift+smoothingShift) u.positiveToNegative := by
  obtain ⟨_, p, t⟩ := u.minus
  obtain ⟨_, q, _⟩ := u.plus
  have e := (u.smoothingTriangle_plus q).leadingClass t (q.symm.trans p) (.refl _ I) rfl
  change LeadingClass (smoothingShift+smoothingShift) ((u.k ⋄ p.inv) ⋄
      (p.val ⋄ q.inv) ⋄ q.val ⋄ u.j) at e
  rwa [cohomComp_assoc p.val, q.crossing_after, cohomComp_assoc, p.crossing_after] at e

lemma SmoothingTriangle.spans_k {x y A : S} {k : S.cohomology x A} {a : S.cohomology A y}
    {s : S.cohomology y x}
    (h : SmoothingTriangle k a s) {b} (gb : Homogeneous 0 b) : ∃ c : ℂ, b = c • k := by
  have p : a ⋄ b = 0 := by
    by_contra n
    obtain ⟨_, r, _⟩ := h.reverseHom
    have q : (2 : ℤ) ≤ 0 := (r.bound (h.formsTriangle.gr₂.mul gb) n).2
    omega
  obtain ⟨z, gz, rfl⟩ := (h.formsTriangle.post x).fg.graded_zero gb p
  obtain ⟨c, rfl⟩ := h.pureX.spans gz
  exact ⟨c, by rw [map_smul, cohomComp_id]⟩

lemma spans_i {b} (gb : Homogeneous 0 b) : ∃ c : ℂ, b = c • u.i := by
  obtain ⟨_, q, _⟩ := u.plus
  exact (u.smoothingTriangle_plus q).spans_k gb

def phaseIso (x : S) {c : ℂ} (n : c ≠ 0) : S.Iso x x where
  val := c • S.underlying.one x
  inv := c⁻¹ • S.underlying.one x
  degree := (S.underlying.one_degree x).smul c
  inv_degree := (S.underlying.one_degree x).smul _
  inverse_laws := ⟨by rw [map_smul,
      map_smul, LinearMap.smul_apply, id_cohomComp, inv_smul_smul₀ n],
    by rw [map_smul,map_smul,LinearMap.smul_apply,id_cohomComp,smul_inv_smul₀ n]⟩

include u in
lemma isomorphic_of_plus {J' : S} {i : S.cohomology I B} {j : S.cohomology B J'}
    {t : S.cohomology J' I}
    (v : PositiveTriangle i j t) (n : i ≠ 0) : S.Isomorphic J J' := by
  obtain ⟨_, q, l⟩ := u.plus
  obtain ⟨_, q', r⟩ := v
  obtain ⟨c, e⟩ := u.spans_i r.gr₁
  have cn : c ≠ 0 := by rintro rfl; exact n (e.trans (zero_smul _ _))
  obtain ⟨d, _⟩ := l.completeIso r (CohomologyIso.refl ..) (phaseIso B cn) (by
    change (c • S.underlying.one B) ⋄ u.i = i ⋄ S.underlying.one I
    rw [map_smul, LinearMap.smul_apply, id_cohomComp, cohomComp_id]
    exact e.symm)
  exact ⟨((q.trans d.change).trans q'.symm).iso⟩

include u in
lemma isomorphic_J {A' J' : S} (v : S.Crossing A' B I J') : S.Isomorphic J J' :=
  u.isomorphic_of_plus v.plus v.i_ne

end Crossing

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
