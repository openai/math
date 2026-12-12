import OAI.CategoryTheory.BigradedDG.Morita.BiproductTriangles

/-!
Vanishing of the connecting morphism splits an oriented triangle. We prove a cancellation
criterion for two successive triangles with shifted simple terms.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace CategoryTheory.BigradedDG.Morita.BundledCategory.OrientedTriangle
open OAI.Algebra.BigradedComplex BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Bimodule.comp
attribute [local irreducible] perf inject
variable {S T : BundledCategory} {x y z : S} {e : Bool}

def Split (x y z : S) : Prop :=
  ∃ (p : S.Retract x y) (q : S.Retract z y),
    p.out ⋄ q.inl = 0 ∧ q.out ⋄ p.inl = 0 ∧ p.idem + q.idem = S.one y

namespace Split

lemma symm (h : Split x y z) : Split z y x :=
  let ⟨p, q, a, b, c⟩ := h
  ⟨q, p, b, a, (add_comm ..).trans c⟩

lemma of_split {f : S.cohomology x y} {g : S.cohomology y z} (h : S.PerfectTriangle f g 0) :
    Split x y z := by
  obtain ⟨p, q, rfl, rfl, a, b⟩ := h.split_zero
  exact ⟨p, q, a, h.gf, b⟩

lemma to_biproduct (h : Split x y z) : Nonempty (S.Biproduct (@Bool.rec (fun _ => S) z x) y) := by
  obtain ⟨p, q, a, b, c⟩ := h
  exact ⟨{
    pieces := Bool.rec q p
    disj := by
      rintro (_|_) (_|_) n
      · cases n rfl
      · exact b
      · exact a
      · cases n rfl
    total := by rw [Fintype.sum_bool]; exact c }⟩

lemma isomorphic {w : S} (h : Split x y z) (k : Split x w z) :
    S.Isomorphic y w := h.to_biproduct.some.isomorphic k.to_biproduct.some

lemma formsTriangle (d : S.IsComplete) (h : Split x y z) : S.FormsTriangle x y z := by
  obtain ⟨_, _, _, t⟩ := d.perfectTriangle_last (.zero : Homogeneous step (0 : S.cohomology z x))
  exact t.formsTriangle.isomorphic (.refl ..) ((of_split t).isomorphic h) (.refl ..)

lemma isomorphic_left (h : Split x y z) (n : S.one z = 0) :
    S.Isomorphic y x := by
  obtain ⟨p, q, _, _, c⟩ := h
  have oq : q.out = 0 := by rw [← id_cohomComp q.out,show S.underlying.one z = 0 from n,map_zero]; rfl
  change p.inl ⋄ p.out + q.inl ⋄ q.out = _ at c
  rw [oq, map_zero, add_zero] at c
  exact ⟨⟨_, p.deg_out, _, p.deg_inl, p.id, c⟩⟩

lemma zero_right (h : Split x y z) (m : Crossing.SimpleDegreeZeroEnd y) (n : S.one x ≠ 0) :
    S.one z = 0 := by
  obtain ⟨p, q, a, _, _⟩ := h
  obtain ⟨c, e⟩ := m.spans (by simpa using p.deg_inl.mul p.deg_out)
    (b := p.inl ⋄ p.out)
  have cn : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at e
    have z : p.inl = 0 := by rw [← cohomComp_id p.inl, ← show p.out ⋄ p.inl = S.underlying.one x from p.id, ← cohomComp_assoc, e, map_zero]; rfl
    exact n (by rw [← p.id, z, map_zero])
  have z' : c • q.inl = 0 := by
    rw [← id_cohomComp q.inl, ← LinearMap.smul_apply, ← map_smul, ← e, cohomComp_assoc, a, map_zero]
  rw [← q.id, (smul_eq_zero.mp z').resolve_left cn, map_zero]

end Split

/-- Extension in orientation e. -/
def FormsTriangle (e : Bool) (x y z : S) : Prop :=
  if e then S.FormsTriangle x y z else S.FormsTriangle z y x

/-- No step-degree arrow. -/
def NoDegreeOneHom (x y : S) : Prop := ∀ {f : S.cohomology x y}, Homogeneous step f → f = 0

/-- No connector in orientation e. -/
def VanishingConnectingHom (e : Bool) (x z : S) : Prop :=
  if e then NoDegreeOneHom z x else NoDegreeOneHom x z

lemma NoDegreeOneHom.ext_in {b : S} (t : S.FormsTriangle x y z)
    (h : NoDegreeOneHom x b) (k : NoDegreeOneHom z b) : NoDegreeOneHom y b := by
  obtain ⟨_, _, _, u⟩ := t.perfectTriangle
  intro _ f
  obtain ⟨_, g, rfl⟩ := (u.pre b).hf.graded_zero f (h (by simpa using f.mul u.gr₁))
  rw [k g, map_zero]; rfl

lemma NoDegreeOneHom.ext_out {a : S} (t : S.FormsTriangle x y z)
    (h : NoDegreeOneHom a x) (k : NoDegreeOneHom a z) : NoDegreeOneHom a y := by
  obtain ⟨_, _, _, u⟩ := t.perfectTriangle
  intro _ f
  obtain ⟨_, g, rfl⟩ := (u.post a).fg.graded_zero f (k (by simpa using u.gr₂.mul f))
  rw [h g, map_zero]

lemma NoDegreeOneHom.of_left (h : S.underlying.one x = 0) : NoDegreeOneHom x y := fun {f} _ => by
  rw [← cohomComp_id f, h, map_zero]

lemma NoDegreeOneHom.of_right (h : S.underlying.one y = 0) : NoDegreeOneHom x y := fun {f} _ => by
  rw [← id_cohomComp f, h, map_zero]; rfl

lemma NoDegreeOneHom.split (m : NoDegreeOneHom z x) (t : S.FormsTriangle x y z) : Split x y z := by
  obtain ⟨_, _, _, u⟩ := t.perfectTriangle
  cases m u.gr₃
  exact Split.of_split u

def orientationShift (e : Bool) : Degree := if e then -step else step

private lemma formsTriangle_step (t : S.FormsTriangle x y z) (p : S.ShiftedIso z x step)
    (m : Crossing.SimpleDegreeZeroEnd z) : S.one y = 0 ∨ Split x y z := by
  obtain ⟨_, _, k, u⟩ := t.perfectTriangle
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, k = c • p.val := by
    have b := m.left p
    rw [cohomComp_id, add_zero] at b
    exact b.spans u.gr₃
  by_cases h : c = 0
  · rw [h, zero_smul] at u
    exact .inr (.of_split u)
  left
  refine @Subsingleton.elim (S.cohomology y y) ((u.post y).rotate.rotate.bijective_iff.mp ?_) _ _
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fun f => (c⁻¹ • p.inv) ⋄ f,
      fun f => by dsimp only; rw [← cohomComp_assoc, map_smul _ _ p.inv, LinearMap.smul_apply,
          map_smul _ _ p.val, inv_smul_smul₀ h,
          p.cancel.2, id_cohomComp],
      fun f => by rw [← cohomComp_assoc, map_smul _ _ p.val, LinearMap.smul_apply,
          map_smul _ _ p.inv, smul_inv_smul₀ h,
          p.cancel.1, id_cohomComp]⟩

lemma Split.fold (d : S.IsComplete) (p : Split x y z) (e : Bool) :
    OrientedTriangle.FormsTriangle e x y z := by
  cases e
  · exact p.symm.formsTriangle d
  · exact p.formsTriangle d

namespace FormsTriangle
variable {a b : S}

lemma invert (f : OrientedTriangle.FormsTriangle e x y z) :
    OrientedTriangle.FormsTriangle (!e) z y x := by
  cases e <;> exact f

lemma map (F : S ⥤ₕ T) (f : OrientedTriangle.FormsTriangle e x y z) :
    OrientedTriangle.FormsTriangle e (F.obj x) (F.obj y) (F.obj z) := by
  cases e <;> exact BundledCategory.FormsTriangle.map F f

lemma acc (d : S.IsComplete) (f : OrientedTriangle.FormsTriangle e x y b)
    (g : OrientedTriangle.FormsTriangle e a b z) :
    ∃ w, OrientedTriangle.FormsTriangle e w y z ∧ OrientedTriangle.FormsTriangle e x w a := by
  cases e
  ·
    obtain ⟨w, u, v⟩ := FormsTriangle.octahedron d g f
    exact ⟨w, u, v⟩
  · obtain ⟨w, u, v⟩ := FormsTriangle.fuse' d f g
    exact ⟨w, u, v⟩

lemma dec (d : S.IsComplete) (f : OrientedTriangle.FormsTriangle e b y z)
    (g : OrientedTriangle.FormsTriangle e x b a) :
    ∃ w, OrientedTriangle.FormsTriangle e x y w ∧ OrientedTriangle.FormsTriangle e a w z := by
  simpa only [Bool.not_not] using
    show ∃ w, OrientedTriangle.FormsTriangle (!(!e)) x y w ∧ OrientedTriangle.FormsTriangle
      (!(!e)) a w z from
      let ⟨w, u, v⟩ := acc d f.invert g.invert
      ⟨w, u.invert, v.invert⟩

lemma clear (f : OrientedTriangle.FormsTriangle e x y z)
    (h : VanishingConnectingHom e a x) (k : VanishingConnectingHom e a z) :
      VanishingConnectingHom e a y := by
  cases e
  · exact NoDegreeOneHom.ext_out f k h
  · exact NoDegreeOneHom.ext_in f h k

lemma split (f : OrientedTriangle.FormsTriangle e x y z) (h : VanishingConnectingHom e x z) :
    Split x y z := by
  cases e
  · exact (NoDegreeOneHom.split h f).symm
  · exact NoDegreeOneHom.split h f

lemma isomorphic_left (f : OrientedTriangle.FormsTriangle e x y z) (n : S.one z = 0) :
    S.Isomorphic y x :=
  (f.split (by
    cases e
    · exact NoDegreeOneHom.of_right n
    · exact NoDegreeOneHom.of_left n)).isomorphic_left n

lemma rotate (f : OrientedTriangle.FormsTriangle e x y z)
    (p : S.ShiftedIso x a (orientationShift e)) :
    OrientedTriangle.FormsTriangle e y z a := by
  cases e
  · exact FormsTriangle.unrotate f p.symm
  · exact BundledCategory.FormsTriangle.rotate f p

lemma step_or (f : OrientedTriangle.FormsTriangle e x y z)
    (p : S.ShiftedIso x z (orientationShift e)) (m : Crossing.SimpleDegreeZeroEnd z) :
    S.one y = 0 ∨ Split x y z := by
  cases e
  · exact (formsTriangle_step f p (m.shiftedIso p.symm)).imp_right Split.symm
  · exact formsTriangle_step f (by simpa only [orientationShift, ite_true, neg_neg] using p.symm) m

theorem cancel
    (d : S.IsComplete)
    (t : OrientedTriangle.FormsTriangle e a z x) (u : OrientedTriangle.FormsTriangle e y x b)
    (stepB : S.ShiftedIso a b (orientationShift e))
    (single : Crossing.SimpleDegreeZeroEnd b)
    (total : Crossing.SimpleDegreeZeroEnd z)
    (by' : VanishingConnectingHom e b y)
    (yb : VanishingConnectingHom e y b)
    (ba : VanishingConnectingHom e b a) :
    S.Isomorphic z y := by
  obtain ⟨w, t', u'⟩ := acc d t ((u.split yb).symm.fold d _)
  rcases u'.step_or stepB single with n|n
  · exact t'.invert.isomorphic_left n
  obtain ⟨v, t'', u''⟩ := dec d t' (n.symm.fold d _)
  have h := t''.split (u''.clear ba by')
  have hn := h.zero_right total single.ne
  exact (h.isomorphic_left hn).trans ((u''.rotate stepB).invert.isomorphic_left hn).symm

end FormsTriangle
end CategoryTheory.BigradedDG.Morita.BundledCategory.OrientedTriangle

end

end OAI
