import OAI.CategoryTheory.BigradedDG.Morita.BiproductTriangles
import OAI.Geometry.ExoticSphere.Annulus.HighestWeights
import OAI.Geometry.ExoticSphere.JetBounds.Corner

/-!
Tensor powers decompose into simple annular summands. Removing the top summand leaves terms of
smaller length and equal charge.
-/

/-! ## `SimpleDecomposition` (annular simples) -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Annulus.SimpleObjects
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords

variable {S : Morita.BundledCategory} {h : PhaseMode}

/-- A system of simples and powers. -/
structure SimpleDecomposition (obj : Word h → S) where
  isComplete : S.IsComplete
  generates : S.Generates obj
  left {x y d} (u : S.cohomology (obj x) (obj y)) : Morita.Homogeneous d u → u ≠ 0 → d.1 ≤ 0
  simple : HighestWeight h → S
  power : HighestWeight h → S
  word_eq_power (x : Word h) : S.Isomorphic (power x.weightLabel) (obj x)
  biproduct (i : HighestWeight h) : S.Biproduct (fun c : i.Summand => simple c.tag) (power i)
  zero_of_ne (i) : S.one (simple i) ≠ 0
  scalar (i) (u : S.cohomology (simple i) (simple i)) : Morita.Homogeneous 0 u → ∃ a : ℂ, u = a • S.one _
  orthogonal {i j} (u : S.cohomology (simple i) (simple j)) : Morita.Homogeneous 0 u → i ≠ j → u = 0

namespace SimpleDecomposition

variable {obj : Word h → S} (v : SimpleDecomposition obj)

lemma power_like (i : HighestWeight h) (x : Word h) (w : i.charge = x.weight)
    (n : i.symmetricDegree = x.n) :
    S.Isomorphic (v.power i) (obj x) := by
  have e : i = x.weightLabel :=
    HighestWeight.ext (by rw [n, x.weightLabel_n]) (by rw [w, x.weightLabel_charge])
  rw [e]
  exact v.word_eq_power x

def biproduct_obj (x : Word h) :
    S.Biproduct (fun c : x.weightLabel.Summand => v.simple c.tag) (obj x) :=
  (v.biproduct x.weightLabel).transport (fun _ => Morita.CohomologyIso.refl _ _)
    (v.word_eq_power x).some

lemma retract (i) : Nonempty (S.Retract (v.simple i) (v.power i)) :=
  ⟨(v.biproduct i).pieces i.highestSummand⟩

lemma retract_word (x : Word h) : Nonempty (S.Retract (v.simple x.weightLabel) (obj x)) :=
  ⟨(v.biproduct_obj x).pieces x.weightLabel.highestSummand⟩

lemma retract_of_obj (j : HighestWeight h) (x : Word h) (w : j.charge = x.weight)
    (n : j.symmetricDegree ≤ x.n) :
    Nonempty (S.Retract (v.simple j) (obj x)) :=
  ⟨(v.biproduct_obj x).pieces ⟨j, 0, HighestWeight.copies_pos.mpr
    ⟨by rw [x.weightLabel_n]; exact n, by rw [x.weightLabel_charge,w]⟩⟩⟩

lemma exists_retract (i : HighestWeight h) :
    ∃ x : Word h, i.charge = x.weight ∧ Nonempty (S.Retract (v.simple i) (obj x)) := by
  obtain ⟨x, n, w⟩ := HighestWeight.exists_bigger_word i
  exact ⟨x, w, v.retract_of_obj i x w n⟩

lemma like_small (i : HighestWeight h) (b : i.symmetricDegree ≤ 1) :
    S.Isomorphic (v.simple i) (v.power i) := by
  let : Unique i.Summand :=
    @uniqueOfSubsingleton _ (HighestWeight.Summand.subsingleton b) i.highestSummand
  have eqn := (v.biproduct i).total
  rw [Fintype.sum_unique] at eqn
  let p := (v.biproduct i).pieces i.highestSummand
  exact ⟨⟨p.inl, p.deg_inl, p.out, p.deg_out, eqn, p.id⟩⟩

lemma power_nil : S.Isomorphic (v.power .nil) (obj .nil) := by
  rw [← Word.weightLabel_nil]
  exact v.word_eq_power .nil

lemma simple_nil : S.Isomorphic (v.simple .nil) (obj .nil) :=
  (v.like_small .nil (by rw [HighestWeight.n_nil]; decide)).trans v.power_nil

lemma build (i : HighestWeight h) :
    S.GeneratedInDegrees v.simple (fun j d => j.symmetricDegree ≤ i.symmetricDegree ∧ j.charge =
        i.charge ∧ d = 0) (v.power i) :=
  .biproduct v.isComplete (v.biproduct i) fun c => .self _ ⟨c.length_le, c.charge, rfl⟩

lemma exists_triangle_lower_length (i : HighestWeight h) :
    ∃ z, S.FormsTriangle (v.simple i) (v.power i) z ∧
      S.GeneratedInDegrees v.simple (fun j d => j.symmetricDegree < i.symmetricDegree ∧ j.charge =
          i.charge ∧ d = 0) z := by
  classical
  obtain ⟨z, t, ⟨b⟩⟩ := (v.biproduct i).splitOff v.isComplete i.highestSummand
  exact ⟨z, t, .biproduct v.isComplete b (fun c => .self _ ⟨c.val.length_lt c.property,
          c.val.charge, rfl⟩)⟩

lemma flat (i) : S.GeneratedOnDiagonal v.simple (v.power i) :=
  (v.build i).monotone fun _ _ h => by rw [h.2.2]; rfl

lemma flat_obj (x) : S.GeneratedOnDiagonal v.simple (obj x) :=
  Morita.BundledCategory.GeneratedInDegrees.isomorphic (v.flat _) (v.word_eq_power x)

lemma gen : S.Generates v.simple := by
  rw [Morita.BundledCategory.generates_iff_thick v.isComplete]
  intro u
  apply (v.generates.thick v.isComplete u).bind
  rintro _ ⟨x, rfl⟩
  exact Morita.BundledCategory.GeneratedInDegrees.thick v.isComplete.shift.some (v.flat_obj x)

lemma lines (secure : ∀ x y, JetBounds.DiagonalSupport (S.homComplex (obj x) (obj y))) :
    S.PositiveGenerators v.simple := by
  refine ⟨v.isComplete, v.gen, ?_, v.zero_of_ne, v.scalar⟩
  intro i j d u g ne
  obtain ⟨x, _, ⟨p⟩⟩ := v.exists_retract i
  obtain ⟨y, _, ⟨q⟩⟩ := v.exists_retract j
  let U := q.inl ⋄ u ⋄ p.out
  have gU : Morita.Homogeneous d U := by simpa using q.deg_inl.mul (g.mul p.deg_out)
  have nU : U ≠ 0 := by
    intro e
    have h := congrArg (fun t => q.out ⋄ t ⋄ p.inl) e
    apply ne
    simpa only [U, Morita.cohomComp_assoc, ← Morita.cohomComp_assoc q.out q.inl, q.id, p.id,
        Morita.BundledCategory.one, Morita.id_cohomComp, Morita.cohomComp_id,
      map_zero, LinearMap.zero_apply] using h
  obtain ⟨_, g₀, f⟩ := secure x y d U gU nU
  refine ⟨v.left U gU nU, ?_⟩
  rcases g₀.eq_or_lt with e|e
  · cases f e.symm
    exact .inr ⟨rfl, by_contradiction (fun ij => ne (v.orthogonal u g ij))⟩
  · exact .inl e

end SimpleDecomposition

end Annulus.SimpleObjects

end

end OAI.Geometry.ExoticSphere

/-! A fully faithful functor transporting powers at a fixed central charge transports tops at
that charge too. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Annulus.SimpleObjects.SimpleDecomposition
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords

variable {S : Morita.BundledCategory} {h : PhaseMode} {obj : Word h → S}
variable (v : SimpleDecomposition obj)

lemma to_power_zero {i j : HighestWeight h} (n : j.symmetricDegree < i.symmetricDegree)
    (u : S.cohomology (v.simple i) (v.power j)) (hu : Morita.Homogeneous 0 u) : u = 0 := by
  rw [← Morita.id_cohomComp u]
  change S.one _ ⋄ u = _
  rw [← (v.biproduct j).total, map_sum, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro c _
  have ne : i ≠ c.tag :=
    fun e => (lt_of_le_of_lt c.length_le n).ne (congrArg HighestWeight.symmetricDegree e.symm)
  rw [Morita.cohomComp_assoc, v.orthogonal (((v.biproduct j).pieces c).out ⋄ u)
      (by simpa using ((v.biproduct j).pieces c).deg_out.mul hu) ne, map_zero]

lemma like_retract_simple {x : S} {i}
    (r : S.Retract x (v.simple i)) (hx : S.one x ≠ 0) :
    S.Isomorphic x (v.simple i) := by
  obtain ⟨a, e⟩ := v.scalar i _ r.gr_idem
  have f := congrArg (fun t => r.out ⋄ t ⋄ r.inl) e
  simp only [Morita.BundledCategory.Retract.idem, Morita.cohomComp_assoc, r.id, Morita.cohomComp_id,
    map_smul, LinearMap.smul_apply, Morita.id_cohomComp] at f
  have g : 1 - a = 0 := by
    refine (smul_eq_zero.mp (show (1-a) • S.one x = 0 from ?_)).resolve_right hx
    rw [sub_smul, one_smul, sub_eq_zero]
    exact f
  rw [← sub_eq_zero.mp g, one_smul] at e
  exact ⟨⟨r.inl, r.deg_inl, r.out, r.deg_out, e, r.id⟩⟩

lemma like_simple {x : S} {i} (r : S.Retract x (v.power i)) (hx : S.one x ≠ 0)
    (test : ∀ j : HighestWeight h, j.symmetricDegree < i.symmetricDegree → j.charge = i.charge →
      ∀ u : S.cohomology x (v.simple j), Morita.Homogeneous 0 u → u = 0) :
    S.Isomorphic x (v.simple i) := by
  let p := (v.biproduct i).pieces i.highestSummand
  have e : p.inl ⋄ p.out ⋄ r.inl = r.inl := by
    have q : S.one _ ⋄ r.inl = r.inl := Morita.id_cohomComp r.inl
    rw [← (v.biproduct i).total, map_sum, LinearMap.sum_apply,
      Finset.sum_eq_single i.highestSummand] at q
    · rwa [← Morita.cohomComp_assoc]
    · intro c _ ne
      rw [Morita.cohomComp_assoc, test _ (c.length_lt ne) c.charge
          (((v.biproduct i).pieces c).out ⋄ r.inl)
        (by simpa using ((v.biproduct i).pieces c).deg_out.mul r.deg_inl),map_zero]
    · simp
  exact v.like_retract_simple (i := i.highestSummand.tag)
    ⟨p.out ⋄ r.inl, r.out ⋄ p.inl, by simpa using p.deg_out.mul r.deg_inl,
      by simpa using r.deg_out.mul p.deg_inl, by rw [Morita.cohomComp_assoc,e,r.id]⟩ hx

variable {T : Morita.BundledCategory} {k : PhaseMode} {obj' : Word k → T}

lemma map_equivalent (v' : SimpleDecomposition obj') (F : S ⥤ₕ T) (ff : F.underlying.FullyFaithful)
    (i j) (e : T.Isomorphic (F.obj (v.power i)) (v'.power j))
    (lower : ∀ l : HighestWeight k, l.symmetricDegree < j.symmetricDegree → l.charge = j.charge →
      ∃ p : HighestWeight h, p.symmetricDegree < i.symmetricDegree ∧ T.Isomorphic (F.obj (v.power p)) (v'.power l)) :
    T.Isomorphic (F.obj (v.simple i)) (v'.simple j) := by
  refine v'.like_simple (((v.retract i).some.map F).trans e.some.retract) ?_ ?_
  · intro eqn
    apply v.zero_of_ne i
    exact (ff ..).injective ((F.underlying.mapCohomology_one _).trans (eqn.trans (map_zero _).symm))
  intro l n c u hu
  obtain ⟨p, pn, m⟩ := lower l n c
  let r := (v'.retract l).some.trans m.symm.some.retract
  obtain ⟨t, tEq⟩ := (ff ..).surjective (r.inl ⋄ u)
  have z : t = 0 :=
    v.to_power_zero pn _ (F.underlying.mapCohomology.reflects_degree (ff ..).injective
      (by rw [tEq]; simpa using r.deg_inl.mul hu))
  have z' : r.out ⋄ r.inl ⋄ u = 0 := by rw [← tEq,z,map_zero,map_zero]
  rwa [← Morita.cohomComp_assoc, r.id, Morita.id_cohomComp] at z'

/-- Transport tops by tracking words, at a small charge (0 or ±1). -/
lemma follow_word (v' : SimpleDecomposition obj') (F : S ⥤ₕ T) (ff : F.underlying.FullyFaithful)
    (i : HighestWeight h) (j : HighestWeight k) (n : j.symmetricDegree = i.symmetricDegree) (b : |i.charge| ≤ 1)
    (f : ∀ x : Word h, x.weight = i.charge → ∃ y : Word k,
      y.n = x.n ∧ y.weight = j.charge ∧ T.Isomorphic (F.obj (obj x)) (obj' y)) :
    T.Isomorphic (F.obj (v.simple i)) (v'.simple j) := by
  have lift (p : HighestWeight h) (l : HighestWeight k) (n : l.symmetricDegree = p.symmetricDegree)
      (e : p.charge = i.charge) (e' : l.charge = j.charge) :
      T.Isomorphic (F.obj (v.power p)) (v'.power l) := by
    have pm := p.n_mod
    obtain ⟨x, rfl⟩ := HighestWeight.exists_word p (by simp only [abs_le] at b ⊢; omega)
    obtain ⟨y, m, c, s⟩ := f x (x.weightLabel_charge.symm.trans e)
    exact ((v.word_eq_power x).map F).trans (s.trans
      (v'.power_like l y (by rw [e',c]) (by rw [m,n,x.weightLabel_n])).symm)
  apply v.map_equivalent v' F ff _ _ (lift i j n rfl rfl)
  intro l m c
  have lm : (l.symmetricDegree : ℤ) % 2 = i.charge % 2 := by
    rw [l.n_mod, c, ← j.n_mod, n, i.n_mod]
  obtain ⟨pn, pc⟩ := HighestWeight.ofNC_spec (h := h) lm (by rintro rfl; rfl)
  exact ⟨_, lt_of_eq_of_lt pn (n ▸ m), lift _ l pn.symm pc c⟩

lemma follow_erase {u : Word .lifted → S} {w : Word .bare → T}
    (v : SimpleDecomposition u) (v' : SimpleDecomposition w) (F : S ⥤ₕ T)
      (ff : F.underlying.FullyFaithful)
    (f : ∀ x, T.Isomorphic (F.obj (u x)) (w x.erase)) (i : HighestWeight .lifted) :
    T.Isomorphic (F.obj (v.simple i)) (v'.simple i.erase) :=
  v.follow_word v' F ff i _ rfl (by simp [HighestWeight.charge]) fun x e =>
    ⟨x.erase, rfl, e.trans i.charge_erase.symm, f x⟩

end Annulus.SimpleObjects.SimpleDecomposition

end

end OAI.Geometry.ExoticSphere
