module

public import OAI.NumberTheory.Langlands.AG.InvSystem.System
public import OAI.NumberTheory.Langlands.AG.FlatDefs
import OAI.NumberTheory.Langlands.AG.AlgebraColim.Algebra
import OAI.NumberTheory.Langlands.AG.InvSystem.BaseChange
import OAI.NumberTheory.Langlands.AG.InvSystem.Spec
import OAI.NumberTheory.Langlands.AG.Locally
import Mathlib.RingTheory.Flat.EquationalCriterion

/-! # Flat projections in an inverse system with affine flat transitions -/

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open _root_.CategoryTheory Limits Space

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]
variable {R : CommAlgCat.{0} k}

lemma flat_iff {B : CommAlgCat.{0} k} (f : R ⟶ B) :
    RingHom.Flat f.hom.toRingHom ↔
      ∀ {n} {a : Fin n → R} {x : Fin n → B}, ∑ i, f (a i) * x i = 0 →
        ∃ (m : ℕ) (b : Fin n → Fin m → R) (y : Fin m → B),
        (∀ i, x i = ∑ j, f (b i j) * y j) ∧ ∀ j, ∑ i, a i * b i j = 0 := by
  let := f.hom.toRingHom.toAlgebra
  exact Module.Flat.iff_forall_isTrivialRelation (R := R) (M := B)

lemma colim [IsDirectedOrder ι] [Nonempty ι] {A : ι ⥤ CommAlgCat.{0} k} {c : Cocone A}
    (hc : IsColimit c) (f : ∀ i, R ⟶ A.obj i) (p : R ⟶ c.pt)
    (ff : ∀ {i j} (a : i ⟶ j), f i ≫ A.map a = f j)
    (fp : ∀ i, f i ≫ c.ι.app i = p) (hf : ∀ i, RingHom.Flat (f i).hom.toRingHom) :
    RingHom.Flat p.hom.toRingHom := by
  rw [flat_iff]
  intro n a x h
  obtain ⟨i, _, z, hz⟩ := AlgebraColim.lift_family hc (Classical.ofNonempty) x
  have h' : c.ι.app i (∑ l, f i (a l) * z l) = c.ι.app i 0 := by
    simp only [map_sum, map_mul, ← ConcreteCategory.comp_apply, fp, map_zero, hz]
    exact h
  obtain ⟨j, w, hj⟩ := AlgebraColim.eq_stage hc h'
  simp only [map_sum, map_mul, ← ConcreteCategory.comp_apply, ff, map_zero] at hj
  obtain ⟨m, b, y, hy, hb⟩ := (flat_iff _).mp (hf j) hj
  refine ⟨m, b, fun t => c.ι.app j (y t), fun l => ?_, hb⟩
  rw [← hz, ← AlgebraColim.w_apply w, hy]
  simp only [map_sum, map_mul, ← ConcreteCategory.comp_apply, fp]

lemma spec_inj {B : CommAlgCat.{0} k} {f g : R ⟶ B} (e : Spec.map f = Spec.map g) : f = g :=
  congrArg (·.app (𝟙 B)) e

lemma spec_surj {B : CommAlgCat.{0} k} (f : Spec B ⟶ Spec R) :
    ∃ g : R ⟶ B, Spec.map g = f :=
  ⟨f.app (𝟙 B), Space.ext_spec (Category.comp_id _)⟩

lemma iso_flat {X Y : Space k} (f : X ⟶ Y) [IsIso f] : Flat f :=
  (OpenImm.of_isIso f).locally _

variable [IsDirectedOrder ι] {s : InvSystem k ι} {X : Space k} {π : ∀ i, X ⟶ s.obj i}

lemma aff [Nonempty ι] (h : s.IsLimit π) (ha : ∀ i, IsAffine (s.obj i))
    (f : ∀ i, s.obj i ⟶ Spec R) (p : X ⟶ Spec R)
    (ff : ∀ {i j} (a : i ≤ j), s.map a ≫ f i = f j)
    (fp : ∀ i, π i ≫ f i = p) (hf : ∀ i, Flat (f i)) :
    Flat p := by
  obtain ⟨A, c, hc, e, e', m, n⟩ := h.exists_model ha
  choose g hg using fun i => spec_surj ((e i).hom ≫ f i)
  obtain ⟨q, hq⟩ := spec_surj (e'.hom ≫ p)
  rw [show p = e'.inv ≫ Spec.map q from by rw [hq, Iso.inv_hom_id_assoc]]
  apply (iso_flat _).comp
  apply locally_spec.mpr
  apply colim hc g
  · intro i j a
    apply spec_inj
    rw [Spec.map_comp, hg, hg, ← Category.assoc,
      show a = homOfLE (leOfHom a) from Subsingleton.elim _ _,
      ← m (leOfHom a), Category.assoc, ff]
  · intro i
    apply spec_inj
    rw [Spec.map_comp, hg, ← Category.assoc, ← n]
    change (e'.hom ≫ π i) ≫ f i = Spec.map q
    rw [Category.assoc, fp, hq]
  · intro i
    have : Flat (Spec.map (g i)) := hg i ▸ (iso_flat (e i).hom).comp (hf i)
    exact this.spec

/-- Flat projection in an inverse system where transitions to a given stage
are affine and flat. No scheme hypotheses. -/
public lemma IsLimit.flat (h : s.IsLimit π) (i : ι)
    (ha : ∀ {j} (a : i ≤ j), Affine (s.map a))
    (hf : ∀ {j} (a : i ≤ j), Flat (s.map a)) :
    Flat (π i) := by
  have base {R} (r : Spec R ⟶ s.obj i) : Flat (pb.snd (π i) r) :=
    aff (h.baseChange r) (fun j => ha j.property (pb.isPullback ..))
      (fun j => pb.snd (s.map j.property) r) _ (fun _ => rfl) (fun _ => rfl)
      (fun j => (hf j.property).pb_snd _)
  exact ⟨Relative.of_pb fun r => (base r).representable, Relative.of_pb fun r => (base r).charts⟩

end OAI.NumberTheory.Langlands.AG.InvSystem
