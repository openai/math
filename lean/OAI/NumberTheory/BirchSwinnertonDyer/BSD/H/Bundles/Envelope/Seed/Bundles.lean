module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.Seed.Heart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.Prefix
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank


@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.H.Bundles

namespace Envelope

open SharedCat

variable {R G : Type u}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    {D : Decoration R} {F : R ⥤ G} [F.Additive]
    {s : Scheme D F}

namespace Seed

variable (K : Seed s)

variable {A B : Interval s}

/-- The degree of every subobject is bounded by the generic cut degree. -/
lemma deg_bound (U : Subobject (K.j.obj A)) :
    ↑(K.deg U) ≤ A.dg (U.fmap K.η) := by
  obtain ⟨B, p, f, hp, eq⟩ := K.span U.arrow
  have h : imageSubobject (K.j.map f) = U := by
    rw [← eq, Subobject.image_comp_epi, imageSubobject_mono, Subobject.mk_arrow]
  rw [← h, deg_image, deg_j, ← deg_iso (PreservesKernel.iso K.j f), deg_j,
    Subobject.fmap_image]
  simp only [K.η_j]
  exact Interval.split_bound f

lemma bundle_j (A : Interval s) : Bundle (K.j.obj A) := by
  intro U h
  apply isZero_of_deg h
  have hb : U.fmap K.η = ⊥ := by
    rw [Subobject.fmap_def, h.eq_of_src (K.η.map U.arrow) 0]
    simp
  have b := K.deg_bound U
  rw [hb, Degree.bot] at b
  exact WithBot.coe_le_coe.mp b

lemma deg_bound_mk {X : K.C} (f : X ⟶ K.j.obj A) [Mono f] :
    ↑(K.deg X) ≤ A.dg (imageSubobject (K.η.map f)) := by
  rw [← Subobject.fmap_mk]
  simpa only [deg_mk] using K.deg_bound (Subobject.mk f)

lemma integral (f : K.j.obj A ⟶ K.j.obj B) : A.Integral B (K.η.map f) := by
  let g : K.j.obj A ⟶ K.j.obj (A.add B) :=
    K.j.map (A.bi B).inl + f ≫ K.j.map (A.bi B).inr
  have hg : K.η.map g = graphIncl (K.η.map f) := by
    dsimp only [g]
    rw [K.η.map_add, K.η.map_comp, η_j, η_j,
      Interval.generic_bi_inl, Interval.generic_bi_inr]
    rw [graphIncl, biprod.lift_eq, Category.id_comp]; rfl
  have : Mono g := (K.bundle_j A).mono _ (by simp only [hg]; infer_instance)
  rw [Interval.Integral, graphSub_eq_image]
  simpa only [deg_j, Interval.coe_d, hg] using K.deg_bound_mk g

instance : K.j.Full where
  map_surjective {A B} f := by
    let g : A ⟶ B := ⟨_, K.integral f⟩
    refine ⟨g, sub_eq_zero.mp ((K.bundle_j B).map_zero ?_)⟩
    rw [K.η.map_sub, η_j, sub_eq_zero]
    rfl

/-- Sharpness, using prefixes. -/
lemma realize {u : Subobject A.g} (h : A.dg.Rat u) :
    ∃ U : Subobject (K.j.obj A), U.fmap K.η = u ∧ K.deg U = A.dg.val u := by
  refine ⟨Subobject.mk (K.j.map (A.inc h)), ?_, ?_⟩
  · rw [Subobject.fmap_mk]
    simp only [η_j, Interval.generic_inc]
    exact (imageSubobject_mono _).trans (Subobject.mk_arrow _)
  · rw [deg_mk, deg_j, Interval.d_pre]

lemma realized (u : Subobject A.g) (r : ℝ) :
    (∃ U : Subobject (K.j.obj A), U.fmap K.η = u ∧ r ≤ K.deg U) ↔ ↑r ≤ A.dg u := by
  constructor
  · rintro ⟨U, rfl, h⟩
    exact (WithBot.coe_le_coe.mpr h).trans (K.deg_bound U)
  · rw [Degree.coe_le_iff]
    rintro ⟨hu, h⟩
    obtain ⟨U, e, e'⟩ := K.realize hu
    exact ⟨U,e,h.trans_eq e'.symm⟩

instance epi_quo {u : Subobject A.g} (h : A.dg.Rat u) :
    Epi (K.j.map (A.quo h)) := by
  apply epi_of_deg
  · simp only [η_j, Interval.generic_quo]
    exact inferInstanceAs (Epi u.proj)
  · rw [deg_j, deg_image, deg_j, ← deg_iso (PreservesKernel.iso K.j _), deg_j,
      Interval.d_kernel_quo]

private lemma descend {T X Y : K.C} (p : T ⟶ X) (q : T ⟶ Y) [Epi p] [Epi q]
    (b : Bundle Y) (h : kernelSubobject (K.η.map q) = kernelSubobject (K.η.map p)) :
    ∃ f : X ⟶ Y, Epi f ∧ Mono (K.η.map f) := by
  have kz : kernel.ι p ≫ q = 0 := by
    apply b.map_zero
    rw [K.η.map_comp, ← Subobject.image_le_kernel_iff, h, Subobject.image_le_kernel_iff]
    simp [← Functor.map_comp]
  set f := Abelian.epiDesc p q kz
  have e : p ≫ f = q := Abelian.comp_epiDesc ..
  refine ⟨f, epi_of_epi_fac e, ?_⟩
  rw [← Subobject.kernel_eq_bot_iff]
  apply Subobject.pull_injective (K.η.map p)
  rw [← Subobject.kernel_comp, Subobject.pull_bot]
  simpa only [← K.η.map_comp, e] using h

/-- Saturate a presentation by replacing its denominator by the
corresponding prefix (equivalently, descending the suffix quotient). -/
lemma saturate (X : K.C) :
    ∃ (B : Interval s) (f : X ⟶ K.j.obj B), Epi f ∧ Mono (K.η.map f) := by
  obtain ⟨A, p, hp⟩ := K.cover X
  have h : A.dg.Rat (kernelSubobject (K.η.map p)) := by
    rw [← Subobject.fmap_kernel]
    exact Degree.rat_of_le (K.deg_bound _)
  refine ⟨_, K.descend p (K.j.map (A.quo h)) (K.bundle_j _) ?_⟩
  simp only [η_j, Interval.generic_quo]
  rw [← Subobject.pull_bot, Subobject.pull_proj_bot]

lemma largest (X : K.C) :
    ∃ U, IsGreatest {U : Subobject X | IsZero (K.η.obj U)} U := by
  obtain ⟨B,f,-,h⟩ := K.saturate X
  exact ⟨_, (K.bundle_j B).greatest f h⟩

variable {K} {X Y : K.C}

lemma Bundle.exists_iso (b : Bundle X) :
    ∃ A, Nonempty (X ≅ K.j.obj A) := by
  obtain ⟨A,f,hf,h⟩ := K.saturate X
  have : IsIso f := (isIso_iff_mono_and_epi _).mpr ⟨b.mono f h, hf⟩
  exact ⟨A,⟨asIso f⟩⟩

lemma deg_push (f : X ⟶ Y) [Mono f] (U : Subobject X) :
    K.deg (U.push f) = K.deg U :=
  congrArg degreePart (K.weight.size_push_of_mono f U)

lemma Bundle.bounded (b : Bundle X) :
    ∃ r, ∀ U : Subobject X, K.deg U ≤ r := by
  obtain ⟨A, ⟨i⟩⟩ := b.exists_iso
  obtain ⟨r, hr⟩ := A.dg.bounded
  refine ⟨r, fun U => ?_⟩
  rw [← deg_push i.hom U, ← WithBot.coe_le_coe]
  exact (K.deg_bound _).trans (hr _)

lemma Bundle.usc (b : Bundle X) (r : ℝ) :
    IsClosed {u | ∃ U : Subobject X, U.fmap K.η = u ∧ r ≤ K.deg U} := by
  obtain ⟨A, ⟨i⟩⟩ := b.exists_iso
  have e (u : Subobject (K.η.obj X)) :
      (∃ U : Subobject X, U.fmap K.η = u ∧ r ≤ K.deg U) ↔
      ↑r ≤ A.dg (u.push (K.η.map i.hom)) := by
    rw [← K.realized]
    constructor
    · rintro ⟨U, rfl, h⟩
      exact ⟨U.push i.hom, Subobject.fmap_push .., by rwa [deg_push]⟩
    · rintro ⟨V, e, h⟩
      refine ⟨V.push i.inv, ?_, by rwa [deg_push]⟩
      rw [Subobject.fmap_push, e, ← Subobject.push_comp, ← K.η.map_comp,
        Iso.hom_inv_id, K.η.map_id, Subobject.push_id]
  simp only [e]
  exact (A.dg.closed r).preimage (continuous_push _)

def Neutral (X : K.C) : Prop := Bundle X ∧ K.deg X = 0 ∧ ∀ U : Subobject X, K.deg U ≤ 0

lemma Neutral.of_iso (i : X ≅ Y) (h : Neutral Y) : Neutral X := by
  refine ⟨h.1.sub i.hom, (deg_iso i).trans h.2.1, fun U => ?_⟩
  rw [← deg_push i.hom U]
  exact h.2.2 _

lemma neutral_j (K : Seed s) (A : Interval s) :
    Neutral (K.j.obj A) ↔ A.d = 0 ∧ ∀ u, A.dg u ≤ ↑(0:ℝ) := by
  rw [Neutral, deg_j, and_iff_right (K.bundle_j A), and_congr_right_iff]
  intro _
  constructor
  · intro h u
    by_cases hu : A.dg.Rat u
    · obtain ⟨U, _, e⟩ := K.realize hu
      rw [hu.ge_iff, ← e]
      exact h U
    · rw [not_not.mp hu]; exact bot_le
  · exact fun h U => WithBot.coe_le_coe.mp ((K.deg_bound U).trans (h _))

end Seed
end Envelope
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
