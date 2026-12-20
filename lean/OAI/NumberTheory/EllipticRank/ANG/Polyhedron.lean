module

public import OAI.NumberTheory.EllipticRank.Apex.Wind.Faces

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

-- Compare OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Match's Motzkin lemma; using explicit
-- upper/lower indexing here, avoiding that additional dependency.

open Set
open scoped Classical
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Cut out by finitely many linear inequalities. -/
def PolyCone (s : Set A) :=
  ∃ T : Finset (A →L[ℝ] ℝ), ∀ x, x ∈ s ↔ ∀ f ∈ T, f x ≤ 0

namespace PolyCone

lemma half (f : A →L[ℝ] ℝ) : PolyCone {x | f x ≤ 0} :=
  ⟨{f}, by simp⟩

lemma inter {s t : Set A} (h : PolyCone s) (j : PolyCone t) :
    PolyCone (s ∩ t) := by
  obtain ⟨F,h⟩ := h
  obtain ⟨G,j⟩ := j
  exact ⟨F ∪ G, by simp [h,j,or_imp,forall_and]⟩

lemma preimage {s : Set A} (h : PolyCone s) (g : B →L[ℝ] A) :
    PolyCone (g ⁻¹' s) := by
  obtain ⟨F,h⟩ := h
  exact ⟨F.image (·.comp g), by simp [h]⟩

lemma sweep {s : Set A} (h : PolyCone s) (a : A) :
    PolyCone {x | ∃ t : ℝ, x + t • a ∈ s} := by
  obtain ⟨F,h⟩ := h
  let Z := F.filter fun f => f a = 0
  let n (f : A →L[ℝ] ℝ) := -(f a)⁻¹ • f
  let L := (F.filter fun f => f a < 0).image n
  let H := (F.filter fun f => 0 < f a).image n
  refine ⟨Z ∪ Finset.image₂ (· - ·) L H, fun x => ?_⟩
  have neg (t : ℝ) (f : A →L[ℝ] ℝ) (e : f a < 0) :
      f (x + t • a) ≤ 0 ↔ n f x ≤ t := by
    rw [map_add,map_smul]
    simp only [n,smul_apply,smul_eq_mul,neg_mul]
    rw [← mul_neg, ← div_eq_inv_mul, div_le_iff_of_neg e]
    constructor <;> intro hle <;> linarith only [hle]
  have pos (t : ℝ) (f : A →L[ℝ] ℝ) (e : 0 < f a) :
      f (x + t • a) ≤ 0 ↔ t ≤ n f x := by
    rw [map_add,map_smul]
    simp only [n,smul_apply,smul_eq_mul,neg_mul]
    rw [← mul_neg, le_inv_mul_iff₀ e]
    constructor <;> intro hle <;> linarith only [hle]
  constructor
  · rintro ⟨t,m⟩ r hr
    rw [h] at m
    rcases Finset.mem_union.mp hr with z | pair
    · obtain ⟨u,e⟩ := Finset.mem_filter.mp z
      simpa [e] using m _ u
    · obtain ⟨l,ml,g,mg,rfl⟩ := Finset.mem_image₂.mp pair
      simp only [L,H,Finset.mem_image,Finset.mem_filter] at ml mg
      obtain ⟨_,⟨p,hp⟩,rfl⟩ := ml
      obtain ⟨_,⟨q,hq⟩,rfl⟩ := mg
      rw [sub_apply]
      exact sub_nonpos.mpr (((neg t _ hp).mp (m _ p)).trans ((pos t _ hq).mp (m _ q)))
  · intro g
    obtain ⟨t,lo,hi⟩ : ∃ t, (∀ f ∈ L, f x ≤ t) ∧ ∀ f ∈ H, t ≤ f x := by
      rcases L.eq_empty_or_nonempty with e | m
      · obtain ⟨t,j⟩ := (H.image (· x)).bddBelow
        exact ⟨t, by simp [e], fun _ p => j (Finset.mem_image_of_mem _ p)⟩
      refine ⟨L.sup' m (· x), fun f p => Finset.le_sup' (f := (· x)) p, fun f p =>
        Finset.sup'_le _ _ fun r q => ?_⟩
      simpa using g (r-f) (Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨r,q,f,p,rfl⟩))
    refine ⟨t,(h _).mpr fun f m => ?_⟩
    rcases lt_trichotomy (f a) 0 with e|e|e
    · exact (neg t f e).mpr (lo _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨m,e⟩)))
    · simpa [e] using g f (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,e⟩))
    · exact (pos t f e).mpr (hi _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨m,e⟩)))

private lemma span {I : Type} {s : Set A} (h : PolyCone s) (a : I → A)
    (F : Finset I) :
    PolyCone {x | ∃ t : I → ℝ, x + ∑ i ∈ F, t i • a i ∈ s} := by
  induction F using Finset.induction with
  | empty => simpa
  | insert i F m ih =>
    convert ih.sweep (a i) using 1
    ext x
    simp only [mem_ofPred, Finset.sum_insert m, add_assoc]
    refine ⟨fun ⟨t,g⟩ => ⟨_,t,g⟩, fun ⟨v,t,g⟩ => ⟨Function.update t i v,?_⟩⟩
    rw [Function.update_self,
      Finset.sum_congr (g := fun i => t i • a i) rfl (fun j mj => by
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)])]
    exact g

lemma proj {s : Set (A × B)} (h : PolyCone s) [FiniteDimensional ℝ B] :
    PolyCone {x | ∃ y, (x,y) ∈ s} := by
  let b := Module.finBasis ℝ B
  convert (h.span (fun i => ((0 : A),b i)) Finset.univ).preimage
    (ContinuousLinearMap.inl ℝ A B) using 1
  ext x
  have eq (t : Fin (Module.finrank ℝ B) → ℝ) :
      (x,(0:B)) + ∑ i, t i • ((0:A), b i) = (x, ∑ i, t i • b i) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  simp only [mem_ofPred,mem_preimage,ContinuousLinearMap.inl_apply,eq]
  constructor
  · rintro ⟨y,m⟩
    exact ⟨b.repr y, by simpa only [b.sum_repr] using m⟩
  · rintro ⟨_,m⟩; exact ⟨_,m⟩

open Wind

lemma sector {ι : Type} [Fintype ι] (k : Sector ι) : PolyCone k.cone :=
  ⟨k.faces, fun _ => Sector.cone_faces⟩

end PolyCone
end OAI.NumberTheory.EllipticRank.ANG
