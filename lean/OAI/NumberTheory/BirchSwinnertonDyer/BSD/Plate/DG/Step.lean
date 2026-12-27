module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Decal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.SES

/-!
# A filtration step of a short exact sequence

We consider triples s,t,u of subcomplexes of a short exact
sequence A,B,C forming a short exact sequence themselves.
By diagram chase with the two long exact sequences:

* If u adapted, H(A) → H(B) strict.
* If s adapted, H(B) → H(C) strict.
* If s and u adapted and H(C) → H(A) strict, t adapted.

Here strict refers to the induced filtrations on cohomology.
No scalars needed.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Plate.DG

variable {A B C : DG} {i j k : ℤ}

/-- Weak strictness of a function on a pair of filtration steps. -/
def Back (f : A → B) (s : A.Sub) (t : B.Sub) : Prop :=
  ∀ x, f x ∈ t → ∃ y ∈ s, f y = f x

theorem Back.top (f : A → B) (t : B.Sub) : Back f ⊤ t :=
  fun x _ => ⟨x, Sub.mem_top, rfl⟩

theorem Back.bot (f : A.Hom B k) (s : A.Sub) : Back f s ⊥ :=
  fun x hx => ⟨0,s.zero_mem,by rw [map_zero,Sub.mem_bot.mp hx]⟩

/-- Step of a filtered short exact sequence. The conditions at
the step, without the exactness hypothesis on the underlying sequence. -/
structure ExactStep (f : A.Hom B) (g : B.Hom C) (s : A.Sub) (t : B.Sub) (u : C.Sub) : Prop where
  pull (x) : f x ∈ t ↔ x ∈ s
  push : t.map g = u

variable {s : A.Sub} {t : B.Sub} {u : C.Sub}

namespace ExactStep

variable {f : A.Hom B} {g : B.Hom C}

variable (h : ExactStep f g s t u)

include h

theorem left : ∀ x ∈ s, f x ∈ t := fun x => (h.pull x).mpr

theorem right : ∀ x ∈ t, g x ∈ u :=
  fun _ hx => h.push ▸ ⟨_,hx,rfl⟩

theorem ses (e : SES f g) :
    SES (f.restrict s t h.left) (g.restrict t u h.right) where
  injective _ _ xy := Sub.dg_ext (e.injective (congrArg t.ι xy))
  exact y := by
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := (e.exact y).mp (congrArg u.ι hy)
      exact ⟨⟨x,(h.pull x).mp (hx.symm ▸ y.property)⟩,Sub.dg_ext hx⟩
    · rintro ⟨x,rfl⟩
      exact Sub.dg_ext (e.zero x)
  surjective z := by
    obtain ⟨y,hy,gy⟩ := show (z : C) ∈ t.map g from h.push.symm ▸ z.property
    exact ⟨⟨y,hy⟩,Sub.dg_ext gy⟩

theorem δ_eq (e : SES f g) (z) :
    e.δ (u.ι.H z) = s.ι.H ((h.ses e).δ z) := by
  simpa using (h.ses e).triangle.naturality e.triangle s.ι t.ι u.ι
    (fun _ => rfl) (fun _ => rfl) z

theorem δ_mem (e : SES f g) {z} (hz : z ∈ u.hIm) :
    e.δ z ∈ s.hIm := by
  obtain ⟨z,rfl⟩ := hz
  exact ⟨_,(h.δ_eq e z).symm⟩

private theorem left_range (e : SES f g) (hu : u.Adapted) (y)
    (hy : g.H (t.ι.H y) = 0) :
    y ∈ Set.range (f.restrict s t h.left).H :=
  ((h.ses e).les.middle y).mp (hu (by rw [map_zero,← g.H_restrict,hy]))

theorem left_back (e : SES f g) (hu : u.Adapted) :
    Back f.H s.hIm t.hIm := by
  rintro x ⟨y,ey⟩
  obtain ⟨w,rfl⟩ := h.left_range e hu y (by rw [ey]; exact e.les.middle.apply_apply_eq_zero x)
  exact ⟨s.ι.H w,⟨_,rfl⟩,(f.H_restrict s t h.left w).trans ey⟩

theorem right_back (e : SES f g) (hs : s.Adapted) :
    Back g.H t.hIm u.hIm := by
  rintro y ⟨z,ez⟩
  obtain ⟨w,rfl⟩ := ((h.ses e).les.right z).mp
    (hs (by rw [map_zero,← h.δ_eq e,ez]; exact e.les.right.apply_apply_eq_zero y))
  exact ⟨t.ι.H w,⟨_,rfl⟩,(g.H_restrict t u h.right w).trans ez⟩

theorem adapted (e : SES f g) (hs : s.Adapted) (hu : u.Adapted)
    (hd : Back e.δ u.hIm s.hIm) : t.Adapted := by
  rw [Sub.Adapted,injective_iff_map_eq_zero]
  intro y ey
  obtain ⟨x,rfl⟩ := h.left_range e hu y (by rw [ey,map_zero])
  obtain ⟨z,ez⟩ := (e.les.left (s.ι.H x)).mp ((f.H_restrict ..).trans ey)
  obtain ⟨_,⟨w,rfl⟩,ew⟩ := hd z ⟨x,ez.symm⟩
  exact ((h.ses e).les.left x).mpr ⟨w,hs (by rw [← h.δ_eq e,ew,ez])⟩

end ExactStep

/-! ## Checking strictness in each degree -/

namespace Back

variable {f : A.Hom B}

theorem of_deg (h : ∀ i x, A.Deg i x → f x ∈ t → ∃ y ∈ s, f y = f x) :
    Back f s t := by
  intro x hx
  refine (s.map f).mem_iff_parts.mpr fun i => ?_
  rw [f.part_apply₀]
  exact h i _ (deg_part ..) (by rw [← f.part_apply₀]; exact t.part_mem hx i)

theorem lift_deg (h : Back f s t) {x} (dx : A.Deg i x) (hx : f x ∈ t) :
    ∃ y ∈ s, A.Deg i y ∧ f y = f x := by
  obtain ⟨y,hy,e⟩ := h x hx
  exact ⟨_,s.part_mem hy i,deg_part ..,by rw [← f.part_apply₀,e,(f.deg₀ dx).eq]⟩

variable {W : ℤ → A.Sub} {X : ℤ → B.Sub} {p : A.H.Hom B.H} {n : ℤ}

theorem decal (h : ∀ i, Back p (W i).hIm (X i).hIm) :
    Back p (A.decal W n) (B.decal X n) := by
  refine of_deg (fun i x dx hx => ?_)
  obtain ⟨y,hy,dy,e⟩ := (h _).lift_deg dx ((p.deg₀ dx).mem_decal.mp hx)
  exact ⟨y,dy.mem_decal.mpr hy,e⟩

theorem decal_inf {s : A.H.Sub} {t : B.H.Sub}
    (h : ∀ i, Back p ((W i).hIm ⊓ s) ((X i).hIm ⊓ t)) :
    Back p (A.decal W n ⊓ s) (B.decal X n ⊓ t) := by
  refine of_deg (fun i x dx hx => ?_)
  obtain ⟨y,hy,dy,e⟩ := (h _).lift_deg dx ⟨(p.deg₀ dx).mem_decal.mp hx.1,hx.2⟩
  exact ⟨y,⟨dy.mem_decal.mpr hy.1,hy.2⟩,e⟩

theorem decal_cleaved (cut : ∀ i, W i = ⊤ ∨ X i = ⊥) :
    Back p (A.decal W n) (B.decal X n) := by
  refine decal (fun i => ?_)
  rcases cut i with e|e
  · rw [e,Sub.hIm_top]; exact top _ _
  · rw [e,Sub.hIm_bot]; exact bot _ _

theorem decal_inf_cleaved (cut : ∀ i, W i = ⊤ ∨ X i = ⊥)
    {s : A.H.Sub} {t : B.H.Sub} (h : Back p s t) :
    Back p (A.decal W n ⊓ s) (B.decal X n ⊓ t) := by
  refine decal_inf (fun i => ?_)
  rcases cut i with e|e
  · rw [e,Sub.hIm_top,top_inf_eq]; exact fun x hx => h x hx.2
  · rw [e,Sub.hIm_bot,bot_inf_eq]; exact bot _ _

end Back
end BSD.Plate.DG

end OAI.NumberTheory.BirchSwinnertonDyer
