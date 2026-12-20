module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Lin
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Frame

/-!
# Arbitrary reservoirs of axes; padding

All powers, even infinite, have universally constant regular
functions (once the individual curves do). Thus for a line pulled
back from some axes, sections pull from the same axes.

Mechanism: split surjective additive maps of groups. On any fiber
over a point, use a frame to turn a section into a regular function;
this fiber is a retract.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open AG AG.Space CategoryTheory

variable {A : Type} [CommRing A]

namespace AG.Line
variable {X Y : Space A} [X.ProperConnected]

private theorem sect_pt_const [IsLocalRing A] {L : Line (pt A)}
    {s : X.Fn} (hs : s ∈ (L.pull X.toPt).sects)
    (x y : X (LR.self A)) : s x = s y := by
  obtain ⟨t, ht⟩ := ((-L).eval_bijective (Universal.pt A)).2 1
  have reg := Line.mul_mem hs ((-L).comap_mem X.toPt t.property)
  rw [Line.pull_neg, add_neg_cancel] at reg
  have h := reg_const (mem_zero.mp reg) x y
  change s x * t.val (R := LR.self A) () = s y * t.val (R := LR.self A) () at h
  change t.val (R := LR.self A) () = 1 at ht
  simpa only [ht, mul_one] using h

variable [Space.Group X] [Space.Group Y]
  {π : X ⟶ Y} {i : Y ⟶ X} {L : Line Y}

private theorem fiber_const_aux [IsLocalRing A] (hπ : π.Additive) (hi : i ≫ π = 𝟙 _)
    {s : X.Fn} (hs : s ∈ (L.pull π).sects)
    {x y : X (LR.self A)} (he : π x = π y) : s x = s y := by
  let p : pt A ⟶ Y := ofValue (π x)
  let e : X ⟶ X := 𝟙 X - (π ≫ i) + (X.toPt ≫ p ≫ i)
  have heπ : e ≫ π = X.toPt ≫ p := by
    simp only [e, hπ.add_comp, hπ.sub_comp, Category.assoc, hi, Category.id_comp,
      Category.comp_id, sub_self, zero_add]
  have hfix (z : X (LR.self A)) (hz : π x = π z) : e z = z := by
    change z - i (π z) + i (value (ofValue (π x))) = z
    rw [value_ofValue, hz, sub_add_cancel]
  have h := (L.pull π).comap_mem e hs
  rw [← pull_comp, heπ, pull_comp] at h
  have hc : s (e x) = s (e y) := sect_pt_const h x y
  rwa [hfix x rfl, hfix y he] at hc

theorem fiber_const (hπ : π.Additive) (hi : i ≫ π = 𝟙 _)
    {s : X.Fn} (hs : s ∈ (L.pull π).sects)
    {R} {x y : X R} (he : π x = π y) : s x = s y := by
  induction R using LR.induction_self with
  | step B f =>
    exact fiber_const_aux (L := L.base f) (hπ.base f)
      (show i.base f ≫ π.base f = _ from congrArg (fun u => Hom.base u f) hi)
      ((L.pull π).extend_mem f hs) (x := x) (y := y) he

theorem split_comap (hπ : π.Additive) (hi : i ≫ π = 𝟙 _)
    {s : X.Fn} (hs : s ∈ (L.pull π).sects) :
    π.comap (i.comap s) = s :=
  Fn.ext _ _ fun x => fiber_const hπ hi hs (x := i (π x)) (by
    change (i ≫ π) _ = _
    rw [hi]; rfl)

theorem Γpull_bijective_of_split (L : Line Y) (hπ : π.Additive) (hi : i ≫ π = 𝟙 _) :
    Function.Bijective (L.Γpull π) := by
  constructor
  · intro s t he
    have h := congrArg (fun u => i.comap (Subtype.val u)) he
    change (i ≫ π).comap s.val = (i ≫ π).comap t.val at h
    rw [hi] at h
    exact Subtype.ext h
  · intro s
    have h := (L.pull π).comap_mem i s.property
    rw [← pull_comp, hi, pull_id] at h
    exact ⟨⟨_, h⟩, Subtype.ext (split_comap hπ hi s.property)⟩

end AG.Line

namespace Curve
variable (E : Curve) [E.Smooth A] {ι κ : Type} (c : ι → Color)

/-! ## Padding -/

section
variable (A)

open scoped Classical in
/-- Zero padding along an injection. -/
@[no_expose] def pad (f : κ → ι) : E.powX A (c ∘ f) ⟶ E.powX A c :=
  Hom.pi fun i => if h : ∃ j, f j = i then E.axisAt A (c i) (c ∘ f) h.choose else 0

variable {f : κ → ι}

open scoped Classical in
private theorem pad_axis_eq (i : ι) :
    E.pad A c f ≫ E.axis A c i =
      if h : ∃ j, f j = i then E.axisAt A (c i) (c ∘ f) h.choose else 0 := by
  unfold pad; rfl

theorem pad_additive (f : κ → ι) : (E.pad A c f).Additive := by
  refine E.additive_axes_iff.mpr fun i => ?_
  rw [pad_axis_eq]
  split
  · exact E.axisAt_additive ..
  · exact .zero

theorem pad_axis (hf : Function.Injective f) (j : κ) :
    E.pad A c f ≫ E.axis A c (f j) = E.axis A (c ∘ f) j := by
  have h : ∃ k, f k = f j := ⟨j,rfl⟩
  rw [pad_axis_eq, dite_eq_left h, hf h.choose_spec]
  exact E.axisAt_self ..

theorem pad_axis_of_notMem {i : ι} (hi : i ∉ Set.range f) :
    E.pad A c f ≫ E.axis A c i = 0 := by
  change ¬∃ j, f j = i at hi
  rw [pad_axis_eq, dite_eq_right hi]

theorem pad_axes (hf : Function.Injective f) :
    E.pad A c f ≫ E.axes A c f = 𝟙 _ :=
  axes_ext fun j => E.pad_axis A c hf j

theorem axes_pad (hf : Function.Bijective f) :
    E.axes A c f ≫ E.pad A c f = 𝟙 _ := by
  apply axes_ext; intro i; obtain ⟨j,rfl⟩ := hf.2 i
  rw [Category.assoc, E.pad_axis A c hf.1]; rfl

theorem pad_apply (hf : Function.Injective f)
    {R} (x : E.powX A (c ∘ f) R) (j : κ) :
    E.pad A c f x (f j) = x j :=
  congrArg (fun v => Hom.app v x) (E.pad_axis A c hf j)

theorem pad_apply_of_notMem {i : ι} (hi : i ∉ Set.range f)
    {R} (x : E.powX A (c ∘ f) R) :
    E.pad A c f x i = 0 :=
  congrArg (fun v => Hom.app v x) (E.pad_axis_of_notMem A c hi)

end

theorem base_pad (f : κ → ι) {B : Type} [CommRing B] [E.Smooth B] (φ : A →+* B) :
    (E.pad A c f).base φ = E.pad B c f := by
  change (show E.powX B (c ∘ f) ⟶ E.powX B c from (E.pad A c f).base φ) = _
  apply axes_ext; intro i
  rw [pad_axis_eq]
  change (E.pad A c f ≫ E.axis A c i).base φ = _
  rw [pad_axis_eq]
  split
  · exact E.base_axisAt _ _ _ φ
  · rfl

theorem lin_select_adj (I : OptI A) (c : ι → Color)
    [Finite κ] {f : κ → ι} (hf : Function.Injective f) :
    E.lin I c (c ∘ f) (QMat.select f).adj = E.pad A c f := by
  classical
  apply axes_ext; intro i
  by_cases h : i ∈ Set.range f
  · obtain ⟨j, rfl⟩ := h
    rw [E.pad_axis A c hf, E.lin_axis_proj I c (c ∘ f) (j := j)]
    · exact E.axisAt_self ..
    · simp [QMat.select_apply]
    · intro k hk; simp [QMat.select_apply, hf.ne hk]
  · rw [E.pad_axis_of_notMem A c h]
    exact E.lin_axis_of_zero I _ _ fun j => by
      simp [QMat.select_apply, show f j ≠ i by exact fun he => h ⟨j,he⟩]

theorem lin_diagId (I : OptI A) (c : ι → Color) (s : Finset ι) :
    E.lin I c c (QMat.diagId s) = E.axes A c ((↑) : s → ι) ≫ E.pad A c ((↑) : s → ι) := by
  classical
  apply axes_ext; intro i
  rw [lin_axis_diagId, Category.assoc]
  split
  · next h =>
      have h' := E.pad_axis A c Subtype.val_injective (⟨i,h⟩ : s)
      dsimp only at h'
      rw [h']; rfl
  · next h =>
      rw [pad_axis_of_notMem, Hom.comp_zero]
      rintro ⟨j,rfl⟩
      exact h j.property

/-! ## Sections -/

variable [(E.powX A c).ProperConnected] {f : κ → ι}

theorem axes_Γpull_bijective (hf : Function.Injective f) (L : Line (E.powX A (c ∘ f))) :
    Function.Bijective (L.Γpull (E.axes A c f)) :=
  L.Γpull_bijective_of_split (E.axes_additive ..) (E.pad_axes A c hf)

theorem axes_sect (hf : Function.Injective f)
    {L : Line (E.powX A (c ∘ f))} {s : (E.powX A c).Fn}
    (hs : s ∈ (L.pull (E.axes A c f)).sects) :
    (E.axes A c f ≫ E.pad A c f).comap s = s :=
  Line.split_comap (E.axes_additive ..) (E.pad_axes A c hf) hs

theorem axes_sect_apply (hf : Function.Injective f)
    {L : Line (E.powX A (c ∘ f))} {s : (E.powX A c).Fn}
    (hs : s ∈ (L.pull (E.axes A c f)).sects)
    {R} {x y : E.powX A c R} (h : ∀ j, x (f j) = y (f j)) :
    s x = s y :=
  Line.fiber_const (E.axes_additive ..) (E.pad_axes A c hf) hs (funext h)

end Curve
end OAI.NumberTheory.BSD.RADCOM
