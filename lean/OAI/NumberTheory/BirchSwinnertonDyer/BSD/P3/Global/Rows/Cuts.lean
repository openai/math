module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Rows
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Cuts on arrays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open BirchSwinnertonDyer.CategoryTheory.Subobject (MapsTo mapsTo_iff_le_pull mapsTo_iff_zero)

variable {C : Type*} [Category* C] [Abelian C]

namespace Rows

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
variable {X Y V W : C} (r : Rows ι X V)

/-- Repeat a cut in array coordinates. -/
def cut (S : Subobject V) : Subobject X :=
  Finset.univ.inf fun i => S.pull (r.π i)

theorem le_cut {S : Subobject V} {T : Subobject X} :
    T ≤ r.cut S ↔ ∀ i, MapsTo (r.π i) T S := by
  simp [cut, mapsTo_iff_le_pull]

theorem cut_π (S : Subobject V) (i) : MapsTo (r.π i) (r.cut S) S :=
  r.le_cut.mp le_rfl i

theorem maps_cut {S : Subobject V} {T : Subobject Y} {f : Y ⟶ X} :
    MapsTo f T (r.cut S) ↔ ∀ i, MapsTo (f ≫ r.π i) T S := by
  simp only [MapsTo.comp_push]
  exact r.le_cut

theorem cut_ι (S : Subobject V) (i) : MapsTo (r.ι' i) S (r.cut S) := by
  refine r.maps_cut.mpr fun j => ?_
  by_cases h : i = j
  · rw [h, ι_π]; exact .id _
  · rw [ι_π_ne _ h]; exact .zero ..

theorem cut_le {S : Subobject V} {T : Subobject X} :
    r.cut S ≤ T ↔ ∀ i, MapsTo (r.ι' i) S T := by
  refine ⟨fun h i => (r.cut_ι _ i).mono_right h, fun h => ?_⟩
  apply MapsTo.id_iff.mp
  rw [← r.total, mapsTo_iff_zero, Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_eq_zero (fun i _ => ((r.cut_π S i).comp (h i)).condition)

theorem cut_maps {S : Subobject V} {T : Subobject Y} {f : X ⟶ Y} :
    MapsTo f (r.cut S) T ↔ ∀ i, MapsTo (r.ι' i ≫ f) S T := by
  simp only [MapsTo.comp_pull]
  rw [mapsTo_iff_le_pull, cut_le]

theorem cut_mono : Monotone r.cut :=
  fun _ _ h => r.le_cut.mpr (fun i => (r.cut_π _ i).mono_right h)

@[simp] theorem cut_top : r.cut ⊤ = ⊤ := top_unique (r.le_cut.mpr fun _ => .top ..)

@[simp] theorem cut_bot : r.cut ⊥ = ⊥ := bot_unique (r.cut_le.mpr fun _ => .bot ..)

@[simp] theorem cut_sup (S T : Subobject V) :
    r.cut (S ⊔ T) = r.cut S ⊔ r.cut T := by
  refine le_antisymm (r.cut_le.mpr ?_) (sup_le (r.cut_mono le_sup_left) (r.cut_mono le_sup_right))
  exact fun i => (r.cut_ι S i).sup (r.cut_ι T i)

@[simp] theorem cut_inf (S T : Subobject V) :
    r.cut (S ⊓ T) = r.cut S ⊓ r.cut T := by
  refine le_antisymm (le_inf (r.cut_mono inf_le_left) (r.cut_mono inf_le_right)) (r.le_cut.mpr ?_)
  exact fun i => (r.cut_π S i).inf (r.cut_π T i)

@[simp] theorem cut_finset_sup {α : Type*} (s : Finset α) (p : α → Subobject V) :
    r.cut (s.sup p) = s.sup (fun i => r.cut (p i)) := by
  classical
  induction s using Finset.induction_on <;> simp_all

@[simp] theorem unit_cut (S : Subobject V) : (unit V).cut S = S :=
  le_antisymm ((unit V).cut_le.mpr fun _ => MapsTo.id _) ((unit V).le_cut.mpr fun _ => MapsTo.id _)

namespace Matches

variable {r} {s : Rows ι Y W} {f : X ⟶ Y} {g : V ⟶ W} (h : r.Matches s f g)

include h

theorem maps {S : Subobject V} {T : Subobject W} (e : MapsTo g S T) :
    MapsTo f (r.cut S) (s.cut T) :=
  s.maps_cut.mpr fun i => by rw [h.π]; exact (r.cut_π S i).comp e

theorem push (S : Subobject V) :
    (r.cut S).push f = s.cut (S.push g) := by
  refine le_antisymm (h.maps (.push ..)).push_le (s.cut_le.mpr fun i => ?_)
  rw [← MapsTo.comp_push, ← h.ι']
  exact (r.cut_ι S i).comp (.push ..)

theorem pull (T : Subobject W) :
    (s.cut T).pull f = r.cut (T.pull g) := by
  refine le_antisymm (r.le_cut.mpr fun i => ?_) (h.maps (.pull ..)).le_pull
  rw [← MapsTo.comp_pull, ← h.π]
  exact (MapsTo.pull ..).comp (s.cut_π T i)

theorem image :
    imageSubobject f = s.cut (imageSubobject g) := by
  simpa only [cut_top, Subobject.push_top] using h.push ⊤

theorem kernel :
    kernelSubobject f = r.cut (kernelSubobject g) := by
  simpa only [cut_bot, Subobject.pull_bot] using h.pull ⊥

end Matches

theorem Refines.cut {r : Rows ι X V} {s : Rows κ V W} {t : Rows μ X W} (h : r.Refines t s)
    (T : Subobject W) : t.cut T = r.cut (s.cut T) := by
  obtain ⟨e,h⟩ := h
  refine le_antisymm (r.le_cut.mpr fun i => s.maps_cut.mpr fun j => ?_) (t.le_cut.mpr ?_)
  · rw [h]
    exact t.cut_π ..
  · rintro k
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective k
    rw [← h]
    exact (r.cut_π ..).comp (s.cut_π ..)

/-! ## Coordinates of a repeated cut and its quotient -/


/-- Coordinates on the subobject. -/
def sub (S : Subobject V) : Rows ι (r.cut S : C) (S : C) where
  π i := (r.cut_π S i).restrict
  ι' i := (r.cut_ι S i).restrict
  ι_π i := by simp [← cancel_mono S.arrow]
  ι_π_ne h := by simp [← cancel_mono S.arrow, h]
  total := by
    rw [← cancel_mono (r.cut S).arrow]
    simp [Preadditive.sum_comp, ← Preadditive.comp_sum]

theorem matches_arrow (S : Subobject V) :
    (r.sub S).Matches r (r.cut S).arrow S.arrow :=
  ⟨fun i => (r.cut_π S i).restrict_arrow.symm⟩

/-- Coordinates on the quotient. -/
def quot (S : Subobject V) : Rows ι (r.cut S).quot S.quot where
  π i := (r.cut_π S i).quot
  ι' i := (r.cut_ι S i).quot
  ι_π i := by simp [← cancel_epi S.proj]
  ι_π_ne h := by simp [← cancel_epi S.proj, h]
  total := by
    rw [← cancel_epi (r.cut S).proj]
    simp only [Preadditive.comp_sum, MapsTo.proj_quot_assoc, MapsTo.proj_quot]
    simp only [← Category.assoc, ← Preadditive.sum_comp, total, Category.id_comp, Category.comp_id]

theorem matches_proj (S : Subobject V) :
    r.Matches (r.quot S) (r.cut S).proj S.proj :=
  ⟨fun i => (r.cut_π S i).proj_quot⟩

namespace Matches

variable {Z U : C} {r} {s : Rows ι Y W} {t : Rows ι Z U}
  {f : X ⟶ Y} {g : V ⟶ W} {f' : Y ⟶ Z} {g' : W ⟶ U}

theorem cancel_right (h : s.Matches t f' g') [Mono g']
    (hc : r.Matches t (f ≫ f') (g ≫ g')) :
    r.Matches s f g := by
  refine ⟨fun i => ?_⟩
  rw [← cancel_mono g', Category.assoc, ← h.π, ← Category.assoc, hc.π, Category.assoc]

theorem cancel_left (h : r.Matches s f g) [Epi g]
    (hc : r.Matches t (f ≫ f') (g ≫ g')) :
    s.Matches t f' g' := by
  have := h.epi
  refine ⟨fun i => ?_⟩
  rw [← cancel_epi f, ← Category.assoc, hc.π, h.π_assoc]

end Matches

theorem fmap_cut {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) [F.Additive] (S : Subobject V) :
    (r.cut S).fmap F = (r.fmap F).cut (S.fmap F) :=
  ((r.matches_arrow S).fmap F).image

end Rows

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
