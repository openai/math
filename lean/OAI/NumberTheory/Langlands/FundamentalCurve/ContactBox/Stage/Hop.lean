module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.ShapeBounds

/-!
# Prefix steps on stages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] {I C : Type}
    (X Y : Stage K I C)

/-- Prefix map taking `c` to restriction of `d`. -/
structure Hop (i : I) (s t : ℝ) (c : Light K → X.L) (d : Light K → Y.L) where
  lift : LatticeHom X.L Y.L
  gaps (x y) : t * gap (lift x) (lift y) = s * gap x y
  zero : Y.axis i 0 = ⊥
  bot : lift ⊥ = ⊥
  top : lift ⊤ = Y.axis i s
  lit (g) : lift (X.lit g) = Y.lit g ⊓ lift ⊤
  beam (F) : lift (c F) = d F ⊓ lift ⊤

structure Match (c : Light K → X.L) (d : Light K → Y.L) where
  iso : X.L ≃o Y.L
  gaps (x y) : gap (iso x) (iso y) = gap x y
  lit (g) : iso (X.lit g) = Y.lit g
  beam (F) : iso (c F) = d F

variable {X Y} {X' Y' : Stage K I C} {i : I} {s t : ℝ} {c d c' d'}

def Hop.matches (h : X.Hop Y i s t c d) (f : X.Match X' c c') (g : Y.Match Y' d d') :
    X'.Hop Y' i s t c' d' where
  lift :=
    { toFun := fun x => g.iso (h.lift (f.iso.symm x))
      map_sup' := by intros; rw [map_sup,map_sup,map_sup]
      map_inf' := by intros; rw [map_inf,map_inf,map_inf] }
  gaps x y := by
    obtain ⟨_,rfl⟩ := f.iso.surjective x
    obtain ⟨_,rfl⟩ := f.iso.surjective y
    change t * gap (g.iso (h.lift (f.iso.symm _))) (g.iso (h.lift (f.iso.symm _))) = _
    rw [g.gaps, h.gaps,f.gaps,f.iso.symm_apply_apply,f.iso.symm_apply_apply]
  zero := by rw [axis, ← g.lit, show Y.lit _ = _ from h.zero,map_bot]
  bot := by
    change g.iso (h.lift (f.iso.symm ⊥)) = _
    rw [map_bot,h.bot,map_bot]
  top := by
    change g.iso (h.lift (f.iso.symm ⊤)) = _
    rw [map_top,h.top]
    exact g.lit _
  lit k := by
    change g.iso (h.lift (f.iso.symm (X'.lit k))) = _ ⊓ g.iso (h.lift (f.iso.symm ⊤))
    rw [map_top, ← f.lit, f.iso.symm_apply_apply,h.lit,map_inf,g.lit]
  beam F := by
    change g.iso (h.lift (f.iso.symm (c' F))) = _ ⊓ g.iso (h.lift (f.iso.symm ⊤))
    rw [map_top, ← f.beam, f.iso.symm_apply_apply,h.beam,map_inf,g.beam]

def Hop.slice [Fintype I] {u w : Shape I} {R : u.Slice w}
    (h : X.Hop Y R.i (u R.i) (w R.i) c d) (r : R.a = 0) :
    X.Slice Y R where
  map := h.lift
  gaps x y := by
    have e := congrArg ((w.vol / w R.i) * ·) (h.gaps x y)
    rw [← mul_assoc,div_mul_cancel₀ _ (w.pos _).ne', ← R.vol_div, ← mul_assoc,
      div_mul_cancel₀ _ (u.pos _).ne'] at e
    exact e
  bot := by rw [r,h.bot,h.zero]
  top := by rw [h.top, ← R.width,r,sub_zero]
  lit g := by
    have e : g.bySlice R = g := by cases g <;> simp [Seed.bySlice,Shape.Slice.shift,r]
    rw [h.lit,h.bot,e,bot_sup_eq]

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage
