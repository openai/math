module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Frame

/-!
# Transport under lattice isomorphisms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open BSD.SharedCat Set
open scoped NNReal

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
  {Y : Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
  {Z : Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]

namespace Degree

/-- An order isomorphism preserves length and degree. -/
structure Iso (D : Degree X) (E : Degree Y) (f : X ≃o Y) : Prop where
  size_eq x : size (f x) = size x
  deg_eq x : E (f x) = D x

namespace Iso

variable {D : Degree X} {E : Degree Y} {f : X ≃o Y} (e : D.Iso E f)
include e

theorem symm : E.Iso D f.symm where
  size_eq y := by rw [← e.size_eq, f.apply_symm_apply]
  deg_eq y := by rw [← e.deg_eq, f.apply_symm_apply]

theorem trans {G : Degree Z} {g : Y ≃o Z} (e' : E.Iso G g) :
    D.Iso G (f.trans g) where
  size_eq x := (e'.size_eq (f x)).trans (e.size_eq x)
  deg_eq x := (e'.deg_eq (f x)).trans (e.deg_eq x)

omit e in
theorem refl (D : Degree X) : D.Iso D (OrderIso.refl _) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem rat (x : X) : E.Rat (f x) ↔ D.Rat x := by rw [Rat, e.deg_eq]; rfl

theorem val_eq (x : X) : E.val (f x) = D.val x := by rw [val, e.deg_eq]; rfl

theorem size_top : size (⊤ : Y) = size (⊤ : X) := by rw [← map_top f, e.size_eq]

theorem val_top : E.val ⊤ = D.val ⊤ := by rw [← map_top f, e.val_eq]

private theorem call_le' (s : ℝ) : D.call s ≤ E.call s := by
  refine D.call_le fun x hx ↦ ?_
  rw [← e.size_eq, ← e.val_eq]
  exact le_call ((e.rat x).mpr hx) s

theorem call_eq (s : ℝ) : E.call s = D.call s :=
  (e.symm.call_le' s).antisymm (e.call_le' s)

theorem put_eq (s : ℝ) : E.put s = D.put s := by
  rw [put,put,e.call_eq,e.val_top,e.size_top]

theorem score_eq (p : Tilt X) (x : X) :
    (p.via f).score (f x) = p.score x := by
  induction p with
  | nil => rfl
  | cons i p ih => rw [Tilt.via_cons,Tilt.score_cons,Tilt.score_cons,ih, ← map_inf, e.size_eq]

theorem tilt (p : Tilt X) :
    (D.tilt p).Iso (E.tilt (p.via f)) f where
  size_eq := e.size_eq
  deg_eq x := by rw [tilt_apply, tilt_apply, e.deg_eq, e.score_eq]

theorem untilt (q : Tilt Y) :
    (D.tilt (q.via f.symm)).Iso (E.tilt q) f :=
  (e.symm.tilt q).symm

theorem law_eq [CompleteSpace X] [CompleteSpace Y] : E.law = D.law :=
  E.law_eq D.integrable (by intro s; rw [integral_call,e.call_eq])

end Iso
end Degree

namespace Frame
variable {D : Degree X} {E : Degree Y} {P : Degree Z}
  {l : X → Z} {r : Y → Z}

/-- Transport a frame along three isomorphisms. -/
theorem iso
    {X' : Type*} [Lattice X'] [BoundedOrder X'] [MetricSpace X'] [LengthLattice X']
    {Y' : Type*} [Lattice Y'] [BoundedOrder Y'] [MetricSpace Y'] [LengthLattice Y']
    {Z' : Type*} [Lattice Z'] [BoundedOrder Z'] [MetricSpace Z'] [LengthLattice Z']
    [CompleteSpace Y] [CompleteSpace Y']
    {D' : Degree X'} {E' : Degree Y'} {P' : Degree Z'}
    {l' : X' → Z'} {r' : Y' → Z'}
    {f : X ≃o X'} {g : Y ≃o Y'} {h : Z ≃o Z'}
    (F : Frame D E P l r)
    (ef : D.Iso D' f) (eg : E.Iso E' g) (eh : P.Iso P' h)
    (hl : ∀ x, h (l x) = l' (f x))
    (hr : ∀ y, h (r y) = r' (g y)) :
    Frame D' E' P' l' r' where
  l_inf := f.surjective.forall.mpr fun x ↦ f.surjective.forall.mpr fun y ↦ by
    rw [← map_inf, ← hl, ← hl, ← hl, F.l_inf, map_inf]
  l_sup := f.surjective.forall.mpr fun x ↦ f.surjective.forall.mpr fun y ↦ by
    rw [← map_sup, ← hl, ← hl, ← hl, F.l_sup, map_sup]
  l_top := by rw [← map_top f, ← hl, F.l_top, map_top]
  r_inf := g.surjective.forall.mpr fun x ↦ g.surjective.forall.mpr fun y ↦ by
    rw [← map_inf, ← hr, ← hr, ← hr, F.r_inf, map_inf]
  r_sup := g.surjective.forall.mpr fun x ↦ g.surjective.forall.mpr fun y ↦ by
    rw [← map_sup, ← hr, ← hr, ← hr, F.r_sup, map_sup]
  r_top := by rw [← map_top g, ← hr, F.r_top, map_top]
  rect := f.surjective.forall.mpr fun x ↦ g.surjective.forall.mpr fun y ↦ by
    rw [← hl, ← hr, ← map_inf, eh.size_eq, ef.size_eq, eg.size_eq, F.rect]
  lower_l := f.surjective.forall.mpr fun x hx ↦ by
    rw [← hl, eh.deg_eq, ef.size_eq, eg.size_top, ef.val_eq, eg.val_top]
    exact F.lower_l _ ((ef.rat _).mp hx)
  lower_r := g.surjective.forall.mpr fun y hy ↦ by
    rw [← hr, eh.deg_eq, eg.size_eq, ef.size_top, eg.val_eq, ef.val_top]
    exact F.lower_r _ ((eg.rat _).mp hy)
  upper p q s := by
    have lh : h.symm ∘ l' = l ∘ f.symm := by
      funext x
      obtain ⟨x,rfl⟩ := f.surjective x
      simp [← hl]
    have rh : h.symm ∘ r' = r ∘ g.symm := by
      funext y
      obtain ⟨y,rfl⟩ := g.surjective y
      simp [← hr]
    rw [(eh.untilt _).call_eq, Tilt.via_append,Tilt.via_via,Tilt.via_via,lh,rh,
      ← Tilt.via_via, ← Tilt.via_via]
    simp only [Degree.conv, (ef.untilt p).call_eq, (eg.untilt q).law_eq]
    exact F.upper _ _ _

end Frame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
