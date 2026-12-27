module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandCore

/-!
Cartesian squares for lands.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Moon

open Land

variable {P X Y Z : Land}

namespace Land

def carrier : Land ⥤ Scheme where
  obj := Land.scm
  map := Arrow.scm
  map_id := id_scm
  map_comp := comp_scm

instance : carrier.Faithful where
  map_injective := arrow_ext

instance : carrier.Full where
  map_surjective := exists_arrow

instance (f : X ⟶ Y) [IsIso f] : IsIso f.scm :=
  carrier.map_isIso f

theorem isIso_iff_scm (f : X ⟶ Y) : IsIso f ↔ IsIso f.scm := by
  constructor
  · intro
    infer_instance
  · intro h
    have : IsIso (carrier.map f) := h
    exact isIso_of_reflects_iso f carrier

instance (f : X.scm ⟶ Y.scm) [IsIso f] : IsIso (arrow f : X ⟶ Y) := by
  rw [isIso_iff_scm, arrow_scm]
  infer_instance

theorem mono_of_scm (f : X ⟶ Y) [Mono f.scm] : Mono f := by
  constructor
  intro W a b h
  refine arrow_ext ((cancel_mono f.scm).mp ?_)
  rw [← comp_scm, ← comp_scm, h]

theorem injective_of_mono (f : X ⟶ Y) [Mono f] : Function.Injective f := by
  rintro ⟨c,x⟩ ⟨d,y⟩ h
  obtain rfl : c = d := congrArg Pt.color h
  change Pt.mk c (x ≫ f) = Pt.mk c (y ≫ f) at h
  have h' : x = y := (cancel_mono f).mp (by injection h)
  subst y
  rfl

end Land

/-- Cartesian square (pullback as schemes). -/
structure PB (a : P ⟶ X) (b : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) : Prop extends
    IsPullback a b f g where
  scm : IsPullback a.scm b.scm f.scm g.scm

variable {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

theorem scm_sq (w : a ≫ f = b ≫ g) :
    a.scm ≫ f.scm = b.scm ≫ g.scm := by rw [← comp_scm, ← comp_scm, w]

namespace PB

theorem of_scm (h : IsPullback a.scm b.scm f.scm g.scm) : PB a b f g :=
  ⟨IsPullback.of_map_of_faithful carrier h, h⟩

theorem flip (h : PB a b f g) : PB b a g f :=
  of_scm h.scm.flip

theorem of_horiz_isIso [IsIso a] [IsIso g] (w : a ≫ f = b ≫ g) : PB a b f g :=
  of_scm (IsPullback.of_horiz_isIso ⟨scm_sq w⟩)

theorem of_vert_isIso [IsIso b] [IsIso f] (w : a ≫ f = b ≫ g) : PB a b f g :=
  (of_horiz_isIso w.symm).flip

theorem id_horiz (f : X ⟶ Y) : PB (𝟙 X) f f (𝟙 Y) :=
  of_horiz_isIso rfl

theorem id_vert (f : X ⟶ Y) : PB f (𝟙 X) (𝟙 Y) f :=
  of_vert_isIso rfl

variable {V W : Land}

section

variable {s : Y ⟶ V} {t : Z ⟶ W} {u : V ⟶ W}

theorem paste_vert (h : PB a b f g) (k : PB g s t u) :
    PB a (b ≫ s) (f ≫ t) u := by
  apply of_scm
  rw [comp_scm, comp_scm]
  exact h.scm.paste_vert k.scm

theorem of_bot (h : PB a (b ≫ s) (f ≫ t) u) (w : a ≫ f = b ≫ g)
    (k : PB g s t u) : PB a b f g := by
  have hh := h.scm
  rw [comp_scm, comp_scm] at hh
  exact of_scm (hh.of_bot (scm_sq w) k.scm)

end

section

variable {s : X ⟶ V} {t : Z ⟶ W} {u : V ⟶ W}

theorem paste_horiz (h : PB a b f g) (k : PB s f u t) :
    PB (a ≫ s) b u (g ≫ t) :=
  (h.flip.paste_vert k.flip).flip

theorem of_right (h : PB (a ≫ s) b u (g ≫ t)) (w : a ≫ f = b ≫ g)
    (k : PB s f u t) : PB a b f g :=
  (h.flip.of_bot w.symm k.flip).flip

end

theorem apply (h : PB a b f g) (p : P.Pt) : f (a p) = g (b p) := by
  rw [← comp_apply, ← comp_apply, h.w]

theorem exists_pt (h : PB a b f g) (x : X.Pt) (y : Y.Pt)
    (w : f x = g y) : ∃ p : P.Pt, a p = x ∧ b p = y := by
  obtain ⟨c,x⟩ := x
  obtain ⟨d,y⟩ := y
  obtain rfl : c = d := congrArg Pt.color w
  change Pt.mk c (x ≫ f) = Pt.mk c (y ≫ g) at w
  obtain ⟨p,pa,pb⟩ := h.exists_lift x y (by injection w)
  exact ⟨⟨c,p⟩, congrArg (Pt.mk c) pa, congrArg (Pt.mk c) pb⟩

theorem pt_ext (h : PB a b f g) {p q : P.Pt}
    (ha : a p = a q) (hb : b p = b q) : p = q := by
  obtain ⟨c,p⟩ := p
  obtain ⟨d,q⟩ := q
  obtain rfl : c = d := congrArg Pt.color ha
  change Pt.mk c (p ≫ a) = Pt.mk c (q ≫ a) at ha
  change Pt.mk c (p ≫ b) = Pt.mk c (q ≫ b) at hb
  exact congrArg _ (h.hom_ext (by injection ha) (by injection hb))

end PB

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
