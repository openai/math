module

public import OAI.NumberTheory.BSD.C15.Pencil.RectDefs
public import OAI.NumberTheory.BSD.Cat.Grid.RectDefs
public import OAI.NumberTheory.BSD.C14.Box.Stretch
public import OAI.NumberTheory.BSD.Central.Point.Tensor
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.C14.Tape.DMap
import OAI.NumberTheory.BSD.C14.Dual.TensorFlat
import OAI.NumberTheory.BSD.C14.Box.PointSpec
import OAI.NumberTheory.BSD.Central.Point.TensorMaps

/-!
# Rectangle API

Lattice and length formulas, specialization, coherence, and basic naturality.
Prove at points, then specialize to the generic system. Beware that at general points
we only assert the product length formula when one side is specialized. Tensor-image
formulas also need hypotheses in general.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.Mixed.Bank

variable {X : Case} {S : ArithSys} (F : Bank X S) (P : S.A.Point)

section Free

variable (s t r : Shape)

@[gcongr] theorem prect_mono
    {U U' : (P.obj (F.obj s)).DCut} {V V' : (P.obj (F.obj t)).DCut}
    (hu : U ≤ U') (hv : V ≤ V') :
    F.prect P s t r U V ≤ F.prect P s t r U' V' :=
  (P.map (F.split s t r)).dmap_mono (P.dbox_mono _ _ hu hv)

@[simp] theorem prect_bot_left (V : (P.obj (F.obj t)).DCut) :
    F.prect P s t r ⊥ V = ⊥ := by simp [prect]

@[simp] theorem prect_bot_right (U : (P.obj (F.obj s)).DCut) :
    F.prect P s t r U ⊥ = ⊥ := by simp [prect]

theorem continuous_prect : Continuous (Function.uncurry (F.prect P s t r)) :=
  (P.map (F.split s t r)).continuous_dmap.comp (P.continuous_dbox ..)

@[gcongr] theorem rect_mono
    {U U' : (F.obj s).DCut} {V V' : (F.obj t).DCut}
    (hu : U ≤ U') (hv : V ≤ V') :
    F.rect s t r U V ≤ F.rect s t r U' V' :=
  F.prect_mono S.A.genPoint s t r hu hv

@[simp] theorem rect_bot_left (V : (F.obj t).DCut) : F.rect s t r ⊥ V = ⊥ :=
  F.prect_bot_left S.A.genPoint s t r V

@[simp] theorem rect_bot_right (U : (F.obj s).DCut) : F.rect s t r U ⊥ = ⊥ :=
  F.prect_bot_right S.A.genPoint s t r U

theorem continuous_rect : Continuous (Function.uncurry (F.rect s t r)) :=
  F.continuous_prect S.A.genPoint s t r

end Free

/-! ## Lattice and specialization -/

variable {s t r s' t' r' : Shape}

section

variable [SplitAPI] (h : s.Join t r)
include h

theorem dspec_rect (U : (F.obj s).DCut) (V : (F.obj t).DCut) :
    P.dspec (F.obj r) (F.rect s t r U V) =
      F.prect P s t r (P.dspec (F.obj s) U) (P.dspec (F.obj t) V) := by
  rw [prect, ← P.dspec_tens]
  exact (P.dmap_dspec_iso (F.splitIso h) _).symm

section Point

variable (U U' : (P.obj (F.obj s)).DCut) (V V' : (P.obj (F.obj t)).DCut)

theorem split_dcomap_prect :
    (P.map (F.split s t r)).dcomap (F.prect P s t r U V) =
      P.dbox (F.obj s) (F.obj t) U V :=
  (P.mapIso (F.splitIso h)).dcomap_dmap _

theorem prect_top : F.prect P s t r ⊤ ⊤ = ⊤ := by
  rw [prect, P.dbox_top]
  exact map_top (P.mapIso (F.splitIso h)).dmapIso

theorem prect_inf :
    F.prect P s t r (U ⊓ U') (V ⊓ V') =
      F.prect P s t r U V ⊓ F.prect P s t r U' V' := by
  rw [prect, P.dbox_inf]
  exact map_inf (P.mapIso (F.splitIso h)).dmapIso _ _

theorem prect_inf_left :
    F.prect P s t r (U ⊓ U') V =
      F.prect P s t r U V ⊓ F.prect P s t r U' V := by
  rw [← F.prect_inf P h, inf_idem]

theorem prect_inf_right :
    F.prect P s t r U (V ⊓ V') =
      F.prect P s t r U V ⊓ F.prect P s t r U V' := by
  rw [← F.prect_inf P h, inf_idem]

theorem prect_eq_inf :
    F.prect P s t r U V =
      F.prect P s t r U ⊤ ⊓ F.prect P s t r ⊤ V := by
  rw [← F.prect_inf P h, inf_top_eq, top_inf_eq]

theorem len_prect :
    len (F.prect P s t r U V) = len (P.dbox (F.obj s) (F.obj t) U V) :=
  (P.mapIso (F.splitIso h)).len_dmap _

theorem len_prect_dspec_left (U : (F.obj s).DCut) (V : (P.obj (F.obj t)).DCut) :
    len (F.prect P s t r (P.dspec (F.obj s) U) V) = len U * len V := by
  rw [F.len_prect P h, P.len_dbox_dspec_left]

theorem len_prect_dspec_right (V : (F.obj t).DCut) :
    len (F.prect P s t r U (P.dspec (F.obj t) V)) = len U * len V := by
  rw [F.len_prect P h, P.len_dbox_dspec_right]

theorem len_prect_top_left :
    len (F.prect P s t r ⊤ V) = (F.obj s).rank * len V := by
  rw [F.len_prect P h, P.len_dbox_top_left]

theorem len_prect_top_right :
    len (F.prect P s t r U ⊤) = len U * (F.obj t).rank := by
  rw [F.len_prect P h, P.len_dbox_top_right]

theorem stretch_prect_dspec_left (U : (F.obj s).DCut) :
    BoxStretch (len U) (F.prect P s t r (P.dspec (F.obj s) U)) :=
  .of_inf_len (F.prect_inf_right P h _) (F.len_prect_dspec_left P h U)

theorem stretch_prect_dspec_right (V : (F.obj t).DCut) :
    BoxStretch (len V) (fun U => F.prect P s t r U (P.dspec (F.obj t) V)) :=
  .of_inf_len (fun _ _ => F.prect_inf_left P h ..)
    (fun _ => by rw [F.len_prect_dspec_right P h, mul_comm])

theorem stretch_prect_top_left :
    BoxStretch (F.obj s).rank (F.prect P s t r ⊤) :=
  .of_inf_len (F.prect_inf_right P h _) (F.len_prect_top_left P h)

theorem stretch_prect_top_right :
    BoxStretch (F.obj t).rank (fun U => F.prect P s t r U ⊤) :=
  .of_inf_len (fun _ _ => F.prect_inf_left P h ..)
    (fun _ => by rw [F.len_prect_top_right P h, mul_comm])

end Point

section Generic

variable (U U' : (F.obj s).DCut) (V V' : (F.obj t).DCut)

theorem split_dcomap_rect :
    (F.split s t r).fiber.dcomap (F.rect s t r U V) = U ⊗ᵈ V :=
  F.split_dcomap_prect S.A.genPoint h U V

theorem rect_top : F.rect s t r ⊤ ⊤ = ⊤ :=
  F.prect_top S.A.genPoint h

theorem rect_inf :
    F.rect s t r (U ⊓ U') (V ⊓ V') = F.rect s t r U V ⊓ F.rect s t r U' V' :=
  F.prect_inf S.A.genPoint h U U' V V'

theorem rect_eq_inf :
    F.rect s t r U V = F.rect s t r U ⊤ ⊓ F.rect s t r ⊤ V :=
  F.prect_eq_inf S.A.genPoint h U V

theorem len_rect :
    len (F.rect s t r U V) = len U * len V :=
  F.len_prect_dspec_left S.A.genPoint h U V

theorem stretch_rect_left :
    BoxStretch (len U) (F.rect s t r U) :=
  F.stretch_prect_dspec_left S.A.genPoint h U

theorem stretch_rect_right :
    BoxStretch (len V) (fun U => F.rect s t r U V) :=
  F.stretch_prect_dspec_right S.A.genPoint h V

theorem rect_eq_bot :
    F.rect s t r U V = ⊥ ↔ U = ⊥ ∨ V = ⊥ := by
  simp only [← len_eq_zero, F.len_rect h, mul_eq_zero]

/-- Generic rectangle as an abstract lattice rectangle. -/
def rectLaw (h : s.Join t r) : Rect (F.obj s).DCut (F.obj t).DCut (F.obj r).DCut where
  left :=
    { toFun := fun U => F.rect s t r U ⊤
      map_inf' := (F.stretch_rect_right h ⊤).inf
      map_sup' := (F.stretch_rect_right h ⊤).sup
      map_bot' := F.rect_bot_left ..
      map_top' := F.rect_top h }
  right :=
    { toFun := F.rect s t r ⊤
      map_inf' := (F.stretch_rect_left h ⊤).inf
      map_sup' := (F.stretch_rect_left h ⊤).sup
      map_bot' := F.rect_bot_right ..
      map_top' := F.rect_top h }
  box := F.rect s t r
  box_eq_inf := F.rect_eq_inf h
  len_box := F.len_rect h
  len_bot_left := DCut.len_bot
  len_bot_right := DCut.len_bot

@[simp] theorem rectLaw_left : (F.rectLaw h).left U = F.rect s t r U ⊤ := rfl
@[simp] theorem rectLaw_right : (F.rectLaw h).right V = F.rect s t r ⊤ V := rfl
@[simp] theorem rectLaw_box : (F.rectLaw h).box U V = F.rect s t r U V := rfl

end Generic

variable {ι : Sort*}

theorem prect_iInf_left (U : ι → (P.obj (F.obj s)).DCut) :
    F.prect P s t r (⨅ i, U i) ⊤ = ⨅ i, F.prect P s t r (U i) ⊤ :=
  map_iInf_of_continuous (F.stretch_prect_top_right P h).continuous
    (F.prect_top P h) (F.stretch_prect_top_right P h).inf U

theorem prect_iInf_right (V : ι → (P.obj (F.obj t)).DCut) :
    F.prect P s t r ⊤ (⨅ i, V i) = ⨅ i, F.prect P s t r ⊤ (V i) :=
  map_iInf_of_continuous (F.stretch_prect_top_left P h).continuous
    (F.prect_top P h) (F.stretch_prect_top_left P h).inf V

theorem rect_iSup_left (U : ι → (F.obj s).DCut) (V : (F.obj t).DCut) :
    F.rect s t r (⨆ i, U i) V = ⨆ i, F.rect s t r (U i) V :=
  (F.rectLaw h).box_iSup_left ..

theorem rect_iSup_right (U : (F.obj s).DCut) (V : ι → (F.obj t).DCut) :
    F.rect s t r U (⨆ i, V i) = ⨆ i, F.rect s t r U (V i) :=
  (F.rectLaw h).box_iSup_right ..

end

/-! ## Coherence -/

section

variable [SplitAPI]

theorem surjective_map_split (h : s.Join t r) :
    Function.Surjective (P.map (F.split s t r)) :=
  (P.mapIso (F.splitIso h)).surjective

theorem prect_comm (h : s.Join t r)
    (U : (P.obj (F.obj s)).DCut) (V : (P.obj (F.obj t)).DCut) :
    F.prect P s t r U V = F.prect P t s r V U := by
  rw [prect, prect, ← F.splitLaw.comm h, P.map_comp, Hom.comp_dmap, P.dbox_braid]

theorem rect_comm (h : s.Join t r) (U : (F.obj s).DCut) (V : (F.obj t).DCut) :
    F.rect s t r U V = F.rect t s r V U :=
  F.prect_comm S.A.genPoint h U V

omit [SplitAPI] in
private theorem id_surj (B : P.D.Obj) : Function.Surjective B.id :=
  fun x => ⟨x, rfl⟩

variable {a b c d e : Shape}

theorem prect_assoc (hab : a.Join b d) (hdc : d.Join c r)
    (hbc : b.Join c e) (hae : a.Join e r)
    (U : (P.obj (F.obj a)).DCut) (V : (P.obj (F.obj b)).DCut)
    (W : (P.obj (F.obj c)).DCut) :
    F.prect P d c r (F.prect P a b d U V) W =
      F.prect P a e r U (F.prect P b c e V W) := by
  have h := congrArg (fun f => (P.map f).dmap (P.dbox _ _ U (P.dbox _ _ V W)))
      (F.splitLaw.assoc hab hdc hbc hae)
  simp only [P.map_comp, P.map_tens, P.map_id, Hom.comp_dmap, P.dbox_assoc] at h
  rw [P.dmap_tensHom_dbox_epi (F.surjective_map_split P hab) (id_surj P _),
    P.dmap_tensHom_dbox_epi (id_surj P _) (F.surjective_map_split P hbc),
    Hom.id_dmap, Hom.id_dmap] at h
  exact h

theorem rect_assoc (hab : a.Join b d) (hdc : d.Join c r)
    (hbc : b.Join c e) (hae : a.Join e r)
    (U : (F.obj a).DCut) (V : (F.obj b).DCut) (W : (F.obj c).DCut) :
    F.rect d c r (F.rect a b d U V) W =
      F.rect a e r U (F.rect b c e V W) :=
  F.prect_assoc S.A.genPoint hab hdc hbc hae U V W

end

/-! ## Tensor arrows -/

section Point

variable {f : P.obj (F.obj s) ⟶ₒ P.obj (F.obj s')}
  {g : P.obj (F.obj t) ⟶ₒ P.obj (F.obj t')}
  {k : P.obj (F.obj r) ⟶ₒ P.obj (F.obj r')}

theorem dmap_prect_le
    (sq : P.map (F.split s' t' r') ∘ₒ k = P.tensHom f g ∘ₒ P.map (F.split s t r))
    (U : (P.obj (F.obj s')).DCut) (V : (P.obj (F.obj t')).DCut) :
    k.dmap (F.prect P s' t' r' U V) ≤ F.prect P s t r (f.dmap U) (g.dmap V) := by
  rw [prect, prect, ← Hom.comp_dmap, sq, Hom.comp_dmap]
  exact Hom.dmap_mono _ (P.dmap_tensHom_dbox_le ..)

theorem dmap_prect_dspec_right
    (sq : P.map (F.split s' t r') ∘ₒ k =
      P.tensHom f (P.obj (F.obj t)).id ∘ₒ P.map (F.split s t r))
    (U : (P.obj (F.obj s')).DCut) (V : (F.obj t).DCut) :
    k.dmap (F.prect P s' t r' U (P.dspec (F.obj t) V)) =
      F.prect P s t r (f.dmap U) (P.dspec (F.obj t) V) := by
  rw [prect, prect, ← Hom.comp_dmap, sq, Hom.comp_dmap, P.dmap_tensHom_id_dbox_dspec]

theorem dmap_prect_dspec_left
    (sq : P.map (F.split s t' r') ∘ₒ k =
      P.tensHom (P.obj (F.obj s)).id g ∘ₒ P.map (F.split s t r))
    (U : (F.obj s).DCut) (V : (P.obj (F.obj t')).DCut) :
    k.dmap (F.prect P s t' r' (P.dspec (F.obj s) U) V) =
      F.prect P s t r (P.dspec (F.obj s) U) (g.dmap V) := by
  rw [prect, prect, ← Hom.comp_dmap, sq, Hom.comp_dmap, P.dmap_id_tensHom_dbox_dspec]

private theorem dcomap_square {C : Stage} {A B A' B' : C.Obj}
    (e : A ≅ₒ B) (e' : A' ≅ₒ B') {f : A ⟶ₒ A'} {g : B ⟶ₒ B'}
    (sq : e'.hom ∘ₒ f = g ∘ₒ e.hom) (U : B.DCut) :
    f.dcomap (e.hom.dmap U) = e'.hom.dmap (g.dcomap U) := by
  rw [← e'.dmap_dcomap (f.dcomap _), ← Hom.comp_dcomap, sq,
    Hom.comp_dcomap, e.dcomap_dmap]

variable [SplitAPI]

theorem dcomap_split (h : s.Join t r) (h' : s'.Join t' r')
    (sq : P.map (F.split s' t' r') ∘ₒ k = P.tensHom f g ∘ₒ P.map (F.split s t r))
    (U : (P.obj (F.obj s ⊗ᵦ F.obj t)).DCut) :
    k.dcomap ((P.map (F.split s t r)).dmap U) =
      (P.map (F.split s' t' r')).dmap ((P.tensHom f g).dcomap U) :=
  dcomap_square (P.mapIso (F.splitIso h)) (P.mapIso (F.splitIso h')) sq U

theorem dcomap_prect_left (h : s.Join t r) (h' : s'.Join t r')
    (sq : P.map (F.split s' t r') ∘ₒ k =
      P.tensHom f (P.obj (F.obj t)).id ∘ₒ P.map (F.split s t r))
    (U : (P.obj (F.obj s)).DCut) :
    k.dcomap (F.prect P s t r U ⊤) = F.prect P s' t r' (f.dcomap U) ⊤ := by
  rw [prect, prect, F.dcomap_split P h h' sq, P.dcomap_tensHom_id_dbox_top]

theorem dcomap_prect_right (h : s.Join t r) (h' : s.Join t' r')
    (sq : P.map (F.split s t' r') ∘ₒ k =
      P.tensHom (P.obj (F.obj s)).id g ∘ₒ P.map (F.split s t r))
    (V : (P.obj (F.obj t)).DCut) :
    k.dcomap (F.prect P s t r ⊤ V) = F.prect P s t' r' ⊤ (g.dcomap V) := by
  rw [prect, prect, F.dcomap_split P h h' sq, P.dcomap_id_tensHom_dbox_top]

theorem dker_eq_prect_left (h : s.Join t r) (h' : s'.Join t r')
    (sq : P.map (F.split s' t r') ∘ₒ k =
      P.tensHom f (P.obj (F.obj t)).id ∘ₒ P.map (F.split s t r)) :
    k.dker = F.prect P s' t r' f.dker ⊤ := by
  simpa using F.dcomap_prect_left P h h' sq ⊥

theorem dker_eq_prect_right (h : s.Join t r) (h' : s.Join t' r')
    (sq : P.map (F.split s t' r') ∘ₒ k =
      P.tensHom (P.obj (F.obj s)).id g ∘ₒ P.map (F.split s t r)) :
    k.dker = F.prect P s t' r' ⊤ g.dker := by
  simpa using F.dcomap_prect_right P h h' sq ⊥

end Point

section Generic

variable {f : (F.obj s).fiber ⟶ₒ (F.obj s').fiber}
  {g : (F.obj t).fiber ⟶ₒ (F.obj t').fiber}
  {k : (F.obj r).fiber ⟶ₒ (F.obj r').fiber}

theorem dmap_rect
    (sq : (F.split s' t' r').fiber ∘ₒ k = f ⊗ₕ g ∘ₒ (F.split s t r).fiber)
    (U : (F.obj s').DCut) (V : (F.obj t').DCut) :
    k.dmap (F.rect s' t' r' U V) = F.rect s t r (f.dmap U) (g.dmap V) := by
  rw [rect, rect, ← Hom.comp_dmap, sq, Hom.comp_dmap, Hom.dmap_tens]

variable [SplitAPI]

theorem dker_eq_rect_left (h : s.Join t r) (h' : s'.Join t r')
    (sq : (F.split s' t r').fiber ∘ₒ k =
      f ⊗ₕ (F.obj t).fiber.id ∘ₒ (F.split s t r).fiber) :
    k.dker = F.rect s' t r' f.dker ⊤ :=
  F.dker_eq_prect_left S.A.genPoint h h' (f := f) (by
    rw [AC.Point.genPoint_tensHom]; exact sq)

theorem dker_eq_rect_right (h : s.Join t r) (h' : s.Join t' r')
    (sq : (F.split s t' r').fiber ∘ₒ k =
      (F.obj s).fiber.id ⊗ₕ g ∘ₒ (F.split s t r).fiber) :
    k.dker = F.rect s t' r' ⊤ g.dker :=
  F.dker_eq_prect_right S.A.genPoint h h' (g := g) (by
    rw [AC.Point.genPoint_tensHom]; exact sq)

end Generic

end OAI.NumberTheory.BSD.Mixed.Bank

/-! ## Helpers combining step and join -/

namespace OAI.NumberTheory.BSD.Mixed.Shape.Join

variable {s t r s' t' r' : Shape} {a b : Width} (h : s.Join t r)
include h

-- Inputs here in shortening order (`h` for the shape being shortened).
theorem step_left (h' : s'.Join t r') (hs : s'.Step s a) :
    r'.Step r a := by simpa only [add_zero] using h'.step h hs (.refl h.right)

theorem step_right (h' : s.Join t' r') (ht : t'.Step t b) :
    r'.Step r b := h.symm.step_left h'.symm ht

theorem step_join (hs : s'.Step s a) (ht : t'.Step t b) (hr : r'.Step r (a+b)) :
    s'.Join t' r' := by
  rw [← hs.dec_eq, ← ht.dec_eq, ← hr.dec_eq]
  exact h.dec hs.width' ht.width'

theorem step_left_join (hs : s'.Step s a) (hr : r'.Step r a) :
    s'.Join t r' := h.step_join hs (.refl h.right) (by rwa [add_zero])

theorem step_right_join (ht : t'.Step t b) (hr : r'.Step r b) :
    s.Join t' r' := (h.symm.step_left_join ht hr).symm

theorem step_add (hs : s'.Step s a) (ht : t'.Step t b) :
    s'.Join t' (s'+t') :=
  hs.left.join ht.left (h.apart.congr hs.same.symm ht.same.symm)

theorem step_left_add (hs : s'.Step s a) : s'.Join t (s'+t) :=
  h.step_add hs (.refl h.right)

theorem step_right_add (ht : t'.Step t b) : s.Join t' (s+t') :=
  h.step_add (.refl h.left) ht

end OAI.NumberTheory.BSD.Mixed.Shape.Join
