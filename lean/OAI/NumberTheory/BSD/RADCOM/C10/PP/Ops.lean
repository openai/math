module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# PP term operations

Lattice and composition laws for image, relative preimage,
and right amplification.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Term
open Sheet Ob Arr

variable {s : Kit} {I : Type} [Fintype I] {P : Pins I}
  {X Y Z : s.N.Ob} {f g : s.N.Arr}

section Map

variable {U U' : Term s P X} {V : Term s P Y}

theorem map_le_iff_le_comap :
    U.map Y f ≤ V ↔ U ≤ V.comap X f := by
  apply forall_congr' (α := Ctx P)
  intro c
  let g := Y.id ⊚ f ⊚ X.id
  change ((c.board s).id * g).map _ ≤ _ ↔ _ ≤ _ ⊓ ((c.board s).id * g).comap _
  rw [le_inf_iff, and_iff_right (U.eval_le c)]
  apply Arr.map_le_iff_le_comap
  rw [src_mul]
  exact U.eval_le_full c

theorem map_mono (h : U ≤ U') (Y : s.N.Ob) (f : s.N.Arr) :
    U.map Y f ≤ U'.map Y f :=
  map_le_iff_le_comap.mpr (h.trans (map_le_iff_le_comap.mp le_rfl))

theorem comap_mono (h : U ≤ U') (Y : s.N.Ob) (f : s.N.Arr) :
    U.comap Y f ≤ U'.comap Y f :=
  map_le_iff_le_comap.mp ((map_le_iff_le_comap.mpr le_rfl).trans h)

@[simp] theorem map_bot (Y : s.N.Ob) (f : s.N.Arr) :
    (⊥ : Term s P X).map Y f = ⊥ :=
  le_bot_iff.mp (map_le_iff_le_comap.mpr bot_le)

@[simp] theorem comap_top (Y : s.N.Ob) (f : s.N.Arr) :
    (⊤ : Term s P X).comap Y f = ⊤ :=
  top_le_iff.mp (map_le_iff_le_comap.mp le_top)

theorem map_sup (U V : Term s P X) (Y : s.N.Ob) (f : s.N.Arr) :
    (U ⊔ V).map Y f = U.map Y f ⊔ V.map Y f := by
  apply eq_of_forall_ge_iff
  intro W
  rw [sup_le_iff]
  simp only [map_le_iff_le_comap, sup_le_iff]

theorem comap_inf (U V : Term s P X) (Y : s.N.Ob) (f : s.N.Arr) :
    (U ⊓ V).comap Y f = U.comap Y f ⊓ V.comap Y f := by
  apply eq_of_forall_le_iff
  intro W
  simp only [← map_le_iff_le_comap, le_inf_iff]

@[simp] theorem map_id (U : Term s P X) : U.map X X.id = U := by
  apply ext; intro c
  rwₒ [eval_map, ← id_mul, Ob.map_id, inf_eq_left.mpr (U.eval_le_full c)]

@[simp] theorem comap_id (U : Term s P X) : U.comap X X.id = U := by
  apply eq_of_forall_le_iff
  intro W
  rw [← map_le_iff_le_comap, map_id]

theorem map_map (U : Term s P X) (hf : f :ₒ X ⟶ Y) (hg : g :ₒ Y ⟶ Z) :
    (U.map Y f).map Z g = U.map Z (g ⊚ f) := by
  apply ext; intro c
  rwₒ [eval_map, eval_map, eval_map, id_mul_comp, Arr.map_comp]

theorem comap_comap (U : Term s P Z) (hf : f :ₒ X ⟶ Y) (hg : g :ₒ Y ⟶ Z) :
    (U.comap Y g).comap X f = U.comap X (g ⊚ f) := by
  apply eq_of_forall_le_iff
  intro W
  simp only [← map_le_iff_le_comap, map_map _ hf hg]

theorem map_inf_comap (U : Term s P X) (V : Term s P Y) (f : s.N.Arr) :
    (U ⊓ V.comap X f).map Y f = U.map Y f ⊓ V := by
  apply ext; intro c
  let g := (c.board s).id * (Y.id ⊚ f ⊚ X.id)
  change g.map (U.eval c ⊓ (_ ⊓ g.comap (V.eval c))) = g.map (U.eval c) ⊓ V.eval c
  rw [← inf_assoc, inf_eq_left.mpr (U.eval_le c), Arr.map_inf_comap]

theorem map_comap (V : Term s P Y) (X : s.N.Ob) (f : s.N.Arr) :
    (V.comap X f).map Y f = (⊤ : Term s P X).map Y f ⊓ V := by
  simpa only [top_inf_eq] using map_inf_comap (⊤ : Term s P X) V f

theorem comap_sup_map (V : Term s P Y) (U : Term s P X) (f : s.N.Arr) :
    (V ⊔ U.map Y f).comap X f = V.comap X f ⊔ U := by
  apply ext; intro c
  let g := (c.board s).id * (Y.id ⊚ f ⊚ X.id)
  have hu : U.eval c ≤ g.src.full := by
    rw [show g.src = c.board s * X by dsimp [g]; wt]
    exact U.eval_le_full c
  change _ ⊓ g.comap (V.eval c ⊔ g.map (U.eval c)) = _ ⊓ g.comap (V.eval c) ⊔ U.eval c
  rw [Arr.comap_sup_map, inf_eq_left.mpr hu, ← inf_sup_assoc_of_le _ (U.eval_le c)]

theorem comap_map (U : Term s P X) (Y : s.N.Ob) (f : s.N.Arr) :
    (U.map Y f).comap X f = (⊥ : Term s P Y).comap X f ⊔ U := by
  simpa only [bot_sup_eq] using comap_sup_map (⊥ : Term s P Y) U f

theorem map_extCut {a : s.N.Cut} (ha : a ≤ X.full) (hf : f :ₒ X ⟶ Y) :
    (extCut s P X a).map Y f = extCut s P Y (f.map a) := by
  apply ext; intro c
  have hc := c.core_le s
  rwₒ [eval_map, eval_extCut, eval_extCut, inf_eq_left.mpr ha,
    inf_eq_left.mpr (show f.map a ≤ Y.full by wt), Arr.map_id_mul]

@[simp] theorem extCut_full :
    extCut s P X X.full = ⊤ := by ext c; simp

@[simp] theorem extCut_bot :
    extCut s P X ⊥ = ⊥ := by ext c; simp

theorem map_top (hf : f :ₒ X ⟶ Y) :
    (⊤ : Term s P X).map Y f = extCut s P Y f.im := by
  rw [← extCut_full, map_extCut le_rfl hf, Arr.map_full hf.src]

theorem map_top_of_epi (hf : f :ₒ X ⟶ Y) (he : f.Epi) :
    (⊤ : Term s P X).map Y f = ⊤ := by
  rw [map_top hf, he, hf.tgt, extCut_full]

theorem map_comap_of_epi (V : Term s P Y) (hf : f :ₒ X ⟶ Y) (he : f.Epi) :
    (V.comap X f).map Y f = V := by
  rw [map_comap, map_top_of_epi hf he, top_inf_eq]

variable [s.N.FlatRects]

theorem comap_extCut {a : s.N.Cut} (ha : a ≤ Y.full) (hf : f :ₒ X ⟶ Y) :
    (extCut s P Y a).comap X f = extCut s P X (f.comap a) := by
  apply ext; intro c
  rw [eval_comap _ _ hf, eval_extCut, eval_extCut, inf_eq_left.mpr ha,
    inf_eq_left.mpr (show f.comap a ≤ X.full by wt),
    Arr.mul_comap_cut (c.core_le s) (by wt), hf.src]

theorem comap_bot (hf : f :ₒ X ⟶ Y) :
    (⊥ : Term s P Y).comap X f = extCut s P X f.ker := by
  rw [← extCut_bot, comap_extCut bot_le hf, Arr.comap_bot]

theorem comap_bot_of_mono (hf : f :ₒ X ⟶ Y) (hm : f.Mono) :
    (⊥ : Term s P Y).comap X f = ⊥ := by
  rw [comap_bot hf, hm, extCut_bot]

theorem comap_map_of_mono (U : Term s P X) (hf : f :ₒ X ⟶ Y) (hm : f.Mono) :
    (U.map Y f).comap X f = U := by
  rw [comap_map, comap_bot_of_mono hf hm, bot_sup_eq]

theorem map_inf_of_mono (U V : Term s P X) (hf : f :ₒ X ⟶ Y) (hm : f.Mono) :
    (U ⊓ V).map Y f = U.map Y f ⊓ V.map Y f := by
  rw [← map_inf_comap, comap_map_of_mono V hf hm]

end Map

theorem comap_sup_of_epi (U V : Term s P Y) (hf : f :ₒ X ⟶ Y) (he : f.Epi) :
    (U ⊔ V).comap X f = U.comap X f ⊔ V.comap X f := by
  rw [← comap_sup_map, map_comap_of_epi V hf he]

instance : IsModularLattice (Term s P X) where
  sup_inf_le_assoc_of_le y _ h c := sup_inf_le_assoc_of_le (y.eval c) (h c)

theorem lift_mono {I' : Type} [Fintype I'] {P' : Pins I'} {U V : Term s P X}
    (h : U ≤ V) (e : PinEmb P P') :
    U.lift e ≤ V.lift e :=
  fun c => h (c.restrict e)

section Cast

@[simp] theorem cast_refl (U : Term s P X) : U.cast rfl = U := rfl

theorem cast_cast (U : Term s P X) (h : X = Y) (k : Y = Z) :
    (U.cast h).cast k = U.cast (h.trans k) := rfl

theorem map_cast (U : Term s P X) (h : X = Y) (Z : s.N.Ob) (f : s.N.Arr) :
    (U.cast h).map Z f = U.map Z f := by cases h; rfl

theorem cast_map (U : Term s P X) (h : Y = Z) (f : s.N.Arr) :
    (U.map Y f).cast h = U.map Z f := by cases h; rfl

theorem comap_cast (U : Term s P X) (h : X = Y) (Z : s.N.Ob) (f : s.N.Arr) :
    (U.cast h).comap Z f = U.comap Z f := by cases h; rfl

theorem cast_comap (U : Term s P X) (h : Y = Z) (f : s.N.Arr) :
    (U.comap Y f).cast h = U.comap Z f := by cases h; rfl

end Cast

section Amp

theorem amp_mono {U V : Term s P X} (h : U ≤ V) (Y : s.N.Ob) :
    U.amp Y ≤ V.amp Y :=
  fun c => PP.rectangle_mono (h c) le_rfl

@[simp] theorem amp_bot (Y : s.N.Ob) :
    (⊥ : Term s P X).amp Y = ⊥ := by ext; simp

@[simp] theorem amp_top (Y : s.N.Ob) :
    (⊤ : Term s P X).amp Y = ⊤ := by
  apply ext; intro c
  rw [eval_amp, eval_top, eval_top, Rectangle.full_mul, mul_assoc]

theorem amp_sup (U V : Term s P X) (Y : s.N.Ob) :
    (U ⊔ V).amp Y = U.amp Y ⊔ V.amp Y :=
  ext fun _ => Rectangle.sup_mul ..

theorem amp_one (U : Term s P X) :
    U.amp 1 = U.cast (mul_one X).symm := by
  apply ext; intro c
  rw [eval_amp, eval_cast, Rectangle.full_one, mul_one]

theorem amp_amp (U : Term s P X) (Y Z : s.N.Ob) :
    (U.amp Y).amp Z = (U.amp (Y * Z)).cast (mul_assoc ..).symm := by
  apply ext; intro c
  rw [eval_amp, eval_amp, eval_cast, eval_amp, Rectangle.full_mul, mul_assoc]

theorem amp_map (U : Term s P X) (hf : f :ₒ X ⟶ Y) (Z : s.N.Ob) :
    (U.map Y f).amp Z = (U.amp Z).map (Y * Z) (f * Z.id) := by
  apply ext; intro c
  have hu := U.eval_le_full c
  rwₒ [eval_amp, eval_map, eval_map, eval_amp, ← mul_assoc ((c.board s).id),
    Arr.map_mul_id]

theorem map_id_mul_amp_of_epi (U : Term s P X) (hg : g :ₒ Y ⟶ Z) (he : g.Epi) :
    (U.amp Y).map (X * Z) (X.id * g) = U.amp Z := by
  apply ext; intro c
  have hu := U.eval_le_full c
  rwₒ [eval_map, eval_amp, eval_amp, ← mul_assoc, ← id_mul, Arr.map_id_mul, Arr.map_full,
    he, hg.tgt]

variable [s.N.FlatRects]

theorem amp_inf (U V : Term s P X) (Y : s.N.Ob) :
    (U ⊓ V).amp Y = U.amp Y ⊓ V.amp Y :=
  ext fun c => FlatRects.inf_mul (U.eval_le_full c) (V.eval_le_full c) le_rfl

theorem amp_comap (U : Term s P Y) (hf : f :ₒ X ⟶ Y) (Z : s.N.Ob) :
    (U.comap X f).amp Z = (U.amp Z).comap (X * Z) (f * Z.id) := by
  apply ext; intro c
  have hu := U.eval_le_full c
  have hc := c.core_le s
  rwₒ [eval_amp, eval_comap, eval_comap, eval_amp, ← mul_assoc ((c.board s).id),
    Arr.comap_mul_id, Rectangle.full_mul, ← mul_assoc,
    FlatRects.inf_mul (X := c.board s * X) _ _ le_rfl]

end Amp

end OAI.NumberTheory.BSD.RADCOM.C10.Term
