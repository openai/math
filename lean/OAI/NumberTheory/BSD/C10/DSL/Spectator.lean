module
public import OAI.NumberTheory.BSD.C10.DSL.Formula
public import OAI.NumberTheory.BSD.C10.Sec.Coherent
public import OAI.NumberTheory.BSD.Cat.Sq
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.IsoCut

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Tensor]
variable {X X' Y Y' Z Z' E E' : C.Obj}

namespace Cut

theorem incR_mono (Z : C.Obj) : Monotone (incR (X := X) (Y := Y) Z) :=
  fun _ _ h => Hom.map_mono _ (tens_mono h le_rfl)

@[simp] theorem incR_bot (Z : C.Obj) : (⊥ : (X ⊗ₒ Y).Cut).incR Z = ⊥ := by
  simp [incR]

@[simp] theorem incR_top (Z : C.Obj) : (⊤ : (X ⊗ₒ Y).Cut).incR Z = ⊤ := by
  simp [incR]

theorem incR_tens (Z : C.Obj) (U : X.Cut) (V : Y.Cut) :
    (U ⊗ₛ V).incR Z = U ⊗ₛ (V ⊗ₛ ⊤) :=
  map_assoc_tens ..

@[simp] theorem incR_sup (Z : C.Obj) (U V : (X ⊗ₒ Y).Cut) :
    (U ⊔ V).incR Z = U.incR Z ⊔ V.incR Z := by
  rw [incR, sup_tens, Hom.map_sup]
  rfl

@[simp] theorem incR_inf [C.TensorFlat] (Z : C.Obj) (U V : (X ⊗ₒ Y).Cut) :
    (U ⊓ V).incR Z = U.incR Z ⊓ V.incR Z := by
  rw [incR, inf_tens, Iso.hom_map_inf]
  rfl

@[simp] theorem len_incR [C.TensorVol] (Z : C.Obj) (U : (X ⊗ₒ Y).Cut) :
    len (U.incR Z) = len U * Z.vol := by
  rw [incR, Iso.hom_len_map, len_tens, len_top]

@[simp] theorem gap_incR [C.TensorVol] (Z : C.Obj) (U V : (X ⊗ₒ Y).Cut) :
    gap (U.incR Z) (V.incR Z) = gap U V * Z.vol := by
  rw [incR, incR, Iso.hom_gap_map, gap_tens_left, len_top]

end Cut

namespace Hom

theorem map_incR (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (Z : C.Obj) (U : (X ⊗ₒ Y).Cut) :
    (f ⊗ₕ g ⊗ₕ Z.id).map (U.incR Z) = ((f ⊗ₕ g).map U).incR Z := by
  rw [Cut.incR, Cut.incR, ← (assoc_sq ..).w_map, map_tens, id_map]

theorem comap_incR [C.TensorFlat]
    (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (Z : C.Obj) (U : (X' ⊗ₒ Y').Cut) :
    (f ⊗ₕ g ⊗ₕ Z.id).comap (U.incR Z) = ((f ⊗ₕ g).comap U).incR Z := by
  rw [Cut.incR, Cut.incR, ← (assoc_sq ..).w_map_comap,
    comap_tens_top_of_flat _ _ (TensorFlat.flat _)]

theorem map_incR_le (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : Z ⟶ₒ Z') (U : (X ⊗ₒ Y).Cut) :
    (f ⊗ₕ g ⊗ₕ h).map (U.incR Z) ≤ ((f ⊗ₕ g).map U).incR Z' := by
  rw [Cut.incR, Cut.incR, ← (assoc_sq ..).w_map, map_tens]
  exact map_mono _ (Cut.tens_mono le_rfl le_top)

theorem map_included (h : Z ⟶ₒ Z') (U : (X ⊗ₒ Y).Cut) :
    (X.id ⊗ₕ Y.id ⊗ₕ h).map (U.incR Z) ≤ U.incR Z' := by
  simpa using map_incR_le X.id Y.id h U

end Hom

variable {f : X ⟶ₒ Y ⊗ₒ Z} {f' : X' ⟶ₒ Y' ⊗ₒ Z'}

theorem _root_.OAI.NumberTheory.ShaFiniteness.Stage.Sq.passR {h : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} {i : Z ⟶ₒ Z'}
    (sq : Sq f f' h (g ⊗ₕ i)) (j : E ⟶ₒ E') :
    Sq (f.passR E) (f'.passR E') (h ⊗ₕ j) (g ⊗ₕ j ⊗ₕ i) :=
  (sq.tens (Sq.vid j)).vert ((assoc_sq ..).vert ((Sq.vid g).tens (braid_sq ..)))

namespace Hom

theorem passR_sq (f : X ⟶ₒ Y ⊗ₒ Z) (j : E ⟶ₒ E') :
    Sq (f.passR E) (f.passR E') (X.id ⊗ₕ j) (Y.id ⊗ₕ j ⊗ₕ Z.id) :=
  Sq.passR (by simpa using Sq.hid f) j

private def passRIso (Y Z E : C.Obj) : (Y ⊗ₒ Z) ⊗ₒ E ≅ₒ Y ⊗ₒ E ⊗ₒ Z :=
  (Y.assoc Z E).trans ((Iso.refl _).tens (Z.braid E))

private theorem passR_eq :
    f.passR E = (passRIso Y Z E).hom ∘ₒ f ⊗ₕ E.id := rfl

theorem passR_injective [C.TensorFlat] (h : Injective f) (E : C.Obj) :
    Injective (f.passR E) := by
  rw [passR_eq]
  exact (passRIso Y Z E).injective.comp (tens_injective h injective_id)

theorem passR_surjective (h : Surjective f) (E : C.Obj) :
    Surjective (f.passR E) := by
  rw [passR_eq]
  exact (passRIso Y Z E).surjective.comp (tens_surjective h surjective_id)

theorem passR_bijective [C.TensorFlat] (h : Bijective f) (E : C.Obj) :
    Bijective (f.passR E) :=
  ⟨passR_injective h.1 _, passR_surjective h.2 _⟩

variable (f)

theorem ker_passR [C.TensorFlat] (E : C.Obj) :
    (f.passR E).ker = f.ker ⊗ₛ ⊤ := by
  rw [passR_eq, ker_comp]
  simp [ker_tens_id_of_flat _ (TensorFlat.flat _)]

theorem pullR_mono : Monotone (f.pullR (E := E)) :=
  (comap_mono _).comp (Cut.incR_mono _)

@[simp] theorem pullR_top (E : C.Obj) : f.pullR (E := E) ⊤ = ⊤ := by
  simp [pullR]

@[simp] theorem pullR_inf [C.TensorFlat] (U V : (Y ⊗ₒ E).Cut) :
    f.pullR (U ⊓ V) = f.pullR U ⊓ f.pullR V := by
  rw [pullR, Cut.incR_inf, comap_inf]
  rfl

theorem pullR_bot (E : C.Obj) : f.pullR ⊥ = (f.passR E).ker := by
  simp [pullR]

theorem comap_pullR [C.TensorFlat] (j : E ⟶ₒ E') (V : (Y ⊗ₒ E').Cut) :
    (X.id ⊗ₕ j).comap (f.pullR V) = f.pullR ((Y.id ⊗ₕ j).comap V) := by
  rw [pullR, (f.passR_sq j).w_comap, comap_incR]
  rfl

theorem map_pullR_le (j : E ⟶ₒ E') (U : (Y ⊗ₒ E).Cut) :
    (X.id ⊗ₕ j).map (f.pullR U) ≤ f.pullR ((Y.id ⊗ₕ j).map U) := by
  rw [pullR, pullR, ← map_incR]
  exact (f.passR_sq j).map_comap_le _

variable [C.TensorVol]

theorem gap_pullR_le (U V : (Y ⊗ₒ E).Cut) :
    gap (f.pullR U) (f.pullR V) ≤ gap U V * Z.vol :=
  (gap_comap_le_comap _ _ _).trans_eq (Cut.gap_incR ..)

theorem len_pullR_lower (U : (Y ⊗ₒ E).Cut) :
    X.vol * E.vol - len (f.pullR U) ≤ (Y.vol * E.vol - len U) * Z.vol := by
  simpa only [pullR_top, gap_eq, len_top, TensorVol.vol_tens, top_inf_eq] using f.gap_pullR_le ⊤ U

variable [C.TensorFlat]

theorem len_ker_passR (E : C.Obj) :
    len (f.passR E).ker = len f.ker * E.vol := by
  rw [ker_passR, Cut.len_tens, len_top]

theorem len_pullR_bot (E : C.Obj) : len (f.pullR (E := E) ⊥) = len f.ker * E.vol := by
  rw [pullR_bot, len_ker_passR]

theorem len_pullR_le (U : (Y ⊗ₒ E).Cut) :
    len (f.pullR U) ≤ len U * Z.vol + len f.ker * E.vol := by
  rw [← len_pullR_bot, ← sub_le_iff_le_add]
  simpa only [gap_eq, ← pullR_inf, inf_bot_eq, Cut.len_bot, sub_zero] using f.gap_pullR_le U ⊥

end Hom

theorem _root_.OAI.NumberTheory.ShaFiniteness.Stage.Sq.map_pullR_le {h : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} {i : Z ⟶ₒ Z'}
    (sq : Sq f f' h (g ⊗ₕ i)) (j : E ⟶ₒ E') (U : (Y ⊗ₒ E).Cut) :
    (h ⊗ₕ j).map (f.pullR U) ≤ f'.pullR ((g ⊗ₕ j).map U) :=
  ((sq.passR j).map_comap_le _).trans (Hom.comap_mono _ (Hom.map_incR_le ..))

theorem _root_.OAI.NumberTheory.ShaFiniteness.Stage.Sq.comap_pullR [C.TensorFlat]
    {f' : X' ⟶ₒ Y' ⊗ₒ Z} {h : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}
    (sq : Sq f f' h (g ⊗ₕ Z.id)) (j : E ⟶ₒ E') (V : (Y' ⊗ₒ E').Cut) :
    (h ⊗ₕ j).comap (f'.pullR V) = f.pullR ((g ⊗ₕ j).comap V) := by
  rw [Hom.pullR, (sq.passR j).w_comap, Hom.comap_incR]
  rfl

theorem Hom.passR_post (f : X ⟶ₒ Y ⊗ₒ Z) (g : Y ⟶ₒ Y') (i : Z ⟶ₒ Z') (E : C.Obj) :
    (g ⊗ₕ i ∘ₒ f).passR E = g ⊗ₕ E.id ⊗ₕ i ∘ₒ f.passR E := by
  have sq : Sq f (g ⊗ₕ i ∘ₒ f) X.id (g ⊗ₕ i) := ⟨rfl⟩
  simpa using (sq.passR E.id).w

theorem Hom.le_pullR_post {g : X ⟶ₒ Y ⊗ₒ Z'} {i : Z ⟶ₒ Z'}
    (eqn : Y.id ⊗ₕ i ∘ₒ f = g) (U : (Y ⊗ₒ E).Cut) : f.pullR U ≤ g.pullR U := by
  have sq : Sq f g X.id (Y.id ⊗ₕ i) := ⟨eqn.symm⟩
  simpa using sq.map_pullR_le E.id U

theorem Hom.pullR_post_iso {g : X ⟶ₒ Y ⊗ₒ Z'} {i : Z ≅ₒ Z'}
    (eqn : Y.id ⊗ₕ i.hom ∘ₒ f = g) (U : (Y ⊗ₒ E).Cut) : f.pullR U = g.pullR U := by
  refine (le_pullR_post eqn U).antisymm (le_pullR_post (i := i.symm.hom) ?_ U)
  rw [← eqn, ← Hom.assoc, ← tens_comp]
  simp

end OAI.NumberTheory.ShaFiniteness.Stage.Obj

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.C10.Engine

variable (e : Engine) {c d : Cfg} {p : Pack palette}
variable (f : Face c d p) (x : Exit p)

section Limit
variable {E E' : e.L.Obj}

theorem exitRLim_injective (h : Injective (e.exit f x).lim) (E : e.L.Obj) :
    Injective (e.exitRLim f x E) :=
  Obj.Hom.passR_injective h _

theorem exitRLim_bijective (h : Bijective (e.exit f x).lim) (E : e.L.Obj) :
    Bijective (e.exitRLim f x E) :=
  Obj.Hom.passR_bijective h _

theorem ker_exitRLim (E : e.L.Obj) :
    (e.exitRLim f x E).ker = (e.exit f x).lim.ker ⊗ₛ ⊤ :=
  Obj.Hom.ker_passR _ _

theorem len_ker_exitRLim (E : e.L.Obj) :
    len (e.exitRLim f x E).ker = len (e.exit f x).lim.ker * E.vol :=
  Obj.Hom.len_ker_passR _ _

theorem exitRLim_sq (j : E ⟶ₒ E') :
    Sq (e.exitRLim f x E) (e.exitRLim f x E')
      ((e.sec d).lim.id ⊗ₕ j)
      ((e.sec c).lim.id ⊗ₕ j ⊗ₕ (e.out x).lim.id) :=
  Obj.Hom.passR_sq _ _

theorem pull_mono : Monotone (e.pull f x (E := E)) :=
  Obj.Hom.pullR_mono _

theorem pull_bot (E : e.L.Obj) :
    e.pull f x ⊥ = (e.exitRLim f x E).ker :=
  Obj.Hom.pullR_bot _ _

@[simp] theorem pull_top (E : e.L.Obj) : e.pull f x (E := E) ⊤ = ⊤ :=
  Obj.Hom.pullR_top _ _

@[simp] theorem pull_inf (U V : ((e.sec c).lim ⊗ₒ E).Cut) :
    e.pull f x (U ⊓ V) = e.pull f x U ⊓ e.pull f x V :=
  Obj.Hom.pullR_inf _ _ _

theorem pull_comap (j : E ⟶ₒ E') (V : ((e.sec c).lim ⊗ₒ E').Cut) :
    e.pull f x (((e.sec c).lim.id ⊗ₕ j).comap V) =
      ((e.sec d).lim.id ⊗ₕ j).comap (e.pull f x V) :=
  (Obj.Hom.comap_pullR _ _ _).symm

theorem map_pull_le (j : E ⟶ₒ E') (U : ((e.sec c).lim ⊗ₒ E).Cut) :
    ((e.sec d).lim.id ⊗ₕ j).map (e.pull f x U) ≤
      e.pull f x (((e.sec c).lim.id ⊗ₕ j).map U) :=
  Obj.Hom.map_pullR_le _ _ _

theorem gap_pull_le (U V : ((e.sec c).lim ⊗ₒ E).Cut) :
    gap (e.pull f x U) (e.pull f x V) ≤ gap U V * (e.out x).lim.vol :=
  Obj.Hom.gap_pullR_le _ _ _

theorem len_pull_lower (U : ((e.sec c).lim ⊗ₒ E).Cut) :
    (e.sec d).lim.vol * E.vol - len (e.pull f x U) ≤
      ((e.sec c).lim.vol * E.vol - len U) * (e.out x).lim.vol :=
  Obj.Hom.len_pullR_lower _ _

theorem len_pull_le (U : ((e.sec c).lim ⊗ₒ E).Cut) :
    len (e.pull f x U) ≤ len U * (e.out x).lim.vol + len (e.exit f x).lim.ker * E.vol :=
  Obj.Hom.len_pullR_le _ _

theorem len_pull_bot (E : e.L.Obj) :
    len (e.pull f x (E := E) ⊥) = len (e.exit f x).lim.ker * E.vol :=
  Obj.Hom.len_pullR_bot _ _

variable [e.Coherent] {x} {y : Exit p}

theorem π_exitRLim (h : x ≤ y) (E : e.L.Obj) :
    (e.sec c).lim.id ⊗ₕ E.id ⊗ₕ (e.π h).lim ∘ₒ e.exitRLim f y E =
      e.exitRLim f x E := by
  unfold exitRLim
  rw [← e.π_exit f h]
  exact (Obj.Hom.passR_post _ _ _ _).symm

theorem pull_le (h : x ≤ y) (U : ((e.sec c).lim ⊗ₒ E).Cut) :
    e.pull f y U ≤ e.pull f x U :=
  Obj.Hom.le_pullR_post (i := (e.π h).lim)
    (congrArg (fun g => g.lim) (e.π_exit f h)) U

end Limit

section Representative
variable (i : Ind)
variable {E E' : e.C.Obj}

theorem exitRFin_injective (h : Injective ((e.exit f x).fin i)) (E : e.C.Obj) :
    Injective (e.exitRFin f x i E) :=
  Obj.Hom.passR_injective h _

theorem exitRFin_bijective (h : Bijective ((e.exit f x).fin i)) (E : e.C.Obj) :
    Bijective (e.exitRFin f x i E) :=
  Obj.Hom.passR_bijective h _

theorem ker_exitRFin (E : e.C.Obj) :
    (e.exitRFin f x i E).ker = ((e.exit f x).fin i).ker ⊗ₛ ⊤ :=
  Obj.Hom.ker_passR _ _

theorem len_ker_exitRFin (E : e.C.Obj) :
    len (e.exitRFin f x i E).ker = len ((e.exit f x).fin i).ker * E.vol :=
  Obj.Hom.len_ker_passR _ _

theorem exitRFin_sq (j : E ⟶ₒ E') :
    Sq (e.exitRFin f x i E) (e.exitRFin f x i E')
      (((e.sec d).fin i).id ⊗ₕ j)
      (((e.sec c).fin i).id ⊗ₕ j ⊗ₕ ((e.out x).fin i).id) :=
  Obj.Hom.passR_sq _ _

theorem pullFin_mono : Monotone (e.pullFin f x i (E := E)) :=
  Obj.Hom.pullR_mono _

theorem pullFin_bot (E : e.C.Obj) :
    e.pullFin f x i ⊥ = (e.exitRFin f x i E).ker :=
  Obj.Hom.pullR_bot _ _

@[simp] theorem pullFin_top (E : e.C.Obj) : e.pullFin f x i (E := E) ⊤ = ⊤ :=
  Obj.Hom.pullR_top _ _

@[simp] theorem pullFin_inf (U V : ((e.sec c).fin i ⊗ₒ E).Cut) :
    e.pullFin f x i (U ⊓ V) = e.pullFin f x i U ⊓ e.pullFin f x i V :=
  Obj.Hom.pullR_inf _ _ _

theorem pullFin_comap (j : E ⟶ₒ E') (V : ((e.sec c).fin i ⊗ₒ E').Cut) :
    e.pullFin f x i ((((e.sec c).fin i).id ⊗ₕ j).comap V) =
      (((e.sec d).fin i).id ⊗ₕ j).comap (e.pullFin f x i V) :=
  (Obj.Hom.comap_pullR _ _ _).symm

theorem map_pullFin_le (j : E ⟶ₒ E') (U : ((e.sec c).fin i ⊗ₒ E).Cut) :
    (((e.sec d).fin i).id ⊗ₕ j).map (e.pullFin f x i U) ≤
      e.pullFin f x i ((((e.sec c).fin i).id ⊗ₕ j).map U) :=
  Obj.Hom.map_pullR_le _ _ _

theorem gap_pullFin_le (U V : ((e.sec c).fin i ⊗ₒ E).Cut) :
    gap (e.pullFin f x i U) (e.pullFin f x i V) ≤ gap U V * ((e.out x).fin i).vol :=
  Obj.Hom.gap_pullR_le _ _ _

theorem len_pullFin_lower (U : ((e.sec c).fin i ⊗ₒ E).Cut) :
    ((e.sec d).fin i).vol * E.vol - len (e.pullFin f x i U) ≤
      (((e.sec c).fin i).vol * E.vol - len U) * ((e.out x).fin i).vol :=
  Obj.Hom.len_pullR_lower _ _

theorem len_pullFin_le (U : ((e.sec c).fin i ⊗ₒ E).Cut) :
    len (e.pullFin f x i U) ≤
      len U * ((e.out x).fin i).vol + len ((e.exit f x).fin i).ker * E.vol :=
  Obj.Hom.len_pullR_le _ _

theorem len_pullFin_bot (E : e.C.Obj) :
    len (e.pullFin f x i (E := E) ⊥) = len ((e.exit f x).fin i).ker * E.vol :=
  Obj.Hom.len_pullR_bot _ _

variable [e.Coherent] {x} {y : Exit p}

theorem π_exitRFin (h : x ≤ y) (E : e.C.Obj) :
    ((e.sec c).fin i).id ⊗ₕ E.id ⊗ₕ (e.π h).fin i ∘ₒ e.exitRFin f y i E =
      e.exitRFin f x i E := by
  unfold exitRFin
  rw [← e.π_exit f h]
  exact (Obj.Hom.passR_post _ _ _ _).symm

theorem pullFin_le (h : x ≤ y) (U : ((e.sec c).fin i ⊗ₒ E).Cut) :
    e.pullFin f y i U ≤ e.pullFin f x i U :=
  Obj.Hom.le_pullR_post (i := (e.π h).fin i)
    (congrArg (fun g => g.fin i) (e.π_exit f h)) U

end Representative

open Transport
open scoped ShaFiniteness.Stage.Transport.External

variable {E E' : e.P.External}

theorem ker_exitR (E : e.P.External) :
    (e.exitR f x E).ker = (e.exit f x).ker ⊗ₛₓ ⊤ :=
  External.Cut.ext fun i => e.ker_exitRFin f x i _

theorem exitR_nat (j : E ⟶ₓ E') :
    e.exitR f x E' ∘ₓ (e.sec d).id ⊗ₕₓ j =
      (e.sec c).id ⊗ₕₓ j ⊗ₕₓ (e.out x).id ∘ₓ e.exitR f x E :=
  External.Hom.ext fun i => (e.exitRFin_sq f x i (j.fin i)).w

theorem pullCut_mono : Monotone (e.pullCut f x (E := E)) :=
  fun _ _ h i => e.pullFin_mono f x i (h i)

theorem pullCut_bot (E : e.P.External) :
    e.pullCut f x ⊥ = (e.exitR f x E).ker :=
  External.Cut.ext fun i => e.pullFin_bot f x i _

@[simp] theorem pullCut_top (E : e.P.External) : e.pullCut f x (E := E) ⊤ = ⊤ :=
  External.Cut.ext fun i => e.pullFin_top f x i _

@[simp] theorem pullCut_inf (U V : (e.sec c ⊗ₓ E).Cut) :
    e.pullCut f x (U ⊓ V) = e.pullCut f x U ⊓ e.pullCut f x V :=
  External.Cut.ext fun i => e.pullFin_inf f x i (U.fin i) (V.fin i)

theorem pullCut_comap (j : E ⟶ₓ E') (V : (e.sec c ⊗ₓ E').Cut) :
    e.pullCut f x (((e.sec c).id ⊗ₕₓ j).comap V) =
      ((e.sec d).id ⊗ₕₓ j).comap (e.pullCut f x V) :=
  External.Cut.ext fun i => e.pullFin_comap f x i (j.fin i) (V.fin i)

theorem map_pullCut_le (j : E ⟶ₓ E') (U : (e.sec c ⊗ₓ E).Cut) :
    ((e.sec d).id ⊗ₕₓ j).map (e.pullCut f x U) ≤
      e.pullCut f x (((e.sec c).id ⊗ₕₓ j).map U) :=
  fun i => e.map_pullFin_le f x i (j.fin i) (U.fin i)

variable [e.Coherent] {x} {y : Exit p}

theorem π_exitR (h : x ≤ y) (E : e.P.External) :
    (e.sec c).id ⊗ₕₓ E.id ⊗ₕₓ e.π h ∘ₓ e.exitR f y E =
      e.exitR f x E :=
  External.Hom.ext fun i => e.π_exitRFin f i h _

theorem pullCut_le (h : x ≤ y) (U : (e.sec c ⊗ₓ E).Cut) :
    e.pullCut f y U ≤ e.pullCut f x U :=
  fun i => e.pullFin_le f i h (U.fin i)

end OAI.NumberTheory.BSD.C10.Engine
