module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Inverse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Run

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open Subobject

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]
variable {P : ProCompletion C} (R : Run P)
variable {h d h' d' : ℝ}

/-! ## Images and cylinders -/

theorem fmap_image (d) (X : Subobject (R.L h)) :
    (R.image d X).fmap P.i = X.push (R.π h d) := by
  rw [← P.subIso_apply]; exact OrderIso.apply_symm_apply ..

theorem image_le {X : Subobject (R.L h)} {S : Subobject (R.slot h d)} :
    R.image d X ≤ S ↔ X ≤ R.cyl S := by
  rw [← fmap_le_fmap_iff P.i, fmap_image, push_le_iff_le_pull, cyl]

theorem gc (h d) : GaloisConnection (R.image (h := h) d) R.cyl := fun _ _ => R.image_le

theorem image_mono (d) : Monotone (R.image (h := h) d) :=
  (R.gc h d).monotone_l

theorem cyl_mono : Monotone (R.cyl (h := h) (d := d)) := (R.gc h d).monotone_u

@[simp] theorem image_cyl (S : Subobject (R.slot h d)) : R.image d (R.cyl S) = S := by
  apply fmap_injective P.i
  rw [fmap_image, cyl, push_pull_of_epi]

theorem cyl_image (d) (X : Subobject (R.L h)) :
    R.cyl (R.image d X) = R.tail h d ⊔ X := by
  rw [cyl, fmap_image, pull_push, tail]

theorem cyl_image_of_le {X : Subobject (R.L h)} (ht : R.tail h d ≤ X) :
    R.cyl (R.image d X) = X := by rw [cyl_image, sup_eq_right.mpr ht]

@[simp] theorem image_bot (h d) : R.image (h := h) d ⊥ = ⊥ := (R.gc h d).l_bot

@[simp] theorem cyl_top (h d) : R.cyl (h := h) (d := d) ⊤ = ⊤ := (R.gc h d).u_top

@[simp] theorem image_top (h d) : R.image (h := h) d ⊤ = ⊤ :=
  R.cyl_top h d ▸ R.image_cyl ⊤

theorem cyl_bot (h d) : R.cyl (h := h) (d := d) ⊥ = R.tail h d := by
  rw [cyl, fmap_bot, pull_bot, tail]

@[simp] theorem image_tail (h d) : R.image d (R.tail h d) = ⊥ := by rw [← cyl_bot, image_cyl]

theorem image_sup (d) (X Y : Subobject (R.L h)) :
    R.image d (X ⊔ Y) = R.image d X ⊔ R.image d Y :=
  (R.gc h d).l_sup

theorem cyl_sup (S T : Subobject (R.slot h d)) :
    R.cyl (S ⊔ T) = R.cyl S ⊔ R.cyl T := by
  simp only [cyl, fmap_sup, pull_sup]

theorem cyl_inf (S T : Subobject (R.slot h d)) :
    R.cyl (S ⊓ T) = R.cyl S ⊓ R.cyl T := (R.gc h d).u_inf

theorem image_inf_cyl (X : Subobject (R.L h)) (S : Subobject (R.slot h d)) :
    R.image d (X ⊓ R.cyl S) = R.image d X ⊓ S := by
  apply fmap_injective P.i
  rw [fmap_inf, fmap_image, fmap_image, cyl, push_inf_pull]

theorem image_inf_of_le (X : Subobject (R.L h)) {Y} (ht : R.tail h d ≤ Y) :
    R.image d (X ⊓ Y) = R.image d X ⊓ R.image d Y := by
  rw [← image_inf_cyl, R.cyl_image_of_le ht]

theorem tail_le_cyl (S : Subobject (R.slot h d)) :
    R.tail h d ≤ R.cyl S := R.image_le.mp ((R.image_tail ..).le.trans bot_le)

section
variable [SubobjectComplete C] {ι : Sort*}

theorem image_iSup (d) (X : ι → Subobject (R.L h)) :
    R.image d (⨆ i, X i) = ⨆ i, R.image d (X i) :=
  (R.gc h d).l_iSup

theorem cyl_iInf (S : ι → Subobject (R.slot h d)) :
    R.cyl (⨅ i, S i) = ⨅ i, R.cyl (S i) :=
  (R.gc h d).u_iInf

theorem image_iInf_of_le (X : ι → Subobject (R.L h)) (ht : ∀ i, R.tail h d ≤ X i) :
    R.image d (⨅ i, X i) = ⨅ i, R.image d (X i) := by
  have e := R.image_cyl (⨅ i, R.image d (X i))
  rwa [cyl_iInf, iInf_congr (fun i => R.cyl_image_of_le (ht i))] at e

theorem image_iInf [Nonempty ι] (d) {X : ι → Subobject (R.L h)} (hX : Directed (· ≥ ·) X) :
    R.image d (⨅ i, X i) = ⨅ i, R.image d (X i) := by
  simp only [image, push_iInf_of_directed _ hX, OrderIso.map_iInf]

end

theorem image_short (hle : d' ≤ d) (X : Subobject (R.L h)) :
    (R.image d X).push (R.short h hle) = R.image d' X := by
  apply fmap_injective P.i
  rw [fmap_push, fmap_image, fmap_image, ← push_comp, short, π_move]

theorem cyl_pull (hle : d' ≤ d) (S : Subobject (R.slot h d')) :
    R.cyl (S.pull (R.short h hle)) = R.cyl S := by
  rw [cyl, fmap_pull, ← pull_comp, short, π_move, cyl]

theorem image_cyl_longer (hle : d' ≤ d) (S : Subobject (R.slot h d')) :
    R.image d (R.cyl S) = S.pull (R.short h hle) := by
  rw [← R.cyl_pull hle, image_cyl]

theorem image_push_incl (hh : h ≤ h') (hl : h - d ≤ h' - d') (X : Subobject (R.L h)) :
    R.image d' (X.push (R.incl hh)) = (R.image d X).push (R.move hh hl) := by
  apply fmap_injective P.i
  rw [fmap_push, fmap_image, fmap_image, ← push_comp, ← push_comp, R.incl_π hh hl]

theorem pull_cyl_incl (hh : h ≤ h') (hl : h - d ≤ h' - d') (S : Subobject (R.slot h' d')) :
    (R.cyl S).pull (R.incl hh) = R.cyl (S.pull (R.move hh hl)) := by
  rw [cyl, cyl, fmap_pull, ← pull_comp, ← pull_comp, R.incl_π hh hl]

/-! ## Tail and detection -/

theorem tail_anti (h) : Antitone (R.tail h) := by
  intro d' d hle
  rw [← R.cyl_bot h d', ← R.cyl_pull hle]
  exact R.tail_le_cyl _

theorem size_image_tail (h d t) :
    size (R.image d (R.tail h t)) = max (d - max t 0) 0 * R.weight := by
  rcases le_total d t with hdt|htd
  · have : R.image d (R.tail h t) = ⊥ := bot_unique <|
      (R.image_mono d (R.tail_anti h hdt)).trans (R.image_tail ..).le
    rw [this, size_bot, max_eq_right (sub_nonpos.mpr (hdt.trans (le_max_left ..))), zero_mul]
  rw [← cyl_bot, R.image_cyl_longer htd, pull_bot]
  have e := size_kernel_add_rk (R.short h htd)
  rw [rk_of_epi, len_slot, len_slot] at e
  rw [eq_sub_of_add_eq e, ← sub_mul]
  congr 1
  grind

theorem tail_eq_top (h) {t : ℝ} (ht : t ≤ 0) : R.tail h t = ⊤ := by
  have e : (⊥ : Subobject (R.slot h t)) = ⊤ := by
    apply eq_of_le_of_size_eq bot_le
    rw [size_bot, size_top, len_slot, max_eq_right ht, zero_mul]
  rw [← cyl_bot, e, cyl_top]

theorem iInf_tail (h) : (⨅ d, R.tail h d) = ⊥ := by
  let X := ⨅ d, R.tail h d
  have : X.arrow = 0 := by
    apply R.hom_ext; intro d
    rw [zero_comp]
    exact le_kernel_iff.mp (iInf_le (R.tail h) d)
  suffices imageSubobject X.arrow = ⊥ by
    rwa [imageSubobject_mono, mk_arrow] at this
  exact image_eq_bot_iff.mpr this

theorem iInf_cyl_image (X : Subobject (R.L h)) :
    (⨅ d, R.cyl (R.image d X)) = X := by
  simp only [cyl_image]
  rw [← iInf_sup_of_directed (R.tail_anti h).directed_ge, iInf_tail, bot_sup_eq]

theorem le_iff_image {X Y : Subobject (R.L h)} :
    X ≤ Y ↔ ∀ d, R.image d X ≤ R.image d Y := by
  refine ⟨fun e d => R.image_mono d e, fun he => ?_⟩
  rw [← R.iInf_cyl_image Y]
  exact le_iInf fun d => R.image_le.mp (he d)

theorem le_of_long {X Y : Subobject (R.L h)}
    (he : ∀ d, ∃ e ≥ d, R.image e X ≤ R.image e Y) : X ≤ Y := by
  refine R.le_iff_image.mpr fun d => ?_
  obtain ⟨e,hde,hXY⟩ := he d
  rw [← R.image_short hde, ← R.image_short hde]
  exact Subobject.push_mono _ hXY

theorem ext_image {X Y : Subobject (R.L h)} (e : ∀ d, R.image d X = R.image d Y) :
    X = Y :=
  le_antisymm (R.le_iff_image.mpr fun d => (e d).le) (R.le_iff_image.mpr fun d => (e d).ge)

theorem eq_of_size {X Y : Subobject (R.L h)} (hle : X ≤ Y)
    (hs : ∀ d, size (R.image d X) = size (R.image d Y)) :
    X = Y :=
  R.ext_image fun d => eq_of_le_of_size_eq (R.image_mono d hle) (hs d)

/-! ## Pole inclusion -/

theorem pull_tail (hh : h ≤ h') (hl : h - d = h' - d') :
    (R.tail h' d').pull (R.incl hh) = R.tail h d := by
  have := R.mono_move hh hl
  rw [← cyl_bot, R.pull_cyl_incl hh hl.le, pull_bot, kernel_eq_bot_iff.mpr this, cyl_bot]

theorem push_tail (hh : h ≤ h') (hl : h - d = h' - d') (hd : 0 ≤ d) :
    (R.tail h d).push (R.incl hh) = R.tail h' d' := by
  refine R.eq_of_size (push_le_iff_le_pull.mpr (R.pull_tail hh hl).ge) fun e' => ?_
  let e := e' + h - h'
  have he : h - e = h' - e' := by dsimp [e]; ring
  have := R.mono_move hh he
  rw [R.image_push_incl hh he.le, size_push_of_mono, size_image_tail, size_image_tail,
    max_eq_left hd, max_eq_left (show 0 ≤ d' by linarith), show e - d = e' - d' by linarith]

theorem image_incl (hh : h ≤ h') (he : h = h' - d') :
    imageSubobject (R.incl hh) = R.tail h' d' := by
  rw [← R.push_tail hh ((sub_zero h).trans he) le_rfl, R.tail_eq_top h le_rfl, push_top]

theorem image_pull_incl (hh : h ≤ h') (hl : h - d = h' - d') (X : Subobject (R.L h')) :
    R.image d (X.pull (R.incl hh)) = (R.image d' X).pull (R.move hh hl.le) := by
  have := R.mono_move hh hl
  apply push_injective (R.move hh hl.le)
  rw [← image_push_incl, push_pull, push_pull]
  have he : imageSubobject (R.move hh hl.le) = R.image d' (imageSubobject (R.incl hh)) := by
    rw [← push_top, ← push_top (R.incl hh), R.image_push_incl hh hl.le, image_top]
  rw [he, inf_comm _ X, inf_comm _ (R.image d' X)]
  let t := h'-h
  have e := R.image_incl hh (show h = h' - t by dsimp [t]; ring)
  rw [e]
  rcases le_total t d' with htd|hdt
  · exact R.image_inf_of_le _ (R.tail_anti _ htd)
  · have hz := (R.image_mono d' (R.tail_anti h' hdt)).trans (R.image_tail ..).le
    rw [bot_unique hz, inf_bot_eq]
    exact bot_unique ((R.image_mono d' inf_le_right).trans hz)

theorem image_nonpos (hd : d ≤ 0) (X : Subobject (R.L h)) : R.image d X = ⊥ :=
  bot_unique (R.image_le.mpr (by rw [cyl_bot, R.tail_eq_top _ hd]; exact le_top))

theorem size_image_pull (hh : h ≤ h') (hl : h - d = h' - d') (hd : 0 ≤ d)
    (X : Subobject (R.L h')) :
    size (R.image d (X.pull (R.incl hh))) =
      size (R.image d' X) - size (R.image (h'-h) X) := by
  have ht : h'-h ≤ d' := by linarith
  have := R.mono_move hh hl
  rw [← size_push_of_mono (R.move hh hl.le), ← image_push_incl, push_pull,
    R.image_incl hh (show h = h' - (h'-h) by ring), inf_comm _ X,
    R.image_inf_of_le X (R.tail_anti h' ht), ← R.cyl_bot, R.image_cyl_longer ht, pull_bot]
  rw [eq_sub_iff_add_eq, ← R.image_short ht, size_inf_add_size_push]

theorem pull_eq_of_size {X : ∀ h, Subobject (R.L h)} {c : ℝ}
    (hsize : ∀ h d, size (R.image d (X h)) = c * len (R.slot h d))
    (hh : h ≤ h') (hle : (X h).push (R.incl hh) ≤ X h') :
    (X h').pull (R.incl hh) = X h := by
  refine (R.eq_of_size (push_le_iff_le_pull.mp hle) fun d => ?_).symm
  rcases le_total d 0 with hd|hd
  · rw [R.image_nonpos hd, R.image_nonpos hd]
  let d' := h'-h+d
  have hl : h - d = h' - d' := by dsimp [d']; ring
  rw [R.size_image_pull hh hl hd, hsize, hsize, hsize, len_slot, len_slot, len_slot,
    max_eq_left hd, max_eq_left (sub_nonneg.mpr hh), max_eq_left (show 0 ≤ d' by linarith)]
  dsimp [d']; ring

/-! ## Descent to slot maps -/

variable {S : Run P}

/-- Descend a map into a finite object, killing a tail. -/
def descend {B : C} (f : R.L h ⟶ P.i.obj B) (hf : R.tail h d ≤ kernelSubobject f) :
    R.slot h d ⟶ B :=
  P.i.preimage (Abelian.epiDesc (R.π h d) f (image_le_kernel_iff.mp (by
    rwa [imageSubobject_mono])))

@[reassoc]
theorem π_descend {B : C} (f : R.L h ⟶ P.i.obj B) (hf) :
    R.π h d ≫ P.i.map (R.descend f hf) = f := by
  rw [descend, P.i.map_preimage, Abelian.comp_epiDesc]

/-- Descent between slots. -/
def desc (f : R.L h ⟶ S.L h') (hf : (R.tail h d).push f ≤ S.tail h' d') :
    R.slot h d ⟶ S.slot h' d' :=
  R.descend (f ≫ S.π h' d') (by
    rw [kernel_comp]
    exact push_le_iff_le_pull.mp hf)

@[reassoc]
theorem π_desc (f : R.L h ⟶ S.L h') (hf) :
    R.π h d ≫ P.i.map (R.desc (d' := d') f hf) = f ≫ S.π h' d' :=
  R.π_descend _ _

/-- If f restricts to a map on lower Laurent objects, it preserves the corresponding tails. -/
theorem tail_pres {f : R.L h ⟶ S.L h'} {l l' : ℝ} (hl : l ≤ h) (hl' : l' ≤ h')
    (he : l = h - d) (he' : l' ≤ h' - d') (g : R.L l ⟶ S.L l')
    (hs : R.incl hl ≫ f = g ≫ S.incl hl') :
    (R.tail h d).push f ≤ S.tail h' d' := by
  rw [← R.image_incl hl he, ← image_comp, hs, image_comp]
  refine (push_le_image ..).trans ?_
  rw [S.image_incl hl' (show l' = h' - (h'-l') by ring)]
  exact S.tail_anti _ (by linarith)

theorem slot_hom_ext {B : C} {f g : R.slot h d ⟶ B}
    (e : R.π h d ≫ P.i.map f = R.π h d ≫ P.i.map g) :
    f = g :=
  P.i.map_injective ((cancel_epi _).mp e)

/-- Project a commutative square to compare images. -/
theorem image_push (f : R.L h ⟶ S.L h') (g : R.slot h d ⟶ S.slot h' d')
    (sq : R.π h d ≫ P.i.map g = f ≫ S.π h' d') (X : Subobject (R.L h)) :
    S.image d' (X.push f) = (R.image d X).push g := by
  apply fmap_injective P.i
  rw [fmap_push, fmap_image, fmap_image, ← push_comp, ← push_comp, sq]

theorem cyl_pull_square (f : R.L h ⟶ S.L h') (g : R.slot h d ⟶ S.slot h' d')
    (sq : R.π h d ≫ P.i.map g = f ≫ S.π h' d') (Y : Subobject (S.slot h' d')) :
    R.cyl (Y.pull g) = (S.cyl Y).pull f := by
  rw [cyl, cyl, fmap_pull, ← pull_comp, ← pull_comp, sq]

/-! ## Flags -/

open Filter Topology

theorem left_of_size (f : ℝ → Subobject (R.L h)) (hf : Antitone f)
    (hc : ∀ d, Continuous (fun s => size (R.image d (f s)))) :
    Left f := by
  intro s
  refine R.eq_of_size (le_iInf₂ fun _ ht => hf ht.le) fun d => le_antisymm ?_ ?_
  · exact size_mono (R.image_mono d (le_iInf₂ fun _ ht => hf ht.le))
  apply ge_of_tendsto ((hc d).continuousWithinAt (s := Set.Iio s))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact size_mono (R.image_mono d (iInf₂_le t ht))

theorem left_tail (h) : Left (R.tail h) := by
  apply R.left_of_size _ (R.tail_anti h)
  intro d
  simp only [size_image_tail]
  fun_prop

namespace Jet

variable {R} (J : R.Jet)

theorem left_van (h) : Left (J.van h) := by
  apply R.left_of_size _ (J.van_anti h)
  intro d
  simp only [J.size_van]
  fun_prop

theorem van_top (h) {s} (hs : s ≤ 0) : J.van h s = ⊤ :=
  R.eq_of_size le_top fun d => by simp [J.size_van, max_eq_right hs]

theorem van_bot (h) {s} (hs : J.width ≤ s) : J.van h s = ⊥ :=
  Eq.symm (R.eq_of_size bot_le fun d => by
    rw [image_bot, size_bot, size_van,
      max_eq_left (sub_nonpos.mpr ((le_div_iff₀ J.width_pos).mpr (by
        simpa using hs.trans (le_max_left s 0)))), zero_mul])

theorem van_le_mod (h s) (hs : 0 ≤ s) {d} (hd : 0 ≤ d) :
    J.van h s ≤ J.modJet h s d := by
  unfold modJet
  refine le_combine_iff.mpr fun t => ?_
  rcases le_total t 1 with ht|ht
  · exact (J.van_anti _ (mul_le_of_le_one_right hs ht)).trans le_sup_left
  · rw [R.tail_eq_top _ (mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr ht)), sup_top_eq]
    exact le_top

theorem tail_le_mod (h s) (hs : 0 ≤ s) {d} (hd : 0 ≤ d) :
    R.tail h d ≤ J.modJet h s d := by
  unfold modJet
  refine le_combine_iff.mpr fun t => ?_
  rcases le_total 0 t with ht|ht
  · exact (R.tail_anti _ (mul_le_of_le_one_right hd (by linarith))).trans le_sup_right
  · rw [J.van_top _ (mul_nonpos_of_nonneg_of_nonpos hs ht), top_sup_eq]
    exact le_top

theorem mod_anti (h) {s s'} (hs : 0 ≤ s) (hd : 0 ≤ d) (hs' : s ≤ s') (hd' : d ≤ d') :
    J.modJet h s' d' ≤ J.modJet h s d := by
  unfold modJet
  refine iInf_mono fun t => ?_
  dsimp only
  rcases le_total t 0 with ht|ht
  · rw [J.van_top _ (mul_nonpos_of_nonneg_of_nonpos hs ht), top_sup_eq]
    exact le_top
  rcases le_total 1 t with ht'|ht'
  · rw [R.tail_eq_top _ (mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr ht')), sup_top_eq]
    exact le_top
  exact sup_le_sup (J.van_anti _ (mul_le_mul_of_nonneg_right hs' ht))
    (R.tail_anti _ (mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr ht')))

theorem mod_le (h) {s} (hs : 0 < s) (hd : 0 < d) {x y} (he : x/s + y/d ≤ 1) :
    J.modJet h s d ≤ J.van h x ⊔ R.tail h y := by
  unfold modJet
  refine (combine_le _ _ _ (x/s)).trans ?_
  rw [mul_div_cancel₀ x hs.ne']
  exact sup_le_sup le_rfl (R.tail_anti _ ((div_le_iff₀' hd).mp (by linarith)))

theorem iInf_mod (h) {s} (hs : 0 < s) :
    (⨅ d, ⨅ (_ : 0 < d), J.modJet h s d) = J.van h s := by
  apply le_antisymm _ (le_iInf₂ fun _ hd => J.van_le_mod _ _ hs.le hd.le)
  rw [J.left_van h s]
  refine le_iInf₂ fun t ht => ?_
  suffices (⨅ d, ⨅ (_ : 0 < d), J.modJet h s d) ≤ ⨅ y, J.van h t ⊔ R.tail h y by
    rwa [← sup_iInf_of_directed _ (R.tail_anti h).directed_ge, iInf_tail, sup_bot_eq] at this
  refine le_iInf fun y => ?_
  have hp : 0 < 1 - t/s := sub_pos.mpr ((div_lt_one hs).mpr ht)
  obtain ⟨d,hd⟩ := exists_gt (max (y / (1 - t/s)) 0)
  have h₁ := (le_max_right ..).trans_lt hd
  have h₂ : y/d ≤ 1 - t/s := (div_le_iff₀ h₁).mpr ((div_le_iff₀' hp).mp
    ((le_max_left ..).trans hd.le))
  exact iInf₂_le_of_le d h₁ (J.mod_le _ hs h₁ (by linarith))

end Jet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Run
