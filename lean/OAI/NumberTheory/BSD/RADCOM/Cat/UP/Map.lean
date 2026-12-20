module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.DescPP
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.FitsCut
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection

/-!
# Rank ultraproduct of a family of uniformly bounded functors
-/

public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable {D : ι → Sheet} [∀ i, (D i).Length] (F : ∀ i, (C i).Map (D i))
variable [∀ i, (F i).Total] [∀ i, (F i).PP]

variable (U)

/-- Uniform rank bound, on lengths of all subquotients. -/
class Uniform : Prop where
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in (U : Filter ι),
    ∀ (X : (C i).Ob) (A B : (C i).Cut), A ≤ B → B ≤ X.full →
      len ((F i).cut B) - len ((F i).cut A) ≤ M * (len B - len A)

variable {U F}

omit [∀ i, (F i).Total] in
theorem Uniform.of_scaling (c : ℝ)
    (h : ∀ᶠ i in (U : Filter ι), ∀ (X : (C i).Ob) (A : (C i).Cut), A ≤ X.full →
      len ((F i).cut A) = c * len A) :
    Uniform U F := by
  refine ⟨⟨max c 0, le_max_right .., ?_⟩⟩
  filter_upwards [h] with i hi X A B hAB hB
  rw [hi X B hB, hi X A (hAB.trans hB), ← mul_sub]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (sub_nonneg.mpr (len_mono hAB))

theorem Uniform.of_scaling_rk [∀ i, (C i).Reg] (c : ℝ)
    (h : ∀ᶠ i in (U : Filter ι), ∀ X, ((F i).ob X).rk = c * X.rk) :
    Uniform U F := by
  apply of_scaling c
  filter_upwards [h] with i hi X A hA
  rw [← Ob.im_incl hA, Map.cut_imT, Arr.len_im, Arr.len_im,
    ((F i).mono_arrT (Ob.mono_incl ..)).len_eq, (Ob.mono_incl ..).len_eq, Map.src_arr, hi]

instance [∀ i, (F i).LengthPreserving] : Uniform U F :=
  Uniform.of_scaling 1 (.of_forall fun i _ _ h => by
    rw [one_mul]; exact (F i).len_cut (Map.dom_all ..) h)

variable (F)

theorem fits_ob_iff [∀ i, (F i).LengthPreserving] : Fits U (fun i => (F i).ob (X i)) ↔ Fits U X := by
  unfold Fits
  simp only [Map.rk_ob _ (Map.dom_all ..)]

variable [Uniform U F]

theorem Fits.ob (hx : Fits U X) : Fits U (fun i => (F i).ob (X i)) := by
  obtain ⟨M,hM,h⟩ := Uniform.bound (U := U) (F := F)
  obtain ⟨r,k⟩ := hx
  refine ⟨M*r, ?_⟩
  filter_upwards [h,k] with i hi ki
  have t := hi (X i) _ _ bot_le le_rfl
  rw [Map.cut_fullT, Map.cut_bot, Cut.len_bot, Cut.len_bot, sub_zero, sub_zero] at t
  exact t.trans (mul_le_mul_of_nonneg_left ki hM)

theorem FitsArr.arr (hf : FitsArr U f) : FitsArr U (fun i => (F i).arr (f i)) :=
  .of_on (hf.src.ob F) (hf.tgt.ob F)
    (.of_forall fun _ => ⟨Map.src_arr .., Map.tgt_arr ..⟩)

theorem FitsCut.cut (ha : FitsCut U A) : FitsCut U (fun i => (F i).cut (A i)) := by
  induction ha using FitsCut.induction_sup with
  | single X A hx h => exact (hx.ob F).cut (h.mono fun i => (F i).cut_le_fullT)
  | sup _ _ _ _ h k =>
    simp only [Map.cut_sup]
    exact h.sup k

variable [Small.{1} ι] [UPTheory]
variable (U)

@[expose] def mapPre : PreFun U C (UP U D) where
  ob X := ob U (fun i => (F i).ob (X i))
  arr f := arr U (fun i => (F i).arr (f i))
  ob_congr _ h := ob_congr (h.mono fun _ => congrArg _)
  arr_congr _ h := arr_congr (h.mono fun _ => congrArg _)
  arr_on _ := arr_on (.of_forall fun _ => ⟨Map.src_arr .., Map.tgt_arr ..⟩)
  arr_id hx := by
    simp only [Map.arr_idT]
    exact arr_id (hx.ob F)
  arr_add hf hg h := by
    rw [← arr_add (hf.arr F) (hg.arr F)]
    exact arr_congr (h.mono fun i => (F i).arr_addT)
  arr_comp hg hf h := by
    rw [← arr_comp (hg.arr F) (hf.arr F)]
    exact arr_congr (h.mono fun i => (F i).arr_compT)

instance [∀ i, (F i).LengthPreserving] : (mapPre U F).LengthPreserving where
  tendsto_rk hx := (ob_rk (hx.ob F)).congr fun _ => Map.rk_ob _ (Map.dom_all ..)

instance : (mapPre U F).MidExact where
  mid hf hg h := arr_exact (hf.arr F) (hg.arr F) (h.mono fun i => (F i).exact_arrT)

instance : (mapPre U F).Inverts where
  iso {f} d := by
    obtain ⟨M,_,h⟩ := Uniform.bound (U := U) (F := F)
    refine Denom.iso ⟨d.fits.arr F, ?_, ?_⟩
    · have z := d.ker.const_mul M
      rw [mul_zero] at z
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
        (.of_forall fun _ => Cut.len_nonneg _) ?_
      filter_upwards [h] with i hi
      have t := hi _ _ _ bot_le (f i).ker_le_full
      rwa [Map.cut_kerT, Map.cut_bot, Cut.len_bot, Cut.len_bot, sub_zero, sub_zero] at t
    · have z := d.coker.const_mul M
      rw [mul_zero] at z
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
        (.of_forall fun _ => sub_nonneg.mpr (Arr.len_le_tgt _)) ?_
      filter_upwards [h] with i hi
      have t := hi _ _ _ (f i).im_le_full le_rfl
      rwa [Map.cut_imT, Map.cut_fullT, ← Map.tgt_arr] at t

variable [∀ i, (C i).Reg]

/-- Rank ultraproduct of uniformly bounded PP functors. -/
@[expose] def map : (UP U C).Map (UP U D) := (mapPre U F).desc

instance : (map U F).Total := by unfold map; infer_instance
instance : (map U F).PP := (mapPre U F).descPP
instance [∀ i, (F i).LengthPreserving] : (map U F).LengthPreserving := by unfold map; infer_instance
instance [∀ i, (F i).LengthPreserving] : (map U F).Reflects := (map U F).reflects_of_length

variable {U}

theorem map_ob (hx : Fits U X) :
    (map U F).ob (ob U X) = ob U (fun i => (F i).ob (X i)) :=
  (mapPre U F).desc_ob hx

theorem map_arr (hf : FitsArr U f) :
    (map U F).arr (arr U f) = arr U (fun i => (F i).arr (f i)) :=
  (mapPre U F).desc_arr hf

theorem map_cut (ha : FitsCut U A) :
    (map U F).cut (cut U A) = cut U (fun i => (F i).cut (A i)) := by
  induction ha using FitsCut.induction_sup with
  | sup _ _ a b h k =>
    simp only [Map.cut_sup]
    rw [cut_sup a b, Map.cut_sup, h, k, cut_sup (a.cut F) (b.cut F)]
  | single X A hx h =>
    rw [← im_arr_incl hx h, Map.cut_imT, map_arr F hx.incl, ← cut_im (hx.incl.arr F)]
    exact cut_congr (h.mono fun i hi => by rw [← Map.cut_imT, Ob.im_incl hi])

theorem len_map_cut_of_scaling (c : ℝ)
    (h : ∀ᶠ i in (U : Filter ι), ∀ (X : (C i).Ob) (A : (C i).Cut), A ≤ X.full →
      len ((F i).cut A) = c * len A) {x : (UP U C).Ob} {a} (ha : a ≤ x.full) :
    len ((map U F).cut a) = c * len a := by
  obtain ⟨X,hx,rfl⟩ := ob_lift x
  obtain ⟨A,hA,rfl⟩ := cut_lift_on hx ha
  have t := hx.cut (.of_forall hA)
  rw [map_cut F t]
  exact tendsto_nhds_unique (cut_len (t.cut F))
    (((cut_len t).const_mul c).congr' (h.mono fun i hi => (hi _ _ (hA i)).symm))

instance [∀ i, (F i).StrictAdd] : (map U F).StrictAdd where
  zero := by
    rw [← ob_zero (C := C) (U := U), map_ob F fits_zero]
    simp only [Map.ob_zero, ob_zero]
  fst x y _ _ := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    obtain ⟨Y,hy,rfl⟩ := ob_lift y
    rw [← arr_fst hx hy, map_arr F (hx.fst hy), map_ob F hx, map_ob F hy]
    simp only [Map.arr_fstT]
    exact arr_fst (hx.ob F) (hy.ob F)
  snd x y _ _ := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    obtain ⟨Y,hy,rfl⟩ := ob_lift y
    rw [← arr_snd hx hy, map_arr F (hx.snd hy), map_ob F hx, map_ob F hy]
    simp only [Map.arr_sndT]
    exact arr_snd (hx.ob F) (hy.ob F)

theorem injective_map_ob (h : ∀ᶠ i in (U : Filter ι), Function.Injective (F i).ob) :
    Function.Injective (map U F).ob := by
  intro x y e
  obtain ⟨X,hx,rfl⟩ := ob_lift x
  obtain ⟨Y,hy,rfl⟩ := ob_lift y
  rw [map_ob F hx, map_ob F hy] at e
  apply ob_congr
  filter_upwards [h, ob_reflect (hx.ob F) (hy.ob F) e] with i hi he using hi he

theorem surjective_map_ob [∀ i, (F i).LengthPreserving] (h : ∀ i, Function.Surjective (F i).ob) :
    Function.Surjective (map U F).ob := by
  intro y
  obtain ⟨Y,hy,rfl⟩ := ob_lift y
  choose X e using fun i => h i (Y i)
  have hx := (fits_ob_iff F (X := X) (U := U)).mp (by simp only [e]; exact hy)
  exact ⟨ob U X, (map_ob F hx).trans (ob_congr (.of_forall e))⟩

instance [∀ i, (F i).CutSurj] : (map U F).CutSurj where
  cut_surj x _ b h := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    rw [map_ob F hx] at h
    obtain ⟨B,hB,rfl⟩ := cut_lift_on (hx.ob F) h
    choose A a e using fun i => Map.CutSurj.cut_surj _ ((F i).dom_all _) _ (hB i)
    refine ⟨cut U A, ?_, (map_cut F (hx.cut (.of_forall a))).trans (cut_congr (.of_forall e))⟩
    rw [← cut_full hx]
    exact cut_mono hx.full (.of_forall a)

variable [∀ i, (F i).LengthPreserving]

section
variable {F} (l : ∀ i, (F i).Link)

omit [Small.{1} ι] [UPTheory] [∀ i, (C i).Reg] [∀ i, (F i).Total] [Uniform U F] in
theorem fits_link_iff :
    Fits U (fun i => (l i).tgt) ↔ Fits U (fun i => (l i).src) := by
  simp only [Fits, Map.Link.rk_tgt]

omit [Small.{1} ι] [UPTheory] [∀ i, (C i).Reg] in
theorem fits_iso (h : Fits U (fun i => (l i).src)) :
    FitsArr U (fun i => (l i).iso) :=
  .of_on (h.ob F) ((fits_link_iff l).mpr h) (.of_forall fun i => (l i).iso_on)

/-- Rank ultraproduct of links. -/
@[expose] def mapLink (h : Fits U (fun i => (l i).src)) : (map U F).Link where
  src := ob U (fun i => (l i).src)
  tgt := ob U (fun i => (l i).tgt)
  iso := arr U (fun i => (l i).iso)
  dom := Map.dom_all ..
  iso_on := by rw [map_ob F h]; exact arr_on (.of_forall fun i => (l i).iso_on)
  isIso := arr_iso (fits_iso l h) (.of_forall fun i => (l i).isIso)

end

instance [∀ i, (F i).EssSurj] : (map U F).EssSurj where
  ess_surj y := by
    obtain ⟨Y,hy,rfl⟩ := ob_lift y
    choose l e using fun i => Map.EssSurj.ess_surj (F := F i) (Y i)
    exact ⟨mapLink l ((fits_link_iff l).mp (by simp only [e]; exact hy)),
      ob_congr (.of_forall e)⟩

instance [∀ i, (F i).Embeds] : (map U F).Embeds where
instance [∀ i, (F i).IsEquiv] : (map U F).IsEquiv where

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
