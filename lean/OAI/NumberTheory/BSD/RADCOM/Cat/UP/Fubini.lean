module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.DescPP
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.FitsCut
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.FubiniOn
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection

/-!
# Flat to iterated ultraproduct: Fubini
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {κ : ι → Type*} {Ω : Type*}
variable {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
variable {C : Ω → Sheet} [∀ w, (C w).Length]
variable {X Y : ∀ w, (C w).Ob}
variable {A : ∀ w, (C w).Cut}
variable {f g : ∀ w, (C w).Arr}

local notation "W" => fubiniOn U V z

theorem Fits.inner (hx : Fits W X) :
    ∀ᶠ i in (U : Filter _), Fits (V i) (fun j => X (z i j)) := by
  obtain ⟨r,h⟩ := hx
  exact (fubiniOn.eventually.mp h).mono fun _ hi => ⟨r,hi⟩

theorem FitsArr.inner (hf : FitsArr W f) :
    ∀ᶠ i in (U : Filter _), FitsArr (V i) (fun j => f (z i j)) :=
  (hf.src.inner.and hf.tgt.inner).mono fun _ h => ⟨h.1,h.2⟩

theorem FitsCut.inner (ha : FitsCut W A) :
    ∀ᶠ i in (U : Filter _), FitsCut (V i) (fun j => A (z i j)) := by
  induction ha with
  | full hx => exact hx.inner.mono fun _ => FitsCut.full
  | sup _ _ h k => exact (h.and k).mono fun _ hk => hk.1.sup hk.2
  | mono _ h k => exact (k.and (fubiniOn.eventually.mp h)).mono fun _ hk => hk.1.mono hk.2

variable [UPTheory] [∀ i, Small.{1} (κ i)]

theorem Fits.outer (hx : Fits W X) :
    Fits U (fun i => ob (V i) (fun j => X (z i j))) := by
  obtain ⟨r,h⟩ := hx
  refine ⟨r, (fubiniOn.eventually.mp h).mono fun i hi => ?_⟩
  exact le_of_tendsto (ob_rk ⟨r,hi⟩) hi

theorem fits_fubini
    (h : ∀ᶠ i in (U : Filter _), Fits (V i) (fun j => X (z i j)))
    (k : Fits U (fun i => ob (V i) (fun j => X (z i j)))) :
    Fits W X := by
  obtain ⟨r,hk⟩ := k
  obtain ⟨s,hs⟩ := exists_gt r
  exact ⟨s, fubiniOn.eventually.mpr ((h.and hk).mono fun _ hh =>
    (ob_rk hh.1).eventually (ge_mem_nhds (hh.2.trans_lt hs)))⟩

theorem FitsArr.outer (hf : FitsArr W f) :
    FitsArr U (fun i => arr (V i) (fun j => f (z i j))) :=
  .of_on hf.src.outer hf.tgt.outer (.of_forall fun _ => ⟨src_arr .., tgt_arr ..⟩)

theorem FitsCut.outer (ha : FitsCut W A) :
    FitsCut U (fun i => cut (V i) (fun j => A (z i j))) := by
  induction ha with
  | full hx =>
    exact hx.outer.full.congr (hx.inner.mono fun _ h => (cut_full h).symm)
  | sup a b h k =>
    exact (h.sup k).congr ((a.inner.and b.inner).mono fun _ e => (cut_sup e.1 e.2).symm)
  | mono a h k =>
    exact k.mono ((a.inner.and (fubiniOn.eventually.mp h)).mono fun _ e => cut_mono e.1 e.2)

variable [Small.{1} ι] (U V z C)

local notation "Nest" => UP U (fun i => UP (V i) (fun j => C (z i j)))

private def fubPre : PreFun W C Nest where
  ob X := ob U (fun i => ob (V i) (fun j => X (z i j)))
  arr f := arr U (fun i => arr (V i) (fun j => f (z i j)))
  ob_congr _ h := ob_congr ((fubiniOn.eventually.mp h).mono fun _ => ob_congr)
  arr_congr _ h := arr_congr ((fubiniOn.eventually.mp h).mono fun _ => arr_congr)
  arr_on _ := arr_on (.of_forall fun _ => ⟨src_arr .., tgt_arr ..⟩)
  arr_id hx := by
    rw [← arr_id hx.outer]
    exact arr_congr (hx.inner.mono fun _ => arr_id)
  arr_add hf hg _ := by
    rw [← arr_add hf.outer hg.outer]
    exact arr_congr ((hf.inner.and hg.inner).mono fun _ h => arr_add h.1 h.2)
  arr_comp hg hf _ := by
    rw [← arr_comp hg.outer hf.outer]
    exact arr_congr ((hg.inner.and hf.inner).mono fun _ h => arr_comp h.1 h.2)

private instance : (fubPre U V z C).LengthPreserving where
  tendsto_rk hx := fubiniOn.tendsto (hx.inner.mono fun _ => ob_rk) (ob_rk hx.outer)

private instance : (fubPre U V z C).MidExact where
  mid hf hg h := arr_exact hf.outer hg.outer (by
    filter_upwards [hf.inner,hg.inner,fubiniOn.eventually.mp h] with i a b c
    exact arr_exact a b c)

variable [Small.{1} Ω]
variable [∀ w, (C w).Reg]

/-- Going from flat ultraproduct to iterated ultraproduct. If
`fubiniOn.Inj z`, this is an isomorphism. -/
@[no_expose] def fubini : (UP W C).Map Nest := (fubPre U V z C).desc

instance : (fubini U V z C).Total := by unfold fubini; infer_instance

@[instance_reducible, no_expose, instance] def fubiniPP : (fubini U V z C).PP :=
  (fubPre U V z C).descPP

instance : (fubini U V z C).LengthPreserving := by unfold fubini; infer_instance
instance : (fubini U V z C).Reflects := (fubini U V z C).reflects_of_length

variable {U V z C}

theorem fubini_ob (hx : Fits W X) :
    (fubini U V z C).ob (ob W X) = ob U (fun i => ob (V i) (fun j => X (z i j))) :=
  (fubPre U V z C).desc_ob hx

theorem fubini_arr (hf : FitsArr W f) :
    (fubini U V z C).arr (arr W f) = arr U (fun i => arr (V i) (fun j => f (z i j))) :=
  (fubPre U V z C).desc_arr hf

theorem fubini_cut (ha : FitsCut W A) :
    (fubini U V z C).cut (cut W A) = cut U (fun i => cut (V i) (fun j => A (z i j))) := by
  induction ha using FitsCut.induction_sup with
  | sup _ _ a b h k =>
    rw [cut_sup a b, Map.cut_sup, h, k, ← cut_sup a.outer b.outer]
    exact cut_congr ((a.inner.and b.inner).mono fun _ t => (cut_sup t.1 t.2).symm)
  | single X A hx h =>
    rw [← im_arr_incl hx h, Map.cut_im _ (Map.dom_all ..) (Map.dom_all ..),
      fubini_arr hx.incl, ← cut_im hx.incl.outer]
    exact cut_congr ((hx.inner.and (fubiniOn.eventually.mp h)).mono fun _ t =>
      im_arr_incl t.1 t.2)

instance : (fubini U V z C).StrictAdd where
  zero := by rw [← ob_zero W C, fubini_ob fits_zero]; simp
  fst x y _ _ := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    obtain ⟨Y,hy,rfl⟩ := ob_lift y
    rw [← arr_fst hx hy, fubini_arr (hx.fst hy), fubini_ob hx, fubini_ob hy,
      ← arr_fst hx.outer hy.outer]
    exact arr_congr ((hx.inner.and hy.inner).mono fun _ h => arr_fst h.1 h.2)
  snd x y _ _ := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    obtain ⟨Y,hy,rfl⟩ := ob_lift y
    rw [← arr_snd hx hy, fubini_arr (hx.snd hy), fubini_ob hx, fubini_ob hy,
      ← arr_snd hx.outer hy.outer]
    exact arr_congr ((hx.inner.and hy.inner).mono fun _ h => arr_snd h.1 h.2)

theorem injective_fubini_ob : Function.Injective (fubini U V z C).ob := by
  intro x y e
  obtain ⟨X,hx,rfl⟩ := ob_lift x
  obtain ⟨Y,hy,rfl⟩ := ob_lift y
  rw [fubini_ob hx, fubini_ob hy] at e
  apply ob_congr
  rw [fubiniOn.eventually]
  filter_upwards [hx.inner, hy.inner, ob_reflect hx.outer hy.outer e] with i h k eq
  exact ob_reflect h k eq

variable (hz : fubiniOn.Inj z)
include hz

theorem bijective_fubini_ob : Function.Bijective (fubini U V z C).ob := by
  refine ⟨injective_fubini_ob, fun x => ?_⟩
  obtain ⟨X,hx,rfl⟩ := ob_lift x
  choose A h e using fun i => ob_lift (X i)
  obtain ⟨B,eq⟩ := hz.extend (X := fun w => (C w).Ob) A
  have hB : Fits W B := by
    apply fits_fubini
    · simp only [eq]
      exact .of_forall h
    · simp only [eq,e]
      exact hx
  exact ⟨ob W B, by rw [fubini_ob hB]; simp only [eq,e]⟩

theorem fubini_cutSurj : (fubini U V z C).CutSurj where
  cut_surj x _ a ha := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    rw [fubini_ob hx] at ha
    obtain ⟨A,hA,rfl⟩ := cut_lift_on hx.outer ha
    choose! B h e using fun i (hi : Fits (V i) (fun j => X (z i j))) =>
      cut_lift_on hi (hA i)
    obtain ⟨B',eq⟩ := hz.extend (X := fun w => (C w).Cut) B
    have le : ∀ᶠ w in (W : Filter _), B' w ≤ (X w).full := by
      rw [fubiniOn.eventually]
      simp only [eq]
      exact hx.inner.mono fun i hi => .of_forall (h i hi)
    refine ⟨cut W B', ?_, ?_⟩
    · rw [← cut_full hx]
      exact cut_mono hx.full le
    · rw [fubini_cut (hx.cut le)]
      simp only [eq]
      exact cut_congr (hx.inner.mono e)

theorem fubini_isEquiv : (fubini U V z C).IsEquiv where
  toCutSurj := fubini_cutSurj hz
  ess_surj y := by
    obtain ⟨x,rfl⟩ := (bijective_fubini_ob hz).2 y
    exact ⟨_, Map.tgt_link _ (Map.dom_all ..)⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
