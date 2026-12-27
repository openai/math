module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Run.RunAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Operators on literal Laurent slots

A matrix family of entrywise bounded log rate acts on the Laurent
objects up to this fee. This action is compatible with local and
global jets. We also note detection of global vanishing from Laurent
vanishing, at a single place.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter _root_.CategoryTheory CategoryTheory Limits Subobject SharedCat P3.Jets

namespace Count

variable {σ : Scale} (c c' : Coords σ) (F : Level) (z : Place F)
variable (h h' : ℝ)

open Classical in
/-- Laurent action, used when `h'-h` is a fee for M. -/
def laur (M : Mat c c' z.Completion) : (c.run F z).L h ⟶ (c'.run F z).L h' :=
  if hM : LocalMatBound σ (h'-h) M then
    (c'.run F z).lift
      (fun d => (c.run F z).π h d ≫ (proCat σ).i.map (slotMap c c' F z h d h' d M)) (by
        intro d d' le
        rw [← (c.run F z).π_move (sub_le_sub_left le h)]
        simp only [Category.assoc, ← Functor.map_comp, Run.short, Coords.run_move]
        congr 2
        rw [← slotMap_one le_rfl (sub_le_sub_left le h'),
          ← slotMap_one le_rfl (sub_le_sub_left le h),
          slotMap_comp (.of_shorter hM le_rfl) (.one le_rfl (sub_le_sub_left le h')),
          slotMap_comp (.one le_rfl (sub_le_sub_left le h)) (.of_shorter hM le_rfl)]
        simp)
  else 0

variable {c c' F z h h'} {M N : Mat c c' z.Completion}

@[reassoc]
theorem laur_π (hM : LocalMatBound σ (h'-h) M) (d) :
    laur c c' F z h h' M ≫ (c'.run F z).π h' d =
      (c.run F z).π h d ≫ (proCat σ).i.map (slotMap c c' F z h d h' d M) := by
  rw [laur, _root_.dite_eq_left hM, Run.lift_π]

theorem laur_congr (hM : LocalMatBound σ (h'-h) M)
    (he : ∀ᶠ n in σ.f, M n = N n) :
    laur c c' F z h h' M = laur c c' F z h h' N := by
  apply Run.hom_ext; intro d
  rw [laur_π hM, laur_π (hM.congr he), slotMap_congr (.of_shorter hM le_rfl) he]

theorem laur_add (hM : LocalMatBound σ (h'-h) M) (hN : LocalMatBound σ (h'-h) N) :
    laur c c' F z h h' (M+N) = laur c c' F z h h' M + laur c c' F z h h' N := by
  apply Run.hom_ext; intro d
  rw [laur_π (hM.add hN), Preadditive.add_comp, laur_π hM, laur_π hN,
    slotMap_add (.of_shorter hM le_rfl) (.of_shorter hN le_rfl),
    Functor.map_add, Preadditive.comp_add]

theorem laur_zero : laur c c' F z h h' 0 = 0 := by
  apply Run.hom_ext; intro d
  rw [laur_π .zero, slotMap_zero, Functor.map_zero, comp_zero, zero_comp]

theorem laur_one [∀ n, DecidableEq (c n)] (le : h ≤ h') :
    laur c c F z h h' 1 = (c.run F z).incl le := by
  apply Run.hom_ext; intro d
  rw [laur_π (.mono .one (sub_nonneg.mpr le)),
    Run.incl_π _ le (sub_le_sub_right le d), slotMap_one le (sub_le_sub_right le d)]
  rfl

theorem laur_comp {c'' : Coords σ} {h'' : ℝ} {N : Mat c' c'' z.Completion}
    (hM : LocalMatBound σ (h'-h) M) (hN : LocalMatBound σ (h''-h') N) :
    laur c c' F z h h' M ≫ laur c' c'' F z h' h'' N =
      laur c c'' F z h h'' (fun n => N n * M n) := by
  apply Run.hom_ext; intro d
  rw [Category.assoc, laur_π hN, laur_π_assoc hM, ← Functor.map_comp,
    slotMap_comp (.of_shorter hM le_rfl) (.of_shorter hN le_rfl),
    laur_π ((hN.mul hM c'.slow).mono (by linarith))]

theorem laur_incl {h''} (hM : LocalMatBound σ (h'-h) M) (le : h' ≤ h'') :
    laur c c' F z h h' M ≫ (c'.run F z).incl le = laur c c' F z h h'' M := by
  classical
  rw [← laur_one, laur_comp hM (.mono .one (sub_nonneg.mpr le))]
  simp

theorem image_laur_push (hM : LocalMatBound σ (h'-h) M)
    (U : Subobject ((c.run F z).L h)) (d) :
    (c'.run F z).image d (U.push (laur c c' F z h h' M)) =
      ((c.run F z).image d U).push (slotMap c c' F z h d h' d M) := by
  apply fmap_injective (proCat σ).i
  rw [Run.fmap_image, ← push_comp, laur_π hM, push_comp, ← Run.fmap_image, fmap_push]

theorem image_laur (hM : LocalMatBound σ (h'-h) M) (d) :
    (c'.run F z).image d (imageSubobject (laur c c' F z h h' M)) =
      imageSubobject (slotMap c c' F z h d h' d M) := by
  rw [← push_top, image_laur_push hM, Run.image_top, push_top]

theorem laur_le_span {V : Spaces c' z.Completion}
    (hM : LocalMatBound σ (h'-h) M)
    (he : ∀ᶠ n in σ.f, ∀ x, (M n).mulVec x ∈ V n) :
    imageSubobject (laur c c' F z h h' M) ≤ c'.span F z h' V := by
  refine (Run.le_iff_image _).mpr fun d => ?_
  rw [image_laur hM, Coords.image_span]
  exact slotMap_image_le_span (.of_shorter hM le_rfl) he

theorem span_le_laur_kernel {U : Spaces c z.Completion}
    (hM : LocalMatBound σ (h'-h) M)
    (he : ∀ᶠ n in σ.f, ∀ x ∈ U n, (M n).mulVec x = 0) :
    c.span F z h U ≤ kernelSubobject (laur c c' F z h h' M) := by
  refine push_eq_bot_iff.mp (Run.ext_image _ fun d => ?_)
  rw [image_laur_push hM, Coords.image_span, Run.image_bot, push_eq_bot_iff]
  exact slotSpan_le_kernel (.of_shorter hM le_rfl) he

theorem MatBound.laur {p q : Pole} {M : Mat c c'} (hM : MatBound σ F (q-p) M)
    (z) :
    LocalMatBound σ (q.down F z - p.down F z) (localMat F z M) := by
  simpa using hM.loc z

@[reassoc]
theorem eval_laur {p q : Pole} {M : Mat c c'}
    (hp : p.Valid F) (hq : q.Valid F) (hM : MatBound σ F (q-p) M) (z) :
    c.eval F p z (p.down F z) ≫ laur c c' F z (p.down F z) (q.down F z) (localMat F z M) =
      (proCat σ).i.map (roomMap c c' F p q M) ≫ c'.eval F q z (q.down F z) := by
  apply Run.hom_ext; intro d
  rw [Category.assoc, laur_π (hM.laur z), Category.assoc,
    c'.eval_π hq le_rfl, c.eval_π_assoc hp le_rfl, ← Functor.map_comp, ← Functor.map_comp,
    roomMap_evalSlot hp hq le_rfl le_rfl hM (.of_shorter (hM.laur z) le_rfl)]

theorem range_laur {M : Mat c c z.Completion} (hM : LocalMatBound σ (h-h) M)
    (he : ∀ᶠ n in σ.f, M n * M n = M n) :
    imageSubobject (laur c c F z h h M) = c.span F z h (fun n => (M n).mulVecLin.range) := by
  refine le_antisymm (laur_le_span hM (.of_forall fun n x => ⟨x,rfl⟩))
    ((Run.le_iff_image _).mpr fun d => ?_)
  rw [image_laur hM, Coords.image_span]
  have hs : Safe σ h d h d M := .of_shorter hM le_rfl
  refine CountCat.le_of_in fun I y hy => CountCat.in_image.mpr ⟨y,?_⟩
  obtain ⟨x,hx,hxy,rfl⟩ := in_slotSpan.mp hy
  rw [slotMap_read hs hx, slotRead_eq (hs.run hx) hx]
  refine Near.zero.congr (he.mono fun n he => funext fun i => ?_)
  obtain ⟨b,hb⟩ := hxy n i; change (M n).mulVec b = _ at hb
  change 0 = (M n).mulVec (x n i) - x n i
  rw [← hb, Matrix.mulVec_mulVec, he, sub_self]

theorem size_laur {M : Mat c c z.Completion} (hM : LocalMatBound σ (h-h) M)
    (he : ∀ᶠ n in σ.f, M n * M n = M n)
    {a : ℝ} {r : ℕ → ℝ} (hr : Tendsto r σ.f (nhds a))
    (hl : ∀ᶠ n in σ.f, r n * c.card n ≤ (M n).rank) (d) :
    a * len ((c.run F z).slot h d) ≤
      size ((c.run F z).image d (imageSubobject (laur c c F z h h M))) := by
  rw [range_laur hM he, Coords.image_span, size_slotSpan, Run.len_slot, Coords.run_weight,
    mul_comm (max d 0), ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (le_max_right d 0)
  refine le_of_tendsto_of_tendsto (hr.mul c.fits) (tendsto_dimVol_finrank _) ?_
  filter_upwards [hl] with n hn
  rw [← mul_div_assoc, mul_left_comm (r n)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (by positivity)) (σ.s_pos n).le

theorem laur_tail {d} (hd : 0 ≤ d) (hM : LocalMatBound σ (h'-d-h) M) :
    imageSubobject (laur c c' F z h h' M) ≤ (c'.run F z).tail h' d := by
  rw [← laur_incl hM (sub_le_self h' hd), ← (c'.run F z).image_incl (sub_le_self h' hd) rfl,
    ← push_top, push_comp, ← push_top]
  exact push_mono _ le_top

end Count

namespace Canvas
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
variable (C : Canvas) {ι : Type} [Fintype ι] [DecidableEq ι]
variable (P : ι → Pencil) (a : ι → ℚ)

/-- Local detection of global vanishing, at a single sector. -/
theorem pull_eval_jet (z : Place C.F) (i : ι) [(P i).IsArith] (b : (P i).Point)
    (ha : ∀ i, 0 < a i) (hb : (P i).GoodPoint b C.F)
    {p} (hp : Pole.Valid p C.F) (s : ℝ) :
    ((C.localJet P a z i b ha hb).van (p.down C.F z) s).pull
      ((C.coords P a).eval C.F p z (p.down C.F z)) =
    ((C.jetScore P a p i b).level s).fmap _ := by
  refine le_antisymm ?_ (push_le_iff_le_pull.mp (C.eval_localJet P a z i b ha hb hp le_rfl s))
  obtain ⟨q,hq,-,h⟩ := matrix_bound a hb s⁺
  let d := C.window P a i (Rows.rows C s)
  let M : Mat (C.coords P a) d := fun n => matrix P a i b n 0 (rows s n)
  have hM : MatBound (C.scale ι) C.F (p+q-p) M := by
    rw [add_sub_cancel_left]
    exact h (.rows C s) le_rfl (fun _ => 0)
  rw [jetScore_level hp hb, (jetTest_kernel hp (hp.add hq) hM
    (Eventually.of_forall fun _ _ => vanish_matrix ..)).jetCut hp, fmap_kernel]
  have := d.mono_eval (hp.add hq) (z := z) le_rfl
  rw [← kernelSubobject_comp_mono _ (d.eval C.F (p+q) z ((p+q).down C.F z)),
    ← congrArg (kernelSubobject ·) (eval_laur hp (hp.add hq) hM z),
    kernel_comp]
  exact pull_mono _ (span_le_laur_kernel (hM.laur z) (.of_forall fun _ _ => id))

theorem laur_le_jet (z : Place C.F) (i : ι) (b : (P i).Point)
    (ha : ∀ i, 0 < a i) (hb : (P i).GoodPoint b C.F) {h h' s : ℝ}
    {M : Mat (C.coords P a) (C.coords P a) z.Completion}
    (hM : LocalMatBound (C.scale ι) (h'-h) M)
    (he : ∀ᶠ n in C.u.f, ∀ j, (M n).col j ∈ localKer P a C.F z i b n (rows s n)) :
    imageSubobject (laur (C.coords P a) (C.coords P a) C.F z h h' M) ≤
      (C.localJet P a z i b ha hb).van h' s := by
  refine laur_le_span hM (he.mono fun n hn x => ?_)
  have hl : (M n).mulVecLin.range ≤ localKer P a C.F z i b n (rows s n) := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j,rfl⟩; exact hn j
  exact hl ⟨x,rfl⟩

end Canvas
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
