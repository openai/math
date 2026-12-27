module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Tau

@[expose] public section

noncomputable section

/-!
# The factorial code

Real and discrete labels, embedded together at factorial moduli.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P3.Zoom
open Probe RAb

def fac (i : ℕ) : ℕ := (i+1).factorial

instance (i : ℕ) : NeZero (fac i) := ⟨(Nat.factorial_pos _).ne'⟩

lemma dvd_fac (m : ℕ) [NeZero m] : ∀ᶠ i in F, m ∣ fac i := by
  apply cofinal
  filter_upwards [eventually_ge_atTop m] with i hi
  exact Nat.dvd_factorial (NeZero.pos m) (hi.trans (Nat.le_succ i))

def Fits (a : Scale) : Prop := ∀ r : ℝ, ∀ᶠ i in F, ⌊r*a i⌋₊ < fac i

lemma fits_τ : Fits τ := by
  intro r
  obtain ⟨n,hn⟩ := exists_nat_gt r
  apply cofinal
  filter_upwards [eventually_ge_atTop n] with i hi
  rw [Nat.floor_lt' (NeZero.ne _)]
  have v : r < i.factorial := hn.trans_le (by exact_mod_cast hi.trans (Nat.self_le_factorial _))
  unfold fac
  rw [Nat.factorial_succ,Nat.cast_mul,mul_comm _ (i.factorial : ℝ)]
  exact mul_lt_mul_of_pos_right v (τ.cast_pos i)

lemma fits_one : Fits 1 := by
  intro r
  apply cofinal
  simpa [fac] using (eventually_ge_atTop ⌊r⌋₊).mono (fun i h =>
    (Nat.lt_succ_of_le h).trans_le (Nat.self_le_factorial _))

end BSD.P3.Zoom

namespace BSD.Probe
open RAb Subobject
lemma factors_on_image {P : Probe.{0}} {X Y Z : P.RAb} (f : X ⟶ Z) (g : Y ⟶ Z) [Mono g]
    (h : Part.image ⊤ f ≤ Part.image ⊤ g) : ∃ k, k ≫ g = f := by
  apply (mk_factors_iff g f).mp
  rwa [← image_le_iff, ← part_le_iff,part_image,part_mk]
end BSD.Probe

namespace BSD.Probe.Stone.Privacy
open P3.Zoom RAb

variable {P : Probe.{0}} {B : P.Stone} (S q : B.Privacy)

abbrev fw : P.up.RAb := RAb.star F _ fun i => q.W (ZMod (fac i))

abbrev fp : P.up.RAb := RAb.star F _ fun i => S.panel q (fac i)

abbrev fpInc : S.fp q ⟶ q.fw := starMap F _ fun _ => S.pInc q _

instance : Mono (S.fpInc q) := mono_starMap (Eventually.of_forall fun _ => inferInstance)

abbrev digitize : P3.Zoom.Star (q.W ℤ) ⟶ q.fw :=
  starMap F _ fun i => q.ambientCast (dvd_zero (fac i))

variable (a : Scale)

/-- Box at the working scale. -/
def pocket (r : ℝ) : (S.fp q).Part :=
  Part.star F _ fun i => S.pBox q (fac i) (r*a i)

lemma digitize_slice (r : ℝ) :
    ((S.lens q a).slice r).image ((S.lens q a).inc ≫ q.digitize) =
      (S.pocket q a r).image (S.fpInc q) := by
  rw [Part.image_comp,Net.image_slice,Net.cut_zoom]
  unfold P3.Zoom.transfer digitize pocket fpInc
  rw [← Part.star_image,← Part.star_image]
  apply Part.star_congr
  refine Eventually.of_forall fun i => ?_
  rw [cut_cub,pBox_image]
  exact image_ibox ..

lemma exists_code :
    ∃ f, f ≫ S.fpInc q = (S.lens q a).inc ≫ q.digitize := by
  apply factors_on_image
  rw [← (S.lens q a).exhaust,Part.image_iSup]
  refine iSup_le fun r => ?_
  rw [digitize_slice]
  exact Part.image_mono _ le_top

def code : (S.lens q a).D ⟶ S.fp q := (S.exists_code q a).choose

@[reassoc] lemma code_inc :
    S.code q a ≫ S.fpInc q = (S.lens q a).inc ≫ q.digitize :=
  (S.exists_code q a).choose_spec

lemma code_image (r : ℝ) : ((S.lens q a).slice r).image (S.code q a) = S.pocket q a r := by
  rw [← Part.same_image (S.fpInc q),← Part.image_comp,code_inc,digitize_slice]

variable {a}

lemma mono_code (ha : Fits a) : Mono (S.code q a) := by
  suffices Mono (S.code q a ≫ S.fpInc q) from mono_of_mono _ (S.fpInc q)
  rw [code_inc,← Subobject.kernel_eq_bot_iff,← le_bot_iff,← Subobject.part_le_iff,
    Subobject.part_kernel, Subobject.part_bot,Part.preimage_comp,
    ← Part.image_le_image_iff (S.lens q a).inc,Part.image_bot,Part.image_preimage,
    ← Subobject.part, Net.hull_part,iSup_inf_eq]
  refine iSup_le fun r => ?_
  rw [Net.cut_zoom,← Part.star_bot (X := fun i => q.W (ZMod (fac i))) F,
    ← Part.star_bot (X := fun _ => q.W ℤ) F]
  unfold P3.Zoom.transfer digitize
  rw [← Part.star_preimage,← Part.star_inf]
  apply Part.star_mono_eventually
  filter_upwards [ha r] with i hi
  rintro U x ⟨hx,e⟩
  exact S.push_zero_on_box (digits_inj hi) hx e

/-! ## Compatibility with multiplication -/

def fpTimes : S.fp q ⟶ S.fp q := starMap F _ fun i => τ i • 𝟙 _

@[reassoc] lemma inflate_code :
    (S.cub q).inflate τ ≫ S.code q τ = S.code q 1 ≫ S.fpTimes q := by
  let t : q.fw ⟶ q.fw := starMap F _ fun i => τ i • 𝟙 _
  have e : S.fpTimes q ≫ S.fpInc q = S.fpInc q ≫ t := by
    unfold fpTimes fpInc t
    rw [← starMap_comp,← starMap_comp]
    simp
  rw [← cancel_mono (S.fpInc q),Category.assoc,code_inc,Net.inflate_inc_assoc,
    Category.assoc,e,code_inc_assoc]
  unfold digitize stretch transferMap t
  rw [← starMap_comp,← starMap_comp]
  simp

/-! ## Reading off all fixed moduli -/

variable (m : ℕ) [NeZero m]

def fwBack : q.fw ⟶ P.diagStar.obj (q.W (ZMod m)) :=
  starMap F _ fun i => if h : m ∣ fac i then q.ambientCast h else 0

def fpBack : S.fp q ⟶ P.diagStar.obj (S.panel q m) :=
  starMap F _ fun i => if h : m ∣ fac i then S.pCast q h else 0

@[reassoc] lemma digitize_back :
    q.digitize ≫ q.fwBack m = P.diagStar.map (q.ambientCast (dvd_zero m)) := by
  unfold digitize fwBack
  rw [← starMap_comp]
  apply starMap_congr
  filter_upwards [dvd_fac m] with i hi
  rw [_root_.dite_eq_left hi]
  exact ambientCast_comp _ _ hi

lemma back_inc :
    S.fpBack q m ≫ P.diagStar.map (S.pInc q m) = S.fpInc q ≫ q.fwBack m := by
  unfold fpBack fpInc fwBack diagStar transferMap
  dsimp only
  rw [← starMap_comp,← starMap_comp]
  apply starMap_congr
  filter_upwards [dvd_fac m] with i hi
  rw [_root_.dite_eq_left hi,_root_.dite_eq_left hi,pCast_inc]

def firm : S.up.panel q.up 0 ⟶ S.fp q :=
  (S.discIso q).hom ≫ S.code q 1

@[reassoc] lemma firm_inc :
    S.firm q ≫ S.fpInc q = S.up.pInc q.up 0 ≫ q.intoDiag 0 ≫ q.digitize := by
  rw [firm,Category.assoc,code_inc]
  exact disc_inc_assoc S q _

@[reassoc] lemma firm_back :
    S.firm q ≫ S.fpBack q m =
      S.up.pCast q.up (dvd_zero m) ≫ (S.pStar q m).hom := by
  rw [← cancel_mono (P.diagStar.map (S.pInc q m)), Category.assoc, back_inc, firm_inc_assoc,
    Category.assoc,pStar_inc,pCast_inc_assoc]
  erw [digitize_back,intoDiag_cast]

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
